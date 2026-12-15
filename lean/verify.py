#!/usr/bin/env python3
"""Rebuild in a temporary directory, recheck proof dependencies, replay declarations."""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = """ListBudget Rigidity FourBounds RateCriterion Partition BinaryCore BinaryToAll
ThreeBoxes SupportLogic Translation BornThree HiddenModel FourPaths Schur
ResponseTest BornFour FifthPath DualCapacity Sequential Delay FamilySupport KernelGeometry RecordGeometry""".split()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
VERSION = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]


def run(args, env, cwd=ROOT):
    proc = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8")
    if proc.returncode:
        raise SystemExit(proc.stdout or "Command failed: " + " ".join(map(str, args)))
    return proc.stdout.strip()


def verify(build):
    if {src.stem for src in ROOT.glob("*.lean")} != set(MODULES):
        raise SystemExit("Module list does not match the Lean sources.")
    env = dict(os.environ, LEAN_PATH=str(build))
    bootstrap = os.environ.get("LEAN", "lean")
    try:
        prefix = Path(run([bootstrap, "--print-prefix"], env).splitlines()[-1])
    except FileNotFoundError:
        raise SystemExit("Lean not found. Use elan or set LEAN to the Lean executable.")
    lean, checker = (prefix / "bin" / s for s in ("lean", "leanchecker"))
    env["PATH"] = str(prefix / "bin") + os.pathsep + env.get("PATH", "")
    version = run([lean, "--version"], env)
    if "version " + VERSION + "," not in version:
        raise SystemExit(f"Expected v{VERSION}, found {version}")
    print(version, flush=True)
    names = []
    legacy = {"ThreeBoxes", "SupportLogic", "Translation", "BornThree"}
    revision = {"FifthPath", "Sequential", "DualCapacity", "Delay", "FamilySupport", "KernelGeometry", "RecordGeometry"}
    orig = added = 0
    private_count = 0
    for module in MODULES:
        src = ROOT / (module + ".lean")
        content = src.read_text(encoding="utf-8")
        if re.findall(r"^namespace (\w+)", content, re.M) != [module]:
            raise SystemExit(f"Check the namespace in {src.name}.")
        # Public theorem declarations in this project start in column 1.
        exports = re.findall(r"^theorem ([^\s:({]+)", content, re.M)
        private_count += len(re.findall(r"^private theorem ", content, re.M))
        if module in legacy:
            orig += len(exports)
        if module in revision:
            added += len(exports)
        names.extend(module + "." + x for x in exports)
        if re.search(r"\b(sorry|admit|sorryAx|native_decide|unsafe|implemented_by)\b"
                     r"|^\s*(?:public |private )?(?:axiom|opaque)\s", content, re.M):
            raise SystemExit("Check unsupported declaration or tactic in " + src.name)
        output = run([lean, "-j2", "-DwarningAsError=true", "-o",
                      build / (module + ".olean"), src.name], env)
        if "sorryAx" in output or "warning:" in output:
            raise SystemExit(output)
        print(f"OK  {src.name:<22}  public theorems {len(exports):3}  "
              f"sha256 {hashlib.sha256(src.read_bytes()).hexdigest()}", flush=True)
    if len(names) != len(set(names)):
        raise SystemExit("Duplicate theorem names.")
    # Run a new import-only audit, outside the source namespaces.
    audit = build / "Audit.lean"
    audit.write_text("".join("import " + m + "\n" for m in MODULES)
                     + "\n".join("#print axioms " + n for n in names) + "\n",
                     encoding="utf-8")
    result = run([lean, "-j2", "-DwarningAsError=true", audit.name], env, build)
    seen = set()
    used = set()
    for line in result.splitlines():
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]"
                             r"|does not depend on any axioms)", line)
        if not match:
            raise SystemExit("Unrecognized audit output: " + line)
        name, raw = match.groups()
        axioms = {item.strip() for item in (raw or "").split(",") if item.strip()}
        if axioms - ALLOWED:
            raise SystemExit(f"Unexpected dependency in {name}: {axioms - ALLOWED}")
        seen.add(name)
        used.update(axioms)
    if seen != set(names):
        raise SystemExit("Incomplete audit: " + str(seen ^ set(names)))
    print(f"Axiom audit passed for {len(seen)} public theorems. "
          f"{private_count} private lemmas compiled.")
    print("Axioms used across all public theorems: " + ", ".join(sorted(used)))
    # Explicit module names are important. Without them leanchecker scans the search path.
    replay = run([checker, "--verbose", *MODULES], env, build)
    replayed = set(re.findall(r"^replaying (\w+)$", replay, re.M))
    if replayed != set(MODULES):
        raise SystemExit("Incomplete kernel replay:\n" + replay)
    print(f"leanchecker replay passed for all {len(replayed)} source modules.")
    print(f"Public declarations: {orig} historical, {len(names)-orig-added} earlier core, {added} new in v2.")
    print("PASS")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="conditional-proofs-") as work:
        verify(Path(work))
