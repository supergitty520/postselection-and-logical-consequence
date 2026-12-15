"""Run the five local numerical checks. No third-party packages required."""
import subprocess
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run the checks with assertions enabled.")

root=Path(__file__).resolve().parent
for script in ("verify_four.py", "verify_capacity.py", "verify_examples.py", "verify_revision.py", "verify_support.py"):
    print("==",script,"==",flush=True)
    subprocess.run([sys.executable,"-B",script],cwd=root,check=True)
print("All five checks passed.")
