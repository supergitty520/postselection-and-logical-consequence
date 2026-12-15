# Effective implication in postselected measurements

*The four-path exception and the geometry of possible records*

**Version 2.0 · Preprint · 15 December 2026**

[Read the paper](paper/postselection.pdf) · [Proof index](PROOFS.md) · [Lean sources](lean/) · [Audit logs](verification/logs/) · [中文导读](NOTES.zh.md)

This repository pairs each paper with the proofs and verification scripts used for that version.

| Version | Paper on Zenodo | GitHub release | Lean source |
|---|---|---|---|
| 2.0 | [10.5281/zenodo.25243977](https://doi.org/10.5281/zenodo.25243977) | [v2.0.0](https://github.com/supergitty520/postselection-and-logical-consequence/releases/tag/v2.0.0) | [8b2743d](https://github.com/supergitty520/postselection-and-logical-consequence/tree/8b2743d6143c2753097a9b212c953753d6d33240/lean) |
| 1.0 | [10.5281/zenodo.25238993](https://doi.org/10.5281/zenodo.25238993) | [v1.0.0](https://github.com/supergitty520/postselection-and-logical-consequence/releases/tag/v1.0.0) | [4db9898](https://github.com/supergitty520/postselection-and-logical-consequence/tree/4db989854671144d86538c0b64bc3aee2a80623d/lean) |

The four-path exception in Version 1.0 motivates the question in Section 8 of Version 2.0. Which inferences remain valid when the probabilities change? The original paper is preserved under its own DOI. Section 10.3 describes the changes, including the correction to Eq. (17). The author's conjecture about logic emerging under physical conditions, including the structure of spacetime itself, remains open.

The PDF links to the [proof commit](https://github.com/supergitty520/postselection-and-logical-consequence/tree/8b2743d6143c2753097a9b212c953753d6d33240/lean). The release adds the paper, the index and documentation. The Lean and verification files match the proof commit exactly. The paper carries the [CC BY-NC-ND 4.0 license](https://creativecommons.org/licenses/by-nc-nd/4.0/). This statement concerns the paper only.

## How to read the results

* Sections 2–4 fix the path projections and the Lüders update. With at least three positive paths and nonzero success without the intermediate measurement, binary agreement can conceal a discrepancy only on four paths. The maximum total variation discrepancy is 1/6.
* Section 5 characterizes a particular classical simulation by subset inequalities. Both success and failure on each path matter. The statement covers arbitrary path ranks and a fixed terminal effect, with the kernel identities specified there.
* Section 6 reduces the four-path conditions to observed rates under additional assumptions. It also shows what sequential data add. The worked example distinguishes two models even though the operations commute.
* Section 7 corrects the first formula in Eq. (17) of v1 for fifth-path weights above 1/2. At 3/4 the correct maximum is 3/40. The limit at zero is unchanged. The statistical examples are designs under specified assumptions.
* Section 8 shows exactly which implications hold on a finite record with a possible premise. Two experiments agree on the pullbacks of all common implications exactly when their possible records have the same images. Under the shared-weight and positivity assumptions, matching all implications on successful block labels requires exactly that every relevant binary block probability be positive. This includes the four-path example with a discrepancy of 1/6. The quantum criterion is a pair of subspace conditions.
* Section 9 separates order, timing resolution and elapsed time. The operational comparison is a test of a prespecified model class on a single counterevent. Varying the timing of measurements does not test a variation in the geometry of spacetime itself. The conjecture in Section 1 remains open. No experimental data are reported.
* Section 10 gives proof coverage and a crosswalk to Lean. Replaying the formalizations does not establish physical emergence, historical priority or independent peer review.

## Reproduce the checks

Use Python 3.10 or newer with assertions enabled and the official Lean 4.29.1 distribution including `leanchecker`. The Python checks and Lean proofs use their respective standard libraries. From the root of this directory run

```sh
python3 -B lean/verify.py
python3 -B verification/run_all.py
```

When using elan the script probes Lean inside `lean/`, which contains the toolchain pin. Otherwise put that distribution's `bin` directory on PATH or set `LEAN` to its Lean executable. The verifier compiles in a new temporary directory, treats warnings as errors, checks each public theorem's axiom dependencies, then replays all 23 modules with `leanchecker`. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The replay uses the same Lean kernel. A regular build is also available via `cd lean && lake build`.

[Lean log](verification/logs/lean.txt) lists hashes and counts for the 253 public theorem declarations and the count of 81 private lemmas. Of the public declarations, 39 belong to historical examples, 128 to the earlier core and 86 to seven new modules. The [numerical log](verification/logs/numerical.txt) covers all five scripts. Finite matrix and probability examples use rational arithmetic. Sample-size calculations use floating-point logarithms. Assertions in a grid search check that grid only.

| New source | What is formalized | Inputs or paper arguments |
|---|---|---|
| [DualCapacity](lean/DualCapacity.lean) | Finite success/failure budgets, subset necessity and allocated transition components | Operator reduction, integration, flow existence and full realization |
| [Sequential](lean/Sequential.lean) | Finite singleton domination, implications of signed probes and the finite example | Identification of the probe rates with quantum probabilities |
| [FifthPath](lean/FifthPath.lean) | Gram form, split cases, maximum, counterexample and error bounds | Physical embedding in a measurement protocol |
| [Delay](lean/Delay.lean) | Two-dimensional characteristic identity, scalar bounds, rotation example and interval algebra | Operator norm step, general dimension, optimality by interpolation and statistical coverage |
| [FamilySupport](lean/FamilySupport.lean) | Nonvacuous implication, support recovery, event restriction, comparison and transfer of successful labels | Nonnegative finite weights, common event meanings, block weights and denominators |
| [KernelGeometry](lean/KernelGeometry.lean) | Complex-coordinate trace identity and vanishing on the joint column span across preparations | Supplied factors for positive operators, basis enumeration and the support identification |
| [RecordGeometry](lean/RecordGeometry.lean) | Two-map comparison, joint-span conditions and their conditional form for the record law normalized by each preparation’s success probability | Nonnegative probabilities, exhaustive duplicate-free bases, two Born identities for joint records or three after conditioning, including positive success trace per preparation |

The historical [SupportLogic](lean/SupportLogic.lean) supplies the finite mass lemma. Its older predicate permits vacuous premises. The manuscript uses `FamilySupport.valid` instead. The restriction map is checked for surjectivity, equality on supported events and Boolean operations. The quotient isomorphism is given on paper.

## Rebuild the manuscript

The three vector figures are included. Regenerating them is optional and needs ReportLab 4. With Tectonic and its TeX resources available, run

```sh
cd paper
python3 -B draw_figure.py
python3 -B draw_branch.py
python3 -B draw_support.py
tectonic main.tex
```

The resulting `main.pdf` corresponds to the published `paper/postselection.pdf`. Its binary metadata can vary between builds. The package manifest `SHA256SUMS` authenticates files only against the supplied copy of the manifest. It is not a signed timestamp. The baseline log is retained from the early 15-module build and does not describe the current release.
