# Binary compatibility and the four-path exception in postselected quantum measurements

[Read the working manuscript](paper/postselection.pdf) · [LaTeX source](paper/main.tex) · [Formal checks](lean/) · [Numerical checks](verification/) · [中文说明](NOTES.zh.md)

A private research manuscript with machine-checked components. No claim of peer review or historical priority is made.

## Main results

For at least three positive-weight paths in a fixed Lüders experiment with positive unmeasured success probability, the conditional probabilities of all binary partitions force agreement for every partition except possibly with four paths. In that case the maximum three-outcome total variation discrepancy is $1/6$.

For one-dimensional paths and a uniform terminal filter, the paper gives an allocation criterion for a restricted classical simulation. If all seven four-path binary comparisons pass, three measured pairing rates decide this criterion. Under only four singleton tests a local condition is also needed. The simulation assumptions concern shared hidden transition kernels, beyond equality of observed frequencies.

## Rebuild and check

Use Python 3.9+ and Lean 4.29.1 (standard library only). With elan installed the pinned toolchain is selected in the Lean directory. To select an existing Lean executable explicitly, set the environment variable `LEAN` to its absolute path.

```sh
python3 -B lean/verify.py
python3 -B verification/verify_four.py
python3 -B verification/verify_capacity.py
python3 -B verification/verify_examples.py
```

The first command rebuilds every module in a temporary directory, fails on compiler warnings, checks public theorem dependencies and invokes `leanchecker` on each named module. The kernel replay uses the same Lean implementation. The three Python scripts run without additional packages. A separate `lake build` in `lean/` is supported. The compiled logs are under [verification/logs](verification/logs/). The initial baseline log belongs to the 15-module version before the rate criterion was added.

## What has been formalized

| Manuscript | Main entry points | Inputs or limits |
| --- | --- | --- |
| Single-pair recovery and full compatibility | `Partition.recover`, `Partition.compatible_iff_zero` | Finite real block-weight representation |
| Binary agreement, outside four paths | `BinaryToAll.binary_iff_all` | Positive fine weights, symmetric coefficients with zero diagonal |
| Four paths | `FourBounds.eliminate`, `paired`, `converse`, `allSix`, `sharp` | Normalized tests and PSD quadratic form for the bound |
| Coordinate example | `BornFour.every_binary`, `three`, `observed_rates` | Explicit real coordinates and a fixed final effect |
| Restricted simulation | `HiddenModel.graph_capacity`, `Schur.compose`, `Schur.implementation` | Finite response-level necessity and explicit transition algebra |
| Pairing rates, allocations, cost and examples | `RateCriterion.singles_criterion`, `binary_criterion`, `nonuniform`, `budget_minimum`, `binary_eighth`, `same_rates`, `signed_allocation` | Four paths, algebraic capacities, and the 15 partition costs |

The general Hilbert-space reduction, max-flow argument for arbitrary size, operational interpretation of the coupling, error bounds and claims about physical implementations remain outside the full Lean proof chain. Related three-box and translation modules come from the earlier study. They are checked in the same build but are not needed for the paper's main conclusions.

## Build the article

```sh
cd paper
tectonic main.tex
```

The resulting `main.pdf` is the manuscript. The checked-in copy is named `postselection.pdf`. The vector diagram is included as `feasible.pdf`. Rebuilding it with `python3 draw_figure.py` requires ReportLab 4. An internet connection may be needed for the first TeX bundle download. The journal references and DOI links are in [references.tex](paper/references.tex).

The paper discloses substantial AI assistance with mathematical development, text and verification. Keep this disclosure with any externally circulated copy.
