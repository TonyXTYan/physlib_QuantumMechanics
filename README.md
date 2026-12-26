# Quantum mechanics figures and data

`assets-only` stores figures, data and downloadable files for [physlib_QuantumMechanics](https://github.com/TonyXTYan/physlib_QuantumMechanics). It has its own root commit and no build workflows. Keep its history separate from the library. Add new commits, never merge or rewrite this branch, and link to a specific commit so that earlier results remain reproducible.

## Bragg splitter calibration

The figure shows 303 numerical examples for a square pulse of duration 25π. The dashed line is the Lean bound for the exact 14-rung evolution. The curves use floating-point diagonalisation. See [pull request #26](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/26) for the proofs and assumptions.

![Numerical port probabilities and state errors for a 14-rung Bragg splitter.](dynamics/bragg-splitter/splitter.png)

[Chart](dynamics/bragg-splitter/splitter.png) · [Data](dynamics/bragg-splitter/comparison.csv) · [Reproduction archive](dynamics/bragg-splitter/bragg-splitter.zip)

Extract the archive and follow `bragg-splitter/README.md` to regenerate the chart and data.

## Two Bragg observations

These numerical examples count every momentum rung. A direct calculation with 196 two-atom basis states agrees with the four probabilities calculated from the two local negative ports to within 2.7 × 10⁻¹² across 1,210 samples. The figure shows how the initial weights affect the fringe. See [pull request #28](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/28) for the infinite-ladder proofs and assumptions.

![Interference fringes for equal and unequal incident weights, and the difference from the ideal fringes.](nonlocality/bragg-pair/pair-fringe.png)

[Chart](nonlocality/bragg-pair/pair-fringe.png) · [Data](nonlocality/bragg-pair/comparison.csv) · [Reproduction archive](nonlocality/bragg-pair/bragg-pair.zip)

Extract the archive and follow `bragg-pair/README.md` to regenerate the chart and data.

These files use the library’s [Apache 2.0 licence](LICENSE).
