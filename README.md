# Quantum mechanics figures and data

`assets-only` stores figures, data and downloadable files for [physlib_QuantumMechanics](https://github.com/TonyXTYan/physlib_QuantumMechanics). It has its own root commit and no build workflows. Keep its history separate from the library. Add new commits, never merge or rewrite this branch, and link to a specific commit so that earlier results remain reproducible.

## Bragg splitter calibration

The figure shows 303 numerical examples for a square pulse of duration 25π. The dashed line is the Lean bound for the exact 14-rung evolution. The curves use floating-point diagonalisation. See [pull request #26](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/26) for the proofs and assumptions.

![Numerical port probabilities and state errors for a 14-rung Bragg splitter.](dynamics/bragg-splitter/splitter.png)

[Chart](dynamics/bragg-splitter/splitter.png) · [Data](dynamics/bragg-splitter/comparison.csv) · [Reproduction archive](dynamics/bragg-splitter/bragg-splitter.zip)

Extract the archive and follow `bragg-splitter/README.md` to regenerate the chart and data.

These files use the library’s [Apache 2.0 licence](LICENSE).
