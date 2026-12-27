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

## Phase scans and the maximum signed Bell score

For an equally weighted input with relative phase π/3, shifting both of Bob’s phases by 0.331186π raises the calculated signed CHSH value from 1.43069 to 2.82841. Alice’s phases stay fixed. Three correlations determine the whole scan. Over 1,444 scanned points, this prediction agrees with direct propagation to within 5.72 × 10⁻¹³.

The chart uses two 14-rung ladders. [The infinite-ladder proof](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/35dffc6d6bfd665c467e63b83715efdda2dd5e3e/PhyslibQuantumMechanics/Nonlocality/BraggFringe.lean#L132) finds the optimum at fixed drive, frequencies and phase calibration offset on each arm. For a balanced input it [guarantees a value above 2.826](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/35dffc6d6bfd665c467e63b83715efdda2dd5e3e/PhyslibQuantumMechanics/Nonlocality/BraggContrast.lean#L238) after optimisation. Every rung counts before detector losses.

![A joint phase shift raises the signed CHSH value above two for a balanced pair. Changing the input weights can reduce the maximum below two.](nonlocality/bragg-fringe/bragg-fringe.png)

[Chart](nonlocality/bragg-fringe/bragg-fringe.png) · [Phase scans](nonlocality/bragg-fringe/comparison.csv) · [Optimal phases](nonlocality/bragg-fringe/optimum.csv) · [Reproduction archive](nonlocality/bragg-fringe/bragg-fringe.zip)

Extract the archive and follow `bragg-fringe/README.md` to run the direct propagations, compare the predictions and regenerate the figure.

These files use the library’s [Apache 2.0 licence](LICENSE).
