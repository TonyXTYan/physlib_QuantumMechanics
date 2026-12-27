# Two-atom Bragg observations · 27 December 2026

## Where to resume

Review `formalise/bragg-fringe` for [#31](https://github.com/TonyXTYan/physlib_QuantumMechanics/issues/31) after the two-atom observations in #28. For other libraries the proof commit is [35dffc6](https://github.com/TonyXTYan/physlib_QuantumMechanics/commit/35dffc6d6bfd665c467e63b83715efdda2dd5e3e).

[PR #28](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/28) on `formalise/bragg-pair` builds on [PR #26](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/26) on `formalise/bragg-splitter`. Earlier stages are [#21](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/21) and [#23](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/23). [ColdAtoms #96](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/96) pins the verified proof revision [e6a3d0a](https://github.com/TonyXTYan/physlib_QuantumMechanics/commit/e6a3d0a2d47f2e5a92e12008531660346e9e9bee).

[BraggObservation](../../../PhyslibQuantumMechanics/Dynamics/BraggObservation.lean) pulls the negative port back through the infinite ladder. Rung one scores −1 and every other rung scores +1. [BraggPair](../../../PhyslibQuantumMechanics/Nonlocality/BraggPair.lean) proves each signed observation vector differs from ideal by at most 0.0199 times the input norm. The four nonnegative outcome weights sum to the incident weight, including zero. Mode assignment and preparation are assumed. ColdAtoms handles detector losses.

## Checks for #28

The build passed and the reference generator wrote 62 pages covering 1,651 declarations.

`checked 2146 declarations; standard axioms only: true`

Across 1,210 numerical examples, direct propagation on 14 rungs per atom and the two local port calculations agreed within 3 × 10⁻¹² on each probability. This checks the sign convention at a finite cutoff. The [figure, data and reproduction archive](https://github.com/TonyXTYan/physlib_QuantumMechanics/tree/a15029b42d381b2ca2bfe86445e184d7d497016f/nonlocality/bragg-pair) are pinned on `assets-only`.

## Exact fringe and optimisation

[The proof for #31](https://github.com/TonyXTYan/physlib_QuantumMechanics/commit/35dffc6d6bfd665c467e63b83715efdda2dd5e3e) assumes that each arm keeps its own drive strength, frequencies, duration and phase calibration offset fixed during the scan. Independently drifting settings still need the perturbation bounds from #28.

- [BraggPhase](../../../PhyslibQuantumMechanics/Dynamics/BraggPhase.lean#L93) gives the transition factor exp(i(n−j)h). At rung one only the transition from input zero gains a phase.
- [BraggFringe](../../../PhyslibQuantumMechanics/Nonlocality/BraggFringe.lean#L74) expresses the raw product score as B + Re(K exp(−i(a+b))). The singles are constant. For a nonzero input, divide both coefficients by the incident weight. The maximum signed CHSH value is 2B + 2√2 |K| using the normalised coefficients. A common shift of Bob's two settings attains it, even at K = 0.
- [Fringe](../../../PhyslibQuantumMechanics/Nonlocality/Fringe.lean) recovers both coefficients from three correlations. Use `integrable_fringe_coefficients` and `integral_fringe` for mixtures. Integrate raw complex coefficients before taking the modulus.
- [BraggContrast](../../../PhyslibQuantumMechanics/Nonlocality/BraggContrast.lean#L218) supplies `fixed_scan_bounds` for fixed phases. Weight T and mismatch D enter linearly through τT + D/(2τ) for any τ > 0. For a single pair of ladders with equal nonzero input magnitudes, `balanced_scan` guarantees signed CHSH above 2.826 after optimisation, before detector loss.

The build passed 6,723 jobs. The reference generator wrote 66 pages covering 1,689 declarations.

`checked 2190 declarations; standard axioms only: true`

The [chart, phase scans, optimum table and reproduction archive](https://github.com/TonyXTYan/physlib_QuantumMechanics/tree/ea65a6f92a5792430776dab746209c3a36532df4/nonlocality/bragg-fringe) are pinned on `assets-only`. The prediction from three correlations agreed with direct propagation on 14 rungs per arm within 5.72 × 10⁻¹³ over 1,444 scan points. A clean extraction reproduced the chart and both CSVs byte for byte. These checks use finite ladders.

## Further work

For ColdAtoms, account for detector loss using the constant singles and add the rejected weight before dividing by the full packet weight. The fixed scan can use `bellS_fringe_fixed` to bound the real part directly. Fitting phases from finite data would also require accounting for statistical errors and keeping the calibration data separate from the test or justifying adaptive choices.
