# Two-atom Bragg observations · 27 December 2026

## Where to resume

[PR #28](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/28) on `formalise/bragg-pair` builds on [PR #26](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/26) on `formalise/bragg-splitter`. Earlier stages are [#21](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/21) and [#23](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/23). [ColdAtoms #96](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/96) pins the verified proof revision [e6a3d0a](https://github.com/TonyXTYan/physlib_QuantumMechanics/commit/e6a3d0a2d47f2e5a92e12008531660346e9e9bee).

[BraggObservation](../../../PhyslibQuantumMechanics/Dynamics/BraggObservation.lean) pulls the negative port back through the infinite ladder. Rung one scores −1 and every other rung scores +1. [BraggPair](../../../PhyslibQuantumMechanics/Nonlocality/BraggPair.lean) proves each signed observation vector differs from ideal by at most 0.0199 times the input norm. The four nonnegative outcome weights sum to the incident weight, including zero. Mode assignment and preparation are assumed. ColdAtoms handles detector losses.

## What passed

The build passed and the reference generator wrote 62 pages covering 1,651 declarations.

`checked 2146 declarations; standard axioms only: true`

Across 1,210 numerical examples, direct propagation on 14 rungs per atom and the two local port calculations agreed within 3 × 10⁻¹² on each probability. This checks the sign convention at a finite cutoff. The [figure, data and reproduction archive](https://github.com/TonyXTYan/physlib_QuantumMechanics/tree/a15029b42d381b2ca2bfe86445e184d7d497016f/nonlocality/bragg-pair) are pinned on `assets-only`.

## Next proof

[Issue #31](https://github.com/TonyXTYan/physlib_QuantumMechanics/issues/31) proposes exact phase covariance. First prove from [IsLadderSolution](../../../PhyslibQuantumMechanics/Dynamics/BraggLadder.lean#L214-L217) that multiplying rung n by exp(i n h) shifts the drive phase by h. Use uniqueness to obtain the factor exp(i(1−j)h) for the negative port from input j.

Keep frequencies, drive strength, duration and calibration offset fixed on each arm. For positive incident weight derive the normalised fringe and optimise Bob’s common phase shift, including zero visibility. Retain every rung. Independently drifting settings still require the perturbation bounds.
