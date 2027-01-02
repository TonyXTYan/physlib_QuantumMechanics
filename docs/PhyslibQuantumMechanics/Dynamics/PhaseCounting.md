# Phase bounds from counts in energy windows

Module `PhyslibQuantumMechanics.Dynamics.PhaseCounting`, source [`PhyslibQuantumMechanics/Dynamics/PhaseCounting.lean`](../../../PhyslibQuantumMechanics/Dynamics/PhaseCounting.lean).

## Overview

In a finite family of modes, count the gaps in each interval of radius r
about zero. If each count is at most C r + D, summing the absolute phase
bounds costs a logarithm of the ratio between the largest and smallest
radii. For the squares of the bounds, the term proportional to C grows
only linearly in the observation time.

The proof integrates over the reciprocal radius s. A mode with gap Δ
contributes at every positive s up to half its phase bound, since then
|Δ| ≤ 1/s. The part before 1/U is charged to the full number of modes.
The count is only needed from radius ħ/t to U.

## Key results

* `sum_phaseBound_le_of_count` estimates the sum of the phase bounds.
* `sum_phaseBound_sq_le_of_count` estimates their sum of squares.

## Hypotheses

The observation time t and ħ are positive and U ≥ ħ/t. The constants
C and D are nonnegative. The gaps may repeat or vanish. The count
includes the endpoints of each energy window and counts modes with
multiplicity.

### `PhyslibQuantumMechanics.Dynamics.Transitions.sum_phaseBound_le_of_count`

**Sum of the phase bounds.** The term proportional to the slope C
of the counting estimate depends logarithmically on the ratio of radii.
The offset D allows a cluster of coincident energies at resonance.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.sum_phaseBound_le_of_count.{u_1} {ι : Type u_1}
  (A : Finset ι) (gap : ι → ℝ) {ħ t U C D : ℝ} (hħ : 0 < ħ) (ht : 0 < t) (hU : ħ / t ≤ U)
  (hC : 0 ≤ C) (hD : 0 ≤ D)
  (hc : ∀ r ∈ Set.Icc (ħ / t) U, ↑{j ∈ A | |gap j| ≤ r}.card ≤ C * r + D) :
  ∑ j ∈ A, PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t (gap j) ≤
    2 * ↑A.card / U + 2 * C * Real.log (U / (ħ / t)) + 2 * D * (t / ħ)
```

Hypotheses:

- `hħ : 0 < ħ`
- `ht : 0 < t`
- `hU : ħ / t ≤ U`
- `hC : 0 ≤ C`
- `hD : 0 ≤ D`
- `hc : ∀ r ∈ Set.Icc (ħ / t) U, ↑{j ∈ A | |gap j| ≤ r}.card ≤ C * r + D`

### `PhyslibQuantumMechanics.Dynamics.Transitions.sum_phaseBound_sq_le_of_count`

**Sum of the squared phase bounds.** Linear growth of the window
count gives a term linear in t. A constant contribution to the count
costs a term quadratic in t.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.sum_phaseBound_sq_le_of_count.{u_1} {ι : Type u_1}
  (A : Finset ι) (gap : ι → ℝ) {ħ t U C D : ℝ} (hħ : 0 < ħ) (ht : 0 < t) (hU : ħ / t ≤ U)
  (hC : 0 ≤ C) (hD : 0 ≤ D)
  (hc : ∀ r ∈ Set.Icc (ħ / t) U, ↑{j ∈ A | |gap j| ≤ r}.card ≤ C * r + D) :
  ∑ j ∈ A, PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t (gap j) ^ 2 ≤
    4 * ↑A.card / U ^ 2 + 8 * C * (t / ħ) + 4 * D * (t / ħ) ^ 2
```

Hypotheses:

- `hħ : 0 < ħ`
- `ht : 0 < t`
- `hU : ħ / t ≤ U`
- `hC : 0 ≤ C`
- `hD : 0 ≤ D`
- `hc : ∀ r ∈ Set.Icc (ħ / t) U, ↑{j ∈ A | |gap j| ≤ r}.card ≤ C * r + D`
