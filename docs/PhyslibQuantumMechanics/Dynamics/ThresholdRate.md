# Finite observation time at a square-root threshold

Module `PhyslibQuantumMechanics.Dynamics.ThresholdRate`, source [`PhyslibQuantumMechanics/Dynamics/ThresholdRate.lean`](../../../PhyslibQuantumMechanics/Dynamics/ThresholdRate.lean).

## Overview

A three-dimensional quadratic dispersion gives a spectral weight proportional to
the square root of the energy above threshold. Its slope diverges at the threshold.
The variation over an energy interval of width δ is still bounded by a constant
times √δ. Integrating this bound against the squared sinc gives an error of order
1/√t with the same constant at every incident energy.

## Key results

* `firstRate_error_le_of_sqrt_bound` needs only a bound on variation from the
  incident energy and measurability.
* `firstRate_sqrt_error_le` applies to a square-root profile with any threshold.
* `firstRate_at_threshold` and `thresholdMoment_pos` show that the exponent is sharp.

The rate is the leading perturbative term for a continuum of final states.

### `PhyslibQuantumMechanics.Dynamics.Transitions.firstRate_error_le_of_sqrt_bound`

**An explicit finite-time bound** for a weight with half-Hölder variation
about E₀. No derivative or upper cut-off is needed.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.firstRate_error_le_of_sqrt_bound {ħ t C : ℝ}
  {W : ℝ → ℝ} (hħ : 0 < ħ) (ht : 0 < t) (E₀ : ℝ) (hm : Measurable W) (hC : 0 ≤ C)
  (h : ∀ (E : ℝ), |W E - W E₀| ≤ C * √|E - E₀|) :
  |PhyslibQuantumMechanics.Dynamics.Transitions.firstRate ħ E₀ W t - 2 * Real.pi / ħ * W E₀| ≤
    12 * C / ħ * √(2 * ħ / t)
```

Hypotheses:

- `hħ : 0 < ħ`
- `ht : 0 < t`
- `hm : Measurable W`
- `hC : 0 ≤ C`
- `h : ∀ (E : ℝ), |W E - W E₀| ≤ C * √|E - E₀|`

### `PhyslibQuantumMechanics.Dynamics.Transitions.firstRate_sqrt_error_le`

A square-root spectral density above a threshold B, extended by zero below.
The same error bound holds at, above and below the threshold.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.firstRate_sqrt_error_le {ħ t C : ℝ} (hħ : 0 < ħ)
  (ht : 0 < t) (E₀ B : ℝ) (hC : 0 ≤ C) :
  |PhyslibQuantumMechanics.Dynamics.Transitions.firstRate ħ E₀ (fun E => C * √(E - B)) t -
        2 * Real.pi / ħ * (C * √(E₀ - B))| ≤
    12 * C / ħ * √(2 * ħ / t)
```

Hypotheses:

- `hħ : 0 < ħ`
- `ht : 0 < t`
- `hC : 0 ≤ C`

### `PhyslibQuantumMechanics.Dynamics.Transitions.thresholdMoment`

The universal constant in the rate at threshold.

```lean
def PhyslibQuantumMechanics.Dynamics.Transitions.thresholdMoment : ℝ
```

Definition:

```lean
def thresholdMoment : ℝ := ∫ x : ℝ, √x * sinc x ^ 2
```

### `PhyslibQuantumMechanics.Dynamics.Transitions.thresholdMoment_pos`

The moment is finite and strictly positive.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.thresholdMoment_pos :
  0 < PhyslibQuantumMechanics.Dynamics.Transitions.thresholdMoment
```

### `PhyslibQuantumMechanics.Dynamics.Transitions.firstRate_at_threshold`

**Sharpness.** At the threshold itself, a nonzero square-root profile gives
exactly a constant times 1/√t. Its golden-rule limit is zero.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.firstRate_at_threshold {ħ t : ℝ} (hħ : 0 < ħ)
  (ht : 0 < t) (B C : ℝ) :
  PhyslibQuantumMechanics.Dynamics.Transitions.firstRate ħ B (fun E => C * √(E - B)) t =
    2 * C / ħ * √(2 * ħ / t) * PhyslibQuantumMechanics.Dynamics.Transitions.thresholdMoment
```

Hypotheses:

- `hħ : 0 < ħ`
- `ht : 0 < t`
