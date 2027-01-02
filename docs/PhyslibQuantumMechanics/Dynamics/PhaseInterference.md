# Interference between integrated phases

Module `PhyslibQuantumMechanics.Dynamics.PhaseInterference`, source [`PhyslibQuantumMechanics/Dynamics/PhaseInterference.lean`](../../../PhyslibQuantumMechanics/Dynamics/PhaseInterference.lean).

## Overview

When several first-order amplitudes feed the same vector on the next
application of the interaction, their complex coefficients add before
taking a norm. Summing their individual norms can overestimate that
norm even when each individual oscillation is evaluated exactly.

At sufficiently small positive times the sinc factors of any two chosen
modes are positive. Their integrated phases then point in the same
direction only if their energy gaps coincide. This gives a strict
triangle inequality on part of every positive time interval as soon
as the family contains two distinct gaps.

## Key results

* `continuous_phaseIntegral` gives continuity in the observation time.
* `integral_norm_phaseIntegral_le` bounds one integrated norm by its phase weight.
* `integral_norm_sum_phaseIntegral_le` compares the coherent sum with
  the sum of the individual norms.
* `integral_norm_sum_phaseIntegral_lt_iff` characterises strict improvement.

## Hypotheses

The energy gaps are real and form a finite family, possibly empty or
with repetitions. The strict comparison requires positive ħ and positive
time. The comparison concerns the time integral of the norm, so it allows
isolated times when different modes happen to align.

### `PhyslibQuantumMechanics.Dynamics.Transitions.continuous_phaseIntegral`

The integrated phase of one free mode varies continuously in time.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.continuous_phaseIntegral (ħ Δ : ℝ) :
  Continuous fun s => PhyslibQuantumMechanics.Dynamics.Transitions.phaseIntegral ħ s Δ
```

### `PhyslibQuantumMechanics.Dynamics.Transitions.phaseIntegral_zero_gap`

A mode with zero gap contributes the full linear term.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.phaseIntegral_zero_gap (ħ t : ℝ) :
  PhyslibQuantumMechanics.Dynamics.Transitions.phaseIntegral ħ t 0 = -(Complex.I / ↑ħ) * ↑t
```

### `PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound_neg`

The phase bound is unchanged when the sign of the gap is reversed.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound_neg (ħ t Δ : ℝ) :
  PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t (-Δ) =
    PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t Δ
```

### `PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound_mono`

Extending the time interval can only increase the phase bound.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound_mono {ħ : ℝ} (hħ : 0 < ħ) (Δ : ℝ) :
  Monotone fun t => PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t Δ
```

Hypotheses:

- `hħ : 0 < ħ`

### `PhyslibQuantumMechanics.Dynamics.Transitions.integral_norm_phaseIntegral_le`

The integrated norm for a single mode is at most the observation
time times the phase bound evaluated at the midpoint.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.integral_norm_phaseIntegral_le {ħ t : ℝ} (hħ : 0 < ħ)
  (ht : 0 ≤ t) (Δ : ℝ) :
  ∫ (s : ℝ) in 0..t, ‖PhyslibQuantumMechanics.Dynamics.Transitions.phaseIntegral ħ s Δ‖ ≤
    t * PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ (t / 2) Δ
```

Hypotheses:

- `hħ : 0 < ħ`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Dynamics.Transitions.integral_norm_sum_phaseIntegral_le`

Combining the amplitudes before taking a norm can only reduce
the time-integrated bound.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.integral_norm_sum_phaseIntegral_le.{u_1} {t : ℝ}
  {ι : Type u_1} [Fintype ι] (ħ : ℝ) (ht : 0 ≤ t) (Δ : ι → ℝ) :
  ∫ (s : ℝ) in 0..t, ‖∑ j, PhyslibQuantumMechanics.Dynamics.Transitions.phaseIntegral ħ s (Δ j)‖ ≤
    ∑ j, ∫ (s : ℝ) in 0..t, ‖PhyslibQuantumMechanics.Dynamics.Transitions.phaseIntegral ħ s (Δ j)‖
```

Hypotheses:

- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Dynamics.Transitions.integral_norm_sum_phaseIntegral_lt_iff`

**Strict interference criterion.** The time integral of the norm
of the sum is strictly below the sum of the individual integrals
exactly when two energy gaps differ. Identical gaps give equality
even when their common value is nonzero.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.integral_norm_sum_phaseIntegral_lt_iff.{u_1} {ħ t : ℝ}
  {ι : Type u_1} [Fintype ι] (hħ : 0 < ħ) (ht : 0 < t) (Δ : ι → ℝ) :
  ∫ (s : ℝ) in 0..t, ‖∑ j, PhyslibQuantumMechanics.Dynamics.Transitions.phaseIntegral ħ s (Δ j)‖ <
      ∑ j,
        ∫ (s : ℝ) in 0..t, ‖PhyslibQuantumMechanics.Dynamics.Transitions.phaseIntegral ħ s (Δ j)‖ ↔
    ∃ j k, Δ j ≠ Δ k
```

Hypotheses:

- `hħ : 0 < ħ`
- `ht : 0 < t`
