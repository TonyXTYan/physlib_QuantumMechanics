# A resolvent estimate for a finite family of modes

Module `PhyslibQuantumMechanics.Dynamics.ModeResolvent`, source [`PhyslibQuantumMechanics/Dynamics/ModeResolvent.lean`](../../../PhyslibQuantumMechanics/Dynamics/ModeResolvent.lean).

## Overview

A rank-one perturbation couples free modes through one scalar amplitude.
Suppose bⱼ are the components of a perturbed eigenstate, with sum u,
and that (y − Δⱼ)bⱼ = aⱼu. Here y is the perturbed energy gap, Δⱼ is
a free gap and aⱼ describes the coupling to mode j.

At time t the imaginary shift iħ/t in the free resolvent keeps every
denominator away from zero. Summing the component equations relates
the resolvent at the perturbed gap to a weighted sum over the free gaps.
When the weighted coupling is small, the latter controls the amplitude
even if y is unknown.

## Key results

* `norm_modeResolvent_le` compares the free resolvent to the phase bound.
* `modeResolvent_sum_eq` gives the exact identity for the sum.
* `phaseBound_mul_norm_le_resolvent` bounds the weighted amplitude at the
  perturbed gap by six times the norm of the free resolvent sum.

## Hypotheses

Time and ħ are positive. The family is finite, the energy gaps are real
and the amplitudes and couplings may be complex. The bound assumes
that the sum of the coupling magnitudes weighted by the free phase
bounds is at most one half. The identity requires no smallness assumption.

### `PhyslibQuantumMechanics.Dynamics.Transitions.modeResolvent`

Resolvent of a single mode with energy resolution ħ/t.

```lean
def PhyslibQuantumMechanics.Dynamics.Transitions.modeResolvent (ħ t x : ℝ) : ℂ
```

Definition:

```lean
noncomputable def modeResolvent (ħ t x : ℝ) : ℂ :=
  ((x : ℂ) + I * ((ħ / t : ℝ) : ℂ))⁻¹
```

### `PhyslibQuantumMechanics.Dynamics.Transitions.norm_modeResolvent_le`

The imaginary shift bounds the resolvent by t/ħ. The real gap
also bounds it by the inverse gap magnitude away from resonance.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.norm_modeResolvent_le {ħ t : ℝ} (hħ : 0 < ħ)
  (ht : 0 < t) (x : ℝ) :
  ‖PhyslibQuantumMechanics.Dynamics.Transitions.modeResolvent ħ t x‖ ≤
    PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t x
```

Hypotheses:

- `hħ : 0 < ħ`
- `ht : 0 < t`

### `PhyslibQuantumMechanics.Dynamics.Transitions.modeResolvent_sum_eq`

**Resolvent identity for a common amplitude.** Multiply each
component equation by its free resolvent and sum. The complex
couplings enter through one scalar factor on the left.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.modeResolvent_sum_eq.{u_1} {ħ t : ℝ} {ι : Type u_1}
  [Fintype ι] {b a : ι → ℂ} {Δ : ι → ℝ} {y : ℝ} {u : ℂ} (hħ : 0 < ħ) (ht : 0 < t)
  (hsum : u = ∑ j, b j) (hshift : ∀ (j : ι), (↑y - ↑(Δ j)) * b j = a j * u) :
  (1 + ∑ j, PhyslibQuantumMechanics.Dynamics.Transitions.modeResolvent ħ t (Δ j) * a j) * u =
    (↑y + Complex.I * ↑(ħ / t)) *
      ∑ j, PhyslibQuantumMechanics.Dynamics.Transitions.modeResolvent ħ t (Δ j) * b j
```

Hypotheses:

- `hħ : 0 < ħ`
- `ht : 0 < t`
- `hsum : u = ∑ j, b j`
- `hshift : ∀ (j : ι), (↑y - ↑(Δ j)) * b j = a j * u`

### `PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound_mul_norm_le_resolvent`

**Control of the amplitude at the perturbed gap.** Under the
weighted coupling condition the factor on the left of the resolvent
identity has norm at least one half. This gives a bound independent
of the location of y relative to the free gaps.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound_mul_norm_le_resolvent.{u_1} {ħ t : ℝ}
  {ι : Type u_1} [Fintype ι] {b a : ι → ℂ} {Δ : ι → ℝ} {y : ℝ} {u : ℂ} (hħ : 0 < ħ) (ht : 0 < t)
  (hsum : u = ∑ j, b j) (hshift : ∀ (j : ι), (↑y - ↑(Δ j)) * b j = a j * u)
  (hsmall :
    ∑ j, ‖a j‖ * PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t (Δ j) ≤ 1 / 2) :
  PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t y * ‖u‖ ≤
    6 * ‖∑ j, PhyslibQuantumMechanics.Dynamics.Transitions.modeResolvent ħ t (Δ j) * b j‖
```

Hypotheses:

- `hħ : 0 < ħ`
- `ht : 0 < t`
- `hsum : u = ∑ j, b j`
- `hshift : ∀ (j : ι), (↑y - ↑(Δ j)) * b j = a j * u`
- `hsmall : ∑ j, ‖a j‖ * PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t (Δ j) ≤ 1 / 2`
