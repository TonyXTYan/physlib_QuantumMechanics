# Stability of Schrödinger evolution

Module `PhyslibQuantumMechanics.Dynamics.Stability`, source [`PhyslibQuantumMechanics/Dynamics/Stability.lean`](../../../PhyslibQuantumMechanics/Dynamics/Stability.lean).

## Overview

An approximate wave can be tested by substituting it into the equation of motion.
The error in its time derivative, integrated in norm, bounds the error in the state.
In particular, an omitted interaction need only be estimated on the reference
trajectory. Self-adjointness makes the part of the motion due to the common
Hamiltonian drop out of the derivative of the squared distance.

## Key results

* `trial_error_le` bounds the distance to an exact solution by the initial error
  plus the integrated residual in units of inverse time.
* `first_remainder_le_integral` and `first_remainder_le_of_residual` control
  the state error by the Hamiltonian acting on the first correction.
* `first_remainder_le` estimates the Dyson remainder using the actual size of
  the first correction throughout the interval.
* `perturbation_le` compares two evolutions using the difference of Hamiltonians
  applied to the second state.
* `solution_distance_le` bounds the error by the integrated operator norm.
* `evol_distance_le` specialises the estimate to time-independent Hamiltonians.

## Hypotheses

The states lie in a complex Hilbert space. The reference equation for the error
uses a bounded self-adjoint Hamiltonian at each time. The trial estimate needs
derivatives on the comparison interval and a continuous residual. The statements
for two evolutions take positive ħ and norm-continuous Hamiltonians.

### `PhyslibQuantumMechanics.Dynamics.Stability.trial_error_le`

If a differentiable trial state φ solves the equation up to an additive
residual r in its derivative, its distance to an exact wave ψ grows by at
most the integral of the norm of r. The starting states can differ.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Stability.trial_error_le.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ħ a b : ℝ} {H : ℝ → E →L[ℂ] E}
  {ψ φ r : ℝ → E} (hab : a ≤ b) (hH : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (H s))
  (hψ : ∀ s ∈ Set.Icc a b, HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (H s)) (ψ s)) s)
  (hφ :
    ∀ s ∈ Set.Icc a b, HasDerivAt φ ((PhyslibQuantumMechanics.Dynamics.gen ħ (H s)) (φ s) + r s) s)
  (hr : Continuous r) : ‖φ b - ψ b‖ ≤ ‖φ a - ψ a‖ + ∫ (s : ℝ) in a..b, ‖r s‖
```

Hypotheses:

- `[CompleteSpace E]`
- `hab : a ≤ b`
- `hH : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (H s)`
- `hψ : ∀ s ∈ Set.Icc a b, HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (H s)) (ψ s)) s`
- `hφ : ∀ s ∈ Set.Icc a b, HasDerivAt φ ((PhyslibQuantumMechanics.Dynamics.gen ħ (H s)) (φ s) + r s) s`
- `hr : Continuous r`

### `PhyslibQuantumMechanics.Dynamics.Stability.first_remainder_le_integral`

**Error of the first Dyson approximation.** Integrate the norm of
H(s) acting on the first correction. This retains cancellation within
the correction and allows a time-dependent bound on the residual.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Stability.first_remainder_le_integral.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ħ t : ℝ} {H : ℝ → E →L[ℂ] E}
  {ψ : ℝ → E} (hħ : 0 < ħ) (ht : 0 ≤ t) (cH : Continuous H) (hH : ∀ (s : ℝ), IsSelfAdjoint (H s))
  (hψ : ∀ (s : ℝ), HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (H s)) (ψ s)) s) :
  ‖ψ t - (ψ 0 + PhyslibQuantumMechanics.Dynamics.Dyson.term ħ H (ψ 0) 1 t)‖ ≤
    (∫ (s : ℝ) in 0..t, ‖(H s) (PhyslibQuantumMechanics.Dynamics.Dyson.term ħ H (ψ 0) 1 s)‖) / ħ
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `ht : 0 ≤ t`
- `cH : Continuous H`
- `hH : ∀ (s : ℝ), IsSelfAdjoint (H s)`
- `hψ : ∀ (s : ℝ), HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (H s)) (ψ s)) s`

### `PhyslibQuantumMechanics.Dynamics.Stability.first_remainder_le_of_residual`

**Residual of the first Dyson approximation.** If H(s) acting on the
first correction has norm at most D throughout the interval, the error
in the trial state is at most tD/ħ. This allows the second application of
the Hamiltonian to be estimated directly.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Stability.first_remainder_le_of_residual.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ħ t : ℝ} {H : ℝ → E →L[ℂ] E}
  {ψ : ℝ → E} (hħ : 0 < ħ) (ht : 0 ≤ t) (cH : Continuous H) (hH : ∀ (s : ℝ), IsSelfAdjoint (H s))
  (hψ : ∀ (s : ℝ), HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (H s)) (ψ s)) s) {D : ℝ}
  (hD :
    ∀ s ∈ Set.Icc 0 t, ‖(H s) (PhyslibQuantumMechanics.Dynamics.Dyson.term ħ H (ψ 0) 1 s)‖ ≤ D) :
  ‖ψ t - (ψ 0 + PhyslibQuantumMechanics.Dynamics.Dyson.term ħ H (ψ 0) 1 t)‖ ≤ t * (D / ħ)
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `ht : 0 ≤ t`
- `cH : Continuous H`
- `hH : ∀ (s : ℝ), IsSelfAdjoint (H s)`
- `hψ : ∀ (s : ℝ), HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (H s)) (ψ s)) s`
- `hD : ∀ s ∈ Set.Icc 0 t, ‖(H s) (PhyslibQuantumMechanics.Dynamics.Dyson.term ħ H (ψ 0) 1 s)‖ ≤ D`

### `PhyslibQuantumMechanics.Dynamics.Stability.first_remainder_le`

Use the first Dyson approximation as the trial wave. If its correction
has norm at most D over the interval, the error is at most t B D / ħ for
an operator bound B. This retains cancellation in the first integral.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Stability.first_remainder_le.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ħ t : ℝ} {H : ℝ → E →L[ℂ] E}
  {ψ : ℝ → E} (hħ : 0 < ħ) (ht : 0 ≤ t) (cH : Continuous H) (hH : ∀ (s : ℝ), IsSelfAdjoint (H s))
  (hψ : ∀ (s : ℝ), HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (H s)) (ψ s)) s) {B D : ℝ}
  (hB : ∀ s ∈ Set.Icc 0 t, ‖H s‖ ≤ B)
  (hD : ∀ s ∈ Set.Icc 0 t, ‖PhyslibQuantumMechanics.Dynamics.Dyson.term ħ H (ψ 0) 1 s‖ ≤ D) :
  ‖ψ t - (ψ 0 + PhyslibQuantumMechanics.Dynamics.Dyson.term ħ H (ψ 0) 1 t)‖ ≤ t * (B * D / ħ)
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `ht : 0 ≤ t`
- `cH : Continuous H`
- `hH : ∀ (s : ℝ), IsSelfAdjoint (H s)`
- `hψ : ∀ (s : ℝ), HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (H s)) (ψ s)) s`
- `hB : ∀ s ∈ Set.Icc 0 t, ‖H s‖ ≤ B`
- `hD : ∀ s ∈ Set.Icc 0 t, ‖PhyslibQuantumMechanics.Dynamics.Dyson.term ħ H (ψ 0) 1 s‖ ≤ D`

### `PhyslibQuantumMechanics.Dynamics.Stability.perturbation_le`

Compare an evolution under H with one under K. The perturbation acts
only on the wave φ evolved under K.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Stability.perturbation_le.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ħ a b : ℝ} {H K : ℝ → E →L[ℂ] E}
  {ψ φ : ℝ → E} (hħ : 0 < ħ) (hab : a ≤ b) (cH : Continuous H) (cK : Continuous K)
  (hH : ∀ (s : ℝ), IsSelfAdjoint (H s))
  (hψ : ∀ (s : ℝ), HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (H s)) (ψ s)) s)
  (hφ : ∀ (s : ℝ), HasDerivAt φ ((PhyslibQuantumMechanics.Dynamics.gen ħ (K s)) (φ s)) s) :
  ‖ψ b - φ b‖ ≤ ‖ψ a - φ a‖ + ∫ (s : ℝ) in a..b, ‖(H s - K s) (φ s)‖ / ħ
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `hab : a ≤ b`
- `cH : Continuous H`
- `cK : Continuous K`
- `hH : ∀ (s : ℝ), IsSelfAdjoint (H s)`
- `hψ : ∀ (s : ℝ), HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (H s)) (ψ s)) s`
- `hφ : ∀ (s : ℝ), HasDerivAt φ ((PhyslibQuantumMechanics.Dynamics.gen ħ (K s)) (φ s)) s`

### `PhyslibQuantumMechanics.Dynamics.Stability.solution_distance_le`

For two norm-continuous self-adjoint Hamiltonians the integral of their
operator-norm difference controls the change of state at nonnegative time.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Stability.solution_distance_le.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ħ t : ℝ} {H K : ℝ → E →L[ℂ] E}
  (hħ : 0 < ħ) (ht : 0 ≤ t) (cH : Continuous H) (cK : Continuous K)
  (hH : ∀ (s : ℝ), IsSelfAdjoint (H s)) (hK : ∀ (s : ℝ), IsSelfAdjoint (K s)) (x y : E) :
  ‖PhyslibQuantumMechanics.Dynamics.Dyson.solution hħ cH hH x t -
        PhyslibQuantumMechanics.Dynamics.Dyson.solution hħ cK hK y t‖ ≤
    ‖x - y‖ + (∫ (s : ℝ) in 0..t, ‖H s - K s‖ / ħ) * ‖y‖
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `ht : 0 ≤ t`
- `cH : Continuous H`
- `cK : Continuous K`
- `hH : ∀ (s : ℝ), IsSelfAdjoint (H s)`
- `hK : ∀ (s : ℝ), IsSelfAdjoint (K s)`

### `PhyslibQuantumMechanics.Dynamics.Stability.evol_distance_le`

For two constant Hamiltonians and a common initial state the perturbation
bound grows at most linearly with elapsed time.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Stability.evol_distance_le.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ħ t : ℝ} {A B : E →L[ℂ] E}
  (hħ : 0 < ħ) (ht : 0 ≤ t) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (x : E) :
  ‖(PhyslibQuantumMechanics.Dynamics.evol ħ A t) x -
        (PhyslibQuantumMechanics.Dynamics.evol ħ B t) x‖ ≤
    t * (‖A - B‖ / ħ) * ‖x‖
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `ht : 0 ≤ t`
- `hA : IsSelfAdjoint A`
- `hB : IsSelfAdjoint B`
