# Interference between free modes in the Dyson remainder

Module `PhyslibQuantumMechanics.Dynamics.CoherentRemainder`, source [`PhyslibQuantumMechanics/Dynamics/CoherentRemainder.lean`](../../../PhyslibQuantumMechanics/Dynamics/CoherentRemainder.lean).

## Overview

Suppose the perturbation V sends the initial free eigenstate x of energy e
to a sum of free eigenvectors wⱼ with energies Eⱼ. After free evolution
the first Dyson correction carries a common phase from e. Relative to
that phase the coefficient of each wⱼ is the integrated phase for the
reversed gap e − Eⱼ.

The second application of V can send different wⱼ to the same direction.
For the residual of the first approximation, we can add the vectors Vwⱼ
with their complex coefficients before taking the norm. If all the Vwⱼ
are the same vector, only a complex scalar sum is needed. This retains
interference between modes, even when the wⱼ are mutually orthogonal.

## Key results

* `evol_firstTerm_modes` extracts the common free phase.
* `firstTerm_residual_eq` gives the residual norm as a single vector norm.
* `interaction_error_coherent_le` bounds the state error by its time integral.
* `interaction_error_common_le` treats a common image under V.
* `transition_error_coherent_le` bounds the error of the transition probability.
* `coherent_le_modes` compares the integral with the sum of separate bounds.

## Hypotheses

The state and transition estimates take bounded self-adjoint H₀ and V
on a complex Hilbert space, positive ħ and nonnegative time. The initial
vector and the finitely many summands of Vx obey the free eigenvalue
equations for real energies. Repeated energies and nonorthogonal summands
are allowed. The transition estimate uses an orthogonal unit final
eigenstate. The probability interpretation also assumes a unit initial state.

### `PhyslibQuantumMechanics.Dynamics.Transitions.evol_firstTerm_modes`

**Free evolution of the first correction.** A common phase of the
initial state factors out. Each integrated phase then uses the energy
of the initial state minus the energy of its intermediate mode.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.evol_firstTerm_modes.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {H₀ V : E →L[ℂ] E} {x : E}
  {e : ℝ} {ι : Type u_2} [Fintype ι] {w : ι → E} {energy : ι → ℝ} (hx : H₀ x = ↑e • x)
  (hw : ∀ (j : ι), H₀ (w j) = ↑(energy j) • w j) (hsum : V x = ∑ j, w j) (ħ t : ℝ) :
  (PhyslibQuantumMechanics.Dynamics.evol ħ H₀ t)
      (PhyslibQuantumMechanics.Dynamics.Dyson.term ħ
        (PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V) x 1 t) =
    Complex.exp (-(Complex.I * ↑e / ↑ħ) * ↑t) •
      ∑ j, PhyslibQuantumMechanics.Dynamics.Transitions.phaseIntegral ħ t (e - energy j) • w j
```

Hypotheses:

- `[CompleteSpace E]`
- `hx : H₀ x = ↑e • x`
- `hw : ∀ (j : ι), H₀ (w j) = ↑(energy j) • w j`
- `hsum : V x = ∑ j, w j`

### `PhyslibQuantumMechanics.Dynamics.Transitions.firstTerm_residual_eq`

**Exact residual norm.** The common phase and the last free evolution
preserve the norm, leaving the coherent sum of the images of the modes.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.firstTerm_residual_eq.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {H₀ V : E →L[ℂ] E} {x : E}
  {e : ℝ} {ι : Type u_2} [Fintype ι] {w : ι → E} {energy : ι → ℝ} (hH : IsSelfAdjoint H₀)
  (hx : H₀ x = ↑e • x) (hw : ∀ (j : ι), H₀ (w j) = ↑(energy j) • w j) (hsum : V x = ∑ j, w j)
  (ħ s : ℝ) :
  ‖(PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V s)
        (PhyslibQuantumMechanics.Dynamics.Dyson.term ħ
          (PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V) x 1 s)‖ =
    ‖∑ j, PhyslibQuantumMechanics.Dynamics.Transitions.phaseIntegral ħ s (e - energy j) • V (w j)‖
```

Hypotheses:

- `[CompleteSpace E]`
- `hH : IsSelfAdjoint H₀`
- `hx : H₀ x = ↑e • x`
- `hw : ∀ (j : ι), H₀ (w j) = ↑(energy j) • w j`
- `hsum : V x = ∑ j, w j`

### `PhyslibQuantumMechanics.Dynamics.Transitions.interaction_error_coherent_le`

**State error with interference.** Add the amplitudes reaching each
direction through different intermediate modes before taking the norm.
Only the integral over the remaining time variable uses a norm bound.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.interaction_error_coherent_le.{u_1, u_2} {ħ t : ℝ}
  {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {H₀ V : E →L[ℂ] E}
  {x : E} {e : ℝ} {ι : Type u_2} [Fintype ι] {w : ι → E} {energy : ι → ℝ} (hħ : 0 < ħ)
  (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (hx : H₀ x = ↑e • x)
  (hw : ∀ (j : ι), H₀ (w j) = ↑(energy j) • w j) (hsum : V x = ∑ j, w j) (ht : 0 ≤ t) :
  ‖PhyslibQuantumMechanics.Dynamics.Transitions.interaction ħ H₀ V x t -
        (x +
          PhyslibQuantumMechanics.Dynamics.Dyson.term ħ
            (PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V) x 1 t)‖ ≤
    (∫ (s : ℝ) in 0..t,
        ‖∑ j,
            PhyslibQuantumMechanics.Dynamics.Transitions.phaseIntegral ħ s (e - energy j) •
              V (w j)‖) /
      ħ
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `hH : IsSelfAdjoint H₀`
- `hV : IsSelfAdjoint V`
- `hx : H₀ x = ↑e • x`
- `hw : ∀ (j : ι), H₀ (w j) = ↑(energy j) • w j`
- `hsum : V x = ∑ j, w j`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Dynamics.Transitions.interaction_error_common_le`

**Common image under the perturbation.** If every intermediate
component maps to the same vector z, the interference is described by
one complex sum, with the norm of z factored out of the integral.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.interaction_error_common_le.{u_1, u_2} {ħ t : ℝ}
  {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {H₀ V : E →L[ℂ] E}
  {x : E} {e : ℝ} {ι : Type u_2} [Fintype ι] {w : ι → E} {energy : ι → ℝ} (hħ : 0 < ħ)
  (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (hx : H₀ x = ↑e • x)
  (hw : ∀ (j : ι), H₀ (w j) = ↑(energy j) • w j) (hsum : V x = ∑ j, w j) {z : E}
  (hz : ∀ (j : ι), V (w j) = z) (ht : 0 ≤ t) :
  ‖PhyslibQuantumMechanics.Dynamics.Transitions.interaction ħ H₀ V x t -
        (x +
          PhyslibQuantumMechanics.Dynamics.Dyson.term ħ
            (PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V) x 1 t)‖ ≤
    (∫ (s : ℝ) in 0..t,
          ‖∑ j, PhyslibQuantumMechanics.Dynamics.Transitions.phaseIntegral ħ s (e - energy j)‖) *
        ‖z‖ /
      ħ
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `hH : IsSelfAdjoint H₀`
- `hV : IsSelfAdjoint V`
- `hx : H₀ x = ↑e • x`
- `hw : ∀ (j : ι), H₀ (w j) = ↑(energy j) • w j`
- `hsum : V x = ∑ j, w j`
- `hz : ∀ (j : ι), V (w j) = z`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Dynamics.Transitions.transition_error_coherent_le`

**Transition probability with interference in the remainder.**
The first probability uses the gap of the final eigenstate. Its error
uses the coherent sum over all intermediate modes.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.transition_error_coherent_le.{u_1, u_2} {ħ t : ℝ}
  {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {H₀ V : E →L[ℂ] E}
  {x : E} {e : ℝ} {ι : Type u_2} [Fintype ι] {w : ι → E} {energy : ι → ℝ} {y : E} {e' : ℝ}
  (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (hx : H₀ x = ↑e • x)
  (hy : H₀ y = ↑e' • y) (ny : ‖y‖ = 1) (horth : inner ℂ y x = 0)
  (hw : ∀ (j : ι), H₀ (w j) = ↑(energy j) • w j) (hsum : V x = ∑ j, w j) (ht : 0 ≤ t) :
  have P₁ :=
    PhyslibQuantumMechanics.Dynamics.Transitions.firstProbability ħ t (e' - e)
      (‖inner ℂ y (V x)‖ ^ 2);
  have «δ» :=
    (∫ (s : ℝ) in 0..t,
        ‖∑ j,
            PhyslibQuantumMechanics.Dynamics.Transitions.phaseIntegral ħ s (e - energy j) •
              V (w j)‖) /
      ħ;
  |‖inner ℂ y ((PhyslibQuantumMechanics.Dynamics.evol ħ (H₀ + V) t) x)‖ ^ 2 - P₁| ≤
    «δ» * (2 * √P₁ + «δ»)
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `hH : IsSelfAdjoint H₀`
- `hV : IsSelfAdjoint V`
- `hx : H₀ x = ↑e • x`
- `hy : H₀ y = ↑e' • y`
- `ny : ‖y‖ = 1`
- `horth : inner ℂ y x = 0`
- `hw : ∀ (j : ι), H₀ (w j) = ↑(energy j) • w j`
- `hsum : V x = ∑ j, w j`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Dynamics.Transitions.coherent_le_modes`

**Comparison with separate phase bounds.** The coherent integral
is at most the previous estimate using a sum of weighted norms.
The vectors zⱼ may be arbitrary, for example Vwⱼ.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.coherent_le_modes.{u_1, u_2} {ħ t : ℝ} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type u_2} [Fintype ι] (hħ : 0 < ħ)
  (ht : 0 ≤ t) (e : ℝ) (energy : ι → ℝ) (z : ι → E) :
  (∫ (s : ℝ) in 0..t,
        ‖∑ j,
            PhyslibQuantumMechanics.Dynamics.Transitions.phaseIntegral ħ s (e - energy j) • z j‖) /
      ħ ≤
    t / ħ *
      ∑ j, PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ (t / 2) (energy j - e) * ‖z j‖
```

Hypotheses:

- `hħ : 0 < ħ`
- `ht : 0 ≤ t`
