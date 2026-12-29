# A spectral estimate for the first Dyson remainder

Module `PhyslibQuantumMechanics.Dynamics.SpectralRemainder`, source [`PhyslibQuantumMechanics/Dynamics/SpectralRemainder.lean`](../../../PhyslibQuantumMechanics/Dynamics/SpectralRemainder.lean).

## Overview

Consider a free eigenstate x and write Vx as a sum of free modes wⱼ
with energy gaps Δⱼ. Suppose Vwⱼ = aⱼ Vx for each mode. The error in
each eigenvector of the full Hamiltonian is a sum of differences of
integrated phases. The differences retain cancellation over both times
of the second interaction.

Suppose the sum of phase bounds at gaps y − Δⱼ, weighted by |aⱼ|, is
at most A + B|y| for every real y. Only the intercept A must be small.
The free resolvent at imaginary part ħ/t controls the term with A.
The inverse-gap bound controls the term with B. Squaring and summing
over the exact energy basis removes all dependence on that basis.

## Key results

* `inner_error_le_resolvent` bounds the error projected onto an exact mode.
* `interaction_error_spectral_sq_le` gives a state estimate from free modes.
* `interaction_error_rankOne_sq_le` treats equally coupled orthonormal modes.
* `transition_error_rankOne_le` transfers this estimate to probabilities.

## Hypotheses

The free Hamiltonian and perturbation are self-adjoint. The state
bound takes a finite-dimensional complex Hilbert space. The projection
bound needs only a single exact eigenvector and bounded operators.
Take positive ħ and time, A ≤ 1/2 and B nonnegative. All energies are
real and may be repeated. The common direction assumption concerns
the action on the specified modes only. The probability estimate takes
an orthogonal unit final eigenstate. Normalise the initial state for
a probability interpretation.

### `PhyslibQuantumMechanics.Dynamics.Transitions.inner_error_le_resolvent`

**A single exact energy.** The weighted sum may grow linearly
with the distance to the incident energy. Its slope costs only the
overlap with the source Vx.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.inner_error_le_resolvent.{u_1, u_2} {ħ t : ℝ}
  {ι : Type u_1} [Fintype ι] {Δ : ι → ℝ} {E : Type u_2} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {H₀ V : E →L[ℂ] E} {x b : E} {e y : ℝ} {w : ι → E}
  {a : ι → ℂ} {A B : ℝ} (hħ : 0 < ħ) (ht : 0 < t) (h : IsSelfAdjoint (H₀ + V)) (hx : H₀ x = ↑e • x)
  (hw : ∀ (j : ι), H₀ (w j) = ↑(e + Δ j) • w j) (hsum : V x = ∑ j, w j)
  (ha : ∀ (j : ι), V (w j) = a j • V x) (hB : 0 ≤ B) (hs : A ≤ 1 / 2)
  (hp :
    ∀ (z : ℝ),
      |z| ≤ |y| →
        ∑ j, ‖a j‖ * PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t (z - Δ j) ≤
          A + B * |z|)
  (hb : (H₀ + V) b = ↑(e + y) • b) :
  ‖inner ℂ b
        ((PhyslibQuantumMechanics.Dynamics.evol ħ H₀ t)
          (PhyslibQuantumMechanics.Dynamics.Transitions.interaction ħ H₀ V x t -
            (x +
              PhyslibQuantumMechanics.Dynamics.Dyson.term ħ
                (PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V) x 1 t)))‖ ≤
    6 * A *
        ‖inner ℂ b
            (∑ j, PhyslibQuantumMechanics.Dynamics.Transitions.modeResolvent ħ t (Δ j) • w j)‖ +
      B * ‖inner ℂ b (V x)‖
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `ht : 0 < t`
- `h : IsSelfAdjoint (H₀ + V)`
- `hx : H₀ x = ↑e • x`
- `hw : ∀ (j : ι), H₀ (w j) = ↑(e + Δ j) • w j`
- `hsum : V x = ∑ j, w j`
- `ha : ∀ (j : ι), V (w j) = a j • V x`
- `hB : 0 ≤ B`
- `hs : A ≤ 1 / 2`
- `hp : ∀ (z : ℝ), |z| ≤ |y| → ∑ j, ‖a j‖ * PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t (z - Δ j) ≤ A + B * |z|`
- `hb : (H₀ + V) b = ↑(e + y) • b`

### `PhyslibQuantumMechanics.Dynamics.Transitions.norm_weighted_modes_sq_le`

For orthonormal modes of equal amplitude, summing squares of the
weights bounds the squared norm of their superposition.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.norm_weighted_modes_sq_le.{u_1, u_2} {ι : Type u_1}
  [Fintype ι] {E : Type u_2} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {w : ι → E}
  (ho : Orthonormal ℂ w) (ρ : ℂ) {c : ι → ℂ} {d : ι → ℝ} (hb : ∀ (j : ι), ‖c j‖ ≤ d j) :
  ‖∑ j, c j • ρ • w j‖ ^ 2 ≤ ‖ρ‖ ^ 2 * ∑ j, d j ^ 2
```

Hypotheses:

- `ho : Orthonormal ℂ w`
- `hb : ∀ (j : ι), ‖c j‖ ≤ d j`

### `PhyslibQuantumMechanics.Dynamics.Transitions.interaction_error_spectral_sq_le`

**State bound summing the exact energy projections.** The result
uses the free resolvent applied to Vx and the norm of Vx. In particular,
the full spectrum need never be computed.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.interaction_error_spectral_sq_le.{u_1, u_2} {ħ t : ℝ}
  {ι : Type u_1} [Fintype ι] {Δ : ι → ℝ} {E : Type u_2} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {H₀ V : E →L[ℂ] E} {x : E} {e : ℝ} {w : ι → E}
  {a : ι → ℂ} {A B : ℝ} [FiniteDimensional ℂ E] (hH : IsSelfAdjoint H₀) (hħ : 0 < ħ) (ht : 0 < t)
  (h : IsSelfAdjoint (H₀ + V)) (hx : H₀ x = ↑e • x) (hw : ∀ (j : ι), H₀ (w j) = ↑(e + Δ j) • w j)
  (hsum : V x = ∑ j, w j) (ha : ∀ (j : ι), V (w j) = a j • V x) (hB : 0 ≤ B) (hs : A ≤ 1 / 2)
  (hp :
    ∀ (z : ℝ),
      ∑ j, ‖a j‖ * PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t (z - Δ j) ≤
        A + B * |z|) :
  ‖PhyslibQuantumMechanics.Dynamics.Transitions.interaction ħ H₀ V x t -
          (x +
            PhyslibQuantumMechanics.Dynamics.Dyson.term ħ
              (PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V) x 1 t)‖ ^
      2 ≤
    72 * A ^ 2 *
        ‖∑ j, PhyslibQuantumMechanics.Dynamics.Transitions.modeResolvent ħ t (Δ j) • w j‖ ^ 2 +
      2 * B ^ 2 * ‖V x‖ ^ 2
```

Hypotheses:

- `[CompleteSpace E]`
- `[FiniteDimensional ℂ E]`
- `hH : IsSelfAdjoint H₀`
- `hħ : 0 < ħ`
- `ht : 0 < t`
- `h : IsSelfAdjoint (H₀ + V)`
- `hx : H₀ x = ↑e • x`
- `hw : ∀ (j : ι), H₀ (w j) = ↑(e + Δ j) • w j`
- `hsum : V x = ∑ j, w j`
- `ha : ∀ (j : ι), V (w j) = a j • V x`
- `hB : 0 ≤ B`
- `hs : A ≤ 1 / 2`
- `hp : ∀ (z : ℝ), ∑ j, ‖a j‖ * PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t (z - Δ j) ≤ A + B * |z|`

### `PhyslibQuantumMechanics.Dynamics.Transitions.interaction_error_rankOne_sq_le`

**Equal coupling to an orthonormal family.** On the free modes
the perturbation has constant matrix elements ρ. Its action outside
their span is unrestricted, subject to self-adjointness. The error
bound uses only the gaps, the number of modes and the two constants
bounding the sum of the shifted phase weights.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.interaction_error_rankOne_sq_le.{u_1, u_2} {ħ t : ℝ}
  {ι : Type u_1} [Fintype ι] {Δ : ι → ℝ} {E : Type u_2} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {H₀ V : E →L[ℂ] E} {x : E} {e : ℝ} {w : ι → E} {A B : ℝ}
  [FiniteDimensional ℂ E] {ρ : ℂ} (hħ : 0 < ħ) (ht : 0 < t) (hH : IsSelfAdjoint H₀)
  (hV : IsSelfAdjoint V) (hx : H₀ x = ↑e • x) (ho : Orthonormal ℂ w)
  (hw : ∀ (j : ι), H₀ (w j) = ↑(e + Δ j) • w j) (hsum : V x = ρ • ∑ j, w j)
  (hv : ∀ (j : ι), V (w j) = V x) (hB : 0 ≤ B) (hs : ‖ρ‖ * A ≤ 1 / 2)
  (hp :
    ∀ (z : ℝ),
      ∑ j, PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t (z - Δ j) ≤ A + B * |z|) :
  ‖PhyslibQuantumMechanics.Dynamics.Transitions.interaction ħ H₀ V x t -
          (x +
            PhyslibQuantumMechanics.Dynamics.Dyson.term ħ
              (PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V) x 1 t)‖ ^
      2 ≤
    ‖ρ‖ ^ 4 *
      (72 * A ^ 2 * ∑ j, PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t (Δ j) ^ 2 +
        2 * B ^ 2 * ↑(Fintype.card ι))
```

Hypotheses:

- `[CompleteSpace E]`
- `[FiniteDimensional ℂ E]`
- `hħ : 0 < ħ`
- `ht : 0 < t`
- `hH : IsSelfAdjoint H₀`
- `hV : IsSelfAdjoint V`
- `hx : H₀ x = ↑e • x`
- `ho : Orthonormal ℂ w`
- `hw : ∀ (j : ι), H₀ (w j) = ↑(e + Δ j) • w j`
- `hsum : V x = ρ • ∑ j, w j`
- `hv : ∀ (j : ι), V (w j) = V x`
- `hB : 0 ≤ B`
- `hs : ‖ρ‖ * A ≤ 1 / 2`
- `hp : ∀ (z : ℝ), ∑ j, PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t (z - Δ j) ≤ A + B * |z|`

### `PhyslibQuantumMechanics.Dynamics.Transitions.transition_error_rankOne_le`

**Finite-time transition estimate.** The first probability is
the squared sinc line shape at the final gap. Its error uses the
spectral bound on the full state.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.transition_error_rankOne_le.{u_1, u_2} {ħ t : ℝ}
  {ι : Type u_1} [Fintype ι] {Δ : ι → ℝ} {E : Type u_2} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {H₀ V : E →L[ℂ] E} {x : E} {e : ℝ} {w : ι → E} {A B : ℝ}
  [FiniteDimensional ℂ E] {ρ : ℂ} (hħ : 0 < ħ) (ht : 0 < t) (hH : IsSelfAdjoint H₀)
  (hV : IsSelfAdjoint V) (hx : H₀ x = ↑e • x) (ho : Orthonormal ℂ w)
  (hw : ∀ (j : ι), H₀ (w j) = ↑(e + Δ j) • w j) (hsum : V x = ρ • ∑ j, w j)
  (hv : ∀ (j : ι), V (w j) = V x) (hB : 0 ≤ B) (hs : ‖ρ‖ * A ≤ 1 / 2)
  (hp :
    ∀ (z : ℝ),
      ∑ j, PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t (z - Δ j) ≤ A + B * |z|)
  {z : E} {e' : ℝ} (hz : H₀ z = ↑e' • z) (nz : ‖z‖ = 1) (hxz : inner ℂ z x = 0) :
  have P₁ :=
    PhyslibQuantumMechanics.Dynamics.Transitions.firstProbability ħ t (e' - e)
      (‖inner ℂ z (V x)‖ ^ 2);
  have «δ» :=
    √(‖ρ‖ ^ 4 *
        (72 * A ^ 2 * ∑ j, PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t (Δ j) ^ 2 +
          2 * B ^ 2 * ↑(Fintype.card ι)));
  |‖inner ℂ z ((PhyslibQuantumMechanics.Dynamics.evol ħ (H₀ + V) t) x)‖ ^ 2 - P₁| ≤
    «δ» * (2 * √P₁ + «δ»)
```

Hypotheses:

- `[CompleteSpace E]`
- `[FiniteDimensional ℂ E]`
- `hħ : 0 < ħ`
- `ht : 0 < t`
- `hH : IsSelfAdjoint H₀`
- `hV : IsSelfAdjoint V`
- `hx : H₀ x = ↑e • x`
- `ho : Orthonormal ℂ w`
- `hw : ∀ (j : ι), H₀ (w j) = ↑(e + Δ j) • w j`
- `hsum : V x = ρ • ∑ j, w j`
- `hv : ∀ (j : ι), V (w j) = V x`
- `hB : 0 ≤ B`
- `hs : ‖ρ‖ * A ≤ 1 / 2`
- `hp : ∀ (z : ℝ), ∑ j, PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t (z - Δ j) ≤ A + B * |z|`
- `hz : H₀ z = ↑e' • z`
- `nz : ‖z‖ = 1`
- `hxz : inner ℂ z x = 0`
