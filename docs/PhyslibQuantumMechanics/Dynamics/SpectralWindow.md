# A Dyson estimate from a bounded interval of energy shifts

Module `PhyslibQuantumMechanics.Dynamics.SpectralWindow`, source [`PhyslibQuantumMechanics/Dynamics/SpectralWindow.lean`](../../../PhyslibQuantumMechanics/Dynamics/SpectralWindow.lean).

## Overview

Take a second time scale τ between zero and the observation time t.
It determines the energy interval of half-width 2ħ/τ about the incident
energy. The sum of shifted phase bounds need only be controlled for
shifts in this interval.

Inside the interval the first Dyson error has a factor given by the
weighted sum of free phase bounds. Outside, the energy difference
alone controls the large-gap part of the state. Summation over the
exact energies then leaves two terms. The first uses the squared
free weights at t. The second uses them at τ and can stay bounded
as the observation time increases.

## Key results

* `interaction_error_window_sq_le` uses the free resolvent at two time scales.
* `interaction_error_rankOne_window_sq_le` gives the bound entirely in terms
  of the free gaps and the common coupling for orthonormal modes.

## Hypotheses

The two operators are self-adjoint on a finite-dimensional complex
Hilbert space, ħ is positive and 0 < τ ≤ t. Decompose Vx into free
modes, each mapped to a multiple of Vx by V. The sum of phase bounds
weighted by the magnitudes of those multiples is at most one half
throughout the interval. The last term need not be small at fixed time.

### `PhyslibQuantumMechanics.Dynamics.Transitions.interaction_error_window_sq_le`

**Two scales for the spectral estimate.** For shifts within
2ħ/τ of resonance the weighted sum is at most A. Larger shifts cost
only the resolvent at τ and the first correction restricted to free
gaps of magnitude greater than ħ/τ.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.interaction_error_window_sq_le.{u_1, u_2} {ħ t : ℝ}
  {ι : Type u_1} [Fintype ι] {Δ : ι → ℝ} {E : Type u_2} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {H₀ V : E →L[ℂ] E} {x : E} {e : ℝ} {w : ι → E}
  [FiniteDimensional ℂ E] {τ A : ℝ} {a : ι → ℂ} (hħ : 0 < ħ) (hτ : 0 < τ) (ht : τ ≤ t)
  (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (hx : H₀ x = ↑e • x)
  (hw : ∀ (j : ι), H₀ (w j) = ↑(e + Δ j) • w j) (hsum : V x = ∑ j, w j)
  (ha : ∀ (j : ι), V (w j) = a j • V x) (hs : A ≤ 1 / 2)
  (hp :
    ∀ (z : ℝ),
      |z| ≤ 2 * ħ / τ →
        ∑ j, ‖a j‖ * PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t (z - Δ j) ≤ A) :
  ‖PhyslibQuantumMechanics.Dynamics.Transitions.interaction ħ H₀ V x t -
          (x +
            PhyslibQuantumMechanics.Dynamics.Dyson.term ħ
              (PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V) x 1 t)‖ ^
      2 ≤
    36 * A ^ 2 *
          ‖∑ j, PhyslibQuantumMechanics.Dynamics.Transitions.modeResolvent ħ t (Δ j) • w j‖ ^ 2 +
        99 * ‖∑ j, PhyslibQuantumMechanics.Dynamics.Transitions.modeResolvent ħ τ (Δ j) • w j‖ ^ 2 +
      11 / 2 * ‖∑ j, PhyslibQuantumMechanics.Dynamics.Transitions.outerPhase ħ t τ (Δ j) • w j‖ ^ 2
```

Hypotheses:

- `[CompleteSpace E]`
- `[FiniteDimensional ℂ E]`
- `hħ : 0 < ħ`
- `hτ : 0 < τ`
- `ht : τ ≤ t`
- `hH : IsSelfAdjoint H₀`
- `hV : IsSelfAdjoint V`
- `hx : H₀ x = ↑e • x`
- `hw : ∀ (j : ι), H₀ (w j) = ↑(e + Δ j) • w j`
- `hsum : V x = ∑ j, w j`
- `ha : ∀ (j : ι), V (w j) = a j • V x`
- `hs : A ≤ 1 / 2`
- `hp : ∀ (z : ℝ), |z| ≤ 2 * ħ / τ → ∑ j, ‖a j‖ * PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t (z - Δ j) ≤ A`

### `PhyslibQuantumMechanics.Dynamics.Transitions.interaction_error_rankOne_window_sq_le`

**Rank-one interaction within a finite energy window.** Here A is
the unweighted phase sum bound and the coupling is ρ. The second term
uses no count of all the modes. Its weights decay quadratically in
the magnitude of the gap after squaring.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.interaction_error_rankOne_window_sq_le.{u_1, u_2}
  {ħ t : ℝ} {ι : Type u_1} [Fintype ι] {Δ : ι → ℝ} {E : Type u_2} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {H₀ V : E →L[ℂ] E} {x : E} {e : ℝ} {w : ι → E}
  [FiniteDimensional ℂ E] {τ A : ℝ} {ρ : ℂ} (hħ : 0 < ħ) (hτ : 0 < τ) (ht : τ ≤ t)
  (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (hx : H₀ x = ↑e • x) (ho : Orthonormal ℂ w)
  (hw : ∀ (j : ι), H₀ (w j) = ↑(e + Δ j) • w j) (hsum : V x = ρ • ∑ j, w j)
  (hv : ∀ (j : ι), V (w j) = V x) (hs : ‖ρ‖ * A ≤ 1 / 2)
  (hp :
    ∀ (z : ℝ),
      |z| ≤ 2 * ħ / τ →
        ∑ j, PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t (z - Δ j) ≤ A) :
  ‖PhyslibQuantumMechanics.Dynamics.Transitions.interaction ħ H₀ V x t -
          (x +
            PhyslibQuantumMechanics.Dynamics.Dyson.term ħ
              (PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V) x 1 t)‖ ^
      2 ≤
    ‖ρ‖ ^ 2 *
      (36 * (‖ρ‖ * A) ^ 2 *
          ∑ j, PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t (Δ j) ^ 2 +
        121 * ∑ j, PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ τ (Δ j) ^ 2)
```

Hypotheses:

- `[CompleteSpace E]`
- `[FiniteDimensional ℂ E]`
- `hħ : 0 < ħ`
- `hτ : 0 < τ`
- `ht : τ ≤ t`
- `hH : IsSelfAdjoint H₀`
- `hV : IsSelfAdjoint V`
- `hx : H₀ x = ↑e • x`
- `ho : Orthonormal ℂ w`
- `hw : ∀ (j : ι), H₀ (w j) = ↑(e + Δ j) • w j`
- `hsum : V x = ρ • ∑ j, w j`
- `hv : ∀ (j : ι), V (w j) = V x`
- `hs : ‖ρ‖ * A ≤ 1 / 2`
- `hp : ∀ (z : ℝ), |z| ≤ 2 * ħ / τ → ∑ j, PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t (z - Δ j) ≤ A`
