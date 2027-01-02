/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PhyslibQuantumMechanics.Dynamics.SpectralRemainder
import PhyslibQuantumMechanics.Dynamics.SpectralTail

/-!
# A Dyson estimate from a bounded interval of energy shifts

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
-/

namespace PhyslibQuantumMechanics.Dynamics.Transitions

open scoped InnerProductSpace

variable {ħ t : ℝ} {ι : Type*} [Fintype ι] {Δ : ι → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {H₀ V : E →L[ℂ] E} {x : E} {e : ℝ} {w : ι → E}
  [FiniteDimensional ℂ E] {τ A : ℝ}

/-- **Two scales for the spectral estimate.** For shifts within
2ħ/τ of resonance the weighted sum is at most A. Larger shifts cost
only the resolvent at τ and the first correction restricted to free
gaps of magnitude greater than ħ/τ. -/
theorem interaction_error_window_sq_le {a : ι → ℂ} (hħ : 0 < ħ) (hτ : 0 < τ) (ht : τ ≤ t)
    (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (hx : H₀ x = (e : ℂ) • x)
    (hw : ∀ j, H₀ (w j) = ((e + Δ j : ℝ) : ℂ) • w j) (hsum : V x = ∑ j, w j)
    (ha : ∀ j, V (w j) = a j • V x) (hs : A ≤ 1 / 2)
    (hp : ∀ z : ℝ, |z| ≤ 2 * ħ / τ → ∑ j, ‖a j‖ * phaseBound ħ t (z - Δ j) ≤ A) :
    ‖interaction ħ H₀ V x t - (x + Dyson.term ħ (heisenberg ħ H₀ V) x 1 t)‖ ^ 2 ≤
      36 * A ^ 2 * ‖∑ j, modeResolvent ħ t (Δ j) • w j‖ ^ 2 +
        99 * ‖∑ j, modeResolvent ħ τ (Δ j) • w j‖ ^ 2 +
        11 / 2 * ‖∑ j, outerPhase ħ t τ (Δ j) • w j‖ ^ 2 := by
  let Z := fun r => ∑ j, modeResolvent ħ r (Δ j) • w j
  let W := ∑ j, outerPhase ħ t τ (Δ j) • w j
  have h := hH.add hV
  rw [← norm_evol_apply ħ hH t]
  refine (Operators.norm_sq_le_of_eigenprojections h _ ![36 * A ^ 2, 99, 11 / 2]
    ![Z t, Z τ, W] ?_).trans_eq (by simp [Fin.sum_univ_three, Z, W, add_assoc])
  intro b s _ hb
  let y := s - e
  have he : (H₀ + V) b = ((e + y : ℝ) : ℂ) • b := by unfold y; rwa [add_sub_cancel]
  rw [Fin.sum_univ_three]
  change _ ≤ 36 * A ^ 2 * ‖⟪b, Z t⟫_ℂ‖ ^ 2 + 99 * ‖⟪b, Z τ⟫_ℂ‖ ^ 2 +
    11 / 2 * ‖⟪b, W⟫_ℂ‖ ^ 2
  rcases le_total |y| (2 * ħ / τ) with hy | hy
  · have hloc := inner_error_le_resolvent hħ (hτ.trans_le ht) h hx hw hsum ha
      (B := 0) le_rfl hs (fun z hz => by simpa using hp z (hz.trans hy)) he
    rw [zero_mul, add_zero] at hloc
    refine (pow_le_pow_left₀ (norm_nonneg _) hloc 2).trans ?_
    change (6 * A * ‖⟪b, Z t⟫_ℂ‖) ^ 2 ≤ _
    linarith only [sq_nonneg ‖⟪b, Z τ⟫_ℂ‖, sq_nonneg ‖⟪b, W⟫_ℂ‖]
  · have hzero : ∑ j, ‖a j‖ * phaseBound ħ t (Δ j) ≤ 1 / 2 := by
      simpa only [zero_sub, phaseBound_neg] using (hp 0 (by rw [abs_zero]; positivity)).trans hs
    have hfar := inner_error_high_le hħ hτ ht h hx hw hsum ha hzero he hy
    refine (pow_le_pow_left₀ (norm_nonneg _) hfar 2).trans ?_
    change (9 * ‖⟪b, Z τ⟫_ℂ‖ + ‖⟪b, W⟫_ℂ‖) ^ 2 ≤ _
    nlinarith only [sq_nonneg (2 * ‖⟪b, Z τ⟫_ℂ‖ - ‖⟪b, W⟫_ℂ‖),
      sq_nonneg (A * ‖⟪b, Z t⟫_ℂ‖)]

/-- **Rank-one interaction within a finite energy window.** Here A is
the unweighted phase sum bound and the coupling is ρ. The second term
uses no count of all the modes. Its weights decay quadratically in
the magnitude of the gap after squaring. -/
theorem interaction_error_rankOne_window_sq_le {ρ : ℂ} (hħ : 0 < ħ) (hτ : 0 < τ) (ht : τ ≤ t)
    (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (hx : H₀ x = (e : ℂ) • x)
    (ho : Orthonormal ℂ w) (hw : ∀ j, H₀ (w j) = ((e + Δ j : ℝ) : ℂ) • w j)
    (hsum : V x = ρ • ∑ j, w j) (hv : ∀ j, V (w j) = V x)
    (hs : ‖ρ‖ * A ≤ 1 / 2)
    (hp : ∀ z : ℝ, |z| ≤ 2 * ħ / τ → ∑ j, phaseBound ħ t (z - Δ j) ≤ A) :
    ‖interaction ħ H₀ V x t - (x + Dyson.term ħ (heisenberg ħ H₀ V) x 1 t)‖ ^ 2 ≤
      ‖ρ‖ ^ 2 * (36 * (‖ρ‖ * A) ^ 2 * (∑ j, phaseBound ħ t (Δ j) ^ 2) +
        121 * ∑ j, phaseBound ħ τ (Δ j) ^ 2) := by
  have he (j : ι) : H₀ (ρ • w j) = ((e + Δ j : ℝ) : ℂ) • (ρ • w j) := by
    rw [ContinuousLinearMap.map_smul, hw, smul_comm]
  have ha (j : ι) : V (ρ • w j) = ρ • V x := by rw [ContinuousLinearMap.map_smul, hv]
  have hw' : V x = ∑ j, ρ • w j := by rw [hsum, Finset.smul_sum]
  have hp' (z : ℝ) (hz : |z| ≤ 2 * ħ / τ) :
      ∑ j, ‖ρ‖ * phaseBound ħ t (z - Δ j) ≤ ‖ρ‖ * A := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hp z hz) (norm_nonneg _)
  have hr {r : ℝ} (h : 0 < r) :
      ‖∑ j, modeResolvent ħ r (Δ j) • (ρ • w j)‖ ^ 2 ≤
        ‖ρ‖ ^ 2 * ∑ j, phaseBound ħ r (Δ j) ^ 2 :=
    norm_weighted_modes_sq_le ho ρ fun j => norm_modeResolvent_le hħ h (Δ j)
  have hu : ‖∑ j, outerPhase ħ t τ (Δ j) • (ρ • w j)‖ ^ 2 ≤
      ‖ρ‖ ^ 2 * ∑ j, (2 * phaseBound ħ τ (Δ j)) ^ 2 :=
    norm_weighted_modes_sq_le ho ρ fun j => norm_outerPhase_le hħ hτ (hτ.le.trans ht) (Δ j)
  refine (interaction_error_window_sq_le hħ hτ ht hH hV hx he hw' ha hs hp').trans ?_
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hr (hτ.trans_le ht)) (by positivity))
    (mul_le_mul_of_nonneg_left (hr hτ) (by norm_num)))
    (mul_le_mul_of_nonneg_left hu (by norm_num))).trans_eq ?_
  simp_rw [mul_pow (2 : ℝ), ← Finset.mul_sum]
  ring

end PhyslibQuantumMechanics.Dynamics.Transitions
