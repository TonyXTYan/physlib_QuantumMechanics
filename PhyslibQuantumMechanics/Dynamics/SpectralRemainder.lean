/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PhyslibQuantumMechanics.Dynamics.SpectralDifference
import PhyslibQuantumMechanics.Dynamics.ModeResolvent
import PhyslibQuantumMechanics.Operators.ProjectionBound

/-!
# A spectral estimate for the first Dyson remainder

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
-/

namespace PhyslibQuantumMechanics.Dynamics.Transitions

open scoped InnerProductSpace

variable {ħ t : ℝ} {ι : Type*} [Fintype ι] {Δ : ι → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {H₀ V : E →L[ℂ] E} {x b : E} {e y : ℝ} {w : ι → E}
  {a : ι → ℂ} {A B : ℝ}

private lemma phaseBound_mul_abs_le (ħ t y : ℝ) :
    phaseBound ħ t y * |y| ≤ 2 := by
  by_cases hy : y = 0
  · simp [hy]
  exact (le_div_iff₀ (abs_pos.mpr hy)).mp (phaseBound_le_gap _ _ hy)

private lemma weighted_sum (P : ℝ → ℝ) (c : ℝ) (a : ι → ℂ) (Δ : ι → ℝ) (y : ℝ) :
    (∑ j, P y * (P (Δ j) + P (y - Δ j)) / 2 * (‖a j‖ * c)) =
      ((∑ j, ‖a j‖ * P (Δ j)) + ∑ j, ‖a j‖ * P (y - Δ j)) / 2 * (P y * c) := by
  rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **A single exact energy.** The weighted sum may grow linearly
with the distance to the incident energy. Its slope costs only the
overlap with the source Vx. -/
theorem inner_error_le_resolvent (hħ : 0 < ħ) (ht : 0 < t)
    (h : IsSelfAdjoint (H₀ + V)) (hx : H₀ x = (e : ℂ) • x)
    (hw : ∀ j, H₀ (w j) = ((e + Δ j : ℝ) : ℂ) • w j) (hsum : V x = ∑ j, w j)
    (ha : ∀ j, V (w j) = a j • V x) (hB : 0 ≤ B)
    (hs : A ≤ 1 / 2)
    (hp : ∀ z : ℝ, |z| ≤ |y| → ∑ j, ‖a j‖ * phaseBound ħ t (z - Δ j) ≤ A + B * |z|)
    (hb : (H₀ + V) b = ((e + y : ℝ) : ℂ) • b) :
    ‖⟪b, evol ħ H₀ t (interaction ħ H₀ V x t - (x + Dyson.term ħ (heisenberg ħ H₀ V) x 1 t))⟫_ℂ‖ ≤
      6 * A * ‖⟪b, ∑ j, modeResolvent ħ t (Δ j) • w j⟫_ℂ‖ + B * ‖⟪b, V x⟫_ℂ‖ := by
  have h0 : ∑ j, ‖a j‖ * phaseBound ħ t (Δ j) ≤ A := by
    simpa only [zero_sub, phaseBound_neg, abs_zero, mul_zero, add_zero] using hp 0 (by simp)
  have hA : 0 ≤ A := le_trans (Finset.sum_nonneg fun j _ =>
    mul_nonneg (norm_nonneg _) (phaseBound_nonneg hħ ht.le _)) h0
  have hshift (j : ι) : ((y : ℂ) - (Δ j : ℂ)) * ⟪b, w j⟫_ℂ = a j * ⟪b, V x⟫_ℂ := by
    rw [gap_mul_inner_eq h hb (hw j), ha, inner_smul_right]
  have hsrc : ⟪b, V x⟫_ℂ = ∑ j, ⟪b, w j⟫_ℂ := by rw [hsum, inner_sum]
  have hr := phaseBound_mul_norm_le_resolvent hħ ht hsrc hshift (h0.trans hs)
  refine (norm_inner_interaction_error_le hħ ht.le h hb hx hw hsum).trans ?_
  simp_rw [ha, inner_smul_right, norm_mul]
  rw [weighted_sum, inner_sum]
  simp_rw [inner_smul_right]
  have hn := phaseBound_nonneg hħ ht.le y
  calc
    _ ≤ (A + (A + B * |y|)) / 2 * (phaseBound ħ t y * ‖⟪b, V x⟫_ℂ‖) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (add_le_add h0 (hp y le_rfl))
        zero_le_two) (by positivity)
    _ = A * (phaseBound ħ t y * ‖⟪b, V x⟫_ℂ‖) +
        B / 2 * (phaseBound ħ t y * |y|) * ‖⟪b, V x⟫_ℂ‖ := by ring
    _ ≤ A * (6 * ‖∑ j, modeResolvent ħ t (Δ j) * ⟪b, w j⟫_ℂ‖) +
        B / 2 * 2 * ‖⟪b, V x⟫_ℂ‖ := by gcongr; exact phaseBound_mul_abs_le ħ t _
    _ = _ := by ring

omit [CompleteSpace E] in
private lemma norm_orthogonal_sum_sq (ho : Orthonormal ℂ w) (c : ι → ℂ) :
    ‖∑ j, c j • w j‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ, ho.inner_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact Complex.ofReal_re _

omit [CompleteSpace E] in
/-- For orthonormal modes of equal amplitude, summing squares of the
weights bounds the squared norm of their superposition. -/
theorem norm_weighted_modes_sq_le (ho : Orthonormal ℂ w) (ρ : ℂ) {c : ι → ℂ}
    {d : ι → ℝ} (hb : ∀ j, ‖c j‖ ≤ d j) :
    ‖∑ j, c j • (ρ • w j)‖ ^ 2 ≤ ‖ρ‖ ^ 2 * ∑ j, d j ^ 2 := by
  simp_rw [smul_comm (c _) ρ, ← Finset.smul_sum, norm_smul, mul_pow, norm_orthogonal_sum_sq ho]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hb j) 2) (sq_nonneg _)

variable [FiniteDimensional ℂ E]

/-- **State bound summing the exact energy projections.** The result
uses the free resolvent applied to Vx and the norm of Vx. In particular,
the full spectrum need never be computed. -/
theorem interaction_error_spectral_sq_le (hH : IsSelfAdjoint H₀)
    (hħ : 0 < ħ) (ht : 0 < t)
    (h : IsSelfAdjoint (H₀ + V)) (hx : H₀ x = (e : ℂ) • x)
    (hw : ∀ j, H₀ (w j) = ((e + Δ j : ℝ) : ℂ) • w j) (hsum : V x = ∑ j, w j)
    (ha : ∀ j, V (w j) = a j • V x) (hB : 0 ≤ B)
    (hs : A ≤ 1 / 2) (hp : ∀ z : ℝ, ∑ j, ‖a j‖ * phaseBound ħ t (z - Δ j) ≤ A + B * |z|) :
    ‖interaction ħ H₀ V x t - (x + Dyson.term ħ (heisenberg ħ H₀ V) x 1 t)‖ ^ 2 ≤
      72 * A ^ 2 * ‖∑ j, modeResolvent ħ t (Δ j) • w j‖ ^ 2 + 2 * B ^ 2 * ‖V x‖ ^ 2 := by
  let Z := ∑ j, modeResolvent ħ t (Δ j) • w j
  rw [← norm_evol_apply ħ hH t]
  refine (Operators.norm_sq_le_of_eigenprojections h _ ![72 * A ^ 2, 2 * B ^ 2]
    ![Z, V x] ?_).trans_eq (by simp [Fin.sum_univ_two, Z])
  intro b s _ hb
  have he := inner_error_le_resolvent hħ ht h hx hw hsum ha hB hs
    (y := s - e) (fun z _ => hp z) (b := b) (by rwa [add_sub_cancel])
  refine ((pow_le_pow_left₀ (norm_nonneg _) he 2).trans add_sq_le).trans_eq ?_
  simp [Fin.sum_univ_two, Z]
  ring

/-- **Equal coupling to an orthonormal family.** On the free modes
the perturbation has constant matrix elements ρ. Its action outside
their span is unrestricted, subject to self-adjointness. The error
bound uses only the gaps, the number of modes and the two constants
bounding the sum of the shifted phase weights. -/
theorem interaction_error_rankOne_sq_le {ρ : ℂ} (hħ : 0 < ħ) (ht : 0 < t)
    (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (hx : H₀ x = (e : ℂ) • x)
    (ho : Orthonormal ℂ w) (hw : ∀ j, H₀ (w j) = ((e + Δ j : ℝ) : ℂ) • w j)
    (hsum : V x = ρ • ∑ j, w j) (hv : ∀ j, V (w j) = V x)
    (hB : 0 ≤ B) (hs : ‖ρ‖ * A ≤ 1 / 2)
    (hp : ∀ z : ℝ, ∑ j, phaseBound ħ t (z - Δ j) ≤ A + B * |z|) :
    ‖interaction ħ H₀ V x t - (x + Dyson.term ħ (heisenberg ħ H₀ V) x 1 t)‖ ^ 2 ≤
      ‖ρ‖ ^ 4 * (72 * A ^ 2 * (∑ j, phaseBound ħ t (Δ j) ^ 2) +
        2 * B ^ 2 * (Fintype.card ι : ℝ)) := by
  have he (j : ι) : H₀ (ρ • w j) = ((e + Δ j : ℝ) : ℂ) • (ρ • w j) := by
    rw [ContinuousLinearMap.map_smul, hw, smul_comm]
  have ha (j : ι) : V (ρ • w j) = ρ • V x := by rw [ContinuousLinearMap.map_smul, hv]
  have hp' (z : ℝ) : ∑ j, ‖ρ‖ * phaseBound ħ t (z - Δ j) ≤
      ‖ρ‖ * A + ‖ρ‖ * B * |z| := by
    rw [← Finset.mul_sum, mul_assoc ‖ρ‖ B, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hp z) (norm_nonneg _)
  have hz : ‖∑ j, modeResolvent ħ t (Δ j) • (ρ • w j)‖ ^ 2 ≤
      ‖ρ‖ ^ 2 * ∑ j, phaseBound ħ t (Δ j) ^ 2 := by
    exact norm_weighted_modes_sq_le ho ρ fun j => norm_modeResolvent_le hħ ht (Δ j)
  have hsrc : ‖V x‖ ^ 2 = ‖ρ‖ ^ 2 * (Fintype.card ι : ℝ) := by
    rw [hsum, norm_smul, mul_pow]
    congr 1
    simpa using norm_orthogonal_sum_sq ho (fun _ => 1)
  have hw' : V x = ∑ j, ρ • w j := by rw [hsum, Finset.smul_sum]
  refine (interaction_error_spectral_sq_le hH hħ ht (hH.add hV) hx he hw' ha
    (mul_nonneg (norm_nonneg _) hB) hs hp').trans ?_
  rw [hsrc]
  refine (add_le_add (mul_le_mul_of_nonneg_left hz (by positivity)) le_rfl).trans_eq ?_
  ring

/-- **Finite-time transition estimate.** The first probability is
the squared sinc line shape at the final gap. Its error uses the
spectral bound on the full state. -/
theorem transition_error_rankOne_le {ρ : ℂ} (hħ : 0 < ħ) (ht : 0 < t)
    (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (hx : H₀ x = (e : ℂ) • x)
    (ho : Orthonormal ℂ w) (hw : ∀ j, H₀ (w j) = ((e + Δ j : ℝ) : ℂ) • w j)
    (hsum : V x = ρ • ∑ j, w j) (hv : ∀ j, V (w j) = V x)
    (hB : 0 ≤ B) (hs : ‖ρ‖ * A ≤ 1 / 2)
    (hp : ∀ z : ℝ, ∑ j, phaseBound ħ t (z - Δ j) ≤ A + B * |z|)
    {z : E} {e' : ℝ} (hz : H₀ z = (e' : ℂ) • z) (nz : ‖z‖ = 1) (hxz : ⟪z, x⟫_ℂ = 0) :
    let P₁ := firstProbability ħ t (e' - e) (‖⟪z, V x⟫_ℂ‖ ^ 2)
    let δ := Real.sqrt (‖ρ‖ ^ 4 * (72 * A ^ 2 * (∑ j, phaseBound ħ t (Δ j) ^ 2) +
        2 * B ^ 2 * (Fintype.card ι : ℝ)))
    |‖⟪z, evol ħ (H₀ + V) t x⟫_ℂ‖ ^ 2 - P₁| ≤ δ * (2 * Real.sqrt P₁ + δ) :=
  transition_error_of_state hH hx hz nz hxz (Real.le_sqrt_of_sq_le
    (interaction_error_rankOne_sq_le hħ ht hH hV hx ho hw hsum hv hB hs hp))

end PhyslibQuantumMechanics.Dynamics.Transitions
