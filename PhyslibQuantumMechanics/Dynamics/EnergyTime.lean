/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.TimeEvolution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Energy spread and the speed of change

## Overview

How fast an average, or the overlap with the initial state, can change when the energy spread is
`ΔE = ‖(H - ⟨H⟩)ψ‖`.

## Key results

* `expectation_const_of_commute` : if `AH = HA`, then `⟨A⟩` is constant.
* `expectation_eigenvector_const` : in an energy eigenstate every average is constant.
* `uncertainty_energy` : `(ħ/2) |d⟨A⟩/dt| ≤ ΔA ΔE`.
* `spread_evol` : `ΔE` is constant in time.
* `abs_deriv_survival_le` : `|dP/dt| ≤ (2ΔE/ħ) √(P(1-P))` for `P = |⟨ψ₀, ψ(t)⟩|²`.
* `orthogonal_time` : **Mandelstam-Tamm bound.** If `ψ(T)` is orthogonal to `ψ₀`, `T ≥ 0`, then
  `πħ/2 ≤ ΔE T`.
* `two_level_survival`, `two_level_orthogonal_iff`, `two_level_limit` : for weights `p₁`, `p₂` on
  two levels `P = 1 - 4p₁p₂ sin²(θ/2)`; equal weights reach zero, first at `T = πħ/(E₂-E₁)`,
  which attains the bound.
* `three_level_survival` : three equal, evenly spaced levels are first orthogonal at `θ = 2π/3`.

## Hypotheses

`H` and `A` are bounded self-adjoint operators and `ψ₀` has norm one.
-/

namespace PhyslibQuantumMechanics.Dynamics

open Complex Set
open scoped ComplexConjugate

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ħ : ℝ} {H A : E →L[ℂ] E}

local notation "⟪" x ", " y "⟫" => inner ℂ x y

lemma inner_symm_of_isSelfAdjoint (hA : IsSelfAdjoint A) (x y : E) : ⟪A x, y⟫ = ⟪x, A y⟫ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hA.star_eq]

/-- The real average `⟨A⟩ = Re ⟨ψ, A ψ⟩`. -/
noncomputable def mean (A : E →L[ℂ] E) (ψ : E) : ℝ := (⟪ψ, A ψ⟫).re

/-- The spread `ΔA = ‖(A - ⟨A⟩) ψ‖`. -/
noncomputable def spread (A : E →L[ℂ] E) (ψ : E) : ℝ := ‖A ψ - (mean A ψ : ℂ) • ψ‖

omit [CompleteSpace E] in
lemma spread_nonneg (A : E →L[ℂ] E) (ψ : E) : 0 ≤ spread A ψ := norm_nonneg _

/-- For a self-adjoint `A` the average is real. -/
lemma inner_eq_mean (hA : IsSelfAdjoint A) (ψ : E) : ⟪ψ, A ψ⟫ = (mean A ψ : ℂ) := by
  have h : conj ⟪ψ, A ψ⟫ = ⟪ψ, A ψ⟫ := by
    rw [inner_conj_symm, inner_symm_of_isSelfAdjoint hA]
  exact (Complex.conj_eq_iff_re.mp h).symm

/-- `(ΔA)² = ‖Aψ‖² - ⟨A⟩²` for a unit vector. -/
lemma spread_sq (hA : IsSelfAdjoint A) {ψ : E} (hψ : ‖ψ‖ = 1) :
    spread A ψ ^ 2 = ‖A ψ‖ ^ 2 - mean A ψ ^ 2 := by
  have h : ⟪A ψ, ψ⟫ = (mean A ψ : ℂ) := by
    rw [inner_symm_of_isSelfAdjoint hA, inner_eq_mean hA]
  rw [spread, @norm_sub_sq ℂ, inner_smul_right, h, norm_smul, hψ, Complex.norm_real]
  have h2 : RCLike.re ((mean A ψ : ℂ) * (mean A ψ : ℂ)) = mean A ψ ^ 2 := by
    rw [← Complex.ofReal_mul]; exact (Complex.ofReal_re _).trans (sq _).symm
  rw [h2, mul_one, Real.norm_eq_abs, sq_abs]; ring

/-! ## A. What stays constant -/

/-- **Conserved averages.** If `A` commutes with `H`, then `⟨A⟩` is constant. -/
theorem expectation_const_of_commute (hH : IsSelfAdjoint H) (h : Commute H A) (ψ₀ : E) (t : ℝ) :
    ⟪evol ħ H t ψ₀, A (evol ħ H t ψ₀)⟫ = ⟪ψ₀, A ψ₀⟫ := by
  have hd : ∀ s, HasDerivAt (fun s => ⟪evol ħ H s ψ₀, A (evol ħ H s ψ₀)⟫) 0 s := fun s => by
    have := hasDerivAt_expectation ħ hH A ψ₀ s
    rw [h.eq, sub_self] at this
    simpa using this
  have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simpa using this

/-- **Stationary states.** In an energy eigenstate every average is constant, also when `A` does
not commute with `H`. -/
theorem expectation_eigenvector_const {φ : E} {e : ℝ} (h : H φ = (e : ℂ) • φ) (A : E →L[ℂ] E)
    (t : ℝ) : ⟪evol ħ H t φ, A (evol ħ H t φ)⟫ = ⟪φ, A φ⟫ := by
  rw [evol_apply_eigenvector ħ H h, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
    mul_comm (conj _), mul_conj, normSq_eq_norm_sq]
  have : -(I * e / ħ) * t = ((-(e / ħ * t) : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, norm_exp_ofReal_mul_I]; simp

/-- `⟨H⟩` is constant. -/
lemma mean_evol (hH : IsSelfAdjoint H) (ψ₀ : E) (t : ℝ) :
    mean H (evol ħ H t ψ₀) = mean H ψ₀ := by
  rw [mean, expectation_hamiltonian_const ħ hH, mean]

/-- The energy spread is constant. -/
theorem spread_evol (hH : IsSelfAdjoint H) (ψ₀ : E) (t : ℝ) :
    spread H (evol ħ H t ψ₀) = spread H ψ₀ := by
  have h : H (evol ħ H t ψ₀) = evol ħ H t (H ψ₀) := by
    rw [← clm_mul_apply, (commute_evol ħ H t).eq, clm_mul_apply]
  rw [spread, mean_evol hH, h, ← map_smul, ← map_sub, norm_evol_apply ħ hH, spread]

/-! ## B. The energy-time relation -/

/-- `|⟨[H, A]⟩| ≤ 2 ΔA ΔH`. -/
lemma norm_inner_commutator_le (hH : IsSelfAdjoint H) (hA : IsSelfAdjoint A) (ψ : E) :
    ‖⟪ψ, (H * A - A * H) ψ⟫‖ ≤ 2 * (spread A ψ * spread H ψ) := by
  set a := A ψ - (mean A ψ : ℂ) • ψ with ha
  set b := H ψ - (mean H ψ : ℂ) • ψ with hb
  have h : ⟪ψ, (H * A - A * H) ψ⟫ = ⟪b, a⟫ - ⟪a, b⟫ := by
    have e1 : ⟪ψ, (H * A - A * H) ψ⟫ = ⟪H ψ, A ψ⟫ - ⟪A ψ, H ψ⟫ := by
      rw [sub_apply, clm_mul_apply, clm_mul_apply, inner_sub_right,
        inner_symm_of_isSelfAdjoint hH, inner_symm_of_isSelfAdjoint hA]
    have e2 : ⟪H ψ, ψ⟫ = ⟪ψ, H ψ⟫ := inner_symm_of_isSelfAdjoint hH _ _
    have e3 : ⟪A ψ, ψ⟫ = ⟪ψ, A ψ⟫ := inner_symm_of_isSelfAdjoint hA _ _
    rw [e1, ha, hb]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_ofReal,
      e2, e3]
    ring
  rw [h]
  calc ‖⟪b, a⟫ - ⟪a, b⟫‖ ≤ ‖⟪b, a⟫‖ + ‖⟪a, b⟫‖ := norm_sub_le _ _
    _ ≤ ‖b‖ * ‖a‖ + ‖a‖ * ‖b‖ := add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ = 2 * (spread A ψ * spread H ψ) := by simp only [spread, ← ha, ← hb]; ring

lemma hasDerivAt_mean (hH : IsSelfAdjoint H) (A : E →L[ℂ] E) (ψ₀ : E) (t : ℝ) :
    HasDerivAt (fun s => mean A (evol ħ H s ψ₀))
      ((I / ħ) * ⟪evol ħ H t ψ₀, (H * A - A * H) (evol ħ H t ψ₀)⟫).re t :=
  reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_expectation ħ hH A ψ₀ t)

/-- **Energy-time relation.** `|d⟨A⟩/dt| ≤ (2/ħ) ΔA ΔE`. -/
theorem abs_deriv_mean_le (hħ : 0 < ħ) (hH : IsSelfAdjoint H) (hA : IsSelfAdjoint A) (ψ₀ : E)
    (t : ℝ) :
    |deriv (fun s => mean A (evol ħ H s ψ₀)) t| ≤
      2 / ħ * (spread A (evol ħ H t ψ₀) * spread H ψ₀) := by
  rw [(hasDerivAt_mean hH A ψ₀ t).deriv]
  have h1 := norm_inner_commutator_le hH hA (evol ħ H t ψ₀)
  rw [spread_evol hH] at h1
  have h2 : ‖I / (ħ : ℂ)‖ = 1 / ħ := by
    rw [norm_div, norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hħ]
  calc _ ≤ ‖(I / ħ) * ⟪evol ħ H t ψ₀, (H * A - A * H) (evol ħ H t ψ₀)⟫‖ := abs_re_le_norm _
    _ = 1 / ħ * ‖⟪evol ħ H t ψ₀, (H * A - A * H) (evol ħ H t ψ₀)⟫‖ := by rw [norm_mul, h2]
    _ ≤ 1 / ħ * (2 * (spread A (evol ħ H t ψ₀) * spread H ψ₀)) := by gcongr
    _ = _ := by ring

/-- The same as `(ħ/2) |d⟨A⟩/dt| ≤ ΔA ΔE`. -/
theorem uncertainty_energy (hħ : 0 < ħ) (hH : IsSelfAdjoint H) (hA : IsSelfAdjoint A) (ψ₀ : E)
    (t : ℝ) :
    ħ / 2 * |deriv (fun s => mean A (evol ħ H s ψ₀)) t| ≤
      spread A (evol ħ H t ψ₀) * spread H ψ₀ := by
  have h := abs_deriv_mean_le hħ hH hA ψ₀ t
  calc _ ≤ ħ / 2 * (2 / ħ * (spread A (evol ħ H t ψ₀) * spread H ψ₀)) := by gcongr
    _ = _ := by field_simp

/-! ## C. How fast a state can leave itself -/

/-- The projector `|φ⟩⟨φ|`. -/
noncomputable def projector (φ : E) : E →L[ℂ] E := (innerSL ℂ φ).smulRight φ

omit [CompleteSpace E] in
lemma projector_apply (φ ψ : E) : projector φ ψ = ⟪φ, ψ⟫ • φ := by simp [projector]

lemma isSelfAdjoint_projector (φ : E) : IsSelfAdjoint (projector φ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪projector φ x, y⟫ = ⟪x, projector φ y⟫
  rw [projector_apply, projector_apply, inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

/-- The probability `P(t) = |⟨ψ₀, ψ(t)⟩|²` to find the initial state again. -/
noncomputable def survival (ħ : ℝ) (H : E →L[ℂ] E) (ψ₀ : E) (t : ℝ) : ℝ :=
  ‖⟪ψ₀, evol ħ H t ψ₀⟫‖ ^ 2

omit [CompleteSpace E] in
lemma mean_projector (φ ψ : E) : mean (projector φ) ψ = ‖⟪φ, ψ⟫‖ ^ 2 := by
  rw [mean, projector_apply, inner_smul_right, ← inner_conj_symm ψ φ, mul_conj,
    normSq_eq_norm_sq, ofReal_re]

omit [CompleteSpace E] in
lemma survival_nonneg (ψ₀ : E) (t : ℝ) : 0 ≤ survival ħ H ψ₀ t := by unfold survival; positivity

lemma survival_le_one (hH : IsSelfAdjoint H) {ψ₀ : E} (h1 : ‖ψ₀‖ = 1) (t : ℝ) :
    survival ħ H ψ₀ t ≤ 1 := by
  have h := norm_inner_le_norm (𝕜 := ℂ) ψ₀ (evol ħ H t ψ₀)
  rw [norm_evol_apply ħ hH, h1, mul_one] at h
  exact pow_le_one₀ (norm_nonneg _) h

lemma differentiableAt_survival (hH : IsSelfAdjoint H) (ψ₀ : E) (t : ℝ) :
    DifferentiableAt ℝ (survival ħ H ψ₀) t := by
  have h := (hasDerivAt_mean (ħ := ħ) hH (projector ψ₀) ψ₀ t).differentiableAt
  simp only [mean_projector] at h
  exact h

/-- **The speed limit.** `|dP/dt| ≤ (2ΔE/ħ) √(P(1-P))`. -/
theorem abs_deriv_survival_le (hħ : 0 < ħ) (hH : IsSelfAdjoint H) {ψ₀ : E} (h1 : ‖ψ₀‖ = 1)
    (t : ℝ) :
    |deriv (survival ħ H ψ₀) t| ≤
      2 * spread H ψ₀ / ħ * √(survival ħ H ψ₀ t * (1 - survival ħ H ψ₀ t)) := by
  have h := abs_deriv_mean_le hħ hH (isSelfAdjoint_projector ψ₀) ψ₀ t
  simp only [mean_projector] at h
  have hu : ‖evol ħ H t ψ₀‖ = 1 := by rw [norm_evol_apply ħ hH, h1]
  have hs : spread (projector ψ₀) (evol ħ H t ψ₀) =
      √(survival ħ H ψ₀ t * (1 - survival ħ H ψ₀ t)) := by
    rw [← Real.sqrt_sq (spread_nonneg _ _), spread_sq (isSelfAdjoint_projector ψ₀) hu,
      mean_projector, projector_apply, norm_smul, h1, mul_one]
    congr 1; unfold survival; ring
  rw [hs] at h
  calc _ ≤ _ := h
    _ = _ := by ring

/-- **Mandelstam-Tamm bound.** If the state is orthogonal to the initial one at a time `T ≥ 0`,
then `πħ/2 ≤ ΔE T`. -/
theorem orthogonal_time (hħ : 0 < ħ) (hH : IsSelfAdjoint H) {ψ₀ : E} (h1 : ‖ψ₀‖ = 1) {T : ℝ}
    (hT : 0 ≤ T) (h0 : ⟪ψ₀, evol ħ H T ψ₀⟫ = 0) : Real.pi * ħ / 2 ≤ spread H ψ₀ * T := by
  set P := survival ħ H ψ₀ with hP
  have dP : ∀ t, DifferentiableAt ℝ P t := differentiableAt_survival hH ψ₀
  have cP : Continuous P := continuous_iff_continuousAt.mpr fun t => (dP t).continuousAt
  have P0 : P 0 = 1 := by
    simp only [hP, survival, evol_zero, one_apply_eq_self]
    rw [inner_self_eq_norm_sq_to_K, h1]; simp
  have PT : P T = 0 := by simp only [hP, survival, h0]; simp
  -- the last time with `P = 1`
  obtain ⟨t₁, ⟨ht₁, Pt₁⟩, max₁⟩ : ∃ t₁, (t₁ ∈ Icc 0 T ∧ P t₁ = 1) ∧
      ∀ s ∈ Icc 0 T, P s = 1 → s ≤ t₁ := by
    have hc : IsCompact (Icc 0 T ∩ P ⁻¹' {1}) :=
      isCompact_Icc.inter_right (isClosed_singleton.preimage cP)
    obtain ⟨t₁, h, hm⟩ := hc.exists_isGreatest ⟨0, ⟨le_rfl, hT⟩, P0⟩
    exact ⟨t₁, h, fun s hs hs1 => hm ⟨hs, hs1⟩⟩
  -- the first time after it with `P = 0`
  obtain ⟨t₂, ⟨ht₂, Pt₂⟩, min₂⟩ : ∃ t₂, (t₂ ∈ Icc t₁ T ∧ P t₂ = 0) ∧
      ∀ s ∈ Icc t₁ T, P s = 0 → t₂ ≤ s := by
    have hc : IsCompact (Icc t₁ T ∩ P ⁻¹' {0}) :=
      isCompact_Icc.inter_right (isClosed_singleton.preimage cP)
    obtain ⟨t₂, h, hm⟩ := hc.exists_isLeast ⟨T, ⟨ht₁.2, le_rfl⟩, PT⟩
    exact ⟨t₂, h, fun s hs hs1 => hm ⟨hs, hs1⟩⟩
  set g : ℝ → ℝ := fun t => Real.arccos (2 * P t - 1) with hg
  have cg : Continuous g := Real.continuous_arccos.comp ((continuous_const.mul cP).sub
    continuous_const)
  have inner_pos : ∀ t ∈ Ioo t₁ t₂, 0 < P t ∧ P t < 1 := fun t ht => by
    constructor
    · refine lt_of_le_of_ne (survival_nonneg ψ₀ t) fun h => ?_
      exact absurd (min₂ t ⟨ht.1.le, ht.2.le.trans ht₂.2⟩ h.symm) (not_le.mpr ht.2)
    · refine lt_of_le_of_ne (survival_le_one hH h1 t) fun h => ?_
      exact absurd (max₁ t ⟨ht₁.1.trans ht.1.le, ht.2.le.trans ht₂.2⟩ h) (not_le.mpr ht.1)
  have dg : ∀ t ∈ Ioo t₁ t₂, HasDerivAt g
      (-(1 / √(1 - (2 * P t - 1) ^ 2)) * (2 * deriv P t)) t := fun t ht => by
    obtain ⟨hp, hq⟩ := inner_pos t ht
    have h := (Real.hasDerivAt_arccos (x := 2 * P t - 1) (by linarith) (by linarith))
    have h2 : HasDerivAt (fun t => 2 * P t - 1) (2 * deriv P t) t :=
      (((dP t).hasDerivAt).const_mul 2).sub_const 1
    exact HasDerivAt.comp (h₂ := Real.arccos) (h := fun t => 2 * P t - 1) t h h2
  have bg : ∀ t ∈ Ioo t₁ t₂, -(1 / √(1 - (2 * P t - 1) ^ 2)) * (2 * deriv P t) ≤
      2 * spread H ψ₀ / ħ := fun t ht => by
    obtain ⟨hp, hq⟩ := inner_pos t ht
    have hr : 1 - (2 * P t - 1) ^ 2 = 2 ^ 2 * (P t * (1 - P t)) := by ring
    have hs : 0 < √(P t * (1 - P t)) := Real.sqrt_pos.mpr (mul_pos hp (by linarith))
    rw [hr, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have h := abs_deriv_survival_le hħ hH h1 t
    have h3 : -deriv P t ≤ 2 * spread H ψ₀ / ħ * √(P t * (1 - P t)) :=
      (neg_le_abs _).trans h
    calc -(1 / (2 * √(P t * (1 - P t)))) * (2 * deriv P t)
        = -deriv P t / √(P t * (1 - P t)) := by field_simp
      _ ≤ _ := by rw [div_le_iff₀ hs]; exact h3
  have key : g t₂ - g t₁ ≤ 2 * spread H ψ₀ / ħ * (t₂ - t₁) := by
    refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc t₁ t₂) cg.continuousOn ?_ ?_ t₁
      ⟨le_rfl, ht₂.1⟩ t₂ ⟨ht₂.1, le_rfl⟩ ht₂.1
    · rw [interior_Icc]; exact fun t ht => (dg t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; exact fun t ht => by rw [(dg t ht).deriv]; exact bg t ht
  have g1 : g t₁ = 0 := by simp only [hg, Pt₁]; norm_num
  have g2 : g t₂ = Real.pi := by simp only [hg, Pt₂]; norm_num
  rw [g1, g2, sub_zero] at key
  have hE := spread_nonneg H ψ₀
  have h4 : 2 * spread H ψ₀ / ħ * (t₂ - t₁) ≤ 2 * spread H ψ₀ / ħ * T := by
    have : t₂ - t₁ ≤ T := by linarith [ht₂.2, ht₁.1]
    gcongr
  have h5 := key.trans h4
  rw [div_mul_eq_mul_div, le_div_iff₀ hħ] at h5
  linarith

end Hilbert

/-! ## D. Two and three levels -/

/-- **Survival of a two-level state.** With weights `p₁ + p₂ = 1` and relative phase `θ`,
`|p₁ + p₂ e^{-iθ}|² = 1 - 4p₁p₂ sin²(θ/2)`. -/
theorem two_level_survival {p₁ p₂ : ℝ} (hp : p₁ + p₂ = 1) (θ : ℝ) :
    normSq (p₁ + p₂ * exp (-(θ * I))) = 1 - 4 * p₁ * p₂ * Real.sin (θ / 2) ^ 2 := by
  have h1 : exp (-(θ * I)) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I := by
    rw [show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, ← ofReal_cos,
      ← ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have h2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    rw [← Real.cos_sq_add_sin_sq (θ / 2)]
    have := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    rw [this]; ring
  have h3 := Real.sin_sq_add_cos_sq θ
  rw [h1]
  rw [show (p₁ : ℂ) + p₂ * ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I) =
    ((p₁ + p₂ * Real.cos θ : ℝ) : ℂ) + ((-(p₂ * Real.sin θ) : ℝ) : ℂ) * I by push_cast; ring,
    normSq_add_mul_I]
  linear_combination p₂ ^ 2 * h3 + 2 * p₁ * p₂ * h2 + (p₁ + p₂ + 1) * hp

/-- The survival never drops below `(p₁ - p₂)²`. -/
theorem two_level_survival_ge {p₁ p₂ : ℝ} (hp : p₁ + p₂ = 1) (h₁ : 0 ≤ p₁) (h₂ : 0 ≤ p₂) (θ : ℝ) :
    (p₁ - p₂) ^ 2 ≤ normSq (p₁ + p₂ * exp (-(θ * I))) := by
  rw [two_level_survival hp]
  have h := Real.sin_sq_le_one (θ / 2)
  have h3 : (p₁ - p₂) ^ 2 = 1 - 4 * p₁ * p₂ := by linear_combination (p₁ + p₂ + 1) * hp
  have h4 := mul_nonneg h₁ h₂
  nlinarith

/-- The lowest survival `(p₁ - p₂)²` is reached at `θ = π`. -/
theorem two_level_survival_min {p₁ p₂ : ℝ} (hp : p₁ + p₂ = 1) :
    normSq (p₁ + p₂ * exp (-((Real.pi : ℝ) * I))) = (p₁ - p₂) ^ 2 := by
  rw [two_level_survival hp, Real.sin_pi_div_two]; linear_combination -(p₁ + p₂ + 1) * hp

/-- With equal weights the survival is `cos²(θ/2)`. -/
theorem two_level_survival_equal (θ : ℝ) :
    normSq ((1 / 2 : ℝ) + (1 / 2 : ℝ) * exp (-(θ * I))) = Real.cos (θ / 2) ^ 2 := by
  rw [two_level_survival (by norm_num)]
  linear_combination -Real.sin_sq_add_cos_sq (θ / 2)

/-- Two levels can reach an orthogonal state only with equal weights. -/
theorem two_level_orthogonal_iff {p₁ p₂ : ℝ} (hp : p₁ + p₂ = 1) (h₁ : 0 ≤ p₁) (h₂ : 0 ≤ p₂) :
    (∃ θ : ℝ, (p₁ + p₂ * exp (-(θ * I)) : ℂ) = 0) ↔ p₁ = p₂ := by
  constructor
  · rintro ⟨θ, h⟩
    have h3 := two_level_survival_ge hp h₁ h₂ θ
    rw [h, map_zero] at h3
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h3 (sq_nonneg _)))
  · intro h
    refine ⟨Real.pi, normSq_eq_zero.mp ?_⟩
    rw [two_level_survival_min hp, h]; ring

/-- With equal weights the overlap is not zero before the relative phase reaches `π`. -/
theorem two_level_first_zero {θ : ℝ} (h0 : 0 ≤ θ) (hθ : θ < Real.pi) :
    normSq ((1 / 2 : ℝ) + (1 / 2 : ℝ) * exp (-(θ * I))) ≠ 0 := by
  rw [two_level_survival_equal]
  have : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  positivity

/-- **Two equal levels attain the bound.** With `ΔE = (E₂-E₁)/2` and the time `T = πħ/(E₂-E₁)` at
which the relative phase is `π`, `ΔE T = πħ/2`. -/
theorem two_level_limit {E₁ E₂ : ℝ} (h : E₁ < E₂) (ħ : ℝ) :
    (E₂ - E₁) / 2 * (Real.pi * ħ / (E₂ - E₁)) = Real.pi * ħ / 2 := by
  have : E₂ - E₁ ≠ 0 := by linarith
  field_simp

/-- **Three equal, evenly spaced levels.** `|1 + e^{-iθ} + e^{-2iθ}|²/9 = (1 + 2cos θ)²/9`. -/
theorem three_level_survival (θ : ℝ) :
    normSq (1 + exp (-(θ * I)) + exp (-(2 * θ * I))) / 9 = (1 + 2 * Real.cos θ) ^ 2 / 9 := by
  have h : (1 + exp (-(θ * I)) + exp (-(2 * θ * I))) =
      exp (-(θ * I)) * ((1 + 2 * Real.cos θ : ℝ) : ℂ) := by
    have h1 : exp (-(2 * θ * I)) = exp (-(θ * I)) * exp (-(θ * I)) := by
      rw [← exp_add]; congr 1; ring
    have h2 : exp (-(θ * I)) * exp (θ * I) = 1 := by rw [← exp_add]; simp
    have h3 : (2 : ℂ) * (Real.cos θ : ℂ) = exp (θ * I) + exp (-(θ * I)) := by
      rw [ofReal_cos, Complex.cos]; ring_nf
    push_cast
    rw [← ofReal_cos, h3, h1]
    linear_combination -h2
  have h4 : ‖exp (-(θ * I))‖ = 1 := by
    rw [show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  rw [h, normSq_mul, normSq_eq_norm_sq, h4, normSq_ofReal]; ring

/-- Three equal levels are orthogonal to the start at `θ = 2π/3` and at no earlier phase, so the
first time is `2πħ/(3δ)` for a spacing `δ`. -/
theorem three_level_first_zero :
    (1 + 2 * Real.cos (2 * Real.pi / 3)) ^ 2 / 9 = 0 ∧
      ∀ θ, 0 ≤ θ → θ < 2 * Real.pi / 3 → 0 < (1 + 2 * Real.cos θ) ^ 2 / 9 := by
  have h : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  refine ⟨by rw [h]; norm_num, fun θ h0 hθ => ?_⟩
  have h2 : Real.cos (2 * Real.pi / 3) < Real.cos θ :=
    Real.cos_lt_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) hθ
  rw [h] at h2
  have : 0 < 1 + 2 * Real.cos θ := by linarith
  positivity

end PhyslibQuantumMechanics.Dynamics
