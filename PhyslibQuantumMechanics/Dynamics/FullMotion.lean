/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.FreeFlight
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The full motion of a collision, its bound states, and its mean over time

## Overview

`FreeFlight` follows a collision from a frame that moves along with the free motion. This file adds
the motion itself, in a fixed frame. A bound state is one that only turns its phase. The file also
takes means of a state over the time, with weights that fall off exponentially. They leave out
energies that are too high, and they let one compare the full motion with the free one.

## Key results

* `Collision.ofForce` : a collision with any bounded force.
* `Collision.evolve` : the full motion, `evolve_add`, `continuous_evolve`.
* `Collision.IsBound` : a state that only turns its phase.
* `Collision.orthogonal_step` : a state at right angles to all bound states is at right angles to
  every state that only turns its phase in a single step of time.
* `blur` : the mean of a state over the time, `tendsto_blur_zero`, `tendsto_blur_atTop`.
* `Collision.blur_evolve_eq` : **the means for the full and for the free motion differ only by what
  the force does to the mean.**

## Hypotheses

Those of `Collision`: a bounded force of any strength on a complete space.
-/

namespace PhyslibQuantumMechanics.Dynamics

open Filter MeasureTheory Set Complex
open scoped InnerProductSpace Topology ComplexConjugate

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### The mean of a state over the time -/

section Blur

variable {U : ℝ → H ≃ₗᵢ[ℂ] H}

/-- The mean of `U t x` over times of the size `δ`. -/
def blur (U : ℝ → H ≃ₗᵢ[ℂ] H) (δ : ℝ) (x : H) : H :=
  ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) • U (δ * u) x

lemma integrable_weight : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi 0) := by
  simpa using integrableOn_exp_neg_Ioi 0

lemma integral_weight : ∫ u in Ioi (0 : ℝ), Real.exp (-u) = 1 := integral_exp_neg_Ioi_zero

variable (hU : ∀ x, Continuous fun t => U t x)

include hU

lemma continuous_blur_integrand (δ : ℝ) (x : H) :
    Continuous fun u : ℝ => (Real.exp (-u) : ℂ) • U (δ * u) x :=
  (by fun_prop : Continuous fun u : ℝ => (Real.exp (-u) : ℂ)).smul
    ((hU x).comp (continuous_const.mul continuous_id))

omit hU in
lemma norm_blur_integrand (δ : ℝ) (x : H) (u : ℝ) :
    ‖(Real.exp (-u) : ℂ) • U (δ * u) x‖ = Real.exp (-u) * ‖x‖ := by
  rw [norm_smul, LinearIsometryEquiv.norm_map, Complex.norm_real, Real.norm_of_nonneg
    (Real.exp_pos _).le]

lemma integrable_blur (δ : ℝ) (x : H) :
    IntegrableOn (fun u : ℝ => (Real.exp (-u) : ℂ) • U (δ * u) x) (Ioi 0) :=
  (integrable_weight.mul_const ‖x‖).mono' (continuous_blur_integrand hU δ x).aestronglyMeasurable
    (Eventually.of_forall fun u => (norm_blur_integrand δ x u).le)

omit hU in
lemma norm_blur_le (δ : ℝ) (x : H) : ‖blur U δ x‖ ≤ ‖x‖ := by
  refine (norm_integral_le_of_norm_le (integrable_weight.mul_const ‖x‖)
    (Eventually.of_forall fun u => (norm_blur_integrand δ x u).le)).trans ?_
  rw [integral_mul_const, integral_weight, one_mul]

lemma blur_sub (δ : ℝ) (x y : H) : blur U δ (x - y) = blur U δ x - blur U δ y := by
  rw [blur, blur, blur, ← integral_sub (integrable_blur hU δ x) (integrable_blur hU δ y)]
  simp only [map_sub, smul_sub]

/-- A map that commutes with the motion commutes with the mean. -/
lemma blur_map [CompleteSpace H] {U' : ℝ → H ≃ₗᵢ[ℂ] H} (A : H →L[ℂ] H)
    (hA : ∀ t x, A (U t x) = U' t (A x)) (δ : ℝ) (x : H) : A (blur U δ x) = blur U' δ (A x) := by
  rw [blur, ← A.integral_comp_comm (integrable_blur hU δ x), blur]
  simp only [map_smul, hA]

/-- **Means over short times change nothing.** -/
lemma tendsto_blur_zero [CompleteSpace H] (h0 : ∀ x, U 0 x = x) (x : H) :
    Tendsto (fun δ => blur U δ x) (𝓝 0) (𝓝 x) := by
  have h1 : Tendsto (fun δ => blur U δ x) (𝓝 0)
      (𝓝 (∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) • U (0 * u) x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => Real.exp (-u) * ‖x‖)
      (Eventually.of_forall fun δ => (continuous_blur_integrand hU δ x).aestronglyMeasurable)
      (Eventually.of_forall fun δ => Eventually.of_forall fun u => (norm_blur_integrand δ x u).le)
      (integrable_weight.mul_const ‖x‖) (Eventually.of_forall fun u => ?_)
    have h2 : Continuous fun δ : ℝ => U (δ * u) x :=
      (hU x).comp (continuous_id.mul continuous_const)
    exact (h2.tendsto 0).const_smul _
  have h3 : ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) • U (0 * u) x = x := by
    simp only [zero_mul, h0]
    rw [integral_smul_const]
    have : ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) = 1 := by
      rw [integral_complex_ofReal, integral_weight, Complex.ofReal_one]
    rw [this, one_smul]
  rwa [h3] at h1

/-- The mean some time later. -/
lemma blur_later [CompleteSpace H] (hadd : ∀ s t x, U (s + t) x = U s (U t x)) (δ : ℝ)
    (x : H) (a : ℝ) : U (δ * a) (blur U δ x) = (Real.exp a : ℂ) •
      (blur U δ x - ∫ u in (0 : ℝ)..a, (Real.exp (-u) : ℂ) • U (δ * u) x) := by
  have hc := continuous_blur_integrand hU δ x
  have h1 : U (δ * a) (blur U δ x) =
      ∫ u in Ioi (0 : ℝ), (Real.exp a : ℂ) • ((Real.exp (-(u + a)) : ℂ) • U (δ * (u + a)) x) := by
    have h2 := ((U (δ * a)).toContinuousLinearEquiv.toContinuousLinearMap).integral_comp_comm
      (integrable_blur hU δ x)
    refine h2.symm.trans (integral_congr_ae (Eventually.of_forall fun u => ?_))
    change U (δ * a) ((Real.exp (-u) : ℂ) • U (δ * u) x) = _
    have e1 : Real.exp (-u) = Real.exp a * Real.exp (-(u + a)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : δ * a + δ * u = δ * (u + a) := by ring
    simp only
    rw [map_smul, ← hadd, smul_smul, ← Complex.ofReal_mul, ← e1, e2]
  rw [h1, integral_smul]
  congr 1
  have h3 : ∫ u in Ioi (0 : ℝ), (Real.exp (-(u + a)) : ℂ) • U (δ * (u + a)) x =
      ∫ u in Ioi (0 + a), (Real.exp (-u) : ℂ) • U (δ * u) x := by
    have h4 := (measurePreserving_add_right (volume : Measure ℝ) a).setIntegral_preimage_emb
      (measurableEmbedding_addRight a) (fun u : ℝ => (Real.exp (-u) : ℂ) • U (δ * u) x)
      (Ioi (0 + a))
    rw [preimage_add_const_Ioi, add_sub_cancel_right] at h4
    exact h4
  rw [h3, zero_add, blur, eq_sub_iff_add_eq, add_comm]
  exact intervalIntegral.integral_interval_add_Ioi (integrable_blur hU δ x)
    (((integrable_blur hU δ x).norm.1.mono_measure le_rfl) |> fun _ => by
      rcases le_total 0 a with ha | ha
      · exact (integrable_blur hU δ x).mono_set (Ioi_subset_Ioi ha)
      · rw [← Ioc_union_Ioi_eq_Ioi ha]
        exact ((hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self).union (integrable_blur hU δ x))

lemma norm_blur_later_le [CompleteSpace H] (hadd : ∀ s t x, U (s + t) x = U s (U t x)) (δ : ℝ)
    (x : H) {a : ℝ} (ha : 0 ≤ a) :
    ‖U (δ * a) (blur U δ x) - blur U δ x‖ ≤ (Real.exp a - 1 + Real.exp a * a) * ‖x‖ := by
  rw [blur_later hU hadd δ]
  have h1 : ‖∫ u in (0 : ℝ)..a, (Real.exp (-u) : ℂ) • U (δ * u) x‖ ≤ ‖x‖ * |a - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    rw [uIoc_of_le ha] at hu
    rw [norm_blur_integrand]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by linarith [hu.1]))
  rw [sub_zero, abs_of_nonneg ha] at h1
  have e : (Real.exp a : ℂ) •
      (blur U δ x - ∫ u in (0 : ℝ)..a, (Real.exp (-u) : ℂ) • U (δ * u) x) - blur U δ x =
      ((Real.exp a - 1 : ℝ) : ℂ) • blur U δ x -
        (Real.exp a : ℂ) • ∫ u in (0 : ℝ)..a, (Real.exp (-u) : ℂ) • U (δ * u) x := by
    push_cast
    module
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos a).le,
    Real.norm_of_nonneg (by linarith [Real.add_one_le_exp a])]
  have h2 := norm_blur_le (U := U) δ x
  have h3 : 0 ≤ Real.exp a - 1 := by linarith [Real.add_one_le_exp a]
  calc (Real.exp a - 1) * ‖blur U δ x‖ + Real.exp a *
        ‖∫ u in (0 : ℝ)..a, (Real.exp (-u) : ℂ) • U (δ * u) x‖
      ≤ (Real.exp a - 1) * ‖x‖ + Real.exp a * (‖x‖ * a) := by gcongr
    _ = _ := by ring

/-- **Means over long times leave only what stands still.** -/
lemma tendsto_blur_atTop [CompleteSpace H] (hadd : ∀ s t x, U (s + t) x = U s (U t x)) {x : H}
    (hx : ∀ v, (∀ t, U t v = v) → ⟪v, x⟫_ℂ = 0) :
    Tendsto (fun δ => blur U δ x) atTop (𝓝 0) := by
  have h0 : ∀ x, U 0 x = x := fun x => by
    have h := hadd 0 0 x
    rw [add_zero] at h
    exact ((U 0).injective h).symm
  let S : Submodule ℂ H := Submodule.span ℂ {z | ∃ s y, z = U s y - y}
  have hS : ∀ z ∈ S, Tendsto (fun δ => blur U δ z) atTop (𝓝 0) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨s, y, rfl⟩ := hz
      have key : ∀ s, 0 ≤ s → ∀ y, Tendsto (fun δ => blur U δ (U s y - y)) atTop (𝓝 0) := by
        intro s hs y
        have h1 : Tendsto (fun δ : ℝ => (Real.exp (s / δ) - 1 + Real.exp (s / δ) * (s / δ)) * ‖y‖)
            atTop (𝓝 ((Real.exp 0 - 1 + Real.exp 0 * 0) * ‖y‖)) := by
          have h2 : Tendsto (fun δ : ℝ => s / δ) atTop (𝓝 0) := tendsto_id.const_div_atTop s
          have h3 := (Real.continuous_exp.tendsto 0).comp h2
          exact ((h3.sub_const 1).add (h3.mul h2)).mul_const _
        rw [Real.exp_zero, sub_self, mul_zero, add_zero, zero_mul] at h1
        refine squeeze_zero_norm' ?_ h1
        filter_upwards [eventually_gt_atTop 0] with δ hδ
        have h4 := norm_blur_later_le hU hadd δ y (div_nonneg hs hδ.le)
        rw [mul_div_cancel₀ _ hδ.ne'] at h4
        have h5 : blur U δ (U s y) = U s (blur U δ y) :=
          (blur_map hU (U' := U) (U s).toContinuousLinearEquiv.toContinuousLinearMap
            (fun t x => by
              change U s (U t x) = U t (U s x)
              rw [← hadd, ← hadd, add_comm]) δ y).symm
        rwa [blur_sub hU, h5]
      rcases le_total 0 s with hs | hs
      · exact key s hs y
      · have h6 := key (-s) (neg_nonneg.2 hs) (U s y)
        rw [← hadd, neg_add_cancel, h0] at h6
        have h7 := h6.neg
        rw [neg_zero] at h7
        refine h7.congr fun δ => ?_
        rw [blur_sub hU, blur_sub hU, neg_sub]
    | zero => simp [blur]
    | add a b _ _ ha hb =>
      have := ha.add hb
      rw [add_zero] at this
      refine this.congr fun δ => ?_
      have h8 := blur_sub hU δ (a + b) b
      rw [add_sub_cancel_right] at h8
      rw [h8, sub_add_cancel]
    | smul c a _ ha =>
      have := ha.const_smul c
      rw [smul_zero] at this
      refine this.congr fun δ => ?_
      simpa using blur_map hU (U' := U) (c • ContinuousLinearMap.id ℂ H) (fun t x => by simp) δ a
  have hxS : x ∈ closure (S : Set H) := by
    have h1 : x ∈ Sᗮᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      refine hx v fun t => ?_
      have h2 : ∀ y, ⟪U t v - v, y⟫_ℂ = 0 := fun y => by
        have h3 := (Submodule.mem_orthogonal' _ _).1 hv (U (-t) y - y)
          (Submodule.subset_span ⟨-t, y, rfl⟩)
        rw [inner_sub_right, ← (U t).inner_map_map, ← hadd, add_neg_cancel, h0] at h3
        rw [inner_sub_left, h3]
      exact sub_eq_zero.1 (inner_self_eq_zero.1 (h2 _))
    rwa [Submodule.orthogonal_orthogonal_eq_closure] at h1
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.1 hxS (ε / 2) (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.1 (hS z hz) (ε / 2) (half_pos hε)] with δ h1
  rw [dist_zero_right] at h1 ⊢
  have h2 : blur U δ x = blur U δ (x - z) + blur U δ z := by rw [blur_sub hU, sub_add_cancel]
  rw [h2]
  rw [dist_eq_norm] at hxz
  exact (norm_add_le _ _).trans_lt (by linarith [norm_blur_le (U := U) δ (x - z)])

end Blur

namespace Collision

variable (C : Collision H)

/-! ### The motion in a fixed frame -/

/-- Waiting for the time `s` gives another motion. -/
lemma IsMotion.shift {C : Collision H} {χ : ℝ → H} (h : C.IsMotion χ) (s : ℝ) :
    C.IsMotion fun t => C.free s (χ (t + s)) := fun t => by
  have h1 := (h (t + s)).comp_add_const t s
  have h2 := ((C.free s).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt t h1
  refine h2.congr_deriv ?_
  change C.free s (C.rate (t + s) (χ (t + s))) = C.rate t (C.free s (χ (t + s)))
  rw [C.rate_apply, C.rate_apply, map_smul, ← C.free_add, ← C.free_add]
  congr 3
  ring

/-- Overlaps of two motions don't change. -/
lemma IsMotion.inner_eq {C : Collision H} {χ η : ℝ → H} (h : C.IsMotion χ) (h' : C.IsMotion η)
    (s t : ℝ) : ⟪χ s, η s⟫_ℂ = ⟪χ t, η t⟫_ℂ := by
  have h1 : ∀ r, HasDerivAt (fun s => ⟪χ s, η s⟫_ℂ) 0 r := fun r => by
    refine ((h r).inner ℂ (h' r)).congr_deriv ?_
    rw [C.inner_rate]
    ring
  exact is_const_of_deriv_eq_zero (fun r => (h1 r).differentiableAt) (fun r => (h1 r).deriv) s t

/-- **A collision with any bounded force `F`**, next to a free motion. -/
def ofForce (free : ℝ → H ≃ₗᵢ[ℂ] H) (free_add : ∀ s t x, free (s + t) x = free s (free t x))
    (continuous_free : ∀ x, Continuous fun t => free t x) (F : H →L[ℂ] H)
    (hF : ∀ x y, ⟪F x, y⟫_ℂ = ⟪x, F y⟫_ℂ) {M : ℝ} (hM : 0 < M) (hFM : ∀ x, ‖F x‖ ≤ M * ‖x‖) :
    Collision H where
  free := free
  free_add := free_add
  continuous_free := continuous_free
  reach := (√M : ℂ) • ContinuousLinearMap.id ℂ H
  sign := (M⁻¹ : ℂ) • F
  inner_reach x y := by
    change ⟪(√M : ℂ) • x, y⟫_ℂ = ⟪x, (√M : ℂ) • y⟫_ℂ
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  inner_sign x y := by
    simp only [_root_.smul_apply, inner_smul_left, inner_smul_right, hF, map_inv₀,
      Complex.conj_ofReal]
  norm_sign_le x := by
    rw [_root_.smul_apply, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hM.le, inv_mul_le_iff₀ hM]
    exact hFM x

lemma ofForce_force (free : ℝ → H ≃ₗᵢ[ℂ] H)
    (free_add : ∀ s t x, free (s + t) x = free s (free t x))
    (continuous_free : ∀ x, Continuous fun t => free t x) (F : H →L[ℂ] H)
    (hF : ∀ x y, ⟪F x, y⟫_ℂ = ⟪x, F y⟫_ℂ) {M : ℝ} (hM : 0 < M) (hFM : ∀ x, ‖F x‖ ≤ M * ‖x‖)
    (x : H) : (ofForce free free_add continuous_free F hF hM hFM).force x = F x := by
  have h1 : (√M : ℂ) * (√M : ℂ) = M := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hM.le]
  have h2 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  change (√M : ℂ) • ((M⁻¹ : ℂ) • F ((√M : ℂ) • x)) = F x
  rw [map_smul, smul_smul, smul_smul]
  have h3 : (√M : ℂ) * (M : ℂ)⁻¹ * (√M : ℂ) = 1 := by
    rw [mul_right_comm, h1, mul_inv_cancel₀ h2]
  rw [h3, one_smul]

variable [CompleteSpace H]

/-- The motion that starts in `x`, seen from the frame that follows the free motion. -/
def path (x : H) : ℝ → H := (C.exists_motion 0 x).choose

lemma path_isMotion (x : H) : C.IsMotion (C.path x) := (C.exists_motion 0 x).choose_spec.1

lemma path_zero (x : H) : C.path x 0 = x := (C.exists_motion 0 x).choose_spec.2

lemma IsMotion.eq_path {C : Collision H} {χ : ℝ → H} (h : C.IsMotion χ) : χ = C.path (χ 0) :=
  h.unique (C.path_isMotion _) (s := 0) (C.path_zero _).symm

lemma path_add (x y : H) (t : ℝ) : C.path (x + y) t = C.path x t + C.path y t := by
  have h : C.IsMotion fun t => C.path x t + C.path y t := fun t => by
    rw [map_add]; exact (C.path_isMotion x t).add (C.path_isMotion y t)
  have h1 := h.eq_path
  simp only [path_zero] at h1
  exact (congrFun h1 t).symm

lemma path_smul (c : ℂ) (x : H) (t : ℝ) : C.path (c • x) t = c • C.path x t := by
  have h : C.IsMotion fun t => c • C.path x t := fun t => by
    rw [map_smul]; exact (C.path_isMotion x t).const_smul c
  have h1 := h.eq_path
  simp only [path_zero] at h1
  exact (congrFun h1 t).symm

/-- The state that `x` turns into after the time `t`. -/
def after (t : ℝ) (x : H) : H := C.free t (C.path x t)

lemma after_add (s t : ℝ) (x : H) : C.after (s + t) x = C.after s (C.after t x) := by
  have h := ((C.path_isMotion x).shift t).eq_path
  simp only [zero_add] at h
  rw [after, after, after, ← congrFun h s, ← C.free_add]

lemma after_zero (x : H) : C.after 0 x = x := by rw [after, path_zero, free_zero]

/-- **The full motion over the time `t`.** -/
def evolve (t : ℝ) : H ≃ₗᵢ[ℂ] H where
  toFun := C.after t
  invFun := C.after (-t)
  left_inv x := by rw [← after_add, neg_add_cancel, after_zero]
  right_inv x := by rw [← after_add, add_neg_cancel, after_zero]
  map_add' x y := by rw [after, path_add, map_add]; rfl
  map_smul' c x := by rw [after, path_smul, map_smul]; rfl
  norm_map' x := by
    change ‖C.after t x‖ = ‖x‖
    rw [after, LinearIsometryEquiv.norm_map, (C.path_isMotion x).norm_eq t 0, path_zero]

lemma evolve_apply (t : ℝ) (x : H) : C.evolve t x = C.free t (C.path x t) := rfl

lemma evolve_add (s t : ℝ) (x : H) : C.evolve (s + t) x = C.evolve s (C.evolve t x) :=
  C.after_add s t x

lemma evolve_zero (x : H) : C.evolve 0 x = x := C.after_zero x

lemma continuous_evolve (x : H) : Continuous fun t => C.evolve t x :=
  C.continuous_free_apply (C.path_isMotion x).continuous

lemma evolve_iterate (s : ℝ) (n : ℕ) (x : H) : (C.evolve s)^[n] x = C.evolve (n * s) x := by
  induction n with
  | zero => simp [evolve_zero]
  | succ n ih =>
    have h : s + n * s = ((n + 1 : ℕ) : ℝ) * s := by push_cast; ring
    rw [Function.iterate_succ_apply', ih, ← evolve_add, h]

/-- The motion of a state that has moved for the time `t`. -/
lemma path_evolve (x : H) (s t : ℝ) : C.path (C.evolve t x) s = C.free t (C.path x (s + t)) := by
  have h := ((C.path_isMotion x).shift t).eq_path
  simp only [zero_add] at h
  exact (congrFun h s).symm

/-! ### Bound states -/

/-- **A bound state** only turns its phase. Its energy is `E`, over `ħ`. -/
def IsBound (v : H) : Prop := ∃ E : ℝ, ∀ t, C.evolve t v = cexp (-(E * t : ℝ) * I) • v

/-- A periodic function with no Fourier components is zero. -/
lemma eq_zero_of_periodic {f : ℝ → ℂ} (hf : Continuous f) (hp : Function.Periodic f 1)
    (h : ∀ n : ℤ, ∫ t in (0 : ℝ)..1, cexp (2 * Real.pi * n * t * I) * f t = 0) : f 0 = 0 := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let F : C(AddCircle (1 : ℝ), ℂ) := ⟨hp.lift, continuous_coinduced_dom.2 hf⟩
  have h1 : ∀ n, fourierCoeff F n = 0 := fun n => by
    rw [fourierCoeff_eq_intervalIntegral F n 0]
    rw [zero_add, one_div, inv_one, one_smul, ← h (-n)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    change fourier (-n) (t : AddCircle (1 : ℝ)) • hp.lift (t : AddCircle (1 : ℝ)) = _
    rw [fourier_coe_apply, smul_eq_mul, Function.Periodic.lift_coe]
    congr 2
    push_cast
    ring
  have h2 := hasSum_fourier_series_of_summable (f := F)
    (by rw [show fourierCoeff F = 0 from funext h1]; exact summable_zero)
  simp only [h1, zero_smul] at h2
  have h3 : F = 0 := h2.unique hasSum_zero
  have h4 := congrArg (fun G : C(AddCircle (1 : ℝ), ℂ) => G ((0 : ℝ) : AddCircle (1 : ℝ))) h3
  exact h4

/-- The phase of a state with the energy `E`, turned back. -/
def unwind (C : Collision H) (v : H) (E t : ℝ) : H := cexp ((E * t : ℝ) * I) • C.evolve t v

lemma continuous_unwind (v : H) (E : ℝ) : Continuous (C.unwind v E) :=
  (by fun_prop : Continuous fun t : ℝ => cexp ((E * t : ℝ) * I)).smul (C.continuous_evolve v)

lemma evolve_unwind (v : H) (E s t : ℝ) :
    C.evolve s (C.unwind v E t) = cexp (-(E * s : ℝ) * I) • C.unwind v E (t + s) := by
  have h : cexp (-(E * s : ℝ) * I) * cexp ((E * (t + s) : ℝ) * I) = cexp ((E * t : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [unwind, unwind, map_smul, ← evolve_add, smul_smul, h, add_comm s t]

/-- The mean of a periodic state is bound. -/
lemma isBound_mean {v : H} {E : ℝ} (hp : Function.Periodic (C.unwind v E) 1) :
    C.IsBound (∫ t in (0 : ℝ)..1, C.unwind v E t) := by
  refine ⟨E, fun s => ?_⟩
  have h2 : C.evolve s (∫ t in (0 : ℝ)..1, C.unwind v E t) =
      ∫ t in (0 : ℝ)..1, C.evolve s (C.unwind v E t) :=
    ((C.evolve s).toContinuousLinearEquiv.toContinuousLinearMap.intervalIntegral_comp_comm
      ((C.continuous_unwind v E).intervalIntegrable 0 1)).symm
  have h3 : ∫ t in (0 : ℝ)..1, C.unwind v E (t + s) = ∫ t in (0 : ℝ)..1, C.unwind v E t := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm 1 s]
    have h5 := hp.intervalIntegral_add_eq s 0
    rwa [zero_add] at h5
  simp only [evolve_unwind] at h2
  rw [h2, intervalIntegral.integral_smul, h3]

/-- **States that look bound in steps of the time `1` are made of bound states.** -/
theorem orthogonal_step {ψ : H} (hψ : ∀ v, C.IsBound v → ⟪v, ψ⟫_ℂ = 0) {v : H} {c : ℂ}
    (hv : C.evolve 1 v = c • v) : ⟪v, ψ⟫_ℂ = 0 := by
  rcases eq_or_ne v 0 with rfl | hv0
  · exact inner_zero_left _
  have hc : ‖c‖ = 1 := by
    have h1 := congrArg norm hv
    rw [LinearIsometryEquiv.norm_map, norm_smul] at h1
    exact (mul_right_cancel₀ (norm_ne_zero_iff.2 hv0) (by rw [one_mul]; exact h1)).symm
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff c).1 hc
  have hper : ∀ n : ℤ, Function.Periodic (C.unwind v (2 * Real.pi * n - θ)) 1 := fun n t => by
    have h1 : (((2 * Real.pi * n - θ) * (t + 1) : ℝ) : ℂ) * I + θ * I =
        ((2 * Real.pi * n - θ) * t : ℝ) * I + n * (2 * Real.pi * I) := by push_cast; ring
    have h2 : cexp (((2 * Real.pi * n - θ) * (t + 1) : ℝ) * I) * c =
        cexp (((2 * Real.pi * n - θ) * t : ℝ) * I) := by
      rw [← hθ, ← Complex.exp_add, h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [unwind, unwind, evolve_add, hv, map_smul, smul_smul, h2]
  have h6 := eq_zero_of_periodic (f := fun t : ℝ => ⟪ψ, C.unwind v (-θ) t⟫_ℂ)
    (continuous_const.inner (C.continuous_unwind v (-θ)))
    (fun t => by
      have h7 := hper 0 t
      rw [Int.cast_zero, mul_zero, zero_sub] at h7
      simp only [h7])
    fun n => by
      have h8 := hψ _ (C.isBound_mean (hper n))
      rw [← inner_conj_symm, map_eq_zero] at h8
      have h9 : ∫ t in (0 : ℝ)..1, ⟪ψ, C.unwind v (2 * Real.pi * n - θ) t⟫_ℂ =
          ⟪ψ, ∫ t in (0 : ℝ)..1, C.unwind v (2 * Real.pi * n - θ) t⟫_ℂ :=
        (innerSL ℂ ψ).intervalIntegral_comp_comm
          ((C.continuous_unwind v (2 * Real.pi * n - θ)).intervalIntegrable 0 1)
      rw [h8] at h9
      rw [← h9]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have h10 : cexp (2 * Real.pi * n * t * I) * cexp ((-θ * t : ℝ) * I) =
          cexp (((2 * Real.pi * n - θ) * t : ℝ) * I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      simp only [unwind, inner_smul_right]
      rw [← mul_assoc, h10]
  simp only [unwind, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul,
    evolve_zero] at h6
  rw [← inner_conj_symm, h6, map_zero]

/-! ### The means for the full and for the free motion -/

/-- The mean for the free motion has a finite energy. -/
lemma hasDerivAt_free_blur {δ : ℝ} (hδ : δ ≠ 0) (x : H) :
    HasDerivAt (fun t => C.free t (blur C.free δ x)) ((δ⁻¹ : ℂ) • (blur C.free δ x - x)) 0 := by
  set y := blur C.free δ x with hy
  have hc := continuous_blur_integrand C.continuous_free δ x
  have h1 : HasDerivAt (fun a : ℝ => ∫ u in (0 : ℝ)..a, (Real.exp (-u) : ℂ) • C.free (δ * u) x)
      x 0 := by
    have h2 := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    simpa [C.free_zero] using h2
  have h3 : HasDerivAt (fun a : ℝ => (Real.exp a : ℂ)) 1 0 := by
    simpa using (Real.hasDerivAt_exp 0).ofReal_comp
  have h4 := h3.smul (h1.const_sub y)
  have h5 : HasDerivAt (fun a : ℝ => C.free (δ * a) y) (y - x) 0 := by
    refine (h4.congr_of_eventuallyEq (Eventually.of_forall fun a =>
      blur_later C.continuous_free C.free_add δ x a)).congr_deriv ?_
    simp
    abel
  have h6 := h5.scomp_of_eq (0 : ℝ) (h := fun t : ℝ => t / δ)
    ((hasDerivAt_id (0 : ℝ)).div_const δ) (by simp)
  have e : (fun t => C.free t y) = (fun a : ℝ => C.free (δ * a) y) ∘ fun t : ℝ => t / δ := by
    funext t
    simp only [Function.comp_apply]
    rw [mul_div_cancel₀ _ hδ]
  rw [e]
  refine h6.congr_deriv ?_
  rw [one_div, ← Complex.coe_smul]
  push_cast
  rfl

lemma hasDerivAt_evolve_blur {δ : ℝ} (hδ : δ ≠ 0) (x : H) (t : ℝ) :
    HasDerivAt (fun t => C.evolve t (blur C.free δ x))
      (C.evolve t ((δ⁻¹ : ℂ) • (blur C.free δ x - x) - I • C.force (blur C.free δ x))) t := by
  set y := blur C.free δ x
  have h0 : HasDerivAt (fun t => C.evolve t y)
      ((δ⁻¹ : ℂ) • (y - x) - I • C.force y) 0 := by
    have h1 := C.hasDerivAt_free_blur hδ x
    have h2 := C.path_isMotion y 0
    rw [C.path_zero, C.rate_apply, neg_zero, C.free_zero, C.free_zero] at h2
    rw [hasDerivAt_iff_tendsto_slope_zero] at h1 h2 ⊢
    have h3 : Tendsto (fun t : ℝ => C.free t (t⁻¹ • (C.path y (0 + t) - C.path y 0))) (𝓝[≠] 0)
        (𝓝 (-I • C.force y)) := by
      have h4 : Tendsto (fun t => C.free t (-I • C.force y)) (𝓝[≠] 0) (𝓝 (-I • C.force y)) := by
        have := (C.continuous_free (-I • C.force y)).tendsto 0
        rw [C.free_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      rw [tendsto_iff_norm_sub_tendsto_zero] at h2 h4 ⊢
      have h5 := h2.add h4
      rw [add_zero] at h5
      refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) h5
      have e : C.free t (t⁻¹ • (C.path y (0 + t) - C.path y 0)) - -I • C.force y =
          C.free t (t⁻¹ • (C.path y (0 + t) - C.path y 0) - -I • C.force y) +
            (C.free t (-I • C.force y) - -I • C.force y) := by rw [map_sub]; abel
      rw [e]
      exact (norm_add_le _ _).trans (by rw [LinearIsometryEquiv.norm_map])
    have h6 := h1.add h3
    rw [neg_smul, ← sub_eq_add_neg] at h6
    refine h6.congr fun t => ?_
    rw [zero_add, C.path_zero, C.free_zero, C.evolve_apply, C.evolve_zero]
    have e : C.free t (t⁻¹ • (C.path y t - y)) = t⁻¹ • (C.free t (C.path y t) - C.free t y) := by
      rw [← Complex.coe_smul, map_smul, map_sub, Complex.coe_smul]
    rw [e, ← smul_add]
    congr 1
    abel
  have h1 : HasDerivAt (fun s => C.evolve (s - t) y) ((δ⁻¹ : ℂ) • (y - x) - I • C.force y) t := by
    have := HasDerivAt.comp_sub_const t t (f := fun s => C.evolve s y) (by rwa [sub_self])
    exact this
  have h2 := ((C.evolve t).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt t h1
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  change C.evolve s y = C.evolve t (C.evolve (s - t) y)
  rw [← evolve_add, add_sub_cancel]

/-- **The means for the full and for the free motion differ only by what the force does.** -/
theorem blur_evolve_eq {δ : ℝ} (hδ : δ ≠ 0) (x : H) : blur C.evolve δ x =
    blur C.free δ x - (I * δ) • blur C.evolve δ (C.force (blur C.free δ x)) := by
  set y := blur C.free δ x
  have h1 : ∀ u : ℝ, HasDerivAt (fun u : ℝ => (Real.exp (-u) : ℂ) • C.evolve (δ * u) y)
      (-((Real.exp (-u) : ℂ) • C.evolve (δ * u) x) -
        (I * δ) • ((Real.exp (-u) : ℂ) • C.evolve (δ * u) (C.force y))) u := fun u => by
    have h2 : HasDerivAt (fun u : ℝ => (Real.exp (-u) : ℂ)) (-(Real.exp (-u) : ℂ)) u := by
      have := ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).ofReal_comp
      simpa [Function.comp_def] using this
    have h3 := (C.hasDerivAt_evolve_blur hδ x (δ * u)).scomp u ((hasDerivAt_id u).const_mul δ)
    refine (h2.smul h3).congr_deriv ?_
    have hδ' : (δ : ℂ) * (δ : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (by exact_mod_cast hδ)
    simp only [Function.comp_apply, mul_one]
    rw [← Complex.coe_smul δ, map_sub, map_smul, map_sub, map_smul, smul_sub (δ : ℂ), smul_smul,
      hδ']
    module
  have hi := integrable_blur C.continuous_evolve δ x
  have hi' := (integrable_blur C.continuous_evolve δ (C.force y)).smul (I * δ)
  have h2 : Tendsto (fun u : ℝ => (Real.exp (-u) : ℂ) • C.evolve (δ * u) y) atTop (𝓝 0) := by
    have h3 : Tendsto (fun u : ℝ => Real.exp (-u) * ‖y‖) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const ‖y‖
    exact squeeze_zero_norm (fun u => (norm_blur_integrand δ y u).le) h3
  have h3 := integral_Ioi_of_hasDerivAt_of_tendsto
    (continuous_blur_integrand C.continuous_evolve δ y).continuousWithinAt (fun u _ => h1 u)
    (hi.neg.sub hi') h2
  have h4 := integral_sub hi.neg hi'
  simp only [Pi.neg_apply, Pi.smul_apply] at h4
  rw [h4, integral_neg, integral_smul] at h3
  simp only [neg_zero, Real.exp_zero, Complex.ofReal_one, one_smul, mul_zero, C.evolve_zero,
    zero_sub] at h3
  change -blur C.evolve δ x - (I * δ) • blur C.evolve δ (C.force y) = -y at h3
  have h5 : blur C.evolve δ x + (I * δ) • blur C.evolve δ (C.force y) = y :=
    neg_injective (by rw [neg_add, ← sub_eq_add_neg]; exact h3)
  exact eq_sub_of_add_eq h5

/-- The two means are as close as the force is small on the mean. -/
lemma norm_blur_sub_le {δ : ℝ} (hδ : δ ≠ 0) (x : H) :
    ‖blur C.evolve δ x - blur C.free δ x‖ ≤ |δ| * ‖C.force (blur C.free δ x)‖ := by
  rw [C.blur_evolve_eq hδ, sub_sub_cancel_left, norm_neg, norm_smul, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  exact norm_blur_le _ _

end Collision

end

end PhyslibQuantumMechanics.Dynamics
