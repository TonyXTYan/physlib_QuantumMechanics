/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license.
-/
import PhyslibQuantumMechanics.Dynamics.ShapedPulse

/-!
# What a detuning does to a Bragg pulse of any shape

## Overview

An atom that moves sees the laser with a detuning `Δ`. This file bounds what that changes for a pulse of any shape, with no closed
solution. The measurement after the pulse gives a vector `(b, c, d)`: the bias `b` between the two momenta and the turn `c + id` of the
coherence. Followed backwards from the end of the pulse it obeys

  `b' = Ω c`,  `c' = -Ω b + Δ d`,  `d' = -Δ c`.

With `Θ(t)`, the area that is left after the time `t`, it is `(cos Θ, sin Θ, 0)` on resonance. `sin Θ` is the sensitivity function of
atom interferometry.

## Key results

* `PulseShape.norm_stay_le` : **a `π` pulse misses at most the amplitude `|Δ| · missTime`**, `missTime = ½ ∫ sin Θ dt`.
* `PulseShape.abs_bias_le` : **the bias of a `π/2` pulse is of second order**, at most `Δ² · tipArea`.
* `PulseShape.norm_turn_sub_le`, `PulseShape.norm_turn_sub_one_le` : the turn changes by at most the change of `Δ` times the duration, and from
  resonance by at most `|Δ| ∫ sin Θ dt`.
* `PulseShape.missTime_sq_le`, `PulseShape.tipArea_le` : **both are at most `π²/8` times the mean square of the duration**, for every shape.
* `PulseShape.missTime_square`, `PulseShape.tipArea_square` : their values for a square pulse, `1/Ω` and `(1 - π/4)/Ω²`.
* `PulseShape.gaussian`, `PulseShape.meanSquare_gaussian_le` : a Gaussian pulse of width `w`, cut off at any two times, has a mean square
  duration of at most `w²`.

## Hypotheses

Those of `ShapedPulse`. The detuning stays the same during the pulse, and the area is exactly `π` or `π/2`.
-/

namespace PhyslibQuantumMechanics.Bragg.PulseShape

open Complex Set MeasureTheory PhyslibQuantumMechanics.Dynamics
open scoped ComplexConjugate

variable (S : PulseShape) (Δ Δ' : ℝ)

/-! ## A. The vector of a pulse -/

/-- The bias from the part of the pulse after the time `t`. -/
noncomputable def vecB (t : ℝ) : ℝ := normSq (S.later Δ t) - normSq (S.laterMove Δ t)
/-- The real part of the turn from the part of the pulse after `t`. -/
noncomputable def vecC (t : ℝ) : ℝ := -(2 * (S.later Δ t * S.laterMove Δ t).im)
/-- The imaginary part of the turn from the part of the pulse after `t`. -/
noncomputable def vecD (t : ℝ) : ℝ := -(2 * (S.later Δ t * S.laterMove Δ t).re)

lemma normSq_later_add {t : ℝ} (ht : t ∈ Icc 0 S.duration) : normSq (S.later Δ t) + normSq (S.laterMove Δ t) = 1 := by
  have h1 := S.normSq_stay_add Δ ht
  have h2 := S.normSq_stay_add Δ S.end_mem
  have e : normSq (S.later Δ t) + normSq (S.laterMove Δ t) =
      (normSq (S.stay Δ S.duration) + normSq (S.move Δ S.duration)) * (normSq (S.stay Δ t) + normSq (S.move Δ t)) := by
    simp only [later, laterMove, normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im]; ring
  rw [e, h1, h2, one_mul]

lemma vec_unit {t : ℝ} (ht : t ∈ Icc 0 S.duration) : S.vecB Δ t ^ 2 + S.vecC Δ t ^ 2 + S.vecD Δ t ^ 2 = 1 := by
  have h := S.normSq_later_add Δ ht
  have e : S.vecB Δ t ^ 2 + S.vecC Δ t ^ 2 + S.vecD Δ t ^ 2 = (normSq (S.later Δ t) + normSq (S.laterMove Δ t)) ^ 2 := by
    simp only [vecB, vecC, vecD, normSq_apply, mul_re, mul_im]; ring
  rw [e, h, one_pow]

@[simp] lemma vecB_end : S.vecB Δ S.duration = 1 := by simp [vecB]
@[simp] lemma vecC_end : S.vecC Δ S.duration = 0 := by simp [vecC]
@[simp] lemma vecD_end : S.vecD Δ S.duration = 0 := by simp [vecD]

/-- The equations of motion of the vector, backwards from the end of the pulse. -/
theorem hasDerivAt_vec {t : ℝ} (ht : t ∈ Icc 0 S.duration) : HasDerivAt (S.vecB Δ) (S.strength t * S.vecC Δ t) t ∧
    HasDerivAt (S.vecC Δ) (-(S.strength t * S.vecB Δ t) + Δ * S.vecD Δ t) t ∧ HasDerivAt (S.vecD Δ) (-(Δ * S.vecC Δ t)) t := by
  obtain ⟨h1, h2⟩ := S.hasDerivAt_later Δ ht
  have re : ∀ {f : ℝ → ℂ} {f' : ℂ}, HasDerivAt f f' t → HasDerivAt (fun s => (f s).re) f'.re t := fun h =>
    reCLM.hasFDerivAt.comp_hasDerivAt t h
  have im : ∀ {f : ℝ → ℂ} {f' : ℂ}, HasDerivAt f f' t → HasDerivAt (fun s => (f s).im) f'.im t := fun h =>
    imCLM.hasFDerivAt.comp_hasDerivAt t h
  refine ⟨((hasDerivAt_normSq h1).sub (hasDerivAt_normSq h2)).congr_deriv ?_, ((im (h1.mul h2)).const_mul 2).neg.congr_deriv ?_,
    ((re (h1.mul h2)).const_mul 2).neg.congr_deriv ?_⟩ <;>
  · simp only [vecB, vecC, vecD, normSq_apply, mul_re, mul_im, conj_re, conj_im, add_re, add_im, sub_re, sub_im, I_re, I_im, ofReal_re,
      ofReal_im, div_ofNat_re, div_ofNat_im]
    ring

/-- On resonance the vector turns with the area. -/
lemma vec_zero {t : ℝ} (ht : t ∈ Icc 0 S.duration) :
    S.vecB 0 t = Real.cos (S.after t) ∧ S.vecC 0 t = Real.sin (S.after t) ∧ S.vecD 0 t = 0 := by
  obtain ⟨a1, a2⟩ := S.stay_zero ht
  obtain ⟨b1, b2⟩ := S.stay_zero S.end_mem
  have e : S.after t / 2 = S.before S.duration / 2 - S.before t / 2 := by rw [before_end, ← S.before_add_after t]; ring
  have h1 : S.later 0 t = (Real.cos (S.after t / 2) : ℝ) := by
    rw [later, a1, a2, b1, b2, e, Real.cos_sub]
    simp only [map_neg, map_mul, conj_I, conj_ofReal]
    push_cast
    linear_combination (-(Complex.sin (S.before S.duration / 2) * Complex.sin (S.before t / 2))) * I_sq
  have h2 : S.laterMove 0 t = -(I * (Real.sin (S.after t / 2) : ℝ)) := by
    rw [laterMove, a1, a2, b1, b2, e, Real.sin_sub]
    simp only [conj_ofReal]
    push_cast; ring
  have c := Real.cos_sq_add_sin_sq (S.after t / 2)
  have e2 : S.after t = 2 * (S.after t / 2) := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [vecB, h1, h2, e2, Real.cos_two_mul', mul_div_cancel_left₀ _ two_ne_zero]; simp [normSq_apply, -ofReal_cos, -ofReal_sin]; ring
  · rw [vecC, h1, h2, e2, Real.sin_two_mul, mul_div_cancel_left₀ _ two_ne_zero]; simp [-ofReal_cos, -ofReal_sin]; ring
  · rw [vecD, h1, h2]; simp [-ofReal_cos, -ofReal_sin]

/-- **Two detunings**: the vectors part at most as fast as the part of one of them outside the axis allows. -/
theorem vec_sub_le {g : ℝ → ℝ} (cg : Continuous g) (g0 : ∀ s, 0 ≤ g s)
    (hg : ∀ s ∈ Icc 0 S.duration, S.vecC Δ' s ^ 2 + S.vecD Δ' s ^ 2 ≤ g s ^ 2) {t : ℝ} (ht : t ∈ Icc 0 S.duration) :
    Real.sqrt ((S.vecB Δ t - S.vecB Δ' t) ^ 2 + (S.vecC Δ t - S.vecC Δ' t) ^ 2 + (S.vecD Δ t - S.vecD Δ' t) ^ 2) ≤
      |Δ - Δ'| * ∫ s in t..S.duration, g s := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun t => (S.vecB Δ t - S.vecB Δ' t) ^ 2 + (S.vecC Δ t - S.vecC Δ' t) ^ 2 +
    (S.vecD Δ t - S.vecD Δ' t) ^ 2 := ⟨_, rfl⟩
  have sub : Icc t S.duration ⊆ Icc 0 S.duration := Icc_subset_Icc_left ht.1
  have key := sqrt_le_integral (F := F) (F' := fun s => 2 * (Δ - Δ') * ((S.vecC Δ s - S.vecC Δ' s) * S.vecD Δ' s -
    (S.vecD Δ s - S.vecD Δ' s) * S.vecC Δ' s)) (g := fun s => |Δ - Δ'| * g s) ht.2 (fun s => by rw [hF]; positivity) (fun s hs => by
      obtain ⟨x1, x2, x3⟩ := S.hasDerivAt_vec Δ (sub hs)
      obtain ⟨y1, y2, y3⟩ := S.hasDerivAt_vec Δ' (sub hs)
      rw [hF]
      refine ((((x1.sub y1).pow 2).add ((x2.sub y2).pow 2)).add ((x3.sub y3).pow 2)).congr_deriv ?_
      simp only [Pi.sub_apply]; push_cast; ring) (cg.const_mul _) (fun s => mul_nonneg (abs_nonneg _) (g0 s)) (fun s hs => by
      have k1 : |(S.vecC Δ s - S.vecC Δ' s) * S.vecD Δ' s - (S.vecD Δ s - S.vecD Δ' s) * S.vecC Δ' s| ≤ Real.sqrt (F s) * g s := by
        have F0 : 0 ≤ F s := by rw [hF]; positivity
        refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (g0 s))
        rw [mul_pow, Real.sq_sqrt F0]
        have k2 : (S.vecC Δ s - S.vecC Δ' s) ^ 2 + (S.vecD Δ s - S.vecD Δ' s) ^ 2 ≤ F s := by
          rw [hF]; dsimp only; linarith [sq_nonneg (S.vecB Δ s - S.vecB Δ' s)]
        refine le_trans ?_ (mul_le_mul k2 (hg s (sub hs)) (by positivity) F0)
        linarith [sq_nonneg ((S.vecC Δ s - S.vecC Δ' s) * S.vecC Δ' s + (S.vecD Δ s - S.vecD Δ' s) * S.vecD Δ' s)]
      rw [abs_mul, abs_mul, abs_two]
      have := mul_le_mul_of_nonneg_left k1 (abs_nonneg (Δ - Δ'))
      linarith) (by rw [hF]; simp)
  rw [intervalIntegral.integral_const_mul] at key
  rw [hF] at key
  exact key

/-! ## B. The whole pulse -/

/-- The bias after the pulse: the share of the atoms from the first momentum that stay there, less the one that moves. -/
noncomputable def bias : ℝ := normSq (S.stay Δ S.duration) - normSq (S.move Δ S.duration)

/-- The turn of the coherence, in units of the one of an ideal `π/2` pulse. -/
noncomputable def turn : ℂ := -(2 * I) * conj (S.stay Δ S.duration * S.move Δ S.duration)

lemma start_mem : (0 : ℝ) ∈ Icc 0 S.duration := ⟨le_rfl, S.duration_nonneg⟩

lemma vecB_start : S.vecB Δ 0 = S.bias Δ := by simp [vecB, bias]
lemma vecC_start : S.vecC Δ 0 = (S.turn Δ).re := by simp [vecC, turn]; ring
lemma vecD_start : S.vecD Δ 0 = (S.turn Δ).im := by simp [vecD, turn]

lemma normSq_turn : normSq (S.turn Δ) = 1 - S.bias Δ ^ 2 := by
  have h := S.vec_unit Δ S.start_mem
  rw [vecB_start, vecC_start, vecD_start] at h
  rw [normSq_apply]; linarith

lemma norm_turn_le : ‖S.turn Δ‖ ≤ 1 := by
  have := S.normSq_turn Δ
  rw [normSq_eq_norm_sq] at this
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by nlinarith [sq_nonneg (S.bias Δ)])

lemma bias_neg : S.bias (-Δ) = S.bias Δ := by
  obtain ⟨a, b⟩ := S.stay_neg Δ S.end_mem
  rw [bias, a, b, normSq_neg, normSq_conj, normSq_conj, bias]

/-- The opposite detuning turns the coherence the other way. -/
theorem turn_neg : S.turn (-Δ) = conj (S.turn Δ) := by
  obtain ⟨a, b⟩ := S.stay_neg Δ S.end_mem
  simp only [turn, a, b, map_mul, map_neg, conj_conj, conj_I, conj_ofNat]; ring

/-- **The turn changes by at most the change of the detuning times the duration.** -/
theorem norm_turn_sub_le : ‖S.turn Δ - S.turn Δ'‖ ≤ |Δ - Δ'| * S.duration := by
  have h := S.vec_sub_le Δ Δ' (g := fun _ => 1) continuous_const (fun _ => zero_le_one) (fun s hs => by
    have := S.vec_unit Δ' hs
    linarith [sq_nonneg (S.vecB Δ' s)]) S.start_mem
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, vecB_start, vecC_start, vecD_start] at h
  refine le_trans ?_ h
  rw [norm_eq_sqrt_sq_add_sq]
  refine Real.sqrt_le_sqrt ?_
  simp only [sub_re, sub_im]
  linarith [sq_nonneg (S.bias Δ - S.bias Δ')]

lemma sin_after_nonneg (hA : S.area ≤ Real.pi) {t : ℝ} (ht : t ∈ Icc 0 S.duration) : 0 ≤ Real.sin (S.after t) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (S.after_nonneg ht.2) (by linarith [S.before_add_after t, S.before_nonneg ht.1])

lemma continuous_sin_after : Continuous fun t => Real.sin (S.after t) := Real.continuous_sin.comp S.continuous_after
lemma continuous_cos_after : Continuous fun t => Real.cos (S.after t) := Real.continuous_cos.comp S.continuous_after

/-- From resonance to the detuning `Δ`. -/
lemma vec_sub_zero_le (hA : S.area ≤ Real.pi) {t : ℝ} (ht : t ∈ Icc 0 S.duration) :
    Real.sqrt ((S.vecB Δ t - Real.cos (S.after t)) ^ 2 + (S.vecC Δ t - Real.sin (S.after t)) ^ 2 + S.vecD Δ t ^ 2) ≤
      |Δ| * ∫ s in t..S.duration, Real.sin (S.after s) := by
  have h := S.vec_sub_le Δ 0 (g := fun s => |Real.sin (S.after s)|) S.continuous_sin_after.abs (fun _ => abs_nonneg _) (fun s hs => by
    obtain ⟨-, h2, h3⟩ := S.vec_zero hs
    rw [h2, h3, sq_abs]; simp) ht
  obtain ⟨h1, h2, h3⟩ := S.vec_zero ht
  rw [h1, h2, h3, sub_zero, sub_zero] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht.2] at hs
  exact abs_of_nonneg (S.sin_after_nonneg hA ⟨ht.1.trans hs.1, hs.2⟩)

/-- **From resonance the turn of a `π/2` pulse changes by at most `|Δ| ∫ sin Θ dt`**, the detuning weighed with the sensitivity function. -/
theorem norm_turn_sub_one_le (hA : S.area = Real.pi / 2) : ‖S.turn Δ - 1‖ ≤ |Δ| * ∫ s in (0 : ℝ)..S.duration, Real.sin (S.after s) := by
  have h := S.vec_sub_zero_le Δ (by rw [hA]; linarith [Real.pi_pos]) S.start_mem
  rw [after_start, hA, Real.cos_pi_div_two, Real.sin_pi_div_two, vecB_start, vecC_start, vecD_start] at h
  refine le_trans ?_ h
  rw [norm_eq_sqrt_sq_add_sq]
  refine Real.sqrt_le_sqrt ?_
  simp only [sub_re, sub_im, one_re, one_im, sub_zero]
  linarith [sq_nonneg (S.bias Δ)]

/-- The time `½ ∫ sin Θ dt` that says how many atoms a `π` pulse misses. -/
noncomputable def missTime : ℝ := (∫ s in (0 : ℝ)..S.duration, Real.sin (S.after s)) / 2

lemma missTime_nonneg (hA : S.area ≤ Real.pi) : 0 ≤ S.missTime :=
  div_nonneg (intervalIntegral.integral_nonneg S.duration_nonneg fun _ hs => S.sin_after_nonneg hA hs) two_pos.le

/-- **A `π` pulse of any shape misses at most the amplitude `|Δ| · missTime`.** -/
theorem norm_stay_le (hA : S.area = Real.pi) : ‖S.stay Δ S.duration‖ ≤ |Δ| * S.missTime := by
  have h := S.vec_sub_zero_le Δ hA.le S.start_mem
  rw [after_start, hA, Real.cos_pi, Real.sin_pi, sub_zero] at h
  have u := S.vec_unit Δ S.start_mem
  have n := S.normSq_stay_add Δ S.end_mem
  have e : (S.vecB Δ 0 - -1) ^ 2 + S.vecC Δ 0 ^ 2 + S.vecD Δ 0 ^ 2 = (2 * ‖S.stay Δ S.duration‖) ^ 2 := by
    rw [mul_pow, ← normSq_eq_norm_sq]
    have : S.vecB Δ 0 = 2 * normSq (S.stay Δ S.duration) - 1 := by rw [vecB_start, bias]; linarith
    nlinarith
  rw [e, Real.sqrt_sq (by positivity)] at h
  rw [missTime]; linarith

/-- The area in time `∫ cos Θ(t) ∫_t^T sin Θ(s) ds dt` that gives the bias of a `π/2` pulse. -/
noncomputable def tipArea : ℝ := ∫ t in (0 : ℝ)..S.duration, Real.cos (S.after t) * ∫ s in t..S.duration, Real.sin (S.after s)

lemma continuous_rest {f : ℝ → ℝ} (hf : Continuous f) : Continuous fun t => ∫ s in t..S.duration, f s := by
  have e : (fun t => ∫ s in t..S.duration, f s) = fun t => -∫ s in S.duration..t, f s := funext fun t => intervalIntegral.integral_symm _ _
  rw [e]
  exact (intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) _).neg

lemma cos_after_nonneg (hA : S.area ≤ Real.pi / 2) {t : ℝ} (ht : t ∈ Icc 0 S.duration) : 0 ≤ Real.cos (S.after t) :=
  Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [S.after_nonneg ht.2, Real.pi_pos])
    (by linarith [S.before_add_after t, S.before_nonneg ht.1])

lemma tipArea_nonneg (hA : S.area ≤ Real.pi / 2) : 0 ≤ S.tipArea :=
  intervalIntegral.integral_nonneg S.duration_nonneg fun t ht => mul_nonneg (S.cos_after_nonneg hA ht)
    (intervalIntegral.integral_nonneg ht.2 fun _ hs => S.sin_after_nonneg (by linarith [Real.pi_pos]) ⟨ht.1.trans hs.1, hs.2⟩)

/-- **The bias of a `π/2` pulse of any shape is of second order in the detuning.** -/
theorem abs_bias_le (hA : S.area = Real.pi / 2) : |S.bias Δ| ≤ Δ ^ 2 * S.tipArea := by
  have hA' : S.area ≤ Real.pi := by rw [hA]; linarith [Real.pi_pos]
  -- the part of the vector along the direction it has left
  have d : ∀ t ∈ uIcc 0 S.duration, HasDerivAt (fun t => -(S.vecB Δ t * Real.sin (S.after t)) + S.vecC Δ t * Real.cos (S.after t))
      (Δ * S.vecD Δ t * Real.cos (S.after t)) t := fun t ht => by
    rw [uIcc_of_le S.duration_nonneg] at ht
    obtain ⟨h1, h2, -⟩ := S.hasDerivAt_vec Δ ht
    have h3 := S.hasDerivAt_after t
    refine ((h1.mul h3.sin).neg.add (h2.mul h3.cos)).congr_deriv ?_
    ring
  have cD : ContinuousOn (S.vecD Δ) (uIcc 0 S.duration) := fun t ht => by
    rw [uIcc_of_le S.duration_nonneg] at ht
    exact (S.hasDerivAt_vec Δ ht).2.2.continuousAt.continuousWithinAt
  have ii : IntervalIntegrable (fun t => Δ * S.vecD Δ t * Real.cos (S.after t)) volume 0 S.duration :=
    ((continuousOn_const.mul cD).mul S.continuous_cos_after.continuousOn).intervalIntegrable
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt d ii
  simp only [after_end, after_start, hA, Real.sin_zero, Real.cos_zero, Real.sin_pi_div_two, Real.cos_pi_div_two, vecB_end, vecC_end,
    vecB_start, mul_zero, mul_one, neg_zero, add_zero, sub_neg_eq_add, zero_add] at e
  rw [← e, tipArea, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  have i2 : IntervalIntegrable (fun t => Δ ^ 2 * (Real.cos (S.after t) * ∫ s in t..S.duration, Real.sin (S.after s))) volume 0 S.duration :=
    (((S.continuous_cos_after.mul (S.continuous_rest S.continuous_sin_after)).const_mul _).intervalIntegrable _ _)
  refine intervalIntegral.norm_integral_le_of_norm_le S.duration_nonneg (ae_of_all _ fun t ht => ?_) i2
  have ht' := Ioc_subset_Icc_self ht
  have h1 := S.vec_sub_zero_le Δ hA' ht'
  have h2 : |S.vecD Δ t| ≤ |Δ| * ∫ s in t..S.duration, Real.sin (S.after s) := by
    refine le_trans ?_ h1
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (S.vecB Δ t - Real.cos (S.after t)), sq_nonneg (S.vecC Δ t - Real.sin (S.after t))])
  have h3 := S.cos_after_nonneg hA.le ht'
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h3]
  calc _ ≤ |Δ| * (|Δ| * ∫ s in t..S.duration, Real.sin (S.after s)) * Real.cos (S.after t) := by gcongr
    _ = _ := by rw [← sq_abs Δ]; ring

/-- **The amplitudes at the end change by at most half the change of the detuning times the duration.** -/
theorem end_sub_le : Real.sqrt (normSq (S.stay Δ S.duration - S.stay Δ' S.duration) + normSq (S.move Δ S.duration - S.move Δ' S.duration)) ≤
    |Δ - Δ'| / 2 * S.duration := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun t => normSq (S.later Δ t - S.later Δ' t) + normSq (S.laterMove Δ t - S.laterMove Δ' t) := ⟨_, rfl⟩
  have F0 : ∀ s, 0 ≤ F s := fun s => by rw [hF]; exact add_nonneg (normSq_nonneg _) (normSq_nonneg _)
  have key := sqrt_le_integral (F := F) (F' := fun s => (Δ - Δ') * (I * (conj (S.later Δ s - S.later Δ' s) * S.later Δ' s +
    conj (S.laterMove Δ s - S.laterMove Δ' s) * S.laterMove Δ' s)).re) (g := fun _ => |Δ - Δ'| / 2) S.duration_nonneg F0 (fun s hs => by
      obtain ⟨x1, x2⟩ := S.hasDerivAt_later Δ hs
      obtain ⟨y1, y2⟩ := S.hasDerivAt_later Δ' hs
      rw [hF]
      refine ((hasDerivAt_normSq (x1.sub y1)).add (hasDerivAt_normSq (x2.sub y2))).congr_deriv ?_
      simp only [mul_re, mul_im, conj_re, conj_im, add_re, add_im, sub_re, sub_im, I_re, I_im, ofReal_re, ofReal_im, div_ofNat_re,
        div_ofNat_im, Pi.sub_apply]
      ring) continuous_const (fun _ => by positivity) (fun s hs => by
      have h1 := S.normSq_later_add Δ' hs
      have k : |(I * (conj (S.later Δ s - S.later Δ' s) * S.later Δ' s + conj (S.laterMove Δ s - S.laterMove Δ' s) * S.laterMove Δ' s)).re| ≤
          Real.sqrt (F s) := by
        refine Real.abs_le_sqrt ?_
        have e : F s = F s * (normSq (S.later Δ' s) + normSq (S.laterMove Δ' s)) := by rw [h1, mul_one]
        rw [e, hF]
        simp only [normSq_apply, mul_re, mul_im, conj_re, conj_im, add_re, add_im, I_re, I_im]
        generalize S.later Δ s - S.later Δ' s = x
        generalize S.laterMove Δ s - S.laterMove Δ' s = y
        generalize S.later Δ' s = u
        generalize S.laterMove Δ' s = v
        nlinarith [sq_nonneg (x.re * u.re + x.im * u.im + y.re * v.re + y.im * v.im), sq_nonneg (x.re * v.re - y.re * u.re - x.im * v.im + y.im * u.im), sq_nonneg (x.re * v.im - y.re * u.im + x.im * v.re - y.im * u.re),
          sq_nonneg (x.re * v.re - y.re * u.re + x.im * v.im - y.im * u.im), sq_nonneg (x.re * v.im + y.re * u.im - x.im * v.re - y.im * u.re),
          sq_nonneg (x.re * v.im - y.im * u.re), sq_nonneg (x.im * v.re - y.re * u.im), sq_nonneg (x.re * v.re - y.re * u.re), sq_nonneg (x.im * v.im - y.im * u.im)]
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_left k (abs_nonneg (Δ - Δ'))
      linarith) (by rw [hF]; simp)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, hF, later_start, laterMove_start] at key
  linarith

/-- The whole pulse changes continuously with the detuning. -/
theorem continuous_end : Continuous (fun Δ => S.stay Δ S.duration) ∧ Continuous fun Δ => S.move Δ S.duration := by
  have h : ∀ {f : ℝ → ℂ}, (∀ Δ Δ', ‖f Δ - f Δ'‖ ≤ |Δ - Δ'| / 2 * S.duration) → Continuous f := fun {f} hf =>
    (LipschitzWith.of_dist_le_mul (K := (S.duration / 2).toNNReal) fun x y => by
      rw [Real.coe_toNNReal _ (by linarith [S.duration_nonneg]), dist_eq_norm, Real.dist_eq]
      linarith [hf x y]).continuous
  constructor <;> refine h fun Δ Δ' => le_trans ?_ (S.end_sub_le Δ Δ')
  · rw [← Real.sqrt_sq (norm_nonneg _), ← normSq_eq_norm_sq]
    exact Real.sqrt_le_sqrt (by linarith [normSq_nonneg (S.move Δ S.duration - S.move Δ' S.duration)])
  · rw [← Real.sqrt_sq (norm_nonneg _), ← normSq_eq_norm_sq]
    exact Real.sqrt_le_sqrt (by linarith [normSq_nonneg (S.stay Δ S.duration - S.stay Δ' S.duration)])

/-! ## C. Only the spread in time counts -/

/-- The mean time of the pulse, weighed with its strength. -/
noncomputable def centre : ℝ := (∫ t in (0 : ℝ)..S.duration, t * S.strength t) / S.area

/-- **The mean square duration**: the spread of the pulse in time about its centre, weighed with its strength. -/
noncomputable def meanSquare : ℝ := (∫ t in (0 : ℝ)..S.duration, (t - S.centre) ^ 2 * S.strength t) / S.area

lemma area_nonneg : 0 ≤ S.area := S.after_nonneg S.duration_nonneg

lemma meanSquare_nonneg : 0 ≤ S.meanSquare :=
  div_nonneg (intervalIntegral.integral_nonneg S.duration_nonneg fun t _ => mul_nonneg (sq_nonneg _) (S.nonneg t)) S.area_nonneg

/-- The spread about any other time is larger. -/
lemma meanSquare_le (hA : 0 < S.area) (c : ℝ) : S.meanSquare ≤ (∫ t in (0 : ℝ)..S.duration, (t - c) ^ 2 * S.strength t) / S.area := by
  have cs := S.cont
  have i0 : IntervalIntegrable S.strength volume 0 S.duration := cs.intervalIntegrable _ _
  have i1 : IntervalIntegrable (fun t => t * S.strength t) volume 0 S.duration := (by fun_prop : Continuous _).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => t ^ 2 * S.strength t) volume 0 S.duration := (by fun_prop : Continuous _).intervalIntegrable _ _
  have e : ∀ c : ℝ, ∫ t in (0 : ℝ)..S.duration, (t - c) ^ 2 * S.strength t = (∫ t in (0 : ℝ)..S.duration, t ^ 2 * S.strength t) -
      2 * c * (S.centre * S.area) + c ^ 2 * S.area := fun c => by
    have e1 : S.centre * S.area = ∫ t in (0 : ℝ)..S.duration, t * S.strength t := div_mul_cancel₀ _ hA.ne'
    rw [e1, area, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub i2 (i1.const_mul _), ← intervalIntegral.integral_add (i2.sub (i1.const_mul _)) (i0.const_mul _)]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [meanSquare, e, e]
  refine div_le_div_of_nonneg_right ?_ hA.le
  linarith [mul_nonneg hA.le (sq_nonneg (S.centre - c))]

/-- **`missTime² ≤ (π²/8) · meanSquare`** for a `π` pulse of any shape. -/
theorem missTime_sq_le (hA : S.area = Real.pi) : S.missTime ^ 2 ≤ Real.pi ^ 2 / 8 * S.meanSquare := by
  have hπ := Real.pi_pos
  have cs := S.cont
  have ca := S.continuous_after
  obtain ⟨m, hm⟩ : ∃ m, m = S.centre := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = ∫ t in (0 : ℝ)..S.duration, (t - m) ^ 2 * S.strength t := ⟨_, rfl⟩
  have eV : S.meanSquare = V / Real.pi := by rw [meanSquare, hA, hV, hm]
  -- by parts
  have e1 : ∫ t in (0 : ℝ)..S.duration, Real.sin (S.after t) = ∫ t in (0 : ℝ)..S.duration, (t - m) * Real.cos (S.after t) * S.strength t := by
    have d : ∀ t ∈ uIcc 0 S.duration, HasDerivAt (fun t => (t - m) * Real.sin (S.after t))
        (Real.sin (S.after t) - (t - m) * Real.cos (S.after t) * S.strength t) t := fun t _ =>
      (((hasDerivAt_id t).sub_const m).mul (S.hasDerivAt_after t).sin).congr_deriv (by simp only [id]; ring)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt d ((by fun_prop : Continuous _).intervalIntegrable _ _)
    rw [after_end, after_start, hA, Real.sin_zero, Real.sin_pi, mul_zero, mul_zero, sub_zero,
      intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)] at h
    linarith
  have e2 : ∫ t in (0 : ℝ)..S.duration, Real.cos (S.after t) ^ 2 * S.strength t = Real.pi / 2 := by
    have d : ∀ t ∈ uIcc 0 S.duration, HasDerivAt (fun t => -((S.after t + Real.sin (S.after t) * Real.cos (S.after t)) / 2))
        (Real.cos (S.after t) ^ 2 * S.strength t) t := fun t _ => by
      have h := S.hasDerivAt_after t
      refine (((h.add (h.sin.mul h.cos)).div_const 2).neg).congr_deriv ?_
      have := Real.sin_sq_add_cos_sq (S.after t)
      linear_combination (-(S.strength t / 2)) * this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d ((by fun_prop : Continuous _).intervalIntegrable _ _), after_end, after_start, hA]
    simp
  have key : ∀ ρ > (0 : ℝ), 4 * S.missTime * ρ ≤ V + ρ ^ 2 * (Real.pi / 2) := fun ρ hρ => by
    have h : ∫ t in (0 : ℝ)..S.duration, 2 * ρ * ((t - m) * Real.cos (S.after t) * S.strength t) ≤
        ∫ t in (0 : ℝ)..S.duration, ((t - m) ^ 2 * S.strength t + ρ ^ 2 * (Real.cos (S.after t) ^ 2 * S.strength t)) := by
      refine intervalIntegral.integral_mono_on S.duration_nonneg ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t _ => ?_
      nlinarith [mul_nonneg (S.nonneg t) (sq_nonneg ((t - m) - ρ * Real.cos (S.after t)))]
    rw [intervalIntegral.integral_const_mul, ← e1, intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul, e2, ← hV] at h
    rw [missTime]; linarith
  rw [eV]
  have h0 := S.missTime_nonneg hA.le
  rcases h0.eq_or_lt with h | h
  · rw [← h]; have h2 := S.meanSquare_nonneg; rw [eV] at h2; rw [zero_pow two_ne_zero]; exact mul_nonneg (by positivity) h2
  · have k := key (4 * S.missTime / Real.pi) (by positivity)
    have e3 : 4 * S.missTime * (4 * S.missTime / Real.pi) = 16 * S.missTime ^ 2 / Real.pi := by ring
    have e4 : (4 * S.missTime / Real.pi) ^ 2 * (Real.pi / 2) = 8 * S.missTime ^ 2 / Real.pi := by field_simp; ring
    rw [e3, e4] at k
    have k2 : 8 * S.missTime ^ 2 / Real.pi ≤ V := by linarith [show 16 * S.missTime ^ 2 / Real.pi = 2 * (8 * S.missTime ^ 2 / Real.pi) by ring]
    rw [div_le_iff₀ hπ] at k2
    have e5 : Real.pi ^ 2 / 8 * (V / Real.pi) = V * Real.pi / 8 := by field_simp
    rw [e5]; linarith

/-- **`tipArea ≤ (π²/8) · meanSquare`** for a `π/2` pulse of any shape. -/
theorem tipArea_le (hA : S.area = Real.pi / 2) : S.tipArea ≤ Real.pi ^ 2 / 8 * S.meanSquare := by
  have hπ := Real.pi_pos
  have cs := S.cont
  have ca := S.continuous_after
  have cb := S.continuous_before
  obtain ⟨m, hm⟩ : ∃ m, m = S.centre := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ → ℝ, V = fun s => ∫ t in (0 : ℝ)..s, (t - m) ^ 2 * S.strength t := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ, H = fun s => ∫ t in (0 : ℝ)..s, (m - t) * S.strength t := ⟨_, rfl⟩
  have ft : ∀ {f : ℝ → ℝ}, Continuous f → ∀ s, HasDerivAt (fun s => ∫ t in (0 : ℝ)..s, f t) (f s) s := fun hf s =>
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _) hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have dV : ∀ s, HasDerivAt V ((s - m) ^ 2 * S.strength s) s := fun s => by rw [hV]; exact ft (by fun_prop) s
  have dH : ∀ s, HasDerivAt H ((m - s) * S.strength s) s := fun s => by rw [hH]; exact ft (by fun_prop) s
  have cH : Continuous H := continuous_iff_continuousAt.2 fun s => (dH s).continuousAt
  have V0 : V 0 = 0 := by rw [hV]; simp
  have H0 : H 0 = 0 := by rw [hH]; simp
  have hA0 : 0 < S.area := by rw [hA]; positivity
  have H1 : H S.duration = 0 := by
    have e1 : S.centre * S.area = ∫ t in (0 : ℝ)..S.duration, t * S.strength t := div_mul_cancel₀ _ hA0.ne'
    have e2 : H S.duration = m * S.area - ∫ t in (0 : ℝ)..S.duration, t * S.strength t := by
      rw [hH, area, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun t _ => by ring
    rw [e2, hm, e1, sub_self]
  -- the area left, added up over the rest of the pulse
  have dG : ∀ s, HasDerivAt (fun s => H s + (m - s) * S.after s) (-S.after s) s := fun s =>
    ((dH s).add (((hasDerivAt_id s).const_sub m).mul (S.hasDerivAt_after s))).congr_deriv (by simp only [id]; ring)
  have dK : ∀ s, HasDerivAt (fun s => H s + (s - m) * S.before s) (S.before s) s := fun s =>
    ((dH s).add (((hasDerivAt_id s).sub_const m).mul (S.hasDerivAt_before s))).congr_deriv (by simp only [id]; ring)
  have h1 : S.tipArea ≤ ∫ s in (0 : ℝ)..S.duration, S.before s * (H s + (m - s) * S.after s) := by
    refine intervalIntegral.integral_mono_on S.duration_nonneg
      ((S.continuous_cos_after.mul (S.continuous_rest S.continuous_sin_after)).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun s hs => ?_
    have b0 := S.before_nonneg hs.1
    have g1 : Real.cos (S.after s) ≤ S.before s := by
      have e : S.after s = Real.pi / 2 - S.before s := by linarith [S.before_add_after s]
      rw [e, Real.cos_pi_div_two_sub]; exact Real.sin_le b0
    have g2 : ∫ u in s..S.duration, Real.sin (S.after u) ≤ H s + (m - s) * S.after s := by
      have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := S.duration) (fun u _ => (dG u).neg)
        ((by fun_prop : Continuous fun u => - -S.after u).intervalIntegrable _ _)
      simp only [Pi.neg_apply, H1, after_end, mul_zero, add_zero, neg_zero, zero_sub, neg_neg] at e
      rw [← e]
      exact intervalIntegral.integral_mono_on hs.2 (S.continuous_sin_after.intervalIntegrable _ _) (ca.intervalIntegrable _ _) fun u hu =>
        Real.sin_le (S.after_nonneg hu.2)
    have g3 : 0 ≤ ∫ u in s..S.duration, Real.sin (S.after u) := intervalIntegral.integral_nonneg hs.2 fun u hu =>
      S.sin_after_nonneg (by linarith) ⟨hs.1.trans hu.1, hu.2⟩
    exact mul_le_mul g1 g2 g3 b0
  -- the integral has a primitive
  have d : ∀ s ∈ uIcc 0 S.duration, HasDerivAt (fun s => ((H s + (s - m) * S.before s) * (H s + (m - s) * S.after s) +
      S.area * ((s - m) * H s + V s)) / 2) (S.before s * (H s + (m - s) * S.after s)) s := fun s _ => by
    refine ((((dK s).mul (dG s)).add ((((((hasDerivAt_id s).sub_const m)).mul (dH s)).add (dV s)).const_mul S.area)).div_const 2).congr_deriv ?_
    simp only [id]
    linear_combination (-(H s) / 2) * S.before_add_after s
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt d ((by fun_prop : Continuous _).intervalIntegrable _ _)
  rw [e] at h1
  simp only [H0, H1, V0, before_start, after_end, mul_zero, add_zero, zero_add, zero_mul, zero_div, sub_zero] at h1
  refine h1.trans (le_of_eq ?_)
  have eV : S.meanSquare = V S.duration / (Real.pi / 2) := by rw [meanSquare, hA, hV, hm]
  rw [eV, hA]; field_simp; ring

/-! ## D. Square and Gaussian pulses -/

section Square

variable {Ω T : ℝ} (hΩ : 0 < Ω) (hT : 0 ≤ T)

lemma area_square : (square hΩ.le hT).area = Ω * T := by simp [area, square, mul_comm]

lemma after_square (t : ℝ) : (square hΩ.le hT).after t = Ω * (T - t) := by simp [after, square, mul_comm]

include hΩ in
lemma integral_sin_square (t : ℝ) : ∫ s in t..T, Real.sin (Ω * (T - s)) = (1 - Real.cos (Ω * (T - t))) / Ω := by
  have h0 := hΩ.ne'
  have l : ∀ s, HasDerivAt (fun s => Ω * (T - s)) (-Ω) s := fun s => (((hasDerivAt_id s).const_sub T).const_mul Ω).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => Real.cos (Ω * (T - s)) / Ω) (fun s _ =>
    (((l s).cos).div_const Ω).congr_deriv (by field_simp)) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp; ring

/-- **A square `π` pulse has the time `1/Ω`.** -/
theorem missTime_square (h : Ω * T = Real.pi) : (square hΩ.le hT).missTime = 1 / Ω := by
  have e : (square hΩ.le hT).after = fun t => Ω * (T - t) := funext (after_square hΩ hT)
  rw [missTime, e, show (square hΩ.le hT).duration = T from rfl, integral_sin_square hΩ, sub_zero, h, Real.cos_pi]; ring

/-- **A square `π/2` pulse has `(1 - π/4)/Ω²`.** -/
theorem tipArea_square (h : Ω * T = Real.pi / 2) : (square hΩ.le hT).tipArea = (1 - Real.pi / 4) / Ω ^ 2 := by
  have h0 := hΩ.ne'
  have e : (square hΩ.le hT).after = fun t => Ω * (T - t) := funext (after_square hΩ hT)
  rw [tipArea, e, show (square hΩ.le hT).duration = T from rfl]
  simp only [integral_sin_square hΩ]
  have l : ∀ s, HasDerivAt (fun s => Ω * (T - s)) (-Ω) s := fun s => (((hasDerivAt_id s).const_sub T).const_mul Ω).congr_deriv (by ring)
  have d : ∀ s ∈ uIcc 0 T, HasDerivAt (fun s => (Real.sin (Ω * (T - s)) * Real.cos (Ω * (T - s)) / 2 + Ω * (T - s) / 2 - Real.sin (Ω * (T - s))) / Ω ^ 2)
      (Real.cos (Ω * (T - s)) * ((1 - Real.cos (Ω * (T - s))) / Ω)) s := fun s _ => by
    refine ((((((l s).sin.mul (l s).cos).div_const 2).add ((l s).div_const 2)).sub (l s).sin).div_const (Ω ^ 2)).congr_deriv ?_
    have := Real.sin_sq_add_cos_sq (Ω * (T - s))
    field_simp
    linear_combination this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d ((by fun_prop : Continuous _).intervalIntegrable _ _), sub_zero, h]
  simp; ring

end Square

section Gaussian

/-- The weight `e^{-(t - T/2)²/2w²}`. -/
noncomputable def bell (w T t : ℝ) : ℝ := Real.exp (-((t - T / 2) ^ 2 / (2 * w ^ 2)))

lemma continuous_bell (w T : ℝ) : Continuous (bell w T) := by unfold bell; fun_prop

lemma bell_area_pos (w : ℝ) {T : ℝ} (hT : 0 < T) : 0 < ∫ t in (0 : ℝ)..T, bell w T t :=
  intervalIntegral.intervalIntegral_pos_of_pos ((continuous_bell w T).intervalIntegrable _ _) (fun _ => Real.exp_pos _) hT

/-- **A Gaussian pulse** of width `w` and area `A`, `Ω(t) ∝ e^{-(t - T/2)²/2w²}`, cut off at `0` and `T`. -/
noncomputable def gaussian (w : ℝ) {A T : ℝ} (hA : 0 ≤ A) (hT : 0 < T) : PulseShape where
  duration := T
  strength := fun t => A / (∫ s in (0 : ℝ)..T, bell w T s) * bell w T t
  duration_nonneg := hT.le
  cont := (continuous_bell w T).const_mul _
  nonneg := fun _ => mul_nonneg (div_nonneg hA (bell_area_pos w hT).le) (Real.exp_pos _).le

variable (w : ℝ) {A T : ℝ} (hA : 0 ≤ A) (hT : 0 < T)

@[simp] lemma area_gaussian : (gaussian w hA hT).area = A := by
  simp only [area, gaussian, intervalIntegral.integral_const_mul]
  exact div_mul_cancel₀ _ (bell_area_pos w hT).ne'

lemma isSymmetric_gaussian : (gaussian w hA hT).IsSymmetric := fun t _ => by
  simp only [gaussian, bell]; congr 4; ring

/-- **The mean square duration of a Gaussian pulse is at most `w²`**, wherever it is cut off. -/
theorem meanSquare_gaussian_le (hw : 0 < w) (hA' : 0 < A) : (gaussian w hA hT).meanSquare ≤ w ^ 2 := by
  have cb := continuous_bell w T
  have B := bell_area_pos w hT
  refine ((gaussian w hA hT).meanSquare_le (by simpa) (T / 2)).trans ?_
  rw [area_gaussian, div_le_iff₀ hA']
  have e : ∫ t in (0 : ℝ)..T, (t - T / 2) ^ 2 * bell w T t = w ^ 2 * (∫ t in (0 : ℝ)..T, bell w T t) - w ^ 2 * (T / 2 * bell w T T + T / 2 * bell w T 0) := by
    have d : ∀ t ∈ uIcc 0 T, HasDerivAt (fun t => -(w ^ 2 * ((t - T / 2) * bell w T t))) ((t - T / 2) ^ 2 * bell w T t - w ^ 2 * bell w T t) t := fun t _ => by
      have h1 : HasDerivAt (fun t => t - T / 2) 1 t := (hasDerivAt_id t).sub_const (T / 2)
      have h2 : HasDerivAt (bell w T) (bell w T t * -((t - T / 2) / w ^ 2)) t :=
        (((h1.pow 2).div_const (2 * w ^ 2)).neg).exp.congr_deriv (by simp only [bell]; push_cast; congr 1; field_simp)
      refine ((h1.mul h2).const_mul (w ^ 2)).neg.congr_deriv ?_
      field_simp; ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt d ((by fun_prop : Continuous _).intervalIntegrable _ _)
    rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at h
    linarith
  have e2 : ∫ t in (0 : ℝ)..(gaussian w hA hT).duration, (t - T / 2) ^ 2 * (gaussian w hA hT).strength t =
      A / (∫ s in (0 : ℝ)..T, bell w T s) * ∫ t in (0 : ℝ)..T, (t - T / 2) ^ 2 * bell w T t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by simp only [gaussian]; ring
  have p1 : 0 ≤ w ^ 2 * (T / 2 * bell w T T + T / 2 * bell w T 0) := by unfold bell; positivity
  rw [e2, e, div_mul_eq_mul_div, div_le_iff₀ B]
  nlinarith [mul_nonneg hA p1]

end Gaussian

end PhyslibQuantumMechanics.Bragg.PulseShape
