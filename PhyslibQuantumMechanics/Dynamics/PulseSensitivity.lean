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
atom interferometry. The area `A` of the pulse need not be exactly `π` or `π/2`: a wrong area is one more part of each bound.

## Key results

* `Turns.sub_le` : two vectors part at most by the difference of the strengths and by the difference of the detunings, weighed with the
  sensitivity function.
* `PulseShape.norm_stay_le` : **a mirror pulse misses at most the amplitude `|cos(A/2)| + |Δ| · missTime`**, for every area `A` and every shape. For
  the area `π` this is `|Δ| · ½ ∫ sin Θ dt`.
* `PulseShape.abs_bias_sub_le` : **the bias of a pulse is `cos A` up to the second order in the detuning**, at most `Δ² · tipArea`.
* `PulseShape.abs_cos_area_le` : `|cos(A/2)| ≤ |A - π|/2` and `|cos A| ≤ |A - π/2|`.
* `PulseShape.norm_turn_sub_le`, `PulseShape.norm_turn_sub_one_le` : the turn changes by at most the change of `Δ` times the duration, and from
  resonance by at most `|Δ| ∫ sin Θ dt`.
* `PulseShape.norm_turn_sub_le_mismatch` : for equal durations `T` the turns differ by at most
  `∫ |Ω - Ω'| dt + |Δ - Δ'| T`. At equal detuning only the envelope mismatch remains.
* `PulseShape.missTime_sq_le`, `PulseShape.tipArea_le` : `missTime² ≤ A(A + sin A)/8` and `tipArea ≤ A²/2` times the mean square of the duration,
  for every shape. **Both factors are `π²/8` for the exact areas.**
* `PulseShape.missTime_square`, `PulseShape.tipArea_square` : their values for a square pulse, `1/Ω` and `(1 - π/4)/Ω²`.
* `PulseShape.end_sub_le_mismatch`, `PulseShape.continuous_end_scale` : **the whole pulse changes continuously with its strength and its detuning**, the
  amplitudes at equal duration `T` by at most `½ ∫ |Ω - Ω'| dt + ½ |Δ - Δ'| T`.
* `PulseShape.scale` : the same shape with another strength. The mean square duration stays the same.
* `PulseShape.gaussian`, `PulseShape.meanSquare_gaussian_le` : a Gaussian pulse of width `w`, cut off at any two times, has a mean square
  duration of at most `w²`.

## Hypotheses

Those of `ShapedPulse`. The detuning stays the same during the pulse.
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

/-- A vector `(b, c, d)` that turns with the strength `Ω` and the detuning `Δ` between the times `x` and `y`. -/
structure Turns (Ω : ℝ → ℝ) (Δ : ℝ) (b c d : ℝ → ℝ) (x y : ℝ) : Prop where
  bias : ∀ t ∈ Icc x y, HasDerivAt b (Ω t * c t) t
  re : ∀ t ∈ Icc x y, HasDerivAt c (-(Ω t * b t) + Δ * d t) t
  im : ∀ t ∈ Icc x y, HasDerivAt d (-(Δ * c t)) t

/-- **Two pulses side by side**: two vectors part at most by the difference `G` of the strengths and by the difference of the detunings, weighed
with the part `g` of one of them outside the axis. -/
theorem Turns.sub_le {Ω Ω' b c d b' c' d' G g : ℝ → ℝ} {δ δ' x y : ℝ} (h : Turns Ω δ b c d x y) (h' : Turns Ω' δ' b' c' d' x y)
    (hxy : x ≤ y) (cG : Continuous G) (hG : ∀ s ∈ Icc x y, |Ω s - Ω' s| ≤ G s) (G0 : ∀ s, 0 ≤ G s) (cg : Continuous g) (g0 : ∀ s, 0 ≤ g s)
    (hg : ∀ s ∈ Icc x y, c' s ^ 2 + d' s ^ 2 ≤ g s ^ 2) (hu : ∀ s ∈ Icc x y, b' s ^ 2 + c' s ^ 2 ≤ 1) :
    Real.sqrt ((b x - b' x) ^ 2 + (c x - c' x) ^ 2 + (d x - d' x) ^ 2) ≤
      Real.sqrt ((b y - b' y) ^ 2 + (c y - c' y) ^ 2 + (d y - d' y) ^ 2) + ((∫ s in x..y, G s) + |δ - δ'| * ∫ s in x..y, g s) := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun t => (b t - b' t) ^ 2 + (c t - c' t) ^ 2 + (d t - d' t) ^ 2 := ⟨_, rfl⟩
  have key := sqrt_le_add_integral (F := F) (F' := fun s => 2 * ((Ω s - Ω' s) * ((b s - b' s) * c' s - (c s - c' s) * b' s) +
    (δ - δ') * ((c s - c' s) * d' s - (d s - d' s) * c' s))) (g := fun s => G s + |δ - δ'| * g s) hxy
    (fun s => by rw [hF]; positivity) (fun s hs => by
      rw [hF]
      refine ((((h.bias s hs).sub (h'.bias s hs)).pow 2).add (((h.re s hs).sub (h'.re s hs)).pow 2)
        |>.add (((h.im s hs).sub (h'.im s hs)).pow 2)).congr_deriv ?_
      simp only [Pi.sub_apply]; push_cast; ring) (cG.add (cg.const_mul _))
    (fun s => add_nonneg (G0 s) (mul_nonneg (abs_nonneg _) (g0 s))) (fun s hs => by
      have F0 : 0 ≤ F s := by rw [hF]; positivity
      have cauchy : ∀ p q p' q' r : ℝ, 0 ≤ r → p ^ 2 + q ^ 2 ≤ F s → p' ^ 2 + q' ^ 2 ≤ r ^ 2 → |p * q' - q * p'| ≤ Real.sqrt (F s) * r :=
        fun p q p' q' r hr h1 h2 => by
          refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hr)
          rw [mul_pow, Real.sq_sqrt F0]
          refine le_trans ?_ (mul_le_mul h1 h2 (by positivity) F0)
          linarith [sq_nonneg (p * p' + q * q')]
      have k1 := cauchy (b s - b' s) (c s - c' s) (b' s) (c' s) 1 zero_le_one (by rw [hF]; dsimp only; linarith [sq_nonneg (d s - d' s)])
        (by rw [one_pow]; exact hu s hs)
      have k2 := cauchy (c s - c' s) (d s - d' s) (c' s) (d' s) (g s) (g0 s) (by rw [hF]; dsimp only; linarith [sq_nonneg (b s - b' s)])
        (hg s hs)
      rw [abs_mul, abs_two]
      have k3 := (abs_add_le ((Ω s - Ω' s) * ((b s - b' s) * c' s - (c s - c' s) * b' s))
        ((δ - δ') * ((c s - c' s) * d' s - (d s - d' s) * c' s)))
      rw [abs_mul, abs_mul] at k3
      have k4 := mul_le_mul (hG s hs) k1 (abs_nonneg _) (G0 s)
      have k5 := mul_le_mul_of_nonneg_left k2 (abs_nonneg (δ - δ'))
      linarith)
  rw [intervalIntegral.integral_add (cG.intervalIntegrable _ _) ((cg.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at key
  rw [hF] at key
  exact key

lemma turns_vec {t : ℝ} (ht : 0 ≤ t) : Turns S.strength Δ (S.vecB Δ) (S.vecC Δ) (S.vecD Δ) t S.duration :=
  ⟨fun _ hs => (S.hasDerivAt_vec Δ (Icc_subset_Icc_left ht hs)).1, fun _ hs => (S.hasDerivAt_vec Δ (Icc_subset_Icc_left ht hs)).2.1,
    fun _ hs => (S.hasDerivAt_vec Δ (Icc_subset_Icc_left ht hs)).2.2⟩

/-- **Two detunings**: the vectors part at most as fast as the part of one of them outside the axis allows. -/
theorem vec_sub_le {g : ℝ → ℝ} (cg : Continuous g) (g0 : ∀ s, 0 ≤ g s)
    (hg : ∀ s ∈ Icc 0 S.duration, S.vecC Δ' s ^ 2 + S.vecD Δ' s ^ 2 ≤ g s ^ 2) {t : ℝ} (ht : t ∈ Icc 0 S.duration) :
    Real.sqrt ((S.vecB Δ t - S.vecB Δ' t) ^ 2 + (S.vecC Δ t - S.vecC Δ' t) ^ 2 + (S.vecD Δ t - S.vecD Δ' t) ^ 2) ≤
      |Δ - Δ'| * ∫ s in t..S.duration, g s := by
  have sub : Icc t S.duration ⊆ Icc 0 S.duration := Icc_subset_Icc_left ht.1
  have key := (S.turns_vec Δ ht.1).sub_le (S.turns_vec Δ' ht.1) ht.2 (G := fun _ => 0) continuous_const (fun s _ => by simp)
    (fun _ => le_rfl) cg g0 (fun s hs => hg s (sub hs)) (fun s hs => by
      have := S.vec_unit Δ' (sub hs); linarith [sq_nonneg (S.vecD Δ' s)])
  simpa using key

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

/-- How much two pulses differ, `∫ |Ω - Ω'| dt`. -/
noncomputable def mismatch (S S' : PulseShape) : ℝ := ∫ t in (0 : ℝ)..S.duration, |S.strength t - S'.strength t|

lemma mismatch_nonneg (S S' : PulseShape) : 0 ≤ S.mismatch S' := intervalIntegral.integral_nonneg S.duration_nonneg fun _ _ => abs_nonneg _

@[simp] lemma mismatch_self : S.mismatch S = 0 := by simp [mismatch]

/-- The areas differ by at most the mismatch. -/
lemma abs_area_sub_le {S S' : PulseShape} (h : S.duration = S'.duration) : |S.area - S'.area| ≤ S.mismatch S' := by
  rw [area, area, ← h, ← intervalIntegral.integral_sub (S.cont.intervalIntegrable _ _) (S'.cont.intervalIntegrable _ _)]
  exact intervalIntegral.abs_integral_le_integral_abs S.duration_nonneg

/-- **Two pulses of equal duration with different shapes and detunings**. The turns differ by at most the mismatch of the pulses, and by the difference of the
detunings times the duration. -/
theorem norm_turn_sub_le_mismatch {S S' : PulseShape} (h : S.duration = S'.duration) (Δ Δ' : ℝ) :
    ‖S.turn Δ - S'.turn Δ'‖ ≤ |Δ - Δ'| * S.duration + S.mismatch S' := by
  have cG : Continuous fun t => |S.strength t - S'.strength t| := (S.cont.sub S'.cont).abs
  have h2 := S'.turns_vec Δ' le_rfl
  rw [← h] at h2
  have u : ∀ s ∈ Icc 0 S.duration, S'.vecB Δ' s ^ 2 + S'.vecC Δ' s ^ 2 + S'.vecD Δ' s ^ 2 = 1 := fun s hs => S'.vec_unit Δ' (by rwa [← h])
  have key := (S.turns_vec Δ le_rfl).sub_le h2 S.duration_nonneg (g := fun _ => 1) cG (fun _ _ => le_rfl) (fun _ => abs_nonneg _)
    continuous_const (fun _ => zero_le_one) (fun s hs => by linarith [u s hs, sq_nonneg (S'.vecB Δ' s)])
    (fun s hs => by linarith [u s hs, sq_nonneg (S'.vecD Δ' s)])
  have e1 : S'.vecB Δ' S.duration = 1 := by rw [h]; simp
  have e2 : S'.vecC Δ' S.duration = 0 := by rw [h]; simp
  have e3 : S'.vecD Δ' S.duration = 0 := by rw [h]; simp
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, vecB_start, vecC_start, vecD_start, vecB_end, vecC_end, vecD_end,
    e1, e2, e3, sub_self] at key
  rw [mismatch]
  refine le_trans ?_ (key.trans (by simp; linarith))
  rw [norm_eq_sqrt_sq_add_sq]
  refine Real.sqrt_le_sqrt ?_
  simp only [sub_re, sub_im]
  linarith [sq_nonneg (S.bias Δ - S'.bias Δ')]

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

lemma continuous_sin_before : Continuous fun t => Real.sin (S.before t) := Real.continuous_sin.comp S.continuous_before

lemma continuous_rest {f : ℝ → ℝ} (hf : Continuous f) : Continuous fun t => ∫ s in t..S.duration, f s := by
  have e : (fun t => ∫ s in t..S.duration, f s) = fun t => -∫ s in S.duration..t, f s := funext fun t => intervalIntegral.integral_symm _ _
  rw [e]
  exact (intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) _).neg

lemma area_nonneg : 0 ≤ S.area := S.after_nonneg S.duration_nonneg

/-- The pulse has done half of its area at some time. -/
lemma exists_half : ∃ x ∈ Icc 0 S.duration, S.before x = S.area / 2 ∧ (∀ t ∈ Icc 0 x, min (S.before t) (S.after t) = S.before t) ∧
    ∀ t ∈ Icc x S.duration, min (S.before t) (S.after t) = S.after t := by
  have h0 := S.area_nonneg
  obtain ⟨x, hx, e⟩ := intermediate_value_Icc S.duration_nonneg S.continuous_before.continuousOn
    (show S.area / 2 ∈ Icc (S.before 0) (S.before S.duration) by rw [before_start, before_end]; constructor <;> linarith)
  have mono : ∀ {s t}, s ≤ t → S.before s ≤ S.before t := fun {s t} hst => by
    have h1 := intervalIntegral.integral_nonneg (μ := volume) hst fun u _ => S.nonneg u
    have h2 := intervalIntegral.integral_add_adjacent_intervals (S.cont.intervalIntegrable (μ := volume) 0 s) (S.cont.intervalIntegrable s t)
    rw [before, before, ← h2]; linarith
  refine ⟨x, hx, e, fun t ht => min_eq_left ?_, fun t ht => min_eq_right ?_⟩
  · linarith [mono ht.2, S.before_add_after t]
  · linarith [mono ht.1, S.before_add_after t]

/-- **The time that says how many atoms a mirror pulse misses because of a detuning**, `½ ∫ |sin θ| dt` with the smaller one `θ` of the areas before
and after `t`. For a `π` pulse this is `½ ∫ sin Θ dt`. -/
noncomputable def missTime : ℝ := (∫ s in (0 : ℝ)..S.duration, |Real.sin (min (S.before s) (S.after s))|) / 2

lemma missTime_nonneg : 0 ≤ S.missTime :=
  div_nonneg (intervalIntegral.integral_nonneg S.duration_nonneg fun _ _ => abs_nonneg _) two_pos.le

/-- The two halves of the pulse. -/
lemma missTime_eq {x : ℝ} (hx : x ∈ Icc 0 S.duration) (h1 : ∀ t ∈ Icc 0 x, min (S.before t) (S.after t) = S.before t)
    (h2 : ∀ t ∈ Icc x S.duration, min (S.before t) (S.after t) = S.after t) :
    2 * S.missTime = (∫ s in (0 : ℝ)..x, |Real.sin (S.before s)|) + ∫ s in x..S.duration, |Real.sin (S.after s)| := by
  have c : Continuous fun s => |Real.sin (min (S.before s) (S.after s))| :=
    (Real.continuous_sin.comp (S.continuous_before.min S.continuous_after)).abs
  have e1 : ∫ s in (0 : ℝ)..x, |Real.sin (min (S.before s) (S.after s))| = ∫ s in (0 : ℝ)..x, |Real.sin (S.before s)| :=
    intervalIntegral.integral_congr fun s hs => by rw [uIcc_of_le hx.1] at hs; simp only [h1 s hs]
  have e2 : ∫ s in x..S.duration, |Real.sin (min (S.before s) (S.after s))| = ∫ s in x..S.duration, |Real.sin (S.after s)| :=
    intervalIntegral.integral_congr fun s hs => by rw [uIcc_of_le hx.2] at hs; simp only [h2 s hs]
  have e3 := intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable (μ := volume) 0 x) (c.intervalIntegrable x S.duration)
  rw [missTime, ← e1, ← e2, e3]
  ring

/-- For a `π` pulse both halves have the same sensitivity function. -/
lemma missTime_eq_of_area (hA : S.area = Real.pi) : S.missTime = (∫ s in (0 : ℝ)..S.duration, Real.sin (S.after s)) / 2 := by
  rw [missTime]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le S.duration_nonneg] at hs
  have e : S.before s = Real.pi - S.after s := by linarith [S.before_add_after s]
  have h : Real.sin (min (S.before s) (S.after s)) = Real.sin (S.after s) := by
    rcases min_choice (S.before s) (S.after s) with h | h <;> rw [h]
    rw [e, Real.sin_pi_sub]
  rw [h, abs_of_nonneg (S.sin_after_nonneg hA.le hs)]

/-- **A pulse of any area and shape leaves at most the amplitude `|cos(A/2)| + |Δ| · missTime` where it was.** The first part is the one on resonance,
which vanishes for the area `A = π`. -/
theorem norm_stay_le : ‖S.stay Δ S.duration‖ ≤ |Real.cos (S.area / 2)| + |Δ| * S.missTime := by
  obtain ⟨x, hx, e, h1, h2⟩ := S.exists_half
  have ea : S.after x = S.area / 2 := by linarith [S.before_add_after x]
  -- the late half, against the pulse on resonance
  have late := S.vec_sub_le Δ 0 (g := fun s => |Real.sin (S.after s)|) S.continuous_sin_after.abs (fun _ => abs_nonneg _) (fun s hs => by
    obtain ⟨-, h2, h3⟩ := S.vec_zero hs
    rw [h2, h3, sq_abs]; simp) hx
  obtain ⟨z1, z2, z3⟩ := S.vec_zero hx
  rw [z1, z2, z3, ea, sub_zero, sub_zero] at late
  -- the early half, against the resonant pulse that ends in the opposite direction
  have sub : Icc 0 x ⊆ Icc 0 S.duration := Icc_subset_Icc_right hx.2
  have t1 : Turns S.strength Δ (S.vecB Δ) (S.vecC Δ) (S.vecD Δ) 0 x :=
    ⟨fun _ hs => (S.hasDerivAt_vec Δ (sub hs)).1, fun _ hs => (S.hasDerivAt_vec Δ (sub hs)).2.1, fun _ hs => (S.hasDerivAt_vec Δ (sub hs)).2.2⟩
  have t2 : Turns S.strength 0 (fun t => -Real.cos (S.before t)) (fun t => Real.sin (S.before t)) (fun _ => 0) 0 x :=
    ⟨fun t _ => (S.hasDerivAt_before t).cos.neg.congr_deriv (by ring), fun t _ => (S.hasDerivAt_before t).sin.congr_deriv (by ring),
      fun t _ => (hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring)⟩
  have early := t1.sub_le t2 hx.1 (G := fun _ => 0) continuous_const (fun s _ => by simp) (fun _ => le_rfl)
    (g := fun s => |Real.sin (S.before s)|) S.continuous_sin_before.abs (fun _ => abs_nonneg _) (fun s _ => by rw [sq_abs]; simp)
    (fun s _ => by rw [neg_sq]; exact (Real.cos_sq_add_sin_sq _).le)
  simp only [before_start, Real.cos_zero, Real.sin_zero, sub_zero, intervalIntegral.integral_const, smul_zero, zero_add, e] at early
  have tri : ∀ a b c d : ℝ, Real.sqrt ((a - -d) ^ 2 + b ^ 2 + c ^ 2) ≤ Real.sqrt ((a - d) ^ 2 + b ^ 2 + c ^ 2) + 2 * |d| := fun a b c d => by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have r2 := Real.sq_sqrt (show 0 ≤ (a - d) ^ 2 + b ^ 2 + c ^ 2 by positivity)
    have r1 : |a - d| ≤ Real.sqrt ((a - d) ^ 2 + b ^ 2 + c ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b, sq_nonneg c])
    have r3 := mul_le_mul_of_nonneg_right r1 (abs_nonneg d)
    rw [← abs_mul] at r3
    have r4 := (le_abs_self _).trans r3
    nlinarith [sq_abs d]
  have mid := tri (S.vecB Δ x) (S.vecC Δ x - Real.sin (S.area / 2)) (S.vecD Δ x) (Real.cos (S.area / 2))
  have u := S.vec_unit Δ S.start_mem
  have n := S.normSq_stay_add Δ S.end_mem
  have e : (S.vecB Δ 0 - -1) ^ 2 + S.vecC Δ 0 ^ 2 + S.vecD Δ 0 ^ 2 = (2 * ‖S.stay Δ S.duration‖) ^ 2 := by
    rw [mul_pow, ← normSq_eq_norm_sq]
    have : S.vecB Δ 0 = 2 * normSq (S.stay Δ S.duration) - 1 := by rw [vecB_start, bias]; linarith
    nlinarith
  rw [e, Real.sqrt_sq (by positivity)] at early
  have total := S.missTime_eq hx h1 h2
  have : |Δ| * (2 * S.missTime) = |Δ| * (∫ s in (0 : ℝ)..x, |Real.sin (S.before s)|) + |Δ| * ∫ s in x..S.duration, |Real.sin (S.after s)| := by
    rw [total]; ring
  linarith

/-- The area in time `∫ |sin θ(t)| ∫_t^T |sin Θ(s)| ds dt` that gives the bias of a pulse, with the areas `θ` before and `Θ` after a time. -/
noncomputable def tipArea : ℝ := ∫ t in (0 : ℝ)..S.duration, |Real.sin (S.before t)| * ∫ s in t..S.duration, |Real.sin (S.after s)|

lemma cos_after_nonneg (hA : S.area ≤ Real.pi / 2) {t : ℝ} (ht : t ∈ Icc 0 S.duration) : 0 ≤ Real.cos (S.after t) :=
  Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [S.after_nonneg ht.2, Real.pi_pos])
    (by linarith [S.before_add_after t, S.before_nonneg ht.1])

lemma tipArea_nonneg : 0 ≤ S.tipArea :=
  intervalIntegral.integral_nonneg S.duration_nonneg fun _ ht => mul_nonneg (abs_nonneg _)
    (intervalIntegral.integral_nonneg ht.2 fun _ _ => abs_nonneg _)

/-- For a `π/2` pulse both functions come from the area that is left. -/
lemma tipArea_eq_of_area (hA : S.area = Real.pi / 2) :
    S.tipArea = ∫ t in (0 : ℝ)..S.duration, Real.cos (S.after t) * ∫ s in t..S.duration, Real.sin (S.after s) := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le S.duration_nonneg] at ht
  have e : S.before t = Real.pi / 2 - S.after t := by linarith [S.before_add_after t]
  rw [e, Real.sin_pi_div_two_sub, abs_of_nonneg (S.cos_after_nonneg hA.le ht)]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht.2] at hs
  exact abs_of_nonneg (S.sin_after_nonneg (by linarith [Real.pi_pos]) ⟨ht.1.trans hs.1, hs.2⟩)

/-- **The detuning changes the bias of a pulse of any area and shape only in the second order.** On resonance the bias is `cos A`, which vanishes for
the area `A = π/2`. -/
theorem abs_bias_sub_le : |S.bias Δ - Real.cos S.area| ≤ Δ ^ 2 * S.tipArea := by
  -- the part of the vector along a direction that turns with the pulse
  have d : ∀ t ∈ uIcc 0 S.duration, HasDerivAt (fun t => S.vecB Δ t * Real.cos (S.before t) - S.vecC Δ t * Real.sin (S.before t))
      (-(Δ * S.vecD Δ t * Real.sin (S.before t))) t := fun t ht => by
    rw [uIcc_of_le S.duration_nonneg] at ht
    obtain ⟨h1, h2, -⟩ := S.hasDerivAt_vec Δ ht
    have h3 := S.hasDerivAt_before t
    refine ((h1.mul h3.cos).sub (h2.mul h3.sin)).congr_deriv ?_
    ring
  have cD : ContinuousOn (S.vecD Δ) (uIcc 0 S.duration) := fun t ht => by
    rw [uIcc_of_le S.duration_nonneg] at ht
    exact (S.hasDerivAt_vec Δ ht).2.2.continuousAt.continuousWithinAt
  have ii : IntervalIntegrable (fun t => -(Δ * S.vecD Δ t * Real.sin (S.before t))) volume 0 S.duration :=
    ((continuousOn_const.mul cD).mul S.continuous_sin_before.continuousOn).neg.intervalIntegrable
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt d ii
  simp only [before_end, before_start, Real.sin_zero, Real.cos_zero, vecB_end, vecC_end, vecB_start, mul_zero, mul_one, zero_mul, one_mul,
    sub_zero] at e
  rw [abs_sub_comm, ← e, tipArea, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  have i2 : IntervalIntegrable (fun t => Δ ^ 2 * (|Real.sin (S.before t)| * ∫ s in t..S.duration, |Real.sin (S.after s)|)) volume 0 S.duration :=
    (((S.continuous_sin_before.abs.mul (S.continuous_rest S.continuous_sin_after.abs)).const_mul _).intervalIntegrable _ _)
  refine intervalIntegral.norm_integral_le_of_norm_le S.duration_nonneg (ae_of_all _ fun t ht => ?_) i2
  have ht' := Ioc_subset_Icc_self ht
  have h1 := S.vec_sub_le Δ 0 (g := fun s => |Real.sin (S.after s)|) S.continuous_sin_after.abs (fun _ => abs_nonneg _) (fun s hs => by
    obtain ⟨-, h2, h3⟩ := S.vec_zero hs
    rw [h2, h3, sq_abs]; simp) ht'
  have h2 : |S.vecD Δ t| ≤ |Δ| * ∫ s in t..S.duration, |Real.sin (S.after s)| := by
    rw [sub_zero] at h1
    refine le_trans ?_ h1
    rw [(S.vec_zero ht').2.2, sub_zero, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (S.vecB Δ t - S.vecB 0 t), sq_nonneg (S.vecC Δ t - S.vecC 0 t)])
  rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul]
  calc _ ≤ |Δ| * (|Δ| * ∫ s in t..S.duration, |Real.sin (S.after s)|) * |Real.sin (S.before t)| := by gcongr
    _ = _ := by rw [← sq_abs Δ]; ring

/-- The bias of a pulse with an area close to `π/2`. -/
theorem abs_bias_le : |S.bias Δ| ≤ |Real.cos S.area| + Δ ^ 2 * S.tipArea := by
  have h := abs_sub_abs_le_abs_sub (S.bias Δ) (Real.cos S.area)
  linarith [S.abs_bias_sub_le Δ]

/-- What a wrong area of a mirror pulse and of a splitting pulse leaves on resonance, from the error of the area. -/
lemma abs_cos_area_le : |Real.cos (S.area / 2)| ≤ |S.area - Real.pi| / 2 ∧ |Real.cos S.area| ≤ |S.area - Real.pi / 2| := by
  have h : ∀ x : ℝ, |Real.cos x| ≤ |x - Real.pi / 2| := fun x => by
    rw [← Real.sin_pi_div_two_sub, abs_sub_comm x]; exact Real.abs_sin_le_abs
  refine ⟨(h _).trans (le_of_eq ?_), h _⟩
  rw [show S.area / 2 - Real.pi / 2 = (S.area - Real.pi) / 2 by ring, abs_div, abs_two]

/-- **Two pulses of the same duration with other strengths and detunings**: the amplitudes at the end differ by at most half the difference of the
detunings times the duration, and half the mismatch of the pulses. -/
theorem end_sub_le_mismatch {S S' : PulseShape} (h : S.duration = S'.duration) (Δ Δ' : ℝ) :
    Real.sqrt (normSq (S.stay Δ S.duration - S'.stay Δ' S'.duration) + normSq (S.move Δ S.duration - S'.move Δ' S'.duration)) ≤
      |Δ - Δ'| / 2 * S.duration + S.mismatch S' / 2 := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun t => normSq (S.later Δ t - S'.later Δ' t) + normSq (S.laterMove Δ t - S'.laterMove Δ' t) := ⟨_, rfl⟩
  have F0 : ∀ s, 0 ≤ F s := fun s => by rw [hF]; exact add_nonneg (normSq_nonneg _) (normSq_nonneg _)
  have cG : Continuous fun t => |S.strength t - S'.strength t| := (S.cont.sub S'.cont).abs
  -- a unit vector picks at most the length
  have pick : ∀ x y u v : ℂ, normSq u + normSq v = 1 → |(I * (conj x * u + conj y * v)).re| ≤ Real.sqrt (normSq x + normSq y) := fun x y u v h1 => by
    refine Real.abs_le_sqrt ?_
    have e : normSq x + normSq y = (normSq x + normSq y) * (normSq u + normSq v) := by rw [h1, mul_one]
    rw [e]
    simp only [normSq_apply, mul_re, mul_im, conj_re, conj_im, add_re, add_im, I_re, I_im]
    nlinarith [sq_nonneg (x.re * u.re + x.im * u.im + y.re * v.re + y.im * v.im), sq_nonneg (x.re * v.re - y.re * u.re - x.im * v.im + y.im * u.im),
      sq_nonneg (x.re * v.im - y.re * u.im + x.im * v.re - y.im * u.re), sq_nonneg (x.re * v.re - y.re * u.re + x.im * v.im - y.im * u.im),
      sq_nonneg (x.re * v.im + y.re * u.im - x.im * v.re - y.im * u.re), sq_nonneg (x.re * v.im - y.im * u.re), sq_nonneg (x.im * v.re - y.re * u.im),
      sq_nonneg (x.re * v.re - y.re * u.re), sq_nonneg (x.im * v.im - y.im * u.im)]
  have key := sqrt_le_integral (F := F) (F' := fun s => (Δ - Δ') * (I * (conj (S.later Δ s - S'.later Δ' s) * S'.later Δ' s +
    conj (S.laterMove Δ s - S'.laterMove Δ' s) * S'.laterMove Δ' s)).re + (S.strength s - S'.strength s) *
      (I * (conj (S.later Δ s - S'.later Δ' s) * (-conj (S'.laterMove Δ' s)) +
        conj (S.laterMove Δ s - S'.laterMove Δ' s) * conj (S'.later Δ' s))).re)
    (g := fun s => |Δ - Δ'| / 2 + |S.strength s - S'.strength s| / 2) S.duration_nonneg F0 (fun s hs => by
      obtain ⟨x1, x2⟩ := S.hasDerivAt_later Δ hs
      obtain ⟨y1, y2⟩ := S'.hasDerivAt_later Δ' (show s ∈ Icc 0 S'.duration by rwa [← h])
      rw [hF]
      refine ((hasDerivAt_normSq (x1.sub y1)).add (hasDerivAt_normSq (x2.sub y2))).congr_deriv ?_
      simp only [mul_re, mul_im, conj_re, conj_im, add_re, add_im, sub_re, sub_im, neg_re, neg_im, I_re, I_im, ofReal_re, ofReal_im, div_ofNat_re,
        div_ofNat_im, Pi.sub_apply]
      ring) (continuous_const.add (cG.div_const 2)) (fun _ => by positivity) (fun s hs => by
      have h1 := S'.normSq_later_add Δ' (show s ∈ Icc 0 S'.duration by rwa [← h])
      have k1 := pick (S.later Δ s - S'.later Δ' s) (S.laterMove Δ s - S'.laterMove Δ' s) _ _ h1
      have k2 := pick (S.later Δ s - S'.later Δ' s) (S.laterMove Δ s - S'.laterMove Δ' s) (-conj (S'.laterMove Δ' s)) (conj (S'.later Δ' s))
        (by rw [normSq_neg, normSq_conj, normSq_conj, add_comm]; exact h1)
      have eF : F s = normSq (S.later Δ s - S'.later Δ' s) + normSq (S.laterMove Δ s - S'.laterMove Δ' s) := by rw [hF]
      rw [← eF] at k1 k2
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have := mul_le_mul_of_nonneg_left k1 (abs_nonneg (Δ - Δ'))
      have := mul_le_mul_of_nonneg_left k2 (abs_nonneg (S.strength s - S'.strength s))
      linarith) (by rw [hF]; dsimp only; rw [later_end, laterMove_end, h, later_end, laterMove_end]; simp)
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) ((cG.div_const 2).intervalIntegrable _ _),
    intervalIntegral.integral_div, hF] at key
  simp only [intervalIntegral.integral_const, intervalIntegral.integral_div, sub_zero, smul_eq_mul, later_start, laterMove_start] at key
  rw [mismatch]
  linarith

/-- **The amplitudes at the end change by at most half the change of the detuning times the duration.** -/
theorem end_sub_le : Real.sqrt (normSq (S.stay Δ S.duration - S.stay Δ' S.duration) + normSq (S.move Δ S.duration - S.move Δ' S.duration)) ≤
    |Δ - Δ'| / 2 * S.duration := by
  simpa using end_sub_le_mismatch (S := S) rfl Δ Δ'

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

/-- **`missTime² ≤ A(A + sin A)/8 · meanSquare`** for a pulse of any shape and any area `A ≤ 2π`, which is `π²/8` for a `π` pulse. -/
theorem missTime_sq_le (hA : 0 < S.area) (hA' : S.area ≤ 2 * Real.pi) :
    S.missTime ^ 2 ≤ S.area * (S.area + Real.sin S.area) / 8 * S.meanSquare := by
  obtain ⟨x, hx, ex, h1, h2⟩ := S.exists_half
  have ea : S.after x = S.area / 2 := by linarith [S.before_add_after x]
  have cs := S.cont
  have ca := S.continuous_after
  have cb := S.continuous_before
  obtain ⟨m, hm⟩ : ∃ m, m = S.centre := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = ∫ t in (0 : ℝ)..S.duration, (t - m) ^ 2 * S.strength t := ⟨_, rfl⟩
  have eV : S.meanSquare = V / S.area := by rw [meanSquare, hV, hm]
  have total := S.missTime_eq hx h1 h2
  have p1 : ∫ s in (0 : ℝ)..x, |Real.sin (S.before s)| = ∫ s in (0 : ℝ)..x, Real.sin (S.before s) :=
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le hx.1] at hs
      have h3 := h1 s hs
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (S.before_nonneg hs.1) (by
        linarith [min_eq_left_iff.1 h3, S.before_add_after s]))
  have p2 : ∫ s in x..S.duration, |Real.sin (S.after s)| = ∫ s in x..S.duration, Real.sin (S.after s) :=
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le hx.2] at hs
      have h3 := h2 s hs
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (S.after_nonneg hs.2) (by
        linarith [min_eq_right_iff.1 h3, S.before_add_after s]))
  -- by parts, in both halves
  have q1 : ∫ t in (0 : ℝ)..x, Real.sin (S.before t) = (x - m) * Real.sin (S.area / 2) - ∫ t in (0 : ℝ)..x, (t - m) * Real.cos (S.before t) * S.strength t := by
    have d : ∀ t ∈ uIcc 0 x, HasDerivAt (fun t => (t - m) * Real.sin (S.before t))
        (Real.sin (S.before t) + (t - m) * Real.cos (S.before t) * S.strength t) t := fun t _ =>
      (((hasDerivAt_id t).sub_const m).mul (S.hasDerivAt_before t).sin).congr_deriv (by simp only [id]; ring)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt d ((by fun_prop : Continuous _).intervalIntegrable _ _)
    rw [ex, before_start, Real.sin_zero, mul_zero, sub_zero,
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)] at h
    linarith
  have q2 : ∫ t in x..S.duration, Real.sin (S.after t) = -((x - m) * Real.sin (S.area / 2)) + ∫ t in x..S.duration, (t - m) * Real.cos (S.after t) * S.strength t := by
    have d : ∀ t ∈ uIcc x S.duration, HasDerivAt (fun t => (t - m) * Real.sin (S.after t))
        (Real.sin (S.after t) - (t - m) * Real.cos (S.after t) * S.strength t) t := fun t _ =>
      (((hasDerivAt_id t).sub_const m).mul (S.hasDerivAt_after t).sin).congr_deriv (by simp only [id]; ring)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt d ((by fun_prop : Continuous _).intervalIntegrable _ _)
    rw [ea, after_end, Real.sin_zero, mul_zero, zero_sub,
      intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)] at h
    linarith
  obtain ⟨C, hC⟩ : ∃ C, C = (S.area + Real.sin S.area) / 2 := ⟨_, rfl⟩
  have eC : S.area / 2 + Real.sin (S.area / 2) * Real.cos (S.area / 2) = C := by
    rw [hC]; have := Real.sin_two_mul (S.area / 2); rw [mul_div_cancel₀ _ two_ne_zero] at this; rw [this]; ring
  have r1 : ∫ t in (0 : ℝ)..x, Real.cos (S.before t) ^ 2 * S.strength t = C / 2 := by
    have d : ∀ t ∈ uIcc 0 x, HasDerivAt (fun t => (S.before t + Real.sin (S.before t) * Real.cos (S.before t)) / 2)
        (Real.cos (S.before t) ^ 2 * S.strength t) t := fun t _ => by
      have h := S.hasDerivAt_before t
      refine ((h.add (h.sin.mul h.cos)).div_const 2).congr_deriv ?_
      have := Real.sin_sq_add_cos_sq (S.before t)
      linear_combination (-(S.strength t / 2)) * this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d ((by fun_prop : Continuous _).intervalIntegrable _ _), ex, eC, before_start]
    simp
  have r2 : ∫ t in x..S.duration, Real.cos (S.after t) ^ 2 * S.strength t = C / 2 := by
    have d : ∀ t ∈ uIcc x S.duration, HasDerivAt (fun t => -((S.after t + Real.sin (S.after t) * Real.cos (S.after t)) / 2))
        (Real.cos (S.after t) ^ 2 * S.strength t) t := fun t _ => by
      have h := S.hasDerivAt_after t
      refine (((h.add (h.sin.mul h.cos)).div_const 2).neg).congr_deriv ?_
      have := Real.sin_sq_add_cos_sq (S.after t)
      linear_combination (-(S.strength t / 2)) * this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d ((by fun_prop : Continuous _).intervalIntegrable _ _), ea, eC, after_end]
    simp
  have key : ∀ ρ : ℝ, 4 * S.missTime * ρ ≤ V + ρ ^ 2 * C := fun ρ => by
    have half : ∀ {f : ℝ → ℝ} {a b : ℝ} (r : ℝ), Continuous f → a ≤ b → r * (2 * ∫ t in a..b, (t - m) * f t * S.strength t) ≤
        (∫ t in a..b, (t - m) ^ 2 * S.strength t) + r ^ 2 * ∫ t in a..b, f t ^ 2 * S.strength t := fun {f a b} r cf hab => by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      refine intervalIntegral.integral_mono_on hab ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t _ => ?_
      nlinarith [mul_nonneg (S.nonneg t) (sq_nonneg ((t - m) - r * f t))]
    have k1 := half (f := fun t => Real.cos (S.before t)) (-ρ) (by fun_prop) hx.1
    have k2 := half (f := fun t => Real.cos (S.after t)) ρ (by fun_prop) hx.2
    rw [r1] at k1
    rw [r2] at k2
    have k3 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((by fun_prop : Continuous fun t => (t - m) ^ 2 * S.strength t).intervalIntegrable 0 x)
      ((by fun_prop : Continuous fun t => (t - m) ^ 2 * S.strength t).intervalIntegrable x S.duration)
    rw [← hV] at k3
    rw [p1, p2, q1, q2] at total
    have k4 : 4 * S.missTime * ρ = 2 * ρ * (2 * S.missTime) := by ring
    rw [k4, total]
    linarith
  have hC0 : 0 < C := by rw [hC]; linarith [(abs_lt.1 (Real.abs_sin_lt_abs hA.ne')).1, abs_of_pos hA]
  have k := key (2 * S.missTime / C)
  have e3 : 4 * S.missTime * (2 * S.missTime / C) = 8 * S.missTime ^ 2 / C := by ring
  have e4 : (2 * S.missTime / C) ^ 2 * C = 4 * S.missTime ^ 2 / C := by field_simp; ring
  rw [e3, e4] at k
  have k2 : 4 * S.missTime ^ 2 / C ≤ V := by linarith [show 8 * S.missTime ^ 2 / C = 2 * (4 * S.missTime ^ 2 / C) by ring]
  rw [div_le_iff₀ hC0] at k2
  have e5 : S.area * (S.area + Real.sin S.area) / 8 * S.meanSquare = V * C / 4 := by rw [eV, hC]; field_simp; ring
  rw [e5]; linarith

/-- **`tipArea ≤ A²/2 · meanSquare`** for a pulse of any shape and any area `A`, which is `π²/8` for a `π/2` pulse. -/
theorem tipArea_le (hA0 : 0 < S.area) : S.tipArea ≤ S.area ^ 2 / 2 * S.meanSquare := by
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
      ((S.continuous_sin_before.abs.mul (S.continuous_rest S.continuous_sin_after.abs)).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun s hs => ?_
    have b0 := S.before_nonneg hs.1
    have small : ∀ y : ℝ, 0 ≤ y → |Real.sin y| ≤ y := fun y hy => (Real.abs_sin_le_abs).trans (abs_of_nonneg hy).le
    have g1 : |Real.sin (S.before s)| ≤ S.before s := small _ b0
    have g2 : ∫ u in s..S.duration, |Real.sin (S.after u)| ≤ H s + (m - s) * S.after s := by
      have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := S.duration) (fun u _ => (dG u).neg)
        ((by fun_prop : Continuous fun u => - -S.after u).intervalIntegrable _ _)
      simp only [Pi.neg_apply, H1, after_end, mul_zero, add_zero, neg_zero, zero_sub, neg_neg] at e
      rw [← e]
      exact intervalIntegral.integral_mono_on hs.2 (S.continuous_sin_after.abs.intervalIntegrable _ _) (ca.intervalIntegrable _ _) fun u hu =>
        small _ (S.after_nonneg hu.2)
    have g3 : 0 ≤ ∫ u in s..S.duration, |Real.sin (S.after u)| := intervalIntegral.integral_nonneg hs.2 fun u _ => abs_nonneg _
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
  have eV : S.meanSquare = V S.duration / S.area := by rw [meanSquare, hV, hm]
  rw [eV]; field_simp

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
  rw [missTime_eq_of_area _ (by rw [area_square hΩ hT, h]), e, show (square hΩ.le hT).duration = T from rfl, integral_sin_square hΩ, sub_zero, h, Real.cos_pi]; ring

/-- **A square `π/2` pulse has `(1 - π/4)/Ω²`.** -/
theorem tipArea_square (h : Ω * T = Real.pi / 2) : (square hΩ.le hT).tipArea = (1 - Real.pi / 4) / Ω ^ 2 := by
  have h0 := hΩ.ne'
  have e : (square hΩ.le hT).after = fun t => Ω * (T - t) := funext (after_square hΩ hT)
  rw [tipArea_eq_of_area _ (by rw [area_square hΩ hT, h]), e, show (square hΩ.le hT).duration = T from rfl]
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

section Scale

/-- **The same shape with another strength**, as when the laser power is off by the factor `r`. -/
def scale (S : PulseShape) {r : ℝ} (hr : 0 ≤ r) : PulseShape :=
  ⟨S.duration, fun t => r * S.strength t, S.duration_nonneg, S.cont.const_mul r, fun t => mul_nonneg hr (S.nonneg t)⟩

variable {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r')

@[simp] lemma area_scale : (S.scale hr).area = r * S.area := by simp [area, scale]

lemma isSymmetric_scale (h : S.IsSymmetric) : (S.scale hr).IsSymmetric := fun t ht => congrArg (r * ·) (h t ht)

/-- The mean square duration depends on the shape alone. -/
lemma meanSquare_scale (h : 0 < r) : (S.scale h.le).meanSquare = S.meanSquare := by
  have e : ∀ f : ℝ → ℝ, (∫ t in (0 : ℝ)..S.duration, f t * (r * S.strength t)) / (r * S.area) = (∫ t in (0 : ℝ)..S.duration, f t * S.strength t) / S.area :=
    fun f => by
      rw [← mul_div_mul_left _ S.area h.ne', ← intervalIntegral.integral_const_mul]
      congr 1
      exact intervalIntegral.integral_congr fun t _ => by ring
  have c : (S.scale h.le).centre = S.centre := by rw [centre, area_scale]; exact e fun t => t
  rw [meanSquare, area_scale, c]; exact e fun t => (t - S.centre) ^ 2

/-- Two strengths of the same shape differ by the difference of their areas. -/
lemma mismatch_scale : (S.scale hr).mismatch (S.scale hr') = |r - r'| * S.area := by
  rw [mismatch, area, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [scale]
  rw [← sub_mul, abs_mul, abs_of_nonneg (S.nonneg t)]

/-- **A pulse changes continuously with its strength and its detuning together.** -/
theorem continuous_end_scale {α : Type*} [TopologicalSpace α] {r Δ : α → ℝ} (cr : Continuous r) (r0 : ∀ a, 0 ≤ r a) (cΔ : Continuous Δ) :
    Continuous (fun a => (S.scale (r0 a)).stay (Δ a) S.duration) ∧ Continuous fun a => (S.scale (r0 a)).move (Δ a) S.duration := by
  have b : ∀ a a₀, Real.sqrt (normSq ((S.scale (r0 a)).stay (Δ a) S.duration - (S.scale (r0 a₀)).stay (Δ a₀) S.duration) +
      normSq ((S.scale (r0 a)).move (Δ a) S.duration - (S.scale (r0 a₀)).move (Δ a₀) S.duration)) ≤
        |Δ a - Δ a₀| / 2 * S.duration + |r a - r a₀| * S.area / 2 := fun a a₀ => by
    have := end_sub_le_mismatch (S := S.scale (r0 a)) (S' := S.scale (r0 a₀)) rfl (Δ a) (Δ a₀)
    rwa [mismatch_scale] at this
  have t : ∀ a₀, Filter.Tendsto (fun a => |Δ a - Δ a₀| / 2 * S.duration + |r a - r a₀| * S.area / 2) (nhds a₀) (nhds 0) := fun a₀ => by
    have c : Continuous fun a => |Δ a - Δ a₀| / 2 * S.duration + |r a - r a₀| * S.area / 2 := by fun_prop
    simpa using c.tendsto a₀
  have h : ∀ {f : α → ℂ}, (∀ a a₀, ‖f a - f a₀‖ ≤ |Δ a - Δ a₀| / 2 * S.duration + |r a - r a₀| * S.area / 2) → Continuous f := fun {f} hf =>
    continuous_iff_continuousAt.2 fun a₀ => tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) (fun a => hf a a₀) (t a₀))
  constructor <;> refine h fun a a₀ => le_trans ?_ (b a a₀) <;> rw [← Real.sqrt_sq (norm_nonneg _), ← normSq_eq_norm_sq]
  · exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (normSq_nonneg _))
  · exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (normSq_nonneg _))

end Scale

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
