/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.GoldenRuleBounds

/-!
# Finite observation time at a square-root threshold

## Overview

A three-dimensional quadratic dispersion gives a spectral weight proportional to
the square root of the energy above threshold. Its slope diverges at the threshold.
The variation over an energy interval of width δ is still bounded by a constant
times √δ. Integrating this bound against the squared sinc gives an error of order
1/√t with the same constant at every incident energy.

## Key results

* `firstRate_error_le_of_sqrt_bound` needs only a bound on variation from the
  incident energy and measurability.
* `firstRate_sqrt_error_le` applies to a square-root profile with any threshold.
* `firstRate_at_threshold` and `thresholdMoment_pos` show that the exponent is sharp.

The rate is the leading perturbative term for a continuum of final states.
-/

namespace PhyslibQuantumMechanics.Dynamics.Transitions

open Filter MeasureTheory Real Set
noncomputable section

/-- A majorant of √x sinc²(x), zero on the negative axis. -/
private def majorant (x : ℝ) : ℝ :=
  (Icc 0 1).indicator (fun _ => 1) x + (Ioi 1).indicator (fun y => y ^ (1 / 2 - 2 : ℝ)) x

private lemma majorant_integral : Integrable majorant ∧ (∫ x, majorant x) = 3 := by
  have h := (integrable_indicator_iff (μ := volume) measurableSet_Icc).mpr
    (integrableOn_const (C := (1 : ℝ)) (s := Icc (0 : ℝ) 1) measure_Icc_lt_top.ne)
  have hp : (1 / 2 - 2 : ℝ) < -1 := by norm_num
  have h' := (integrableOn_Ioi_rpow_of_lt hp zero_lt_one).integrable_indicator measurableSet_Ioi
  refine ⟨h.add h', ?_⟩
  unfold majorant
  rw [integral_add h h', integral_indicator measurableSet_Icc, setIntegral_const,
    volume_real_Icc, integral_indicator measurableSet_Ioi, integral_Ioi_rpow_of_lt hp zero_lt_one]
  norm_num

private lemma sqrt_mul_sinc_sq_le (x : ℝ) : √x * sinc x ^ 2 ≤ majorant x := by
  unfold majorant
  rcases lt_or_ge x 0 with hx | hx
  · simp [sqrt_eq_zero_of_nonpos hx.le, not_le.mpr hx, not_lt.mpr (hx.le.trans zero_le_one)]
  rcases le_or_gt x 1 with h | h
  · rw [indicator_of_mem (mem_Icc.mpr ⟨hx, h⟩), indicator_of_notMem (not_lt.mpr h : x ∉ Ioi 1),
      add_zero]
    exact (mul_le_of_le_one_right (sqrt_nonneg _)
      ((sq_le_one_iff_abs_le_one _).mpr (abs_sinc_le_one _))).trans (sqrt_le_one.mpr h)
  · have hx' := zero_lt_one.trans h
    rw [indicator_of_notMem (show x ∉ Icc 0 1 from fun hx => h.not_ge hx.2), zero_add,
      indicator_of_mem (mem_Ioi.mpr h), Real.rpow_sub hx', Real.rpow_two, ← sqrt_eq_rpow,
      sinc_of_ne_zero hx'.ne', div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (sqrt_nonneg _) (sin_sq_le_one x))
      (sq_nonneg _)

private lemma moment_le (x : ℝ) : √|x| * sinc x ^ 2 ≤ majorant x + majorant (-x) := by
  have e : √|x| = √x + √(-x) := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, sqrt_eq_zero_of_nonpos (neg_nonpos.mpr h), add_zero]
    · rw [abs_of_nonpos h, sqrt_eq_zero_of_nonpos h, zero_add]
  rw [e, add_mul]
  exact add_le_add (sqrt_mul_sinc_sq_le x) (by simpa using sqrt_mul_sinc_sq_le (-x))

variable {ħ t C : ℝ} {W : ℝ → ℝ}

/-- **An explicit finite-time bound** for a weight with half-Hölder variation
about E₀. No derivative or upper cut-off is needed. -/
theorem firstRate_error_le_of_sqrt_bound (hħ : 0 < ħ) (ht : 0 < t) (E₀ : ℝ)
    (hm : Measurable W) (hC : 0 ≤ C) (h : ∀ E, |W E - W E₀| ≤ C * √|E - E₀|) :
    |firstRate ħ E₀ W t - 2 * π / ħ * W E₀| ≤ 12 * C / ħ * √(2 * ħ / t) := by
  let D (x : ℝ) := (W (E₀ + 2 * ħ * x / t) - W E₀) * sinc x ^ 2
  let b := C * √(2 * ħ / t)
  have hi := (majorant_integral.1.add majorant_integral.1.comp_neg).const_mul b
  have hb : ∀ᵐ x : ℝ, ‖D x‖ ≤ b * (majorant x + majorant (-x)) := by
    refine ae_of_all _ fun x => ?_
    unfold D b
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_right (h _) (sq_nonneg _)).trans ?_
    rw [add_sub_cancel_left, show 2 * ħ * x / t = (2 * ħ / t) * x by ring, abs_mul,
      abs_of_pos (show 0 < 2 * ħ / t by positivity), sqrt_mul (by positivity), ← mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (moment_le x) (by positivity)
  have hmD : Measurable D := by unfold D; fun_prop
  have hiD : Integrable D := hi.mono' hmD.aestronglyMeasurable hb
  have hD := norm_integral_le_of_norm_le hi hb
  simp only [Pi.add_apply] at hD
  rw [integral_const_mul, integral_add majorant_integral.1 majorant_integral.1.comp_neg,
    integral_neg_eq_self, majorant_integral.2, norm_eq_abs] at hD
  have hsum := integral_add hiD (integrable_sinc_sq.const_mul (W E₀))
  have he (x : ℝ) : D x + W E₀ * sinc x ^ 2 = W (E₀ + 2 * ħ * x / t) * sinc x ^ 2 := by
    unfold D
    ring
  simp only [he, integral_const_mul, integral_sinc_sq] at hsum
  rw [rate_rescaled hħ ht, hsum, show 2 / ħ * ((∫ x, D x) + W E₀ * π) - 2 * π / ħ * W E₀ =
    2 / ħ * ∫ x, D x by ring, abs_mul, abs_of_pos (show 0 < 2 / ħ by positivity)]
  refine (mul_le_mul_of_nonneg_left hD (by positivity)).trans_eq ?_
  unfold b
  ring

private lemma sqrt_variation (x y : ℝ) : |√x - √y| ≤ √|x - y| := by
  have aux (u v : ℝ) : √u - √v ≤ √|u - v| := by
    have hv : v ≤ √v ^ 2 := by
      rcases le_total 0 v with h | h
      · rw [sq_sqrt h]
      · exact h.trans (sq_nonneg _)
    rw [sub_le_iff_le_add, sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [le_abs_self (u - v), sq_sqrt (abs_nonneg (u - v)),
      mul_nonneg (sqrt_nonneg |u - v|) (sqrt_nonneg v)]
  exact abs_sub_le_iff.mpr ⟨aux x y, by rw [abs_sub_comm]; exact aux y x⟩

/-- A square-root spectral density above a threshold B, extended by zero below.
The same error bound holds at, above and below the threshold. -/
theorem firstRate_sqrt_error_le (hħ : 0 < ħ) (ht : 0 < t) (E₀ B : ℝ) (hC : 0 ≤ C) :
    |firstRate ħ E₀ (fun E => C * √(E - B)) t - 2 * π / ħ * (C * √(E₀ - B))| ≤
      12 * C / ħ * √(2 * ħ / t) := by
  refine firstRate_error_le_of_sqrt_bound hħ ht E₀ (by fun_prop) hC ?_
  intro E
  rw [← mul_sub, abs_mul, abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_left (by simpa using sqrt_variation (E - B) (E₀ - B)) hC

/-- The universal constant in the rate at threshold. -/
def thresholdMoment : ℝ := ∫ x : ℝ, √x * sinc x ^ 2

/-- The moment is finite and strictly positive. -/
theorem thresholdMoment_pos : 0 < thresholdMoment := by
  have hc : Continuous (fun x : ℝ => √x * sinc x ^ 2) := continuous_sqrt.mul (continuous_sinc.pow _)
  have hi := majorant_integral.1.mono' hc.aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact sqrt_mul_sinc_sq_le x)
  refine integral_pos_of_integrable_nonneg_ne_zero (x := π / 2) hc hi
    (fun x => by dsimp; positivity) ?_
  rw [sinc_of_ne_zero (by positivity), sin_pi_div_two]
  positivity

/-- **Sharpness.** At the threshold itself, a nonzero square-root profile gives
exactly a constant times 1/√t. Its golden-rule limit is zero. -/
theorem firstRate_at_threshold (hħ : 0 < ħ) (ht : 0 < t) (B C : ℝ) :
    firstRate ħ B (fun E => C * √(E - B)) t =
      2 * C / ħ * √(2 * ħ / t) * thresholdMoment := by
  have he (x : ℝ) : C * √(B + 2 * ħ * x / t - B) * sinc x ^ 2 =
      C * √(2 * ħ / t) * (√x * sinc x ^ 2) := by
    rw [add_sub_cancel_left, show 2 * ħ * x / t = (2 * ħ / t) * x by ring, sqrt_mul (by positivity)]
    ring
  rw [rate_rescaled hħ ht]
  simp_rw [he]
  rw [integral_const_mul, thresholdMoment]
  ring

end
end PhyslibQuantumMechanics.Dynamics.Transitions
