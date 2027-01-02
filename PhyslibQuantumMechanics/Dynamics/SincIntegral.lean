/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.OneDimension.Spectrum
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion

/-!
# Normalisation of the squared sinc line shape

With `Real.sinc x = sin x / x` away from zero, the integral of its square over the real
line is `π`. The proof uses the Fourier transform of a unit rectangular pulse. Convolving
the pulse with itself gives the overlap length of two unit intervals, continuous and
equal to one at the origin. Fourier inversion there fixes the normalisation.
-/

namespace PhyslibQuantumMechanics.Dynamics.Transitions

open MeasureTheory Set FourierTransform
open scoped Real Convolution
open Complex (I)

noncomputable section

/-- The squared sinc is integrable on the line. Combining `|sinc x| ≤ 1` and
`|x sinc x| ≤ 1` gives the integrable majorant `2 / (1 + x²)`. -/
theorem integrable_sinc_sq : Integrable (fun x : ℝ => Real.sinc x ^ 2) := by
  refine (integrable_inv_one_add_sq.const_mul 2).mono'
    (Real.continuous_sinc.pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), mul_add, mul_one, ← mul_pow]
  have h : Real.sinc x * x = Real.sin x := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    rw [Real.sinc_of_ne_zero hx, div_mul_cancel₀ _ hx]
  rw [h]
  linarith [(sq_le_one_iff_abs_le_one _).mpr (Real.abs_sinc_le_one x), Real.sin_sq_le_one x]

private def pulse : ℝ → ℂ := (Icc (-(1 / 2)) (1 / 2)).indicator (fun _ => 1)

private lemma integrable_pulse : Integrable pulse :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)

private lemma fourier_pulse (ξ : ℝ) : 𝓕 pulse ξ = (Real.sinc (π * ξ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have h : ∀ t : ℝ, Complex.exp (((-2 * π * t * ξ : ℝ) : ℂ) * I) • pulse t =
      (Icc (-(1 / 2)) (1 / 2)).indicator
        (fun t : ℝ => Complex.exp (-(I * ((2 * π * ξ : ℝ) : ℂ) * t))) t := by
    intro t
    by_cases ht : t ∈ Icc (-(1 / 2)) (1 / 2)
    · simp only [pulse, indicator_of_mem ht, smul_eq_mul, mul_one]
      congr 1
      push_cast
      ring
    · simp only [pulse, indicator_of_notMem ht, smul_zero]
  simp_rw [h]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), Spectrum.integral_exp_symm,
    one_mul, show 2 * π * ξ * 1 / 2 = π * ξ by ring]

private def overlap : ℝ → ℂ := pulse ⋆[ContinuousLinearMap.mul ℂ ℂ] pulse

private lemma overlap_eq (x : ℝ) :
    overlap x = ((max (min (1 / 2) (x + 1 / 2) - max (-(1 / 2)) (x - 1 / 2)) 0 : ℝ) : ℂ) := by
  rw [overlap, convolution_mul]
  have h : ∀ t : ℝ, pulse t * pulse (x - t) =
      (Icc (max (-(1 / 2)) (x - 1 / 2)) (min (1 / 2) (x + 1 / 2))).indicator
        (fun _ => (1 : ℂ)) t := by
    intro t
    have hm : t ∈ Icc (max (-(1 / 2)) (x - 1 / 2)) (min (1 / 2) (x + 1 / 2)) ↔
        t ∈ Icc (-(1 / 2)) (1 / 2) ∧ x - t ∈ Icc (-(1 / 2)) (1 / 2) := by
      simp only [mem_Icc, max_le_iff, le_min_iff]
      constructor <;> rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;> constructor <;> constructor <;> linarith
    by_cases ht : t ∈ Icc (-(1 / 2)) (1 / 2)
    · simp only [pulse, indicator, hm, ht, ite_true, true_and, one_mul]
    · simp only [pulse, indicator, hm, ht, ite_false, false_and, zero_mul]
  simp_rw [h]
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc]
  simp

private lemma fourier_overlap :
    𝓕 overlap = fun x : ℝ => ((Real.sinc (π * x) ^ 2 : ℝ) : ℂ) := by
  funext x
  rw [overlap, Real.fourier_mul_convolution_eq integrable_pulse integrable_pulse, fourier_pulse,
    Complex.ofReal_pow, sq]

private lemma integral_sinc_pi_sq : (∫ x : ℝ, Real.sinc (π * x) ^ 2) = 1 := by
  have hi : Integrable overlap := integrable_pulse.integrable_convolution _ integrable_pulse
  have hf : Integrable (𝓕 overlap) := by
    rw [fourier_overlap]
    exact (integrable_sinc_sq.comp_mul_left' Real.pi_ne_zero).ofReal
  have hc : Continuous overlap := by
    rw [show overlap = _ from funext overlap_eq]
    fun_prop
  have h := hi.fourierInv_fourier_eq hf (hc.continuousAt (x := 0))
  rw [Real.fourierInv_eq', fourier_overlap, overlap_eq] at h
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul,
    integral_complex_ofReal] at h
  norm_num at h
  exact h

/-- **Area of the squared sinc line shape**, with `sinc 0 = 1` and angular argument `x`. -/
theorem integral_sinc_sq : (∫ x : ℝ, Real.sinc x ^ 2) = Real.pi := by
  have h := integral_sinc_pi_sq
  rw [Measure.integral_comp_mul_left (fun x => Real.sinc x ^ 2) π, abs_of_pos
    (inv_pos.mpr Real.pi_pos), smul_eq_mul, ← div_eq_inv_mul, div_eq_iff Real.pi_ne_zero,
    one_mul] at h
  exact h

end

end PhyslibQuantumMechanics.Dynamics.Transitions
