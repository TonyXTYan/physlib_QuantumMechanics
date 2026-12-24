/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Spectra of simple waves

## Overview

The spectrum of a wave is `φ(k) = (1/√2π) ∫ ψ(x) e^{-ikx} dx`. With this choice `|φ(k)|²` is the
density of the wave number `k = p/ħ`.

## Key results

* `spectrum_carrier` : a carrier `e^{ik₀x}` shifts the spectrum by `k₀`.
* `spectrum_flat` : a flat packet of length `d` has `φ(k) = √(d/2π) sinc((k-k₀)d/2)`, and
  `spectrum_flat_zero` : its first zeros are at `k - k₀ = ±2π/d`. For a slit of width `d` this is
  the direction `sin α = λ/d`, `slit_first_zero`.
* `flat_infinite_spread` : for a hard-edged packet `∫ k² |φ|²` does not converge, so `Δk` is
  infinite.
* `constant_not_normalisable` : a wave of constant modulus cannot be normalised on the line.
* `spectrum_box_level` : the momentum density of a level of the infinite square well.
* `spectrum_cusp`, `cusp_probability` : `√λ e^{-λ|x|}` has `|φ|² = 2λ³/(π(λ²+k²)²)`, and
  `P(|k| < λ) = 1/2 + 1/π`.
* `decay_amplitude`, `lorentzian_half_width` : an amplitude that decays with lifetime `T` has a
  Lorentzian energy distribution of full width `ħ/T`.
-/

namespace PhyslibQuantumMechanics.Spectrum

open MeasureTheory Set Filter
open Complex (I)
open scoped Real Topology

/-- The spectrum `(1/√2π) ∫ ψ(x) e^{-ikx} dx`. -/
noncomputable def spectrum (ψ : ℝ → ℂ) (k : ℝ) : ℂ :=
  (1 / √(2 * π) : ℝ) * ∫ x : ℝ, ψ x * Complex.exp (-(I * k * x))

/-! ## A. Carrier and flat packets -/

/-- **A carrier shifts the spectrum.** -/
theorem spectrum_carrier (ψ : ℝ → ℂ) (k₀ k : ℝ) :
    spectrum (fun x => ψ x * Complex.exp (I * k₀ * x)) k = spectrum ψ (k - k₀) := by
  unfold spectrum
  refine congrArg _ (integral_congr_ae (Eventually.of_forall fun x => ?_))
  change ψ x * Complex.exp (I * k₀ * x) * Complex.exp (-(I * k * x)) =
    ψ x * Complex.exp (-(I * ((k - k₀ : ℝ) : ℂ) * x))
  rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- `∫_{-d/2}^{d/2} e^{-iqx} dx = d sinc(qd/2)`. -/
lemma integral_exp_symm (q d : ℝ) :
    ∫ x in (-(d / 2))..(d / 2), Complex.exp (-(I * q * x)) = ((d * Real.sinc (q * d / 2) : ℝ) : ℂ) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  have hc : -(I * (q : ℂ)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hq))
  have h : ∀ x : ℝ, Complex.exp (-(I * q * x)) = Complex.exp (-(I * q) * x) := fun x => by
    congr 1; ring
  simp_rw [h]
  rw [integral_exp_mul_complex hc, Real.sinc_of_ne_zero (by positivity)]
  have e1 : -(I * (q : ℂ)) * ((d / 2 : ℝ) : ℂ) = ((-(q * d / 2) : ℝ) : ℂ) * I := by push_cast; ring
  have e2 : -(I * (q : ℂ)) * ((-(d / 2) : ℝ) : ℂ) = ((q * d / 2 : ℝ) : ℂ) * I := by push_cast; ring
  rw [e1, e2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  generalize Real.sin (q * d / 2) = s
  push_cast
  field_simp
  ring

/-- The flat packet `(1/√d) e^{ik₀x}` on `(-d/2, d/2]`, zero elsewhere. -/
noncomputable def flat (d k₀ : ℝ) : ℝ → ℂ :=
  (Ioc (-(d / 2)) (d / 2)).indicator fun x => (1 / √d : ℝ) * Complex.exp (I * k₀ * x)

/-- **Spectrum of a flat packet**: `√(d/2π) sinc((k-k₀)d/2)`. -/
theorem spectrum_flat {d : ℝ} (hd : 0 < d) (k₀ k : ℝ) :
    spectrum (flat d k₀) k = ((√(d / (2 * π)) * Real.sinc ((k - k₀) * d / 2) : ℝ) : ℂ) := by
  have h : ∀ x : ℝ, flat d k₀ x * Complex.exp (-(I * k * x)) =
      (Ioc (-(d / 2)) (d / 2)).indicator
        (fun x : ℝ => (1 / √d : ℝ) * Complex.exp (-(I * ((k - k₀ : ℝ) : ℂ) * x))) x := fun x => by
    unfold flat
    by_cases hx : x ∈ Ioc (-(d / 2)) (d / 2)
    · rw [indicator_of_mem hx, indicator_of_mem hx, mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
  unfold spectrum
  simp_rw [h]
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_const_mul, integral_exp_symm]
  have h1 : √(d / (2 * π)) = 1 / √(2 * π) * (1 / √d * d) := by
    rw [Real.sqrt_div hd.le]
    have : 1 / √d * d = √d := by
      have hs := (Real.sqrt_pos.mpr hd).ne'
      field_simp; exact (Real.sq_sqrt hd.le).symm
    rw [this]; ring
  rw [h1]; push_cast; ring

/-- The first zeros of the flat spectrum lie at `k = k₀ ± 2π/d`. -/
theorem spectrum_flat_zero {d : ℝ} (hd : 0 < d) (k₀ : ℝ) :
    spectrum (flat d k₀) (k₀ + 2 * π / d) = 0 ∧ spectrum (flat d k₀) (k₀ - 2 * π / d) = 0 := by
  have e1 : (k₀ + 2 * π / d - k₀) * d / 2 = π := by field_simp; ring
  have e2 : (k₀ - 2 * π / d - k₀) * d / 2 = -π := by field_simp; ring
  have h : Real.sinc π = 0 := by
    rw [Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]
  constructor
  · rw [spectrum_flat hd, e1, h]; simp
  · rw [spectrum_flat hd, e2, Real.sinc_neg, h]; simp

/-- There is no zero closer to `k₀` than `2π/d`. -/
theorem spectrum_flat_ne_zero {d : ℝ} (hd : 0 < d) {k₀ k : ℝ} (h : |k - k₀| < 2 * π / d) :
    spectrum (flat d k₀) k ≠ 0 := by
  have hπ := Real.pi_pos
  rw [spectrum_flat hd]
  have h1 : 0 < √(d / (2 * π)) := Real.sqrt_pos.mpr (by positivity)
  have h3 : |(k - k₀) * d / 2| < π := by
    rw [abs_div, abs_mul, abs_of_pos hd, abs_two]
    rw [lt_div_iff₀ hd] at h; linarith
  have h2 := (Real.sinc_pos h3).ne'
  exact_mod_cast mul_ne_zero h1.ne' h2

/-- **The first dark direction of a slit.** With `k = 2π/λ`, the sideways wave number
`k sin α = 2π/d` means `sin α = λ/d`. -/
theorem slit_first_zero {l d s : ℝ} (hl : l ≠ 0) (hd : d ≠ 0) :
    2 * π / l * s = 2 * π / d ↔ s = l / d := by
  have := Real.pi_ne_zero
  constructor <;> intro h
  · field_simp at h ⊢; linarith
  · rw [h]; field_simp

lemma not_integrable_sin_sq {a : ℝ} (ha : a ≠ 0) :
    ¬ Integrable fun x : ℝ => Real.sin (a * x) ^ 2 := by
  intro h
  have h1 : Integrable fun x : ℝ => Real.sin x ^ 2 := by
    have := h.comp_mul_left' (inv_ne_zero ha)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only; rw [mul_inv_cancel_left₀ ha]
  have hp : Function.Periodic (fun x : ℝ => Real.sin x ^ 2) (2 * π) := fun x => by
    simp only [Real.sin_add_two_pi]
  have hpos : 0 < ∫ x in (0 : ℝ)..(2 * π), Real.sin x ^ 2 := by
    rw [integral_sin_sq]; simp; exact Real.pi_pos
  have h2 := hp.tendsto_atTop_intervalIntegral_of_pos hpos (by have := Real.pi_pos; positivity)
  have h3 := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) h1.integrableOn tendsto_id
  exact not_tendsto_nhds_of_tendsto_atTop h2 _ h3

/-- **A hard-edged packet has infinite `Δk`**: `k² |φ(k)|²` is not integrable, here for the flat
packet without carrier. -/
theorem flat_infinite_spread {d : ℝ} (hd : 0 < d) :
    ¬ Integrable fun k : ℝ => k ^ 2 * ‖spectrum (flat d 0) k‖ ^ 2 := by
  intro h
  refine not_integrable_sin_sq (a := d / 2) (by positivity)
    ((h.const_mul (π * d / 2)).congr (Eventually.of_forall fun k => ?_))
  simp only
  rw [spectrum_flat hd, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt (by have := Real.pi_pos; positivity), sub_zero]
  have hπ := Real.pi_pos
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  rw [Real.sinc_of_ne_zero (by positivity), show d / 2 * k = k * d / 2 by ring]
  field_simp

/-- **A wave of constant modulus cannot be normalised on the line.** -/
theorem constant_not_normalisable {ψ : ℝ → ℂ} {c : ℝ} (hc : c ≠ 0) (h : ∀ x, ‖ψ x‖ = c) :
    ¬ Integrable fun x => ‖ψ x‖ ^ 2 := by
  simp only [h]
  rw [integrable_const_iff]
  push Not
  refine ⟨pow_ne_zero 2 hc, fun hf => ?_⟩
  have := hf.measure_univ_lt_top
  simp at this

/-! ## B. A level of the infinite square well -/

/-- `∫₀ᴸ sin(nπx/L) e^{-ikx} dx = a (1 - (-1)ⁿ e^{-ikL})/(a² - k²)` with `a = nπ/L`. -/
lemma integral_sin_mul_exp {L : ℝ} (hL : L ≠ 0) (n : ℕ) {k : ℝ} (hk : (n * π / L) ^ 2 ≠ k ^ 2) :
    ∫ x in (0 : ℝ)..L, ((Real.sin (n * π / L * x) : ℝ) : ℂ) * Complex.exp (-(I * k * x)) =
      ((n * π / L : ℝ) : ℂ) * (1 - (-1) ^ n * Complex.exp (-(I * k * L))) /
        (((n * π / L) ^ 2 - k ^ 2 : ℝ) : ℂ) := by
  set a := n * π / L with ha
  have hne : (((a ^ 2 - k ^ 2 : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hk
  have hs : ∀ x : ℝ, HasDerivAt (fun x : ℝ => ((Real.sin (a * x) : ℝ) : ℂ))
      ((a * Real.cos (a * x) : ℝ) : ℂ) x := fun x => by
    have h1 : HasDerivAt (fun y => a * y) a x := by simpa using (hasDerivAt_id x).const_mul a
    simpa [mul_comm] using h1.sin.ofReal_comp
  have hc : ∀ x : ℝ, HasDerivAt (fun x : ℝ => ((Real.cos (a * x) : ℝ) : ℂ))
      ((-(a * Real.sin (a * x)) : ℝ) : ℂ) x := fun x => by
    have h1 : HasDerivAt (fun y => a * y) a x := by simpa using (hasDerivAt_id x).const_mul a
    simpa [mul_comm] using h1.cos.ofReal_comp
  have he : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (-(I * k * x)))
      (-(I * k) * Complex.exp (-(I * k * x))) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => -(I * k * (x : ℂ))) (-(I * k)) x := by
      have h2 : (fun x : ℝ => -(I * k * (x : ℂ))) = fun x : ℝ => -(I * k) * (x : ℂ) := by
        funext y; ring
      rw [h2]
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-(I * (k : ℂ)))
    exact h1.cexp.congr_deriv (by ring)
  have hd : ∀ x ∈ uIcc 0 L, HasDerivAt (fun x : ℝ => Complex.exp (-(I * k * x)) *
      (-(I * k) * ((Real.sin (a * x) : ℝ) : ℂ) - a * ((Real.cos (a * x) : ℝ) : ℂ)) /
        (((a ^ 2 - k ^ 2 : ℝ)) : ℂ))
      (((Real.sin (a * x) : ℝ) : ℂ) * Complex.exp (-(I * k * x))) x := fun x _ => by
    refine (((he x).mul (((hs x).const_mul (-(I * (k : ℂ)))).sub
      ((hc x).const_mul (a : ℂ)))).div_const _).congr_deriv ?_
    rw [div_eq_iff hne]
    simp only [Pi.sub_apply]
    push_cast
    linear_combination ((k : ℂ) ^ 2 * Complex.exp (-(I * k * x)) * Complex.sin (a * x)) *
      Complex.I_sq
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have e1 : a * L = n * π := by rw [ha]; field_simp
  rw [e1, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  push_cast
  simp only [mul_zero, neg_zero, Complex.exp_zero, Complex.sin_zero, Complex.cos_zero]
  ring

/-- **Momentum density of a level of the infinite square well.** With `k = πq/L` and `q² ≠ n²`,
`(π/L) |φₙ(k)|² = 2n² (1 - (-1)ⁿ cos πq)/(π² (n² - q²)²)`, the density in the variable `q`. -/
theorem spectrum_box_level {L : ℝ} (hL : 0 < L) (n : ℕ) {q : ℝ} (hq : (n : ℝ) ^ 2 ≠ q ^ 2) :
    π / L * ‖(1 / √(2 * π) : ℝ) * ∫ x in (0 : ℝ)..L,
        ((√(2 / L) * Real.sin (n * π / L * x) : ℝ) : ℂ) * Complex.exp (-(I * (π * q / L : ℝ) * x))‖
          ^ 2 = 2 * n ^ 2 * (1 - (-1) ^ n * Real.cos (π * q)) / (π ^ 2 * (n ^ 2 - q ^ 2) ^ 2) := by
  have hπ := Real.pi_pos
  have hk : (n * π / L) ^ 2 ≠ (π * q / L) ^ 2 := by
    intro h; apply hq; field_simp at h; exact h
  have e : ∀ x : ℝ, ((√(2 / L) * Real.sin (n * π / L * x) : ℝ) : ℂ) *
      Complex.exp (-(I * (π * q / L : ℝ) * x)) = (√(2 / L) : ℝ) *
        (((Real.sin (n * π / L * x) : ℝ) : ℂ) * Complex.exp (-(I * (π * q / L : ℝ) * x))) :=
    fun x => by push_cast; ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, integral_sin_mul_exp hL.ne' n hk]
  have h1 : ‖(1 : ℂ) - (-1) ^ n * Complex.exp (-(I * (π * q / L : ℝ) * L))‖ ^ 2 =
      2 * (1 - (-1) ^ n * Real.cos (π * q)) := by
    have h2 : -(I * ((π * q / L : ℝ) : ℂ) * L) = ((-(π * q) : ℝ) : ℂ) * I := by
      have : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      push_cast; field_simp
    have h3 : ((-1 : ℂ)) ^ n = (((-1) ^ n : ℝ) : ℂ) := by push_cast; rfl
    have h4 : (((-1 : ℝ)) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h2, h3, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    generalize ((-1 : ℝ)) ^ n = σ at *
    have h5 := Real.cos_sq_add_sin_sq (π * q)
    generalize Real.cos (π * q) = c at *
    generalize Real.sin (π * q) = s at *
    simp
    linear_combination σ ^ 2 * h5 + h4
  have hne : ((n : ℝ) ^ 2 - q ^ 2) ≠ 0 := sub_ne_zero.mpr hq
  simp only [norm_mul, norm_div, mul_pow, div_pow, h1, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    norm_one, one_pow]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp

/-! ## C. The cusp -/

/-- **Spectrum of the cusp** `√λ e^{-λ|x|}`: `(1/√2π) √λ 2λ/(λ²+k²)`. -/
theorem spectrum_cusp {l : ℝ} (hl : 0 < l) (k : ℝ) :
    spectrum (fun x => ((√l * Real.exp (-l * |x|) : ℝ) : ℂ)) k =
      ((1 / √(2 * π) * (√l * (2 * l / (l ^ 2 + k ^ 2))) : ℝ) : ℂ) := by
  have key : ∀ k : ℝ, IntegrableOn (fun x : ℝ => Complex.exp (-(l + I * k) * x)) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), Complex.exp (-(l + I * k) * x) = 1 / (l + I * k) := fun k => by
    have hre : (-(l + I * k) : ℂ).re < 0 := by simp [hl]
    refine ⟨integrableOn_exp_mul_complex_Ioi hre 0, ?_⟩
    rw [integral_exp_mul_complex_Ioi hre]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [neg_div_neg_eq]
  set F : ℝ → ℂ := fun x => ((√l * Real.exp (-l * |x|) : ℝ) : ℂ) * Complex.exp (-(I * k * x))
    with hF
  have e1 : ∀ x ∈ Ioi (0 : ℝ), F x = (√l : ℝ) * Complex.exp (-(l + I * k) * x) := fun x hx => by
    simp only [hF]; rw [abs_of_pos hx]; push_cast; rw [mul_assoc, ← Complex.exp_add]; ring_nf
  have e2 : ∀ x ∈ Ioi (0 : ℝ), F (-x) = (√l : ℝ) * Complex.exp (-(l + I * ((-k : ℝ) : ℂ)) * x) :=
    fun x hx => by
      simp only [hF]; rw [abs_neg, abs_of_pos hx]; push_cast
      rw [mul_assoc, ← Complex.exp_add]; ring_nf
  have j : ∀ k : ℝ, IntegrableOn (fun x : ℝ => ((√l : ℝ) : ℂ) * Complex.exp (-(l + I * k) * x))
      (Ioi 0) := fun k => (key k).1.const_mul _
  have i1 : IntegrableOn F (Ioi 0) :=
    (j k).congr_fun (fun x hx => (e1 x hx).symm) measurableSet_Ioi
  have i2 : IntegrableOn (fun x => F (-x)) (Ioi 0) :=
    (j (-k)).congr_fun (fun x hx => (e2 x hx).symm) measurableSet_Ioi
  have i3 : IntegrableOn F (Iic 0) := by
    have h1 : IntegrableOn (fun x => F (-x)) (Ici 0) := (integrableOn_Ici_iff_integrableOn_Ioi).mpr i2
    have h2 : (fun x : ℝ => -x) ⁻¹' Iic 0 = Ici 0 := by ext x; simp
    rw [← h2] at h1
    exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mp h1
  have hsum : ∫ x, F x = (∫ x in Ioi (0 : ℝ), F (-x)) + ∫ x in Ioi (0 : ℝ), F x := by
    have a := integral_comp_neg_Ioi (0 : ℝ) F
    rw [neg_zero] at a
    rw [a]
    exact (intervalIntegral.integral_Iic_add_Ioi i3 i1).symm
  unfold spectrum
  change _ * ∫ x, F x = _
  rw [hsum, setIntegral_congr_fun measurableSet_Ioi e1, setIntegral_congr_fun measurableSet_Ioi e2,
    integral_const_mul, integral_const_mul, (key k).2, (key (-k)).2]
  have h1 : (l : ℂ) + I * k ≠ 0 := fun h => by simpa [hl.ne'] using congrArg Complex.re h
  have h2 : (l : ℂ) + I * ((-k : ℝ) : ℂ) ≠ 0 := fun h => by
    simpa [hl.ne'] using congrArg Complex.re h
  have h3 : ((l : ℂ) ^ 2 + (k : ℂ) ^ 2) ≠ 0 := by
    have : l ^ 2 + k ^ 2 ≠ 0 := by positivity
    exact_mod_cast this
  have h4 : ((l : ℂ) + I * k) * ((l : ℂ) + I * ((-k : ℝ) : ℂ)) = (l : ℂ) ^ 2 + (k : ℂ) ^ 2 := by
    push_cast; linear_combination (-(k : ℂ) ^ 2) * Complex.I_sq
  have h5 : 1 / ((l : ℂ) + I * ((-k : ℝ) : ℂ)) + 1 / ((l : ℂ) + I * k) =
      2 * l / ((l : ℂ) ^ 2 + (k : ℂ) ^ 2) := by
    rw [← h4]; field_simp; push_cast; ring
  push_cast at h5 ⊢
  linear_combination ((1 : ℂ) / (√(2 * π) : ℝ) * (√l : ℝ)) * h5

/-- `|φ(k)|² = 2λ³/(π(λ²+k²)²)`. -/
theorem norm_sq_spectrum_cusp {l : ℝ} (hl : 0 < l) (k : ℝ) :
    ‖spectrum (fun x => ((√l * Real.exp (-l * |x|) : ℝ) : ℂ)) k‖ ^ 2 =
      2 * l ^ 3 / (π * (l ^ 2 + k ^ 2) ^ 2) := by
  have hπ := Real.pi_pos
  rw [spectrum_cusp hl, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, div_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt hl.le]
  have : l ^ 2 + k ^ 2 ≠ 0 := by positivity
  field_simp

/-- **Weight near the centre**: `P(|k| < λ) = 1/2 + 1/π`. -/
theorem cusp_probability {l : ℝ} (hl : 0 < l) :
    ∫ k in (-l)..l, 2 * l ^ 3 / (π * (l ^ 2 + k ^ 2) ^ 2) = 1 / 2 + 1 / π := by
  have hπ := Real.pi_pos
  have hd : ∀ k ∈ uIcc (-l) l, HasDerivAt
      (fun k => (k * l / (l ^ 2 + k ^ 2) + Real.arctan (k / l)) / π)
      (2 * l ^ 3 / (π * (l ^ 2 + k ^ 2) ^ 2)) k := fun k _ => by
    have hne : l ^ 2 + k ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun k : ℝ => l ^ 2 + k ^ 2) (2 * k) k := by
      simpa using (hasDerivAt_pow 2 k).const_add (l ^ 2)
    have h2 : HasDerivAt (fun k : ℝ => k * l) l k := by simpa using (hasDerivAt_id k).mul_const l
    have h3 : HasDerivAt (fun k : ℝ => k / l) (1 / l) k := (hasDerivAt_id k).div_const l
    refine (((h2.div h1 hne).add h3.arctan).div_const π).congr_deriv ?_
    have h4 : 1 + (k / l) ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have hc : Continuous fun k : ℝ => 2 * l ^ 3 / (π * (l ^ 2 + k ^ 2) ^ 2) := by
    have h1 : Continuous fun k : ℝ => π * (l ^ 2 + k ^ 2) ^ 2 := by fun_prop
    exact continuous_const.div h1 fun k => (show π * (l ^ 2 + k ^ 2) ^ 2 ≠ 0 by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _), neg_div,
    div_self hl.ne', Real.arctan_neg, Real.arctan_one]
  field_simp; ring

/-! ## D. A finite lifetime -/

/-- **Energy amplitude of a decaying state.** For the amplitude `e^{-iE₀t/ħ} e^{-t/2T}`, `t > 0`,
whose probability decays as `e^{-t/T}`, `∫₀^∞ e^{iEt/ħ} a(t) dt = 1/(1/(2T) - i(E-E₀)/ħ)`. -/
theorem decay_amplitude (ħ E E₀ : ℝ) {T : ℝ} (hT : 0 < T) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (I * (E / ħ : ℝ) * t) *
      (Complex.exp (-(I * (E₀ / ħ : ℝ) * t)) * Complex.exp (-(t / (2 * T) : ℝ))) =
        1 / (((1 / (2 * T) : ℝ) : ℂ) - I * (((E - E₀) / ħ : ℝ) : ℂ)) := by
  have e : ∀ t : ℝ, Complex.exp (I * (E / ħ : ℝ) * t) *
      (Complex.exp (-(I * (E₀ / ħ : ℝ) * t)) * Complex.exp (-(t / (2 * T) : ℝ))) =
      Complex.exp (-(((1 / (2 * T) : ℝ) : ℂ) - I * (((E - E₀) / ħ : ℝ) : ℂ)) * t) := fun t => by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [e]
  have hre : (-(((1 / (2 * T) : ℝ) : ℂ) - I * (((E - E₀) / ħ : ℝ) : ℂ))).re < 0 := by
    rw [Complex.neg_re, Complex.sub_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im]
    simp only [neg_zero, sub_zero, neg_neg_iff_pos]; positivity
  rw [integral_exp_mul_complex_Ioi hre]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [neg_div_neg_eq]

/-- **The Lorentzian.** `|1/(1/(2T) - i(E-E₀)/ħ)|² = 1/((E-E₀)²/ħ² + 1/(4T²))`. -/
theorem lorentzian (ħ E E₀ T : ℝ) :
    ‖1 / (((1 / (2 * T) : ℝ) : ℂ) - I * (((E - E₀) / ħ : ℝ) : ℂ))‖ ^ 2 =
      1 / (((E - E₀) / ħ) ^ 2 + (1 / (2 * T)) ^ 2) := by
  rw [norm_div, div_pow, norm_one, one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  congr 1
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_mul_re, Complex.I_mul_im]
  ring

/-- **Full width at half maximum `ħ/T`**: the curve is at half its top value exactly when
`|E - E₀| = ħ/(2T)`. -/
theorem lorentzian_half_width {ħ T : ℝ} (hħ : 0 < ħ) (hT : 0 < T) (E E₀ : ℝ) :
    1 / (((E - E₀) / ħ) ^ 2 + (1 / (2 * T)) ^ 2) = 1 / 2 * (1 / (0 + (1 / (2 * T)) ^ 2)) ↔
      |E - E₀| = ħ / T / 2 := by
  have h1 : 0 < (1 / (2 * T)) ^ 2 := by positivity
  have h2 : 0 < ((E - E₀) / ħ) ^ 2 + (1 / (2 * T)) ^ 2 := by positivity
  have h3 : |E - E₀| = ħ / T / 2 ↔ (E - E₀) ^ 2 = (ħ / T / 2) ^ 2 := by
    rw [← sq_abs (E - E₀)]
    exact (pow_left_inj₀ (abs_nonneg _) (by positivity) two_ne_zero).symm
  rw [h3, zero_add]
  constructor
  · intro h
    have h4 : ((E - E₀) / ħ) ^ 2 = (1 / (2 * T)) ^ 2 := by
      rw [div_mul_div_comm, div_eq_div_iff h2.ne' (by positivity)] at h; linarith
    rw [div_pow, div_eq_iff (by positivity)] at h4
    rw [h4]; field_simp
  · intro h
    rw [div_pow, h]; field_simp; ring

end PhyslibQuantumMechanics.Spectrum
