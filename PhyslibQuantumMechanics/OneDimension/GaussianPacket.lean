/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import PhyslibQuantumMechanics.OneDimension.Spectrum

/-!
# The free Gaussian packet

## Overview

The packet with spread `s` and carrier `k₀` is
`ψ(x) = (2πs²)^{-1/4} e^{-x²/4s²} e^{ik₀x}`. Its spectrum is a Gaussian about `k₀`, and its free
evolution is known in closed form.

## Key results

* `integral_gaussian_density`, `gaussian_mean`, `gaussian_variance` : the normal density with
  parameters `X`, `σ` is normalised, with mean `X` and variance `σ²`.
* `gaussian_spread_of_exponent` : a density proportional to `e^{-b(x-X)²}` has variance `1/(2b)`.
* `spectrum_packet`, `norm_sq_spectrum` : the spectrum of the packet is
  `(2s²/π)^{1/4} e^{-s²(k-k₀)²}`; its square is the normal density with mean `k₀` and spread
  `1/(2s)`, so `Δx Δk = 1/2`.
* `packet_solves` : the explicit `Ψ(x,t)` solves `iħ ∂Ψ/∂t = -(ħ²/2m) ∂²Ψ/∂x²`, with
  `Ψ(x,0) = ψ(x)`.
* `norm_sq_packet` : `|Ψ(x,t)|²` is the normal density with mean `ħk₀t/m` and spread
  `s√(1+τ²)`, `τ = ħt/(2ms²)`.
* `norm_phase_spectrum`, `packet_product` : multiplying a spectral amplitude by a phase preserves its modulus.
  The product with the initial `Δk = 1/(2s)` grows as `√(1+τ²)/2`. Identifying the Fourier transform
  of the evolved packet with this phase evolution remains a separate step.

## Hypotheses

`s > 0`, `ħ` and `m` nonzero.
-/

namespace PhyslibQuantumMechanics.GaussianPacket

open MeasureTheory Real
open PhyslibQuantumMechanics.Spectrum (spectrum)

/-! ## A. The normal density -/

/-- The normal density with mean `X` and spread `σ`. -/
noncomputable def normal (X σ x : ℝ) : ℝ := 1 / (√(2 * π) * σ) * exp (-((x - X) ^ 2 / (2 * σ ^ 2)))

lemma integrable_pow_mul_gaussian {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable fun x : ℝ => x ^ n * exp (-b * x ^ 2) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hb (s := (n : ℝ))
    (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  simpa [rpow_natCast] using h

/-- `∫ x e^{-bx²} = 0`. -/
lemma integral_mul_gaussian (b : ℝ) : ∫ x : ℝ, x * exp (-b * x ^ 2) = 0 := by
  have h := integral_neg_eq_self (fun x : ℝ => x * exp (-b * x ^ 2)) volume
  simp only [neg_mul, even_two, Even.neg_pow, integral_neg] at h ⊢
  linarith

/-- `∫ x² e^{-bx²} = (1/2b) ∫ e^{-bx²}`. -/
lemma integral_sq_mul_gaussian {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * exp (-b * x ^ 2) = 1 / (2 * b) * √(π / b) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => x * exp (-b * x ^ 2))
      (exp (-b * x ^ 2) - 2 * b * (x ^ 2 * exp (-b * x ^ 2))) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => -b * x ^ 2) (-b * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (-b)
    exact ((hasDerivAt_id x).mul h1.exp).congr_deriv (by simp only [id]; ring)
  have i0 := integrable_exp_neg_mul_sq hb
  have i2 := integrable_pow_mul_gaussian hb 2
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd (i0.sub (i2.const_mul (2 * b)))
    (integrable_mul_exp_neg_mul_sq hb)
  rw [integral_sub i0 (i2.const_mul (2 * b)), integral_const_mul, integral_gaussian] at h
  have h2 : 2 * b ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, one_mul, eq_div_iff h2]; linarith

lemma normal_eq (X : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    normal X σ x = 1 / (√(2 * π) * σ) * exp (-(1 / (2 * σ ^ 2)) * (x - X) ^ 2) := by
  unfold normal; congr 2; field_simp

lemma sqrt_normal {σ : ℝ} (hσ : 0 < σ) : √(π / (1 / (2 * σ ^ 2))) = √(2 * π) * σ := by
  rw [show π / (1 / (2 * σ ^ 2)) = 2 * π * σ ^ 2 by field_simp,
    sqrt_mul (by positivity), sqrt_sq hσ.le]

/-- The normal density is normalised. -/
theorem integral_gaussian_density (X : ℝ) {σ : ℝ} (hσ : 0 < σ) : ∫ x, normal X σ x = 1 := by
  simp_rw [normal_eq X hσ.ne']
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => exp (-(1 / (2 * σ ^ 2)) * x ^ 2)) X,
    integral_gaussian, sqrt_normal hσ]
  have := pi_pos
  field_simp

lemma integrable_normal (X : ℝ) {σ : ℝ} (hσ : 0 < σ) : Integrable (normal X σ) := by
  have h := (integrable_exp_neg_mul_sq (show 0 < 1 / (2 * σ ^ 2) by positivity)).comp_sub_right X
  exact (h.const_mul (1 / (√(2 * π) * σ))).congr
    (Filter.Eventually.of_forall fun x => (normal_eq X hσ.ne' x).symm)

/-- The normal density has mean `X`. -/
theorem gaussian_mean (X : ℝ) {σ : ℝ} (hσ : 0 < σ) : ∫ x, x * normal X σ x = X := by
  have hb : 0 < 1 / (2 * σ ^ 2) := by positivity
  have h1 : Integrable fun x => (x - X) * normal X σ x := by
    have h := (integrable_mul_exp_neg_mul_sq hb).comp_sub_right X
    refine (h.const_mul (1 / (√(2 * π) * σ))).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only; rw [normal_eq X hσ.ne']; ring
  have h2 : ∫ x, (x - X) * normal X σ x = 0 := by
    have e : ∀ x, (x - X) * normal X σ x = 1 / (√(2 * π) * σ) *
        ((fun y => y * exp (-(1 / (2 * σ ^ 2)) * y ^ 2)) (x - X)) := fun x => by
      simp only; rw [normal_eq X hσ.ne']; ring
    simp_rw [e]
    rw [integral_const_mul, integral_sub_right_eq_self
      (fun y => y * exp (-(1 / (2 * σ ^ 2)) * y ^ 2)) X, integral_mul_gaussian, mul_zero]
  have e : ∀ x, x * normal X σ x = (x - X) * normal X σ x + X * normal X σ x := fun x => by ring
  simp_rw [e]
  rw [integral_add h1 ((integrable_normal X hσ).const_mul X), h2, integral_const_mul,
    integral_gaussian_density X hσ]; ring

/-- The normal density has variance `σ²`. -/
theorem gaussian_variance (X : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, (x - X) ^ 2 * normal X σ x = σ ^ 2 := by
  have hb : 0 < 1 / (2 * σ ^ 2) := by positivity
  have e : ∀ x, (x - X) ^ 2 * normal X σ x = 1 / (√(2 * π) * σ) *
      ((fun y => y ^ 2 * exp (-(1 / (2 * σ ^ 2)) * y ^ 2)) (x - X)) := fun x => by
    simp only; rw [normal_eq X hσ.ne']; ring
  simp_rw [e]
  rw [integral_const_mul, integral_sub_right_eq_self
    (fun y => y ^ 2 * exp (-(1 / (2 * σ ^ 2)) * y ^ 2)) X, integral_sq_mul_gaussian hb,
    sqrt_normal hσ]
  have := pi_pos
  field_simp

/-- **Reading a spread from an exponent.** A normal density proportional to `e^{-b(x-X)²}` has
`σ² = 1/(2b)`. -/
theorem gaussian_spread_of_exponent (X : ℝ) {b : ℝ} (hb : 0 < b) (x : ℝ) :
    normal X √(1 / (2 * b)) x = √(b / π) * exp (-b * (x - X) ^ 2) := by
  have h : √(1 / (2 * b)) ^ 2 = 1 / (2 * b) := sq_sqrt (by positivity)
  unfold normal
  rw [h, ← sqrt_mul (by positivity), one_div, ← sqrt_inv]
  have := pi_pos
  congr 2
  · field_simp
  · field_simp

/-- A density proportional to `e^{-8(x-3)²}` has spread `1/4`. -/
example : √(1 / (2 * 8 : ℝ)) = 1 / 4 := by
  rw [show (1 : ℝ) / (2 * 8) = (1 / 4) ^ 2 by norm_num, sqrt_sq (by norm_num)]

/-! ## B. The spectrum -/

/-- The real normalisation `(2πs²)^{-1/4}`. -/
noncomputable def amplitude (s : ℝ) : ℝ := √(1 / (√(2 * π) * s))

lemma amplitude_sq {s : ℝ} (hs : 0 < s) : amplitude s ^ 2 = 1 / (√(2 * π) * s) :=
  sq_sqrt (by positivity)

/-- The packet `ψ(x) = (2πs²)^{-1/4} e^{-x²/4s²} e^{ik₀x}`. -/
noncomputable def packet₀ (s k₀ x : ℝ) : ℂ :=
  amplitude s * Complex.exp (-(1 / (4 * s ^ 2) : ℝ) * x ^ 2 + Complex.I * k₀ * x)

/-- **The spectrum of a Gaussian packet** is a Gaussian about the carrier, `∝ e^{-s²(k-k₀)²}`. -/
theorem spectrum_packet {s : ℝ} (hs : 0 < s) (k₀ k : ℝ) :
    spectrum (packet₀ s k₀) k =
      ((amplitude s * (√2 * s) * exp (-(s ^ 2) * (k - k₀) ^ 2) : ℝ) : ℂ) := by
  have hb : 0 < (((1 / (4 * s ^ 2) : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]; positivity
  have h := fourierIntegral_gaussian hb ((k₀ - k : ℝ) : ℂ)
  have e : ∀ x : ℝ, packet₀ s k₀ x * Complex.exp (-(Complex.I * k * x)) =
      amplitude s * (Complex.exp (Complex.I * ((k₀ - k : ℝ) : ℂ) * x) *
        Complex.exp (-((1 / (4 * s ^ 2) : ℝ) : ℂ) * x ^ 2)) := fun x => by
    rw [packet₀, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hc : ((π : ℂ) / ((1 / (4 * s ^ 2) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = ((√π * (2 * s) : ℝ) : ℂ) := by
    have h1 : (π : ℂ) / ((1 / (4 * s ^ 2) : ℝ) : ℂ) = ((π * (2 * s) ^ 2 : ℝ) : ℂ) := by
      have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      push_cast; field_simp; ring
    have h2 : √(π * (2 * s) ^ 2) = √π * (2 * s) := by
      rw [sqrt_mul pi_pos.le, sqrt_sq (by positivity)]
    rw [h1, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← sqrt_eq_rpow, h2]
  have he : Complex.exp (-((k₀ - k : ℝ) : ℂ) ^ 2 / (4 * ((1 / (4 * s ^ 2) : ℝ) : ℂ))) =
      ((exp (-(s ^ 2) * (k - k₀) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    push_cast; field_simp; ring
  rw [Spectrum.spectrum]
  simp_rw [e]
  rw [integral_const_mul, h, hc, he]
  have h2 : √(2 * π) = √2 * √π := sqrt_mul (by norm_num) π
  have h3 : 1 / √(2 * π) * (√π * (2 * s)) = √2 * s := by
    have h4 : √2 * √2 = (2 : ℝ) := mul_self_sqrt (by norm_num)
    have h5 : √2 ≠ (0 : ℝ) := by positivity
    have h6 : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
    rw [h2]; field_simp; linear_combination -h4
  rw [← h3]; push_cast; ring

/-- **The weight of the spectrum** is the normal density with mean `k₀` and spread `1/(2s)`. -/
theorem norm_sq_spectrum {s : ℝ} (hs : 0 < s) (k₀ k : ℝ) :
    ‖spectrum (packet₀ s k₀) k‖ ^ 2 = normal k₀ (1 / (2 * s)) k := by
  rw [spectrum_packet hs, Complex.norm_real, norm_eq_abs, sq_abs, mul_pow, mul_pow, mul_pow,
    amplitude_sq hs, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← exp_nat_mul, normal]
  have := pi_pos
  congr 1
  · field_simp
  · congr 1; push_cast; field_simp

/-- **A Gaussian packet has the smallest product**, `Δx Δk = 1/2`. -/
theorem packet_product_initial {s : ℝ} (hs : 0 < s) : s * (1 / (2 * s)) = 1 / 2 := by
  field_simp

/-! ## C. Free evolution -/

/-- `D(t) = s² + iħt/(2m) = s²(1 + iτ)`. -/
noncomputable def width (ħ m s t : ℝ) : ℂ := (s ^ 2 : ℝ) + Complex.I * (ħ * t / (2 * m) : ℝ)

/-- The free evolution of the packet,
`Ψ = (2πs²)^{-1/4} (D/s²)^{-1/2} exp(-(x-vt)²/4D + ik₀x - iħk₀²t/2m)` with `v = ħk₀/m`. -/
noncomputable def packet (ħ m s k₀ x t : ℝ) : ℂ :=
  amplitude s * Complex.exp (-(1 / 2) * Complex.log (width ħ m s t / (s ^ 2 : ℝ)) -
    ((x - ħ * k₀ / m * t : ℝ) : ℂ) ^ 2 / (4 * width ħ m s t) + Complex.I * k₀ * x -
      Complex.I * (ħ * k₀ ^ 2 / (2 * m) * t : ℝ))

lemma width_re (ħ m s t : ℝ) : (width ħ m s t).re = s ^ 2 := by
  rw [width, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero,
    add_zero]

lemma width_im (ħ m s t : ℝ) : (width ħ m s t).im = ħ * t / (2 * m) := by
  rw [width, Complex.add_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re, zero_add]

lemma width_ne_zero {s : ℝ} (hs : 0 < s) (ħ m t : ℝ) : width ħ m s t ≠ 0 := fun h => by
  have := congrArg Complex.re h
  rw [width_re, Complex.zero_re] at this
  exact (pow_pos hs 2).ne' this

/-- At `t = 0` the packet is `packet₀`. -/
theorem packet_zero {s : ℝ} (hs : 0 < s) (ħ m k₀ x : ℝ) :
    packet ħ m s k₀ x 0 = packet₀ s k₀ x := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h : width ħ m s 0 = ((s ^ 2 : ℝ) : ℂ) := by simp [width]
  rw [packet, packet₀, h, div_self (by exact_mod_cast (pow_pos hs 2).ne'), Complex.log_one]
  congr 2; push_cast; simp only [mul_zero, sub_zero]; field_simp; ring

/-- **The packet solves the free equation**: `∂ₜΨ = (iħ/2m) ∂ₓ²Ψ`, with the two `x` derivatives
given explicitly. -/
theorem packet_solves {ħ m s : ℝ} (hm : m ≠ 0) (hs : 0 < s) (k₀ x t : ℝ) :
    ∃ Ψ₁ Ψ₂ : ℝ → ℂ, (∀ y, HasDerivAt (fun y => packet ħ m s k₀ y t) (Ψ₁ y) y) ∧
      (∀ y, HasDerivAt Ψ₁ (Ψ₂ y) y) ∧
      HasDerivAt (fun u => packet ħ m s k₀ x u) (Complex.I * ħ / (2 * m) * Ψ₂ x) t := by
  have hD := width_ne_zero hs ħ m t
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  -- the logarithmic slope
  set g : ℝ → ℂ := fun y => -((y - ħ * k₀ / m * t : ℝ) : ℂ) / (2 * width ħ m s t) + Complex.I * k₀
    with hg
  have dlin : ∀ y : ℝ, HasDerivAt (fun y : ℝ => ((y - ħ * k₀ / m * t : ℝ) : ℂ)) 1 y := fun y => by
    simpa using ((hasDerivAt_id y).sub_const (ħ * k₀ / m * t)).ofReal_comp
  have dg : ∀ y, HasDerivAt g (-1 / (2 * width ħ m s t)) y := fun y =>
    (((dlin y).neg).div_const (2 * width ħ m s t)).add_const _
  have d1 : ∀ y, HasDerivAt (fun y => packet ħ m s k₀ y t) (g y * packet ħ m s k₀ y t) y :=
    fun y => by
      have h1 : HasDerivAt (fun y : ℝ => ((y - ħ * k₀ / m * t : ℝ) : ℂ) ^ 2 / (4 * width ħ m s t))
          (2 * ((y - ħ * k₀ / m * t : ℝ) : ℂ) / (4 * width ħ m s t)) y :=
        (((dlin y).pow 2).div_const (4 * width ħ m s t)).congr_deriv (by simp)
      have h2 : HasDerivAt (fun y : ℝ => Complex.I * k₀ * (y : ℂ)) (Complex.I * k₀) y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (Complex.I * k₀)
      have h3 := (((h1.const_sub (-(1 / 2) * Complex.log (width ħ m s t / (s ^ 2 : ℝ)))).add
        h2).sub_const (Complex.I * (ħ * k₀ ^ 2 / (2 * m) * t : ℝ))).cexp.const_mul
          (amplitude s : ℂ)
      refine h3.congr_deriv ?_
      simp only [packet, hg, Pi.add_apply]
      generalize Complex.exp _ = X
      push_cast; field_simp; ring
  refine ⟨fun y => g y * packet ħ m s k₀ y t,
    fun y => (-1 / (2 * width ħ m s t) + g y ^ 2) * packet ħ m s k₀ y t, d1,
    fun y => ((dg y).mul (d1 y)).congr_deriv (by ring), ?_⟩
  -- the derivative in time
  have dD : HasDerivAt (fun u => width ħ m s u) (Complex.I * (ħ / (2 * m) : ℝ)) t := by
    have : HasDerivAt (fun u : ℝ => ħ * u / (2 * m)) (ħ / (2 * m)) t := by
      simpa using ((hasDerivAt_id t).const_mul ħ).div_const (2 * m)
    exact ((this.ofReal_comp).const_mul Complex.I).const_add _
  have hslit : width ħ m s t / ((s ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane := by
    left
    rw [Complex.div_ofReal_re, width_re, div_self (pow_pos hs 2).ne']; exact one_pos
  have dlog := (dD.div_const ((s ^ 2 : ℝ) : ℂ)).clog_real hslit
  have dx : HasDerivAt (fun u : ℝ => ((x - ħ * k₀ / m * u : ℝ) : ℂ)) (-(ħ * k₀ / m : ℝ) : ℂ) t := by
    have : HasDerivAt (fun u : ℝ => x - ħ * k₀ / m * u) (-(ħ * k₀ / m)) t := by
      simpa using ((hasDerivAt_id t).const_mul (ħ * k₀ / m)).const_sub x
    simpa using this.ofReal_comp
  have dx2 : HasDerivAt (fun u : ℝ => ((x - ħ * k₀ / m * u : ℝ) : ℂ) ^ 2)
      (2 * ((x - ħ * k₀ / m * t : ℝ) : ℂ) * (-(ħ * k₀ / m : ℝ) : ℂ)) t :=
    (dx.pow 2).congr_deriv (by simp)
  have dq := dx2.div (dD.const_mul 4) (mul_ne_zero (by norm_num) hD)
  have dp : HasDerivAt (fun u : ℝ => Complex.I * ((ħ * k₀ ^ 2 / (2 * m) * u : ℝ) : ℂ))
      (Complex.I * (ħ * k₀ ^ 2 / (2 * m) : ℝ)) t := by
    have : HasDerivAt (fun u : ℝ => ħ * k₀ ^ 2 / (2 * m) * u) (ħ * k₀ ^ 2 / (2 * m)) t := by
      simpa using (hasDerivAt_id t).const_mul (ħ * k₀ ^ 2 / (2 * m))
    exact this.ofReal_comp.const_mul Complex.I
  have h := ((((dlog.const_mul (-(1 / 2) : ℂ)).sub dq).add_const (Complex.I * k₀ * x)).sub
    dp).cexp.const_mul (amplitude s : ℂ)
  refine h.congr_deriv ?_
  simp only [packet, hg, Pi.sub_apply, Pi.div_apply]
  generalize Complex.exp _ = X
  generalize width ħ m s t = D at *
  generalize Complex.log (D / ((s ^ 2 : ℝ) : ℂ)) = ℓ
  push_cast
  field_simp
  ring_nf
  simp only [Complex.I_sq, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
  ring

/-- The spread at time `t`: `s√(1+τ²)` with `τ = ħt/(2ms²)`. -/
noncomputable def spreadAt (ħ m s t : ℝ) : ℝ := s * √(1 + (ħ * t / (2 * m * s ^ 2)) ^ 2)

lemma spreadAt_pos {s : ℝ} (hs : 0 < s) (ħ m t : ℝ) : 0 < spreadAt ħ m s t :=
  mul_pos hs (sqrt_pos.mpr (by positivity))

lemma normSq_width {m s : ℝ} (hm : m ≠ 0) (hs : 0 < s) (ħ t : ℝ) :
    Complex.normSq (width ħ m s t) = s ^ 2 * spreadAt ħ m s t ^ 2 := by
  rw [Complex.normSq_apply, width_re, width_im, spreadAt, mul_pow, sq_sqrt (by positivity)]
  field_simp

/-- **The spreading packet.** `|Ψ(x,t)|²` is the normal density with mean `ħk₀t/m` and spread
`s√(1+τ²)`. -/
theorem norm_sq_packet {ħ m s : ℝ} (hm : m ≠ 0) (hs : 0 < s) (k₀ x t : ℝ) :
    ‖packet ħ m s k₀ x t‖ ^ 2 = normal (ħ * k₀ / m * t) (spreadAt ħ m s t) x := by
  have hD := width_ne_zero hs ħ m t
  have hσ := spreadAt_pos hs ħ m t
  have hN := normSq_width hm hs ħ t
  have hNpos : 0 < Complex.normSq (width ħ m s t) := Complex.normSq_pos.mpr hD
  set y := x - ħ * k₀ / m * t with hy
  -- the real part of the exponent
  have hlog : (Complex.log (width ħ m s t / (s ^ 2 : ℝ))).re = log (spreadAt ħ m s t / s) := by
    rw [Complex.log_re, norm_div, Complex.norm_real, norm_eq_abs, abs_of_pos (pow_pos hs 2)]
    congr 1
    have h1 : ‖width ħ m s t‖ = s * spreadAt ħ m s t := by
      rw [← sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, hN, ← mul_pow,
        sqrt_sq (by positivity)]
    rw [h1]; field_simp
  have hquad : (((y : ℂ)) ^ 2 / (4 * width ħ m s t)).re = y ^ 2 / (4 * spreadAt ħ m s t ^ 2) := by
    have h1 : ((y : ℂ)) ^ 2 / (4 * width ħ m s t) = ((y ^ 2 / 4 : ℝ) : ℂ) * (width ħ m s t)⁻¹ := by
      push_cast; field_simp
    rw [h1, Complex.re_ofReal_mul, Complex.inv_re, width_re, hN]
    field_simp
  have hre : (-(1 / 2) * Complex.log (width ħ m s t / (s ^ 2 : ℝ)) -
      ((y : ℝ) : ℂ) ^ 2 / (4 * width ħ m s t) + Complex.I * k₀ * x -
        Complex.I * (ħ * k₀ ^ 2 / (2 * m) * t : ℝ)).re =
      -(1 / 2) * log (spreadAt ħ m s t / s) - y ^ 2 / (4 * spreadAt ħ m s t ^ 2) := by
    have e1 : (-(1 / 2) * Complex.log (width ħ m s t / (s ^ 2 : ℝ)) : ℂ) =
        ((-(1 / 2) : ℝ) : ℂ) * Complex.log (width ħ m s t / (s ^ 2 : ℝ)) := by push_cast; rfl
    have e2 : (Complex.I * k₀ * x : ℂ) = Complex.I * ((k₀ * x : ℝ) : ℂ) := by push_cast; ring
    rw [Complex.sub_re, Complex.add_re, Complex.sub_re, e1, Complex.re_ofReal_mul, hlog, hquad, e2,
      Complex.I_mul_re, Complex.I_mul_re, Complex.ofReal_im, Complex.ofReal_im]
    ring
  rw [packet, ← hy, norm_mul, mul_pow, Complex.norm_real, norm_eq_abs, sq_abs, amplitude_sq hs,
    Complex.norm_exp, hre, ← exp_nat_mul, normal, ← hy]
  have e3 : ((2 : ℕ) : ℝ) * (-(1 / 2) * log (spreadAt ħ m s t / s) -
      y ^ 2 / (4 * spreadAt ħ m s t ^ 2)) =
      -log (spreadAt ħ m s t / s) + -(y ^ 2 / (2 * spreadAt ħ m s t ^ 2)) := by
    push_cast; field_simp; ring
  rw [e3, exp_add, exp_neg, exp_log (by positivity)]
  have := pi_pos
  field_simp

/-- **Mean and spread of the free packet**: total one, mean `ħk₀t/m`, variance `s²(1+τ²)`. -/
theorem packet_moments {ħ m s : ℝ} (hm : m ≠ 0) (hs : 0 < s) (k₀ t : ℝ) :
    ∫ x, ‖packet ħ m s k₀ x t‖ ^ 2 = 1 ∧
    ∫ x, x * ‖packet ħ m s k₀ x t‖ ^ 2 = ħ * k₀ / m * t ∧
    ∫ x, (x - ħ * k₀ / m * t) ^ 2 * ‖packet ħ m s k₀ x t‖ ^ 2 =
      s ^ 2 * (1 + (ħ * t / (2 * m * s ^ 2)) ^ 2) := by
  have hσ := spreadAt_pos hs ħ m t
  simp_rw [norm_sq_packet hm hs]
  refine ⟨integral_gaussian_density _ hσ, gaussian_mean _ hσ, ?_⟩
  rw [gaussian_variance _ hσ, spreadAt, mul_pow, sq_sqrt (by positivity)]

/-- A spectral amplitude multiplied by a unit phase keeps its modulus. -/
theorem norm_phase_spectrum (φ : ℂ) (ω t : ℝ) :
    ‖φ * Complex.exp (-(Complex.I * ((ω * t : ℝ) : ℂ)))‖ = ‖φ‖ := by
  rw [norm_mul, show -(Complex.I * ((ω * t : ℝ) : ℂ)) = ((-(ω * t) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The product of the time-dependent position spread and the initial momentum wave-number spread grows as `√(1+τ²)/2`. -/
theorem packet_product {s : ℝ} (hs : 0 < s) (ħ m t : ℝ) :
    spreadAt ħ m s t * (1 / (2 * s)) = √(1 + (ħ * t / (2 * m * s ^ 2)) ^ 2) / 2 := by
  unfold spreadAt; field_simp

end PhyslibQuantumMechanics.GaussianPacket
