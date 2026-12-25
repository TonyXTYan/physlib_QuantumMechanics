/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Physlib.QuantumMechanics.HarmonicOscillator.OneDimension.Eigenfunction

/-!
# Mehler's formula: the harmonic oscillator in thermal equilibrium

## Overview

The sum of `tⁿ ψₙ(x) ψₙ(y)` over all levels of a harmonic oscillator is a Gaussian:

  `∑ₙ tⁿ ψₙ(x) ψₙ(y) = exp(-((1-t)/(1+t) (x+y)² + (1+t)/(1-t) (x-y)²)/4ξ²)/(ξ √(π(1-t²)))`

for `|t| < 1`. With `t = e^{-βħω}` this is the density matrix of a particle in a harmonic trap at
temperature `1/β`. Read the other way it is the Schmidt decomposition of a Gaussian of two variables.

The proof writes each Hermite polynomial as the mean of `(2(x + iu))ⁿ` over a Gaussian `e^{-u²}`, so
the sum over `n` becomes an exponential series under the integral.

## Key results

* `integral_hermite` : `Hₙ(x) = (1/√π) ∫ (2(x + iu))ⁿ e^{-u²} du`.
* `hasSum_generating` : `∑ Hₙ(y) zⁿ/n! = e^{2yz - z²}` for complex `z`.
* `hasSum_hermite` : `∑ (t/2)ⁿ/n! Hₙ(x) Hₙ(y) = e^{(2xyt - t²(x²+y²))/(1-t²)}/√(1-t²)`.
* `hasSum_hermiteWave` : **Mehler's formula** for the normalised Hermite functions of any length `ξ`,
  which are orthonormal, `integral_hermiteWave_mul`; `hasSum_mehler` : the same for the levels of
  Physlib's harmonic oscillator.
* `mehler_self`, `mehler_ratio` : the density, and
  `K(x, y)/√(K(x, x)K(y, y)) = e^{-(x-y)² t/((1-t²)ξ²)}`: the coherence between two points depends only
  on their distance.
-/

namespace PhyslibQuantumMechanics.Oscillator

open MeasureTheory QuantumMechanics.OneDimension Constants Polynomial Complex
open scoped ComplexConjugate Nat

/-! ## A. Gaussian integrals -/

/-- `e^{s|u| - cu²}` can be integrated for `c > 0`. -/
lemma integrable_exp_abs {c : ℝ} (hc : 0 < c) (s : ℝ) :
    Integrable fun u : ℝ => Real.exp (s * |u| - c * u ^ 2) := by
  have key : ∀ s : ℝ, Integrable fun u : ℝ => Real.exp (s * u - c * u ^ 2) := fun s => by
    have h := (integrable_cexp_quadratic (b := (c : ℂ)) (by simpa using hc) (s : ℂ) 0).norm
    refine h.congr (Filter.Eventually.of_forall fun u => ?_)
    have e : -(c : ℂ) * (u : ℂ) ^ 2 + s * u + 0 = ((s * u - c * u ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    simp only
    rw [e, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine ((key s).add (key (-s))).mono' (by fun_prop) (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply]
  rcases abs_cases u with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · linarith [Real.exp_pos (-s * u - c * u ^ 2)]
  · rw [show s * -u = -s * u by ring]
    linarith [Real.exp_pos (s * u - c * u ^ 2)]

/-- `∫ e^{s|u| - u²} du ≤ 2√π e^{s²/4}`. -/
lemma integral_exp_abs_le (s : ℝ) :
    ∫ u : ℝ, Real.exp (s * |u| - 1 * u ^ 2) ≤ 2 * √Real.pi * Real.exp (s ^ 2 / 4) := by
  have key : ∀ s : ℝ, Integrable (fun u : ℝ => Real.exp (s * u - 1 * u ^ 2)) ∧
      ∫ u : ℝ, Real.exp (s * u - 1 * u ^ 2) = √Real.pi * Real.exp (s ^ 2 / 4) := fun s => by
    have e : ∀ u : ℝ, Real.exp (s * u - 1 * u ^ 2) =
        Real.exp (-1 * (u - s / 2) ^ 2) * Real.exp (s ^ 2 / 4) := fun u => by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : Integrable fun u : ℝ => Real.exp (-1 * (u - s / 2) ^ 2) :=
      (integrable_exp_neg_mul_sq one_pos).comp_sub_right (s / 2)
    refine ⟨(h1.mul_const _).congr (Filter.Eventually.of_forall fun u => (e u).symm), ?_⟩
    simp_rw [e]
    rw [integral_mul_const, integral_sub_right_eq_self fun u : ℝ => Real.exp (-1 * u ^ 2),
      integral_gaussian, div_one]
  obtain ⟨i1, h1⟩ := key s
  obtain ⟨i2, h2⟩ := key (-s)
  have h3 : ∫ u : ℝ, Real.exp (s * |u| - 1 * u ^ 2) ≤
      ∫ u : ℝ, (Real.exp (s * u - 1 * u ^ 2) + Real.exp (-s * u - 1 * u ^ 2)) := by
    refine integral_mono (integrable_exp_abs one_pos s) (i1.add i2) fun u => ?_
    simp only
    rcases abs_cases u with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · linarith [Real.exp_pos (-s * u - 1 * u ^ 2)]
    · rw [show s * -u = -s * u by ring]
      linarith [Real.exp_pos (s * u - 1 * u ^ 2)]
  rw [integral_add i1 i2, h1, h2, neg_sq] at h3
  linarith

/-! ## B. Hermite polynomials as Gaussian means -/

/-- The integrand `(2(x + iu))ⁿ e^{-u²}`. -/
noncomputable def hermiteKernel (n : ℕ) (x u : ℝ) : ℂ :=
  (2 * ((x : ℂ) + u * I)) ^ n * ((Real.exp (-u ^ 2) : ℝ) : ℂ)

lemma norm_base_le (x u : ℝ) : ‖2 * ((x : ℂ) + u * I)‖ ≤ 2 * (|x| + |u|) := by
  rw [norm_mul, Complex.norm_ofNat]
  gcongr
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]

lemma continuous_hermiteKernel (n : ℕ) (x : ℝ) : Continuous (hermiteKernel n x) := by
  unfold hermiteKernel; fun_prop

/-- `yⁿ/n! ≤ e^y` for `y ≥ 0`. -/
lemma pow_div_factorial_le {y : ℝ} (hy : 0 ≤ y) (n : ℕ) : y ^ n / (n ! : ℕ) ≤ Real.exp y :=
  Real.pow_div_factorial_le_exp y hy n

/-- Partial sums of the exponential series. -/
lemma sum_exp_le {y : ℝ} (hy : 0 ≤ y) (T : Finset ℕ) : ∑ n ∈ T, y ^ n / (n ! : ℕ) ≤ Real.exp y := by
  rw [Real.exp_eq_exp_ℝ, congrFun NormedSpace.exp_eq_tsum_div y]
  exact (Real.summable_pow_div_factorial y).sum_le_tsum _ fun n _ => by positivity

lemma tsum_cexp (w : ℂ) : ∑' n : ℕ, w ^ n / (n ! : ℕ) = cexp w := by
  rw [Complex.exp_eq_exp_ℂ, congrFun NormedSpace.exp_eq_tsum_div w]

lemma integrable_hermiteKernel (n : ℕ) (x : ℝ) : Integrable (hermiteKernel n x) := by
  have h := (integrable_exp_abs one_pos 2).const_mul ((n ! : ℕ) * Real.exp (2 * |x|))
  refine h.mono' (continuous_hermiteKernel n x).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  rw [hermiteKernel, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 := pow_div_factorial_le (by positivity : 0 ≤ 2 * (|x| + |u|)) n
  rw [div_le_iff₀ (by positivity)] at h1
  calc _ ≤ (2 * (|x| + |u|)) ^ n * Real.exp (-u ^ 2) := by
        gcongr; exact norm_base_le x u
    _ ≤ Real.exp (2 * (|x| + |u|)) * (n ! : ℕ) * Real.exp (-u ^ 2) := by gcongr
    _ = _ := by
        rw [show 2 * (|x| + |u|) = 2 * |x| + 2 * |u| by ring, Real.exp_add,
          show 2 * |u| - 1 * u ^ 2 = 2 * |u| + -u ^ 2 by ring, Real.exp_add]
        ring

/-- `∫ 2iu (2(x + iu))ⁿ e^{-u²} du = -2n ∫ (2(x + iu))ⁿ⁻¹ e^{-u²} du`, by parts. -/
lemma integral_hermiteKernel_succ (n : ℕ) (x : ℝ) : ∫ u, hermiteKernel (n + 1) x u =
    2 * x * (∫ u, hermiteKernel n x u) - 2 * n * ∫ u, hermiteKernel (n - 1) x u := by
  have hd : ∀ u : ℝ, HasDerivAt (hermiteKernel n x)
      (2 * n * I * hermiteKernel (n - 1) x u +
        I * (hermiteKernel (n + 1) x u - 2 * x * hermiteKernel n x u)) u := fun u => by
    have h1 : HasDerivAt (fun u : ℝ => 2 * ((x : ℂ) + u * I)) (2 * (1 * I)) u :=
      (((hasDerivAt_id u).ofReal_comp.mul_const I).const_add (x : ℂ)).const_mul 2
    have h2 : HasDerivAt (fun u : ℝ => ((Real.exp (-u ^ 2) : ℝ) : ℂ))
        ((Real.exp (-u ^ 2) * (-(2 * u)) : ℝ) : ℂ) u := by
      have h3 : HasDerivAt (fun u : ℝ => -u ^ 2) (-(2 * u)) u := by
        simpa using (hasDerivAt_pow 2 u).fun_neg
      exact h3.exp.ofReal_comp
    refine ((h1.pow n).mul h2).congr_deriv ?_
    simp only [hermiteKernel, Pi.pow_apply]
    push_cast
    rw [pow_succ _ n]
    linear_combination (-(2 * (x + u * I)) ^ n * 2 * u * Complex.exp (-(u : ℂ) ^ 2)) * I_sq
  have i1 : Integrable fun u => 2 * n * I * hermiteKernel (n - 1) x u :=
    (integrable_hermiteKernel (n - 1) x).const_mul _
  have i2 : Integrable fun u => 2 * x * hermiteKernel n x u :=
    (integrable_hermiteKernel n x).const_mul _
  have i3 : Integrable fun u => I * (hermiteKernel (n + 1) x u - 2 * x * hermiteKernel n x u) :=
    ((integrable_hermiteKernel (n + 1) x).sub i2).const_mul _
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hd (i1.add i3) (integrable_hermiteKernel n x)
  rw [integral_add i1 i3, integral_const_mul, integral_const_mul,
    integral_sub (integrable_hermiteKernel (n + 1) x) i2, integral_const_mul] at h0
  refine mul_left_cancel₀ I_ne_zero ?_
  linear_combination h0

/-- **A Hermite polynomial is a Gaussian mean**: `√π Hₙ(x) = ∫ (2(x + iu))ⁿ e^{-u²} du`. -/
theorem integral_hermite (n : ℕ) (x : ℝ) :
    ∫ u, hermiteKernel n x u = ((√Real.pi * physHermite n x : ℝ) : ℂ) := by
  have h0 : ∫ u, hermiteKernel 0 x u = ((√Real.pi * physHermite 0 x : ℝ) : ℂ) := by
    simp only [hermiteKernel, pow_zero, one_mul]
    rw [integral_complex_ofReal]
    have := integral_gaussian 1
    rw [div_one] at this
    simp only [neg_mul, one_mul] at this
    rw [this]; simp
  have key : ∀ n, ∫ u, hermiteKernel n x u = ((√Real.pi * physHermite n x : ℝ) : ℂ) ∧
      ∫ u, hermiteKernel (n + 1) x u = ((√Real.pi * physHermite (n + 1) x : ℝ) : ℂ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨h0, ?_⟩
      rw [integral_hermiteKernel_succ, h0, physHermite_succ_apply']
      push_cast; ring
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [integral_hermiteKernel_succ, ih.2, Nat.add_sub_cancel, ih.1,
        physHermite_succ_apply' (n + 1), Nat.add_sub_cancel]
      push_cast; ring
  exact (key n).1

/-! ## C. The generating function -/

/-- **The generating function of the Hermite polynomials**, for complex `z`. -/
theorem hasSum_generating (y : ℝ) (z : ℂ) : HasSum (fun n : ℕ =>
    ((physHermite n y : ℝ) : ℂ) * (z ^ n / (n ! : ℕ))) (cexp (2 * y * z - z ^ 2)) := by
  have hint : ∀ n : ℕ, Integrable fun u => z ^ n / (n ! : ℕ) * hermiteKernel n y u := fun n =>
    (integrable_hermiteKernel n y).const_mul _
  have hb : ∀ (n : ℕ) (u : ℝ), ‖z ^ n / (n ! : ℕ) * hermiteKernel n y u‖ ≤
      (2 * ‖z‖ * (|y| + |u|)) ^ n / (n ! : ℕ) * Real.exp (-u ^ 2) := fun n u => by
    rw [hermiteKernel, norm_mul, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_base_le y u) n
    calc _ ≤ ‖z‖ ^ n / (n ! : ℕ) * ((2 * (|y| + |u|)) ^ n * Real.exp (-u ^ 2)) := by gcongr
      _ = _ := by rw [show 2 * ‖z‖ * (|y| + |u|) = ‖z‖ * (2 * (|y| + |u|)) by ring, mul_pow ‖z‖]; ring
  have hB := ((integrable_exp_abs one_pos (2 * ‖z‖)).const_mul (Real.exp (2 * ‖z‖ * |y|)))
  have hs : Summable fun n : ℕ => ∫ u, ‖z ^ n / (n ! : ℕ) * hermiteKernel n y u‖ := by
    refine summable_of_sum_le (c := ∫ u : ℝ, Real.exp (2 * ‖z‖ * |y|) *
      Real.exp (2 * ‖z‖ * |u| - 1 * u ^ 2)) (fun n => integral_nonneg fun u => norm_nonneg _)
      fun T => ?_
    rw [← integral_finsetSum _ fun n _ => (hint n).norm]
    refine integral_mono (integrable_finsetSum _ fun n _ => (hint n).norm) hB fun u => ?_
    simp only
    calc ∑ n ∈ T, ‖z ^ n / (n ! : ℕ) * hermiteKernel n y u‖
        ≤ ∑ n ∈ T, (2 * ‖z‖ * (|y| + |u|)) ^ n / (n ! : ℕ) * Real.exp (-u ^ 2) :=
          Finset.sum_le_sum fun n _ => hb n u
      _ = (∑ n ∈ T, (2 * ‖z‖ * (|y| + |u|)) ^ n / (n ! : ℕ)) * Real.exp (-u ^ 2) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ Real.exp (2 * ‖z‖ * (|y| + |u|)) * Real.exp (-u ^ 2) := by
          gcongr
          exact sum_exp_le (by positivity) T
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h := hasSum_integral_of_summable_integral_norm hint hs
  have e1 : ∀ u : ℝ, ∑' n : ℕ, z ^ n / (n ! : ℕ) * hermiteKernel n y u =
      cexp (-1 * (u : ℂ) ^ 2 + 2 * z * I * u + 2 * y * z) := fun u => by
    have e : ∀ n : ℕ, z ^ n / (n ! : ℕ) * hermiteKernel n y u =
        (z * (2 * (y + u * I))) ^ n / (n ! : ℕ) * ((Real.exp (-u ^ 2) : ℝ) : ℂ) := fun n => by
      rw [hermiteKernel, mul_pow z]; ring
    rw [tsum_congr e, tsum_mul_right, tsum_cexp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [e1, integral_const_mul, integral_hermite] at h
  rw [integral_cexp_quadratic (by simp)] at h
  have hπ : ((√Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have e2 : ((Real.pi : ℂ) / -(-1)) ^ (1 / 2 : ℂ) = ((√Real.pi : ℝ) : ℂ) := by
    rw [neg_neg, div_one, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]; norm_num
  rw [e2] at h
  have h2 := h.mul_left ((√Real.pi : ℝ) : ℂ)⁻¹
  rw [← mul_assoc, inv_mul_cancel₀ hπ, one_mul] at h2
  convert h2 using 1
  · funext n
    push_cast; field_simp
  · congr 1
    linear_combination (-z ^ 2) * I_sq

/-- The same series with absolute values: `∑ |Hₙ(y)| sⁿ/n! ≤ 2 e^{2s|y| + s²}`. -/
lemma sum_abs_hermite_le (y : ℝ) {s : ℝ} (hs : 0 ≤ s) (T : Finset ℕ) :
    ∑ n ∈ T, |physHermite n y| * (s ^ n / (n ! : ℕ)) ≤ 2 * Real.exp (2 * s * |y| + s ^ 2) := by
  have hπ : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have h1 : ∀ n, |physHermite n y| = (√Real.pi)⁻¹ * ‖∫ u, hermiteKernel n y u‖ := fun n => by
    rw [integral_hermite, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hπ]
    field_simp
  have h2 : ∀ n, |physHermite n y| * (s ^ n / (n ! : ℕ)) ≤
      (√Real.pi)⁻¹ * ∫ u, s ^ n / (n ! : ℕ) * ‖hermiteKernel n y u‖ := fun n => by
    rw [h1, integral_const_mul]
    have := norm_integral_le_integral_norm (μ := volume) (hermiteKernel n y)
    have h3 : 0 ≤ s ^ n / (n ! : ℕ) := by positivity
    calc _ = (√Real.pi)⁻¹ * (s ^ n / (n ! : ℕ) * ‖∫ u, hermiteKernel n y u‖) := by ring
      _ ≤ _ := by gcongr
  refine (Finset.sum_le_sum fun n _ => h2 n).trans ?_
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun n _ =>
    (integrable_hermiteKernel n y).norm.const_mul _]
  have h4 : ∫ u, ∑ n ∈ T, s ^ n / (n ! : ℕ) * ‖hermiteKernel n y u‖ ≤
      ∫ u : ℝ, Real.exp (2 * s * |y|) * Real.exp (2 * s * |u| - 1 * u ^ 2) := by
    refine integral_mono (integrable_finsetSum _ fun n _ =>
      (integrable_hermiteKernel n y).norm.const_mul _)
      ((integrable_exp_abs one_pos (2 * s)).const_mul _) fun u => ?_
    simp only
    calc ∑ n ∈ T, s ^ n / (n ! : ℕ) * ‖hermiteKernel n y u‖
        ≤ ∑ n ∈ T, (2 * s * (|y| + |u|)) ^ n / (n ! : ℕ) * Real.exp (-u ^ 2) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [hermiteKernel, norm_mul, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          have h5 := pow_le_pow_left₀ (norm_nonneg _) (norm_base_le y u) n
          calc _ ≤ s ^ n / (n ! : ℕ) * ((2 * (|y| + |u|)) ^ n * Real.exp (-u ^ 2)) := by gcongr
            _ = _ := by rw [show 2 * s * (|y| + |u|) = s * (2 * (|y| + |u|)) by ring, mul_pow s]; ring
      _ = (∑ n ∈ T, (2 * s * (|y| + |u|)) ^ n / (n ! : ℕ)) * Real.exp (-u ^ 2) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ Real.exp (2 * s * (|y| + |u|)) * Real.exp (-u ^ 2) := by
          gcongr
          exact sum_exp_le (by positivity) T
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [integral_const_mul] at h4
  have h5 := integral_exp_abs_le (2 * s)
  calc _ ≤ (√Real.pi)⁻¹ * (Real.exp (2 * s * |y|) *
        (2 * √Real.pi * Real.exp ((2 * s) ^ 2 / 4))) := by
        gcongr
        exact h4.trans (by gcongr)
    _ = 2 * (Real.exp (2 * s * |y|) * Real.exp ((2 * s) ^ 2 / 4)) := by field_simp
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-! ## D. Mehler's formula -/

/-- **Mehler's formula for the Hermite polynomials.** -/
theorem hasSum_hermite {t : ℝ} (ht : |t| < 1) (x y : ℝ) :
    HasSum (fun n : ℕ => (t / 2) ^ n / (n ! : ℕ) * (physHermite n x * physHermite n y))
      ((√(1 - t ^ 2))⁻¹ * Real.exp ((2 * x * y * t - t ^ 2 * (x ^ 2 + y ^ 2)) / (1 - t ^ 2))) := by
  have ht2 : 0 < 1 - t ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one t).2 ht; linarith
  set F : ℕ → ℝ → ℂ := fun n u =>
    ((physHermite n y * ((t / 2) ^ n / (n ! : ℕ)) : ℝ) : ℂ) * hermiteKernel n x u with hF
  have hint : ∀ n, Integrable (F n) := fun n => (integrable_hermiteKernel n x).const_mul _
  -- the bound
  have hb : ∀ (T : Finset ℕ) (u : ℝ), ∑ n ∈ T, ‖F n u‖ ≤
      2 * Real.exp (2 * |t| * |x| * |y| + t ^ 2 * x ^ 2) *
        Real.exp ((2 * |t| * |y| + 2 * t ^ 2 * |x|) * |u| - (1 - t ^ 2) * u ^ 2) := fun T u => by
    calc ∑ n ∈ T, ‖F n u‖ ≤ ∑ n ∈ T, |physHermite n y| *
          ((|t| * (|x| + |u|)) ^ n / (n ! : ℕ)) * Real.exp (-u ^ 2) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [hF]
          simp only
          rw [hermiteKernel, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
            abs_div, Nat.abs_cast, abs_two]
          have h5 := pow_le_pow_left₀ (norm_nonneg _) (norm_base_le x u) n
          calc _ ≤ |physHermite n y| * ((|t| / 2) ^ n / (n ! : ℕ)) *
                ((2 * (|x| + |u|)) ^ n * Real.exp (-u ^ 2)) := by gcongr
            _ = _ := by
              rw [show |t| * (|x| + |u|) = |t| / 2 * (2 * (|x| + |u|)) by ring, mul_pow (|t| / 2)]; ring
      _ = (∑ n ∈ T, |physHermite n y| * ((|t| * (|x| + |u|)) ^ n / (n ! : ℕ))) *
          Real.exp (-u ^ 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * Real.exp (2 * (|t| * (|x| + |u|)) * |y| + (|t| * (|x| + |u|)) ^ 2) *
          Real.exp (-u ^ 2) := by
          gcongr; exact sum_abs_hermite_le y (by positivity) T
      _ = _ := by
          rw [mul_assoc 2 (Real.exp _), mul_assoc 2 (Real.exp _), ← Real.exp_add, ← Real.exp_add]
          congr 2
          have h1 := sq_abs t
          have h2 := sq_abs x
          have h3 := sq_abs u
          linear_combination (|x| + |u|) ^ 2 * h1 + t ^ 2 * h2 + t ^ 2 * h3
  have hs : Summable fun n : ℕ => ∫ u, ‖F n u‖ := by
    refine summable_of_sum_le (c := ∫ u : ℝ, 2 * Real.exp (2 * |t| * |x| * |y| + t ^ 2 * x ^ 2) *
      Real.exp ((2 * |t| * |y| + 2 * t ^ 2 * |x|) * |u| - (1 - t ^ 2) * u ^ 2))
      (fun n => integral_nonneg fun u => norm_nonneg _) fun T => ?_
    rw [← integral_finsetSum _ fun n _ => (hint n).norm]
    exact integral_mono (integrable_finsetSum _ fun n _ => (hint n).norm)
      ((integrable_exp_abs ht2 _).const_mul _) fun u => hb T u
  have h := hasSum_integral_of_summable_integral_norm hint hs
  have e1 : ∀ u : ℝ, ∑' n : ℕ, F n u = cexp (((-(1 - t ^ 2) : ℝ) : ℂ) * (u : ℂ) ^ 2 +
      2 * t * (y - t * x) * I * u + (2 * x * y * t - t ^ 2 * x ^ 2)) := fun u => by
    have e : ∀ n : ℕ, F n u = ((physHermite n y : ℝ) : ℂ) *
        ((t * (x + u * I)) ^ n / (n ! : ℕ)) * ((Real.exp (-u ^ 2) : ℝ) : ℂ) := fun n => by
      rw [hF]
      simp only [hermiteKernel]
      rw [show (t : ℂ) * (x + u * I) = t / 2 * (2 * (x + u * I)) by ring, mul_pow (t / 2 : ℂ)]
      push_cast; ring
    rw [tsum_congr e, tsum_mul_right, (hasSum_generating y _).tsum_eq, Complex.ofReal_exp,
      ← Complex.exp_add]
    congr 1; push_cast
    linear_combination (-(t : ℂ) ^ 2 * u ^ 2) * I_sq
  simp_rw [e1] at h
  rw [integral_cexp_quadratic (by rw [Complex.ofReal_re]; linarith)] at h
  simp_rw [hF, integral_const_mul, integral_hermite] at h
  have hπ : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have e2 : ((Real.pi : ℂ) / -((-(1 - t ^ 2) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((√Real.pi * (√(1 - t ^ 2))⁻¹ : ℝ) : ℂ) := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul Real.pi_pos.le, ← div_eq_mul_inv, Real.sqrt_eq_rpow,
      Complex.ofReal_cpow (by positivity)]
    push_cast; rw [neg_neg]
  have hne : (1 - (t : ℂ) ^ 2) ≠ 0 := by exact_mod_cast ht2.ne'
  have e3 : (2 * x * y * t - t ^ 2 * x ^ 2 - (2 * t * (y - t * x) * I) ^ 2 /
      (4 * ((-(1 - t ^ 2) : ℝ) : ℂ)) : ℂ) =
        (((2 * x * y * t - t ^ 2 * (x ^ 2 + y ^ 2)) / (1 - t ^ 2) : ℝ) : ℂ) := by
    rw [mul_pow, I_sq]
    push_cast
    field_simp
    ring
  rw [e2, e3, ← Complex.ofReal_exp, ← Complex.ofReal_mul] at h
  have h2 : HasSum (fun n : ℕ => physHermite n y * ((t / 2) ^ n / (n ! : ℕ)) *
      (√Real.pi * physHermite n x)) (√Real.pi * (√(1 - t ^ 2))⁻¹ *
        Real.exp ((2 * x * y * t - t ^ 2 * (x ^ 2 + y ^ 2)) / (1 - t ^ 2))) := by
    rw [← Complex.hasSum_ofReal]
    refine h.congr_fun fun n => ?_
    push_cast; ring
  have h3 := h2.mul_left (√Real.pi)⁻¹
  convert h3 using 1
  · funext n; field_simp
  · field_simp

/-- **Mehler's kernel**: the Gaussian that the sum over all levels gives, for a trap of length `ξ`. -/
noncomputable def mehler (ξ t x y : ℝ) : ℝ := (ξ * √(Real.pi * (1 - t ^ 2)))⁻¹ *
  Real.exp (-((1 - t) / (1 + t) * (x + y) ^ 2 + (1 + t) / (1 - t) * (x - y) ^ 2) / (4 * ξ ^ 2))

/-- The Hermite functions of length `ξ`: `ψₙ(x) = Hₙ(x/ξ) e^{-x²/2ξ²}/√(2ⁿ n! √π ξ)`. -/
noncomputable def hermiteWave (ξ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  1 / √(2 ^ n * (n ! : ℕ)) * (1 / √(√Real.pi * ξ)) * physHermite n (x / ξ) *
    Real.exp (-x ^ 2 / (2 * ξ ^ 2))

/-- **Mehler's formula** for the Hermite functions of any length `ξ`. -/
theorem hasSum_hermiteWave {ξ : ℝ} (hξ : 0 < ξ) {t : ℝ} (ht : |t| < 1) (x y : ℝ) :
    HasSum (fun n : ℕ => t ^ n * (hermiteWave ξ n x * hermiteWave ξ n y)) (mehler ξ t x y) := by
  have hπ : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have ht2 : 0 < 1 - t ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one t).2 ht; linarith
  obtain ⟨ha, hb⟩ := abs_lt.1 ht
  have h1 : 1 + t ≠ 0 := by linarith
  have h2 : 1 - t ≠ 0 := by linarith
  have h := (hasSum_hermite ht (x / ξ) (y / ξ)).mul_left
    ((√Real.pi * ξ)⁻¹ * Real.exp (-x ^ 2 / (2 * ξ ^ 2)) * Real.exp (-y ^ 2 / (2 * ξ ^ 2)))
  convert h using 1
  · funext n
    have e1 : √(2 ^ n * (n ! : ℕ)) * √(2 ^ n * (n ! : ℕ)) = 2 ^ n * (n ! : ℕ) :=
      Real.mul_self_sqrt (by positivity)
    have e2 : √(√Real.pi * ξ) * √(√Real.pi * ξ) = √Real.pi * ξ :=
      Real.mul_self_sqrt (by positivity)
    have e3 : 1 / √(2 ^ n * (n ! : ℕ)) * (1 / √(2 ^ n * (n ! : ℕ))) = (2 ^ n * (n ! : ℕ) : ℝ)⁻¹ := by
      rw [div_mul_div_comm, e1, one_mul, one_div]
    have e4 : 1 / √(√Real.pi * ξ) * (1 / √(√Real.pi * ξ)) = (√Real.pi * ξ)⁻¹ := by
      rw [div_mul_div_comm, e2, one_mul, one_div]
    calc t ^ n * (hermiteWave ξ n x * hermiteWave ξ n y)
        = t ^ n * (1 / √(2 ^ n * (n ! : ℕ)) * (1 / √(2 ^ n * (n ! : ℕ)))) *
          (1 / √(√Real.pi * ξ) * (1 / √(√Real.pi * ξ))) *
          (physHermite n (x / ξ) * physHermite n (y / ξ)) *
          (Real.exp (-x ^ 2 / (2 * ξ ^ 2)) * Real.exp (-y ^ 2 / (2 * ξ ^ 2))) := by
          rw [hermiteWave, hermiteWave]; ring
      _ = _ := by rw [e3, e4, div_pow, mul_inv]; ring
  · rw [mehler, Real.sqrt_mul Real.pi_pos.le]
    have e5 : -((1 - t) / (1 + t) * (x + y) ^ 2 + (1 + t) / (1 - t) * (x - y) ^ 2) /
        (4 * ξ ^ 2) = -x ^ 2 / (2 * ξ ^ 2) + -y ^ 2 / (2 * ξ ^ 2) +
          (2 * (x / ξ) * (y / ξ) * t - t ^ 2 * ((x / ξ) ^ 2 + (y / ξ) ^ 2)) /
            (1 - t ^ 2) := by
      have h3 : 1 - t ^ 2 ≠ 0 := ht2.ne'
      have h4 : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
      rw [h4]
      field_simp
      ring
    rw [e5, Real.exp_add, Real.exp_add, mul_inv, mul_inv, mul_inv]
    ring

variable (Q : HarmonicOscillator)

/-- The levels of Physlib's harmonic oscillator are the Hermite functions of length `ξ = √(ħ/mω)`. -/
lemma eigenfunction_eq_hermiteWave (n : ℕ) (x : ℝ) :
    Q.eigenfunction n x = ((hermiteWave Q.ξ n x : ℝ) : ℂ) := by
  rw [HarmonicOscillator.eigenfunction, hermiteWave]; push_cast; rfl

/-- **Mehler's formula**: `∑ₙ tⁿ ψ̄ₙ(x) ψₙ(y)` over all levels of the harmonic oscillator is a
Gaussian. For `t = e^{-βħω}` this is the density matrix at temperature `1/β`, times the partition
sum. -/
theorem hasSum_mehler {t : ℝ} (ht : |t| < 1) (x y : ℝ) :
    HasSum (fun n : ℕ => ((t ^ n : ℝ) : ℂ) * (conj (Q.eigenfunction n x) * Q.eigenfunction n y))
      ((mehler Q.ξ t x y : ℝ) : ℂ) := by
  simp_rw [eigenfunction_eq_hermiteWave, Complex.conj_ofReal, ← Complex.ofReal_mul]
  exact Complex.hasSum_ofReal.2 (hasSum_hermiteWave Q.ξ_pos ht x y)

/-- The Hermite functions of one length are orthonormal. -/
theorem integral_hermiteWave_mul {ξ : ℝ} (hξ : 0 < ξ) (n k : ℕ) :
    ∫ x, hermiteWave ξ n x * hermiteWave ξ k x = if n = k then 1 else 0 := by
  let Q : HarmonicOscillator := ⟨1, ℏ / ξ ^ 2, div_pos ℏ_pos (by positivity), one_pos⟩
  have e : Q.ξ = ξ := by
    rw [HarmonicOscillator.ξ]
    change √(ℏ / (1 * (ℏ / ξ ^ 2))) = ξ
    have := ℏ_ne_zero
    rw [one_mul, div_div_cancel₀ this, Real.sqrt_sq hξ.le]
  have h := orthonormal_iff_ite.1 Q.eigenfunction_orthonormal n k
  rw [HilbertSpace.inner_mk_mk] at h
  simp_rw [eigenfunction_eq_hermiteWave, e, Complex.conj_ofReal, ← Complex.ofReal_mul] at h
  rw [integral_complex_ofReal] at h
  split_ifs at h ⊢ <;> exact_mod_cast h

/-! ## E. Density and coherence -/

lemma mehler_pos {ξ t : ℝ} (hξ : 0 < ξ) (ht : |t| < 1) (x y : ℝ) : 0 < mehler ξ t x y := by
  have ht2 : 0 < 1 - t ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one t).2 ht; linarith
  have := Real.pi_pos
  unfold mehler; positivity

/-- The density `K(x, x) = e^{-x²(1-t)/((1+t)ξ²)}/(ξ√(π(1-t²)))`. -/
theorem mehler_self (ξ : ℝ) {t : ℝ} (ht : |t| < 1) (x : ℝ) :
    mehler ξ t x x = (ξ * √(Real.pi * (1 - t ^ 2)))⁻¹ *
      Real.exp (-((1 - t) / (1 + t) * x ^ 2) / ξ ^ 2) := by
  have h1 : 1 + t ≠ 0 := by linarith [(abs_lt.1 ht).1]
  rw [mehler]
  congr 2
  rcases eq_or_ne ξ 0 with rfl | h
  · simp
  · have h2 : 1 - t ≠ 0 := by linarith [(abs_lt.1 ht).2]
    field_simp; ring

/-- **The coherence between two points depends only on their distance**:
`K(x, y) = √(K(x, x) K(y, y)) e^{-(x-y)² t/((1-t²)ξ²)}`. -/
theorem mehler_ratio {ξ t : ℝ} (hξ : 0 < ξ) (ht : |t| < 1) (x y : ℝ) :
    mehler ξ t x y / √(mehler ξ t x x * mehler ξ t y y) =
      Real.exp (-(t / (1 - t ^ 2) * (x - y) ^ 2) / ξ ^ 2) := by
  have h0 := mul_pos (mehler_pos hξ ht x x) (mehler_pos hξ ht y y)
  rw [div_eq_iff (Real.sqrt_pos.2 h0).ne', ← Real.sqrt_sq (Real.exp_pos
    (-(t / (1 - t ^ 2) * (x - y) ^ 2) / ξ ^ 2)).le, ← Real.sqrt_mul (sq_nonneg _)]
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (mehler_pos hξ ht x y).le]
  have ht2 : 0 < 1 - t ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one t).2 ht; linarith
  obtain ⟨ha, hb⟩ := abs_lt.1 ht
  have h1 : 1 + t ≠ 0 := by linarith
  have h2 : 1 - t ≠ 0 := by linarith
  have h3 : 1 - t ^ 2 ≠ 0 := ht2.ne'
  rw [mehler_self ξ ht, mehler_self ξ ht, mehler]
  have e : Real.exp (-((1 - t) / (1 + t) * (x + y) ^ 2 + (1 + t) / (1 - t) * (x - y) ^ 2) /
      (4 * ξ ^ 2)) * Real.exp (-((1 - t) / (1 + t) * (x + y) ^ 2 +
        (1 + t) / (1 - t) * (x - y) ^ 2) / (4 * ξ ^ 2)) =
      Real.exp (-(t / (1 - t ^ 2) * (x - y) ^ 2) / ξ ^ 2) ^ 2 *
        (Real.exp (-((1 - t) / (1 + t) * x ^ 2) / ξ ^ 2) *
          Real.exp (-((1 - t) / (1 + t) * y ^ 2) / ξ ^ 2)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    have h4 : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
    rw [h4]
    push_cast
    field_simp
    ring
  linear_combination -(ξ * √(Real.pi * (1 - t ^ 2)))⁻¹ ^ 2 * e

end PhyslibQuantumMechanics.Oscillator
