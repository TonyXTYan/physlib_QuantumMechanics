/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Means and spreads of simple shapes

## Overview

Normalisation, mean and spread of the densities `|ψ|²` that are used as first examples: a flat
density, an arc, a triangle, a cusp and a power.

## Key results

* `uniform_mean`, `uniform_variance`, `uniform_spread` : a flat density on `[0, L]` has mean `L/2`
  and spread `L/√12`.
* `arc_*` : `(√3/2) √(1-x²)` on `[-1, 1]` is normalised, has variance `1/5` and
  `P(-d, d) = (3/2)(d - d³/3)`.
* `triangle_*` : a triangular amplitude on `[0, 1]` with its apex at `a` has probability `a` to the
  left of the apex and mean `1/4 + a/2`.
* `cusp_*` : `√λ e^{-λ|x|}` is normalised, has mean zero and spread `1/(√2 λ)`.
* `power_*` : a density proportional to `p²` on `[0, b]` has `|A|² = 3/b³` and variance `3b²/80`.
* `mean_quadratic_force` : for `F(x) = -3x²`, `⟨F⟩ - F(⟨x⟩) = -3(Δx)²`.
-/

namespace PhyslibQuantumMechanics.SimpleShapes

open MeasureTheory Set
open scoped ComplexConjugate

/-! ## A. Flat density -/

/-- A flat density on `[0, L]` has mean `L/2`. -/
theorem uniform_mean {L : ℝ} (hL : L ≠ 0) : ∫ x in (0 : ℝ)..L, x * (1 / L) = L / 2 := by
  rw [intervalIntegral.integral_mul_const, integral_id]; field_simp; ring

/-- A flat density on `[0, L]` has variance `L²/12`. -/
theorem uniform_variance {L : ℝ} (hL : L ≠ 0) :
    ∫ x in (0 : ℝ)..L, (x - L / 2) ^ 2 * (1 / L) = L ^ 2 / 12 := by
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_sub_right (fun x => x ^ 2), integral_pow]
  push_cast; field_simp; ring

/-- Its spread is `L/√12`. -/
theorem uniform_spread {L : ℝ} (hL : 0 < L) :
    √(∫ x in (0 : ℝ)..L, (x - L / 2) ^ 2 * (1 / L)) = L / √12 := by
  rw [uniform_variance hL.ne', Real.sqrt_div (sq_nonneg L), Real.sqrt_sq hL.le]

/-! ## B. An arc -/

/-- The density of `(√3/2) √(1-x²)` is `(3/4)(1-x²)`. -/
lemma arc_density {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (√3 / 2 * √(1 - x ^ 2)) ^ 2 = 3 / 4 * (1 - x ^ 2) := by
  have h : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt h]; norm_num

lemma arc_upTo (d : ℝ) : ∫ x in (-d)..d, 3 / 4 * (1 - x ^ 2) = 3 / 2 * (d - d ^ 3 / 3) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _) ((continuous_pow 2).intervalIntegrable _ _),
    integral_pow]
  simp; ring

/-- The arc is normalised by `A = √3/2`. -/
theorem arc_normalised : ∫ x in (-1 : ℝ)..1, (√3 / 2 * √(1 - x ^ 2)) ^ 2 = 1 := by
  rw [intervalIntegral.integral_congr fun x hx => arc_density (by
    rwa [uIcc_of_le (by norm_num)] at hx), arc_upTo]
  norm_num

/-- The arc has `P(-d, d) = (3/2)(d - d³/3)` for `0 ≤ d ≤ 1`. -/
theorem arc_probability {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) :
    ∫ x in (-d)..d, (√3 / 2 * √(1 - x ^ 2)) ^ 2 = 3 / 2 * (d - d ^ 3 / 3) := by
  rw [intervalIntegral.integral_congr fun x hx => arc_density (by
    rw [uIcc_of_le (by linarith)] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩), arc_upTo]

/-- The arc has variance `1/5` (its mean is zero by symmetry). -/
theorem arc_variance : ∫ x in (-1 : ℝ)..1, x ^ 2 * (√3 / 2 * √(1 - x ^ 2)) ^ 2 = 1 / 5 := by
  have h : ∫ x in (-1 : ℝ)..1, x ^ 2 * (√3 / 2 * √(1 - x ^ 2)) ^ 2 =
      ∫ x in (-1 : ℝ)..1, 3 / 4 * (x ^ 2 - x ^ 4) :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le (by norm_num)] at hx
      rw [arc_density hx]; ring
  rw [h, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    ((continuous_pow 2).intervalIntegrable _ _) ((continuous_pow 4).intervalIntegrable _ _),
    integral_pow, integral_pow]
  norm_num

/-! ## C. A triangle with its apex at `a` -/

/-- The rising side `√3 x/a` on `[0, a]`: probability, first and second moments. -/
theorem triangle_left {a : ℝ} (ha : a ≠ 0) :
    ∫ x in (0 : ℝ)..a, (√3 * (x / a)) ^ 2 = a ∧
    ∫ x in (0 : ℝ)..a, x * (√3 * (x / a)) ^ 2 = 3 / 4 * a ^ 2 ∧
    ∫ x in (0 : ℝ)..a, x ^ 2 * (√3 * (x / a)) ^ 2 = 3 / 5 * a ^ 3 := by
  have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e : ∀ x : ℝ, (√3 * (x / a)) ^ 2 = 3 / a ^ 2 * x ^ 2 := fun x => by
    rw [mul_pow, h3, div_pow]; ring
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [e]; rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast; field_simp; ring
  · have : ∀ x : ℝ, x * (√3 * (x / a)) ^ 2 = 3 / a ^ 2 * x ^ 3 := fun x => by rw [e]; ring
    simp_rw [this]; rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast; field_simp; ring
  · have : ∀ x : ℝ, x ^ 2 * (√3 * (x / a)) ^ 2 = 3 / a ^ 2 * x ^ 4 := fun x => by rw [e]; ring
    simp_rw [this]; rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast; field_simp; ring

/-- The falling side `√3 (1-x)/(1-a)` on `[a, 1]`: probability, first and second moments. -/
theorem triangle_right {a : ℝ} (ha : a ≠ 1) :
    ∫ x in a..1, (√3 * ((1 - x) / (1 - a))) ^ 2 = 1 - a ∧
    ∫ x in a..1, x * (√3 * ((1 - x) / (1 - a))) ^ 2 = (1 - a) - 3 / 4 * (1 - a) ^ 2 ∧
    ∫ x in a..1, x ^ 2 * (√3 * ((1 - x) / (1 - a))) ^ 2 =
      (1 - a) - 3 / 2 * (1 - a) ^ 2 + 3 / 5 * (1 - a) ^ 3 := by
  have hc : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm
  obtain ⟨h0, h1, h2⟩ := triangle_left hc
  -- reflect: `y = 1 - x`
  have r : ∀ g : ℝ → ℝ, ∫ x in a..1, g (1 - x) = ∫ y in (0 : ℝ)..(1 - a), g y := fun g => by
    rw [intervalIntegral.integral_comp_sub_left g 1, sub_self]
  have i : ∀ n : ℕ, IntervalIntegrable (fun y : ℝ => y ^ n * (√3 * (y / (1 - a))) ^ 2)
      volume 0 (1 - a) := fun n => Continuous.intervalIntegrable (by fun_prop) _ _
  have i0 : IntervalIntegrable (fun y : ℝ => (√3 * (y / (1 - a))) ^ 2) volume 0 (1 - a) := by
    simpa using i 0
  have i1 : IntervalIntegrable (fun y : ℝ => y * (√3 * (y / (1 - a))) ^ 2) volume 0 (1 - a) := by
    simpa using i 1
  refine ⟨?_, ?_, ?_⟩
  · rw [r fun y => (√3 * (y / (1 - a))) ^ 2, h0]
  · refine Eq.trans (intervalIntegral.integral_congr fun x _ => ?_)
      ((r (fun y => (√3 * (y / (1 - a))) ^ 2 - y * (√3 * (y / (1 - a))) ^ 2)).trans ?_)
    · ring
    · rw [intervalIntegral.integral_sub i0 i1, h0, h1]
  · refine Eq.trans (intervalIntegral.integral_congr fun x _ => ?_)
      ((r (fun y => (√3 * (y / (1 - a))) ^ 2 - 2 * (y * (√3 * (y / (1 - a))) ^ 2) +
      y ^ 2 * (√3 * (y / (1 - a))) ^ 2)).trans ?_)
    · ring
    · rw [intervalIntegral.integral_add (i0.sub (i1.const_mul 2)) (i 2),
        intervalIntegral.integral_sub i0 (i1.const_mul 2), intervalIntegral.integral_const_mul, h0,
        h1, h2]
      ring

/-- **The triangle**: total probability one, probability `a` to the left of the apex, mean
`1/4 + a/2`, and second moment `(1 + 2a + 3a²)/10`. -/
theorem triangle_moments {a : ℝ} (h0 : a ≠ 0) (h1 : a ≠ 1) :
    (∫ x in (0 : ℝ)..a, (√3 * (x / a)) ^ 2) +
      (∫ x in a..1, (√3 * ((1 - x) / (1 - a))) ^ 2) = 1 ∧
    (∫ x in (0 : ℝ)..a, x * (√3 * (x / a)) ^ 2) +
      (∫ x in a..1, x * (√3 * ((1 - x) / (1 - a))) ^ 2) = 1 / 4 + a / 2 ∧
    (∫ x in (0 : ℝ)..a, x ^ 2 * (√3 * (x / a)) ^ 2) +
      (∫ x in a..1, x ^ 2 * (√3 * ((1 - x) / (1 - a))) ^ 2) = (1 + 2 * a + 3 * a ^ 2) / 10 := by
  obtain ⟨l0, l1, l2⟩ := triangle_left h0
  obtain ⟨r0, r1, r2⟩ := triangle_right h1
  refine ⟨by rw [l0, r0]; ring, by rw [l1, r1]; ring, by rw [l2, r2]; ring⟩

/-! ## D. A cusp -/

lemma integrableOn_pow_mul_exp {c : ℝ} (hc : 0 < c) (n : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ n * Real.exp (-c * x)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1) (b := c)
    (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith) one_pos hc
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  simp [Real.rpow_natCast]

/-- `∫₀^∞ e^{-cx} dx = 1/c`. -/
lemma integral_exp_half {c : ℝ} (hc : 0 < c) : ∫ x in Ioi (0 : ℝ), Real.exp (-c * x) = 1 / c := by
  rw [integral_exp_mul_Ioi (by linarith : -c < 0)]; simp

/-- `∫₀^∞ x² e^{-cx} dx = 2/c³`. -/
lemma integral_sq_mul_exp_half {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-c * x) = 2 / c ^ 3 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := c) (by norm_num) hc
  have h2 : ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-c * x) =
      ∫ t in Ioi (0 : ℝ), t ^ ((3 : ℝ) - 1) * Real.exp (-(c * t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ => by
      rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, neg_mul]
  rw [h2, h, show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
    show ((2 : ℕ) : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
  field_simp; norm_num [Nat.factorial]

/-- The density of the cusp `√λ e^{-λ|x|}`. -/
lemma cusp_density {l : ℝ} (hl : 0 < l) (x : ℝ) :
    (√l * Real.exp (-l * |x|)) ^ 2 = l * Real.exp (-(2 * l) * |x|) := by
  rw [mul_pow, Real.sq_sqrt hl.le, ← Real.exp_nat_mul]; congr 2; push_cast; ring

/-- **The cusp is normalised**, `∫ λ e^{-2λ|x|} = 1`. -/
theorem cusp_normalised {l : ℝ} (hl : 0 < l) : ∫ x, (√l * Real.exp (-l * |x|)) ^ 2 = 1 := by
  simp_rw [cusp_density hl]
  rw [integral_comp_abs (f := fun x => l * Real.exp (-(2 * l) * x)), integral_const_mul,
    integral_exp_half (by positivity)]
  field_simp

/-- The mean position of the cusp is zero. -/
theorem cusp_mean (l : ℝ) : ∫ x, x * (√l * Real.exp (-l * |x|)) ^ 2 = 0 := by
  have h := integral_neg_eq_self (fun x : ℝ => x * (√l * Real.exp (-l * |x|)) ^ 2) volume
  simp only [abs_neg, neg_mul, integral_neg] at h ⊢
  linarith

/-- **The spread of the cusp**: `⟨x²⟩ = 1/(2λ²)`, so `Δx = 1/(√2 λ)`. -/
theorem cusp_variance {l : ℝ} (hl : 0 < l) :
    ∫ x, x ^ 2 * (√l * Real.exp (-l * |x|)) ^ 2 = 1 / (2 * l ^ 2) := by
  have e : ∀ x : ℝ, x ^ 2 * (√l * Real.exp (-l * |x|)) ^ 2 =
      (fun y => l * (y ^ 2 * Real.exp (-(2 * l) * y))) |x| := fun x => by
    simp only [cusp_density hl, sq_abs]; ring
  simp_rw [e]
  rw [integral_comp_abs (f := fun y => l * (y ^ 2 * Real.exp (-(2 * l) * y))), integral_const_mul,
    integral_sq_mul_exp_half (by positivity)]
  field_simp

/-- `√(1/(2λ²)) = 1/(√2 λ)`. -/
theorem cusp_spread {l : ℝ} (hl : 0 < l) : √(1 / (2 * l ^ 2)) = 1 / (√2 * l) := by
  rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num), Real.sqrt_sq hl.le, Real.sqrt_one]

/-! ## E. A power -/

/-- The amplitude `A p e^{-ip}` on `[0, b]` is normalised by `|A|² = 3/b³`. The phase plays no
part. -/
theorem power_normalised {b : ℝ} (hb : b ≠ 0) (A : ℂ) (hA : Complex.normSq A = 3 / b ^ 3) :
    ∫ p in (0 : ℝ)..b, Complex.normSq (A * p * Complex.exp (((-p : ℝ) : ℂ) * Complex.I)) = 1 := by
  have h : ∀ p : ℝ, Complex.normSq (A * p * Complex.exp (((-p : ℝ) : ℂ) * Complex.I)) =
      3 / b ^ 3 * p ^ 2 := fun p => by
    rw [Complex.normSq_mul, Complex.normSq_mul, hA, Complex.normSq_ofReal,
      Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, integral_pow]; push_cast; field_simp; ring

/-- For the density `3p²/b³` on `[0, b]`: mean `3b/4` and variance `3b²/80`. -/
theorem power_moments {b : ℝ} (hb : b ≠ 0) :
    ∫ p in (0 : ℝ)..b, p * (3 / b ^ 3 * p ^ 2) = 3 / 4 * b ∧
    (∫ p in (0 : ℝ)..b, p ^ 2 * (3 / b ^ 3 * p ^ 2)) - (3 / 4 * b) ^ 2 = 3 * b ^ 2 / 80 := by
  have e1 : ∀ p : ℝ, p * (3 / b ^ 3 * p ^ 2) = 3 / b ^ 3 * p ^ 3 := fun p => by ring
  have e2 : ∀ p : ℝ, p ^ 2 * (3 / b ^ 3 * p ^ 2) = 3 / b ^ 3 * p ^ 4 := fun p => by ring
  constructor
  · simp_rw [e1]; rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast; field_simp; ring
  · simp_rw [e2]; rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast; field_simp; ring

/-! ## F. A force that is not linear -/

/-- **The mean force is not the force at the mean.** For `F(x) = -3x²` and a normalised density `ρ`
with mean `X`, `⟨F⟩ - F(X) = -3 ∫ (x-X)² ρ`. -/
theorem mean_quadratic_force {ρ : ℝ → ℝ} {X : ℝ} (h0 : Integrable ρ)
    (h1 : Integrable fun x => x * ρ x) (h2 : Integrable fun x => x ^ 2 * ρ x)
    (hn : ∫ x, ρ x = 1) (hX : ∫ x, x * ρ x = X) :
    (∫ x, -3 * x ^ 2 * ρ x) - (-3 * X ^ 2) = -3 * ∫ x, (x - X) ^ 2 * ρ x := by
  have e : ∀ x, (x - X) ^ 2 * ρ x = x ^ 2 * ρ x - 2 * X * (x * ρ x) + X ^ 2 * ρ x := fun x => by
    ring
  have e3 : ∀ x, -3 * x ^ 2 * ρ x = -3 * (x ^ 2 * ρ x) := fun x => by ring
  simp_rw [e, e3]
  have i1 : Integrable fun x => 2 * X * (x * ρ x) := h1.const_mul _
  have i2 : Integrable fun x => x ^ 2 * ρ x - 2 * X * (x * ρ x) := h2.sub i1
  rw [integral_add i2 (h0.const_mul _), integral_sub h2 i1,
    integral_const_mul, integral_const_mul, integral_const_mul, hn, hX]
  ring

end PhyslibQuantumMechanics.SimpleShapes
