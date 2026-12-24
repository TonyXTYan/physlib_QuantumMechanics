/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Physlib.QuantumMechanics.HarmonicOscillator.OneDimension.Completeness
import Physlib.QuantumMechanics.HarmonicOscillator.OneDimension.TISE

/-!
# Averages and matrix elements of the harmonic oscillator

## Overview

Physlib gives the levels `ψₙ` of the one-dimensional harmonic oscillator, their energies and their
orthonormality. This file adds the action of `x` and `d/dx` on the levels and what follows from it.
The length `ξ` is `√(ħ/mω)`.

## Key results

* `x_mul_eigenfunction` : `x ψₙ = ξ (√((n+1)/2) ψₙ₊₁ + √(n/2) ψₙ₋₁)`.
* `hasDerivAt_eigenfunction` : `ψₙ' = (1/ξ) (√(n/2) ψₙ₋₁ - √((n+1)/2) ψₙ₊₁)`.
* `raise_eigenfunction`, `iterate_raise` : `b ψₙ = √(n+1) ψₙ₊₁`, so `bⁿ ψ₀ = √n! ψₙ`.
* `integral_x_succ`, `integral_x_eq_zero` : `⟨n+1|x|n⟩ = ξ √((n+1)/2)`; all pairs that are not
  neighbours give zero.
* `integral_x_sq`, `integral_deriv_sq` : `⟨x²⟩ = ξ²(n + 1/2)` and `⟨p²⟩ = (ħ/ξ)²(n + 1/2)`.
* `uncertainty_product` : `Δx Δp = (n + 1/2) ħ`.
* `mean_kinetic`, `mean_potential` : `⟨T⟩ = ⟨V⟩ = Eₙ/2`.
* `mean_position_superposition` : every finite superposition has `⟨x⟩ = A cos(ωt - δ)`.
* `mean_x_sq_one_three` : equal weights on levels 1 and 3 give
  `⟨x²⟩ = ξ² (5/2 + (√6/2) cos 2ωt)`.
* `zero_point_estimate` : `ħ²/(8ms²) + mω²s²/2 ≥ ħω/2`, with equality at `s² = ħ/(2mω)`.
* `linear_force_levels` : a constant force `F` lowers every level by `F²/(2mω²)`.
-/

namespace PhyslibQuantumMechanics.Oscillator

open MeasureTheory QuantumMechanics.OneDimension Constants Polynomial
open scoped ComplexConjugate Nat

variable (Q : HarmonicOscillator)

/-! ## A. `x` and `d/dx` on the levels -/

/-- The normalisation `1/√(2ⁿ n!)`. -/
noncomputable def norm (n : ℕ) : ℝ := 1 / √(2 ^ n * n !)

lemma eigenfunction_eq' (n : ℕ) (x : ℝ) :
    Q.eigenfunction n x = ((norm n * physHermite n (x / Q.ξ) : ℝ) : ℂ) * Q.eigenfunction 0 x := by
  rw [Q.eigenfunction_eq_mul_eigenfunction_zero n, norm]; push_cast; ring

lemma norm_succ (n : ℕ) : norm n = √(2 * (n + 1)) * norm (n + 1) := by
  unfold norm
  have h : (2 : ℝ) ^ (n + 1) * ((n + 1) ! : ℕ) = 2 * (n + 1) * (2 ^ n * (n ! : ℕ)) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [h, Real.sqrt_mul (show (0 : ℝ) ≤ 2 * (n + 1) by positivity) (2 ^ n * (n ! : ℕ))]
  have h1 : √(2 * ((n : ℝ) + 1)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

lemma sqrt_half (a : ℝ) (ha : 0 ≤ a) : √(2 * a) / 2 = √(a / 2) := by
  rw [show a / 2 = 2 * a / 2 ^ 2 by ring, Real.sqrt_div (by positivity),
    Real.sqrt_sq (by norm_num)]

/-- `H_{n+1}(y) = 2y Hₙ(y) - 2n H_{n-1}(y)`. -/
lemma hermite_rec (n : ℕ) (y : ℝ) :
    physHermite (n + 1) y = 2 * y * physHermite n y - 2 * n * physHermite (n - 1) y :=
  physHermite_succ_apply' n y

/-- **Position on a level.** `x ψₙ = ξ (√((n+1)/2) ψₙ₊₁ + √(n/2) ψₙ₋₁)`. For `n = 0` the second
coefficient is zero. -/
theorem x_mul_eigenfunction (n : ℕ) (x : ℝ) :
    (x : ℂ) * Q.eigenfunction n x = (Q.ξ : ℂ) * ((√((n + 1) / 2) : ℝ) * Q.eigenfunction (n + 1) x +
      (√(n / 2) : ℝ) * Q.eigenfunction (n - 1) x) := by
  have hξ := Q.ξ_ne_zero
  have h1 : norm n * physHermite n (x / Q.ξ) * (x / Q.ξ) =
      √((n + 1) / 2) * (norm (n + 1) * physHermite (n + 1) (x / Q.ξ)) +
        √(n / 2) * (norm (n - 1) * physHermite (n - 1) (x / Q.ξ)) := by
    have hr := hermite_rec n (x / Q.ξ)
    have hs := sqrt_half (n + 1) (by positivity)
    rcases n with _ | k
    · simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero, zero_div, Real.sqrt_zero,
        add_zero] at hr hs ⊢
      rw [hr, ← hs, norm_succ 0]; push_cast; ring
    · have hk := norm_succ k
      have hs2 := sqrt_half (k + 1) (by positivity)
      have hq : √(2 * ((k : ℝ) + 1)) * √(2 * ((k : ℝ) + 1)) = 2 * (k + 1) :=
        Real.mul_self_sqrt (by positivity)
      simp only [Nat.add_sub_cancel] at hr ⊢
      push_cast at hr hs ⊢
      rw [← hs, ← hs2, hk, hr, norm_succ (k + 1)]
      push_cast
      linear_combination (-(1 / 2) * √(2 * ((k : ℝ) + 1 + 1)) * norm (k + 1 + 1) *
        physHermite k (x / Q.ξ)) * hq
  have h2 : (x : ℂ) * Q.eigenfunction n x = (Q.ξ : ℂ) *
      (((norm n * physHermite n (x / Q.ξ) * (x / Q.ξ) : ℝ) : ℂ) * Q.eigenfunction 0 x) := by
    have hξ' : (Q.ξ : ℂ) ≠ 0 := by exact_mod_cast hξ
    rw [eigenfunction_eq' Q n]; push_cast; field_simp
  rw [h2, h1, eigenfunction_eq' Q (n + 1), eigenfunction_eq' Q (n - 1)]
  push_cast; ring

lemma hasDerivAt_ground (x : ℝ) :
    HasDerivAt (Q.eigenfunction 0) (-(x / Q.ξ ^ 2 : ℝ) * Q.eigenfunction 0 x) x := by
  have h := (Q.eigenfunction_differentiableAt x 0).hasDerivAt
  rw [Q.deriv_eigenfunction_zero'] at h
  refine h.congr_deriv ?_
  have hξ' : (Q.ξ : ℂ) ≠ 0 := by exact_mod_cast Q.ξ_ne_zero
  have hx := x_mul_eigenfunction Q 0 x
  have hs := congrArg (fun r : ℝ => (r : ℂ)) (sqrt_half 1 zero_le_one)
  simp only [Nat.cast_zero, zero_div, Real.sqrt_zero, Complex.ofReal_zero, zero_mul, add_zero,
    zero_add] at hx
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_one] at hs
  push_cast at hs hx ⊢
  rw [show -((x : ℂ) / Q.ξ ^ 2) * Q.eigenfunction 0 x = -(x * Q.eigenfunction 0 x) / Q.ξ ^ 2 by ring,
    hx, ← hs]
  field_simp

/-- **Slope of a level.** `ψₙ' = (1/ξ) (√(n/2) ψₙ₋₁ - √((n+1)/2) ψₙ₊₁)`. -/
theorem hasDerivAt_eigenfunction (n : ℕ) (x : ℝ) :
    HasDerivAt (Q.eigenfunction n) ((1 / Q.ξ : ℝ) * ((√(n / 2) : ℝ) * Q.eigenfunction (n - 1) x -
      (√((n + 1) / 2) : ℝ) * Q.eigenfunction (n + 1) x)) x := by
  have hξ := Q.ξ_ne_zero
  have hξ' : (Q.ξ : ℂ) ≠ 0 := by exact_mod_cast hξ
  have hH : HasDerivAt (fun x => norm n * physHermite n (x / Q.ξ))
      (norm n * (2 * n * physHermite (n - 1) (x / Q.ξ) * (1 / Q.ξ))) x := by
    have h1 : HasDerivAt (physHermite n) (2 * n * physHermite (n - 1) (x / Q.ξ)) (x / Q.ξ) := by
      have h2 := (physHermite_differentiable n (x / Q.ξ)).hasDerivAt
      rw [deriv_physHermite] at h2; simpa using h2
    exact (h1.comp x ((hasDerivAt_id x).div_const Q.ξ)).const_mul _
  have h := hH.ofReal_comp.mul (hasDerivAt_ground Q x)
  have e : Q.eigenfunction n = fun x =>
      ((norm n * physHermite n (x / Q.ξ) : ℝ) : ℂ) * Q.eigenfunction 0 x :=
    funext (eigenfunction_eq' Q n)
  have hx := x_mul_eigenfunction Q n x
  have key : (n : ℝ) * norm n * physHermite (n - 1) (x / Q.ξ) * 2 =
      2 * (√(n / 2) * (norm (n - 1) * physHermite (n - 1) (x / Q.ξ))) := by
    rcases n with _ | k
    · simp
    · have hk := norm_succ k
      have hs2 := sqrt_half (k + 1) (by positivity)
      have hq : √(2 * ((k : ℝ) + 1)) * √(2 * ((k : ℝ) + 1)) = 2 * (k + 1) :=
        Real.mul_self_sqrt (by positivity)
      simp only [Nat.add_sub_cancel]
      push_cast
      rw [← hs2, hk]
      linear_combination (-(norm (k + 1) * physHermite k (x / Q.ξ))) * hq
  conv => enter [1]; rw [e]
  refine h.congr_deriv ?_
  have key' := congrArg (fun r : ℝ => (r : ℂ)) key
  rw [eigenfunction_eq' Q n, eigenfunction_eq' Q (n - 1), eigenfunction_eq' Q (n + 1)] at hx
  rw [eigenfunction_eq' Q (n - 1), eigenfunction_eq' Q (n + 1)]
  push_cast at key' hx ⊢
  generalize Q.eigenfunction 0 x = g at *
  field_simp
  linear_combination (Q.ξ : ℂ) * g * key' - hx

/-- The raising operator `b f = (1/√2) (x f/ξ - ξ f')`. -/
noncomputable def raise (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 / √2 : ℝ) * ((x / Q.ξ : ℝ) * f x - Q.ξ * deriv f x)

/-- The lowering operator `a f = (1/√2) (x f/ξ + ξ f')`. -/
noncomputable def lower (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 / √2 : ℝ) * ((x / Q.ξ : ℝ) * f x + Q.ξ * deriv f x)

lemma two_sqrt_half (a : ℝ) (ha : 0 ≤ a) : 1 / √2 * (2 * √(a / 2)) = √a := by
  have h : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h2 : √2 ≠ (0 : ℝ) := by positivity
  rw [Real.sqrt_div ha]; field_simp; linear_combination (-√a) * h

/-- `b ψₙ = √(n+1) ψₙ₊₁`. -/
theorem raise_eigenfunction (n : ℕ) (x : ℝ) :
    raise Q (Q.eigenfunction n) x = (√(n + 1) : ℝ) * Q.eigenfunction (n + 1) x := by
  have hξ' : (Q.ξ : ℂ) ≠ 0 := by exact_mod_cast Q.ξ_ne_zero
  have hx := x_mul_eigenfunction Q n x
  rw [raise, (hasDerivAt_eigenfunction Q n x).deriv, ← two_sqrt_half (n + 1) (by positivity)]
  push_cast
  field_simp
  linear_combination hx

/-- `a ψₙ = √n ψₙ₋₁`. -/
theorem lower_eigenfunction (n : ℕ) (x : ℝ) :
    lower Q (Q.eigenfunction n) x = (√n : ℝ) * Q.eigenfunction (n - 1) x := by
  have hξ' : (Q.ξ : ℂ) ≠ 0 := by exact_mod_cast Q.ξ_ne_zero
  have hx := x_mul_eigenfunction Q n x
  rw [lower, (hasDerivAt_eigenfunction Q n x).deriv, ← two_sqrt_half n (by positivity)]
  push_cast
  field_simp
  linear_combination hx

/-- **Every level from the ground state.** `bⁿ ψ₀ = √n! ψₙ`. -/
theorem iterate_raise (n : ℕ) :
    (raise Q)^[n] (Q.eigenfunction 0) = fun x => (√(n ! : ℕ) : ℝ) * Q.eigenfunction n x := by
  induction n with
  | zero => funext x; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    have hd : deriv (fun x => ((√(n ! : ℕ) : ℝ) : ℂ) * Q.eigenfunction n x) x =
        (√(n ! : ℕ) : ℝ) * deriv (Q.eigenfunction n) x :=
      ((Q.eigenfunction_differentiableAt x n).hasDerivAt.const_mul _).deriv
    have h : raise Q (fun x => ((√(n ! : ℕ) : ℝ) : ℂ) * Q.eigenfunction n x) x =
        (√(n ! : ℕ) : ℝ) * raise Q (Q.eigenfunction n) x := by
      rw [raise, raise, hd]; ring
    rw [h, raise_eigenfunction, ← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
    congr 4
    rw [Nat.factorial_succ]; push_cast; ring

/-! ## B. Matrix elements -/

/-- Orthonormality as an integral of two real waves. -/
lemma integral_eigenfunction_mul (n p : ℕ) :
    ∫ x, Q.eigenfunction n x * Q.eigenfunction p x = if n = p then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp Q.eigenfunction_orthonormal) n p
  rw [HilbertSpace.inner_mk_mk] at h
  simpa only [HarmonicOscillator.eigenfunction_conj] using h

lemma integrable_eigenfunction_mul (n p : ℕ) :
    Integrable fun x => Q.eigenfunction n x * Q.eigenfunction p x :=
  Q.mul_eigenfunction_integrable (Q.eigenfunction p) (Q.eigenfunction_memHS p)

/-- `⟨m|x|n⟩ = ξ (√((n+1)/2) δ_{m,n+1} + √(n/2) δ_{m,n-1})`. -/
theorem integral_x (m n : ℕ) :
    ∫ x : ℝ, Q.eigenfunction m x * ((x : ℂ) * Q.eigenfunction n x) =
      (Q.ξ : ℂ) * ((√((n + 1) / 2) : ℝ) * (if m = n + 1 then 1 else 0) +
        (√(n / 2) : ℝ) * (if m = n - 1 then 1 else 0)) := by
  have e : ∀ x : ℝ, Q.eigenfunction m x * ((x : ℂ) * Q.eigenfunction n x) =
      (Q.ξ : ℂ) * ((√((n + 1) / 2) : ℝ) * (Q.eigenfunction m x * Q.eigenfunction (n + 1) x) +
        (√(n / 2) : ℝ) * (Q.eigenfunction m x * Q.eigenfunction (n - 1) x)) := fun x => by
    rw [x_mul_eigenfunction]; ring
  simp_rw [e]
  rw [integral_const_mul, integral_add ((integrable_eigenfunction_mul Q _ _).const_mul _)
    ((integrable_eigenfunction_mul Q _ _).const_mul _), integral_const_mul, integral_const_mul,
    integral_eigenfunction_mul, integral_eigenfunction_mul]

/-- **Neighbours.** `⟨n+1|x|n⟩ = ξ √((n+1)/2)`. -/
theorem integral_x_succ (n : ℕ) :
    ∫ x, Q.eigenfunction (n + 1) x * ((x : ℂ) * Q.eigenfunction n x) =
      ((Q.ξ * √((n + 1) / 2) : ℝ) : ℂ) := by
  rw [integral_x, ite_eq_left rfl, ite_eq_right (by omega)]; push_cast; ring

/-- **All other pairs give zero**, the mean position of a level included. -/
theorem integral_x_eq_zero {m n : ℕ} (h1 : m ≠ n + 1) (h2 : n ≠ m + 1) :
    ∫ x : ℝ, Q.eigenfunction m x * ((x : ℂ) * Q.eigenfunction n x) = 0 := by
  rw [integral_x, ite_eq_right h1]
  rcases n with _ | k
  · simp
  · rw [ite_eq_right (by omega)]; simp

/-- `⟨x⟩ = 0` in every level. -/
theorem mean_x (n : ℕ) : ∫ x, Q.eigenfunction n x * ((x : ℂ) * Q.eigenfunction n x) = 0 :=
  integral_x_eq_zero Q (by omega) (by omega)

/-- `⟨p⟩ = 0` in every level: `∫ ψₙ ψₙ' = 0`. -/
theorem mean_deriv (n : ℕ) : ∫ x, Q.eigenfunction n x * deriv (Q.eigenfunction n) x = 0 := by
  have e : ∀ x : ℝ, Q.eigenfunction n x * deriv (Q.eigenfunction n) x =
      (1 / Q.ξ : ℝ) * ((√(n / 2) : ℝ) * (Q.eigenfunction n x * Q.eigenfunction (n - 1) x) -
        (√((n + 1) / 2) : ℝ) * (Q.eigenfunction n x * Q.eigenfunction (n + 1) x)) := fun x => by
    rw [(hasDerivAt_eigenfunction Q n x).deriv]; ring
  simp_rw [e]
  rw [integral_const_mul, integral_sub ((integrable_eigenfunction_mul Q _ _).const_mul _)
    ((integrable_eigenfunction_mul Q _ _).const_mul _), integral_const_mul, integral_const_mul,
    integral_eigenfunction_mul, integral_eigenfunction_mul, ite_eq_right (by omega : n ≠ n + 1)]
  rcases n with _ | k
  · simp
  · rw [ite_eq_right (by omega)]; simp

/-- The four products of neighbours, integrated. `σ = 1` gives `x²`, `σ = -1` the slopes. -/
lemma integral_neighbours (σ : ℂ) (m n : ℕ) (a b c d : ℂ) :
    ∫ x, (a * Q.eigenfunction (m + 1) x + σ * (b * Q.eigenfunction (m - 1) x)) *
        (c * Q.eigenfunction (n + 1) x + σ * (d * Q.eigenfunction (n - 1) x)) =
      a * c * (if m + 1 = n + 1 then 1 else 0) + σ * (a * d) * (if m + 1 = n - 1 then 1 else 0) +
        σ * (b * c) * (if m - 1 = n + 1 then 1 else 0) +
          σ ^ 2 * (b * d) * (if m - 1 = n - 1 then 1 else 0) := by
  have e : ∀ x : ℝ, (a * Q.eigenfunction (m + 1) x + σ * (b * Q.eigenfunction (m - 1) x)) *
        (c * Q.eigenfunction (n + 1) x + σ * (d * Q.eigenfunction (n - 1) x)) =
      a * c * (Q.eigenfunction (m + 1) x * Q.eigenfunction (n + 1) x) +
        σ * (a * d) * (Q.eigenfunction (m + 1) x * Q.eigenfunction (n - 1) x) +
        σ * (b * c) * (Q.eigenfunction (m - 1) x * Q.eigenfunction (n + 1) x) +
          σ ^ 2 * (b * d) * (Q.eigenfunction (m - 1) x * Q.eigenfunction (n - 1) x) := fun x => by
    ring
  have i := fun (z : ℂ) (j k : ℕ) => (integrable_eigenfunction_mul Q j k).const_mul z
  simp_rw [e]
  have i1 : Integrable fun x => a * c * (Q.eigenfunction (m + 1) x * Q.eigenfunction (n + 1) x) +
      σ * (a * d) * (Q.eigenfunction (m + 1) x * Q.eigenfunction (n - 1) x) :=
    (i _ _ _).add (i _ _ _)
  have i2 : Integrable fun x => a * c * (Q.eigenfunction (m + 1) x * Q.eigenfunction (n + 1) x) +
      σ * (a * d) * (Q.eigenfunction (m + 1) x * Q.eigenfunction (n - 1) x) +
      σ * (b * c) * (Q.eigenfunction (m - 1) x * Q.eigenfunction (n + 1) x) := i1.add (i _ _ _)
  rw [integral_add i2 (i _ _ _), integral_add i1 (i _ _ _), integral_add (i _ _ _) (i _ _ _)]
  simp only [integral_const_mul, integral_eigenfunction_mul]

lemma sqrt_mul_self_half (a : ℝ) (ha : 0 ≤ a) :
    ((√(a / 2) : ℝ) : ℂ) * ((√(a / 2) : ℝ) : ℂ) = (a : ℂ) / 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl

/-- `⟨x²⟩ = ξ² (n + 1/2)`. -/
theorem integral_x_sq (n : ℕ) :
    ∫ x : ℝ, ((x : ℂ) * Q.eigenfunction n x) * ((x : ℂ) * Q.eigenfunction n x) =
      ((Q.ξ ^ 2 * (n + 1 / 2) : ℝ) : ℂ) := by
  have e : ∀ x : ℝ, ((x : ℂ) * Q.eigenfunction n x) * ((x : ℂ) * Q.eigenfunction n x) =
      (Q.ξ : ℂ) ^ 2 * (((√((n + 1) / 2) : ℝ) * Q.eigenfunction (n + 1) x +
        1 * ((√(n / 2) : ℝ) * Q.eigenfunction (n - 1) x)) *
          ((√((n + 1) / 2) : ℝ) * Q.eigenfunction (n + 1) x +
        1 * ((√(n / 2) : ℝ) * Q.eigenfunction (n - 1) x))) := fun x => by
    rw [x_mul_eigenfunction]; ring
  simp_rw [e]
  rw [integral_const_mul, integral_neighbours, ite_eq_left rfl,
    ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left rfl]
  have h1 := sqrt_mul_self_half (n + 1) (by positivity)
  have h2 := sqrt_mul_self_half n (by positivity)
  push_cast at h1 h2 ⊢
  linear_combination (Q.ξ : ℂ) ^ 2 * h1 + (Q.ξ : ℂ) ^ 2 * h2

/-- `∫ (ψₙ')² = (n + 1/2)/ξ²`, so `⟨p²⟩ = ħ² (n + 1/2)/ξ²`. -/
theorem integral_deriv_sq (n : ℕ) :
    ∫ x, deriv (Q.eigenfunction n) x * deriv (Q.eigenfunction n) x =
      ((1 / Q.ξ ^ 2 * (n + 1 / 2) : ℝ) : ℂ) := by
  have e : ∀ x : ℝ, deriv (Q.eigenfunction n) x * deriv (Q.eigenfunction n) x =
      (1 / Q.ξ ^ 2 : ℝ) * (((√((n + 1) / 2) : ℝ) * Q.eigenfunction (n + 1) x +
        (-1) * ((√(n / 2) : ℝ) * Q.eigenfunction (n - 1) x)) *
          ((√((n + 1) / 2) : ℝ) * Q.eigenfunction (n + 1) x +
        (-1) * ((√(n / 2) : ℝ) * Q.eigenfunction (n - 1) x))) := fun x => by
    rw [(hasDerivAt_eigenfunction Q n x).deriv]; push_cast; ring
  simp_rw [e]
  rw [integral_const_mul, integral_neighbours, ite_eq_left rfl,
    ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left rfl]
  have h1 := sqrt_mul_self_half (n + 1) (by positivity)
  have h2 := sqrt_mul_self_half n (by positivity)
  push_cast at h1 h2 ⊢
  linear_combination (1 / (Q.ξ : ℂ) ^ 2) * h1 + (1 / (Q.ξ : ℂ) ^ 2) * h2

/-- **Uncertainty product of a level**, `Δx Δp = (n + 1/2) ħ`. Both means are zero, so the spreads
are `ξ√(n+1/2)` and `(ħ/ξ)√(n+1/2)`. -/
theorem uncertainty_product (n : ℕ) :
    √(Q.ξ ^ 2 * (n + 1 / 2)) * √((ℏ : ℝ) ^ 2 * (1 / Q.ξ ^ 2 * (n + 1 / 2))) = (n + 1 / 2) * ℏ := by
  have hξ := Q.ξ_pos
  have hh := ℏ_pos
  rw [← Real.sqrt_mul (by positivity)]
  rw [show Q.ξ ^ 2 * (n + 1 / 2) * ((ℏ : ℝ) ^ 2 * (1 / Q.ξ ^ 2 * (n + 1 / 2))) =
    ((n + 1 / 2) * ℏ) ^ 2 by field_simp]
  exact Real.sqrt_sq (by positivity)

/-- **Mean kinetic energy**, `⟨T⟩ = Eₙ/2`. -/
theorem mean_kinetic (n : ℕ) :
    (ℏ : ℝ) ^ 2 / (2 * Q.m) * (1 / Q.ξ ^ 2 * (n + 1 / 2)) = Q.eigenValue n / 2 := by
  have h1 := Q.m_ne_zero
  have h2 := Q.ω_ne_zero
  have h3 := ℏ_ne_zero
  rw [Q.ξ_sq, HarmonicOscillator.eigenValue]; field_simp

/-- **Mean potential energy**, `⟨V⟩ = Eₙ/2`. -/
theorem mean_potential (n : ℕ) :
    1 / 2 * Q.m * Q.ω ^ 2 * (Q.ξ ^ 2 * (n + 1 / 2)) = Q.eigenValue n / 2 := by
  have h1 := Q.m_ne_zero
  have h2 := Q.ω_ne_zero
  rw [Q.ξ_sq, HarmonicOscillator.eigenValue]; field_simp

/-! ## C. Motion -/

/-- `Ψ(x,t) = ∑_{n<N} cₙ e^{-i(n+1/2)ωt} ψₙ(x)`. -/
noncomputable def evolve (N : ℕ) (c : ℕ → ℂ) (t x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N, c n * Complex.exp ((-((n + 1 / 2) * Q.ω * t) : ℝ) * Complex.I) *
    Q.eigenfunction n x

/-- The complex number that carries the motion, `z = ∑ √((n+1)/2) cₙ* cₙ₊₁`. -/
noncomputable def link (N : ℕ) (c : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Finset.range (N - 1), (√(((n : ℝ) + 1) / 2) : ℝ) * (conj (c n) * c (n + 1))

/-- **Every superposition swings at `ω`.** For any finite superposition of levels,
`⟨x⟩ = 2ξ Re(z e^{-iωt}) = 2ξ|z| cos(ωt - arg z)`. -/
theorem mean_position_superposition (N : ℕ) (c : ℕ → ℂ) (t : ℝ) :
    ∫ x, conj (evolve Q N c t x) * ((x : ℂ) * evolve Q N c t x) =
      ((2 * Q.ξ * ‖link N c‖ * Real.cos (Q.ω * t - Complex.arg (link N c)) : ℝ) : ℂ) := by
  set d : ℕ → ℂ := fun n => c n * Complex.exp ((-((n + 1 / 2) * Q.ω * t) : ℝ) * Complex.I) with hd
  have e : ∀ x, conj (evolve Q N c t x) * ((x : ℂ) * evolve Q N c t x) =
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        conj (d m) * d n * (Q.eigenfunction m x * ((x : ℂ) * Q.eigenfunction n x)) := fun x => by
    simp only [evolve, map_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    simp only [hd, map_mul, HarmonicOscillator.eigenfunction_conj]; ring
  have hi : ∀ m n, Integrable fun x : ℝ =>
      Q.eigenfunction m x * ((x : ℂ) * Q.eigenfunction n x) := fun m n => by
    have h : (fun x : ℝ => Q.eigenfunction m x * ((x : ℂ) * Q.eigenfunction n x)) = fun x : ℝ =>
        (Q.ξ : ℂ) * ((√((n + 1) / 2) : ℝ) * (Q.eigenfunction m x * Q.eigenfunction (n + 1) x) +
          (√(n / 2) : ℝ) * (Q.eigenfunction m x * Q.eigenfunction (n - 1) x)) := by
      funext x; rw [x_mul_eigenfunction]; ring
    rw [h]
    exact (((integrable_eigenfunction_mul Q _ _).const_mul _).add
      ((integrable_eigenfunction_mul Q _ _).const_mul _)).const_mul _
  simp_rw [e]
  rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => (hi m n).const_mul _]
  have e2 : ∀ m ∈ Finset.range N, ∫ x, ∑ n ∈ Finset.range N,
      conj (d m) * d n * (Q.eigenfunction m x * ((x : ℂ) * Q.eigenfunction n x)) =
      ∑ n ∈ Finset.range N, conj (d m) * d n * ((Q.ξ : ℂ) *
        ((√((n + 1) / 2) : ℝ) * (if m = n + 1 then 1 else 0) +
          (√(m / 2 + 1 / 2) : ℝ) * (if n = m + 1 then 1 else 0))) := fun m _ => by
    rw [integral_finsetSum _ fun n _ => (hi m n).const_mul _]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, integral_x]
    congr 3
    rcases n with _ | k
    · simp
    · by_cases h : m = k
      · subst h; simp only [Nat.add_sub_cancel, ite_true]; congr 3; push_cast; ring
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  rw [Finset.sum_congr rfl e2]
  -- the two halves are complex conjugates of each other
  set w : ℂ := ∑ n ∈ Finset.range (N - 1), (√(((n : ℝ) + 1) / 2) : ℝ) * (conj (d n) * d (n + 1))
    with hw
  have hup : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, conj (d m) * d n *
      ((√((n + 1) / 2) : ℝ) * (if m = n + 1 then 1 else 0)) = conj w := by
    rw [Finset.sum_comm, hw, map_sum]
    have h1 : ∀ n ∈ Finset.range N, ∑ m ∈ Finset.range N, conj (d m) * d n *
        ((√((n + 1) / 2) : ℝ) * (if m = n + 1 then 1 else 0)) =
        if n + 1 < N then conj (d (n + 1)) * d n * (√((n + 1) / 2) : ℝ) else 0 := fun n _ => by
      simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq']; simp
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    have h2 : Finset.filter (fun n => n + 1 < N) (Finset.range N) = Finset.range (N - 1) := by
      ext n; simp; omega
    rw [h2]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]; ring
  have hdown : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, conj (d m) * d n *
      ((√(m / 2 + 1 / 2) : ℝ) * (if n = m + 1 then 1 else 0)) = w := by
    have h1 : ∀ m ∈ Finset.range N, ∑ n ∈ Finset.range N, conj (d m) * d n *
        ((√(m / 2 + 1 / 2) : ℝ) * (if n = m + 1 then 1 else 0)) =
        if m + 1 < N then conj (d m) * d (m + 1) * (√(m / 2 + 1 / 2) : ℝ) else 0 := fun m _ => by
      simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq']; simp
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    have h2 : Finset.filter (fun n => n + 1 < N) (Finset.range N) = Finset.range (N - 1) := by
      ext n; simp; omega
    rw [h2, hw]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [show (n : ℝ) / 2 + 1 / 2 = (n + 1) / 2 by ring]; ring
  have hsum : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, conj (d m) * d n * ((Q.ξ : ℂ) *
        ((√((n + 1) / 2) : ℝ) * (if m = n + 1 then 1 else 0) +
          (√(m / 2 + 1 / 2) : ℝ) * (if n = m + 1 then 1 else 0))) = (Q.ξ : ℂ) * (conj w + w) := by
    rw [← hup, ← hdown, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hwz : w = link N c * Complex.exp ((-(Q.ω * t) : ℝ) * Complex.I) := by
    rw [hw, link, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hd, map_mul]
    have h1 : conj (Complex.exp ((-(((n : ℝ) + 1 / 2) * Q.ω * t) : ℝ) * Complex.I)) *
        Complex.exp ((-((((n + 1 : ℕ) : ℝ) + 1 / 2) * Q.ω * t) : ℝ) * Complex.I) =
        Complex.exp ((-(Q.ω * t) : ℝ) * Complex.I) := by
      rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
    rw [← h1]; ring
  rw [hsum, add_comm, Complex.add_conj, hwz]
  have hz : (link N c * Complex.exp ((-(Q.ω * t) : ℝ) * Complex.I)).re =
      ‖link N c‖ * Real.cos (Q.ω * t - Complex.arg (link N c)) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (link N c)]
    rw [mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, ← Real.cos_neg]
    congr 2; ring
  rw [hz]; push_cast; ring

/-- `⟨3|x²|1⟩ = ξ² √6/2`. -/
theorem integral_x_sq_one_three :
    ∫ x : ℝ, ((x : ℂ) * Q.eigenfunction 1 x) * ((x : ℂ) * Q.eigenfunction 3 x) =
      ((Q.ξ ^ 2 * (√6 / 2) : ℝ) : ℂ) := by
  have e : ∀ x : ℝ, ((x : ℂ) * Q.eigenfunction 1 x) * ((x : ℂ) * Q.eigenfunction 3 x) =
      (Q.ξ : ℂ) ^ 2 * (((√(((1 : ℕ) + 1) / 2) : ℝ) * Q.eigenfunction (1 + 1) x +
        1 * ((√((1 : ℕ) / 2) : ℝ) * Q.eigenfunction (1 - 1) x)) *
          ((√(((3 : ℕ) + 1) / 2) : ℝ) * Q.eigenfunction (3 + 1) x +
        1 * ((√((3 : ℕ) / 2) : ℝ) * Q.eigenfunction (3 - 1) x))) := fun x => by
    rw [x_mul_eigenfunction Q 1, x_mul_eigenfunction Q 3]; ring
  simp_rw [e]
  rw [integral_const_mul, integral_neighbours]
  have h : √(((1 : ℕ) + 1 : ℝ) / 2) * √((3 : ℕ) / 2 : ℝ) = √6 / 2 := by
    have h6 : √(6 : ℝ) = √(3 / 2) * 2 := by
      rw [show (6 : ℝ) = 3 / 2 * 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h6]; norm_num
  have h' : ((√(((1 : ℕ) + 1 : ℝ) / 2) : ℝ) : ℂ) * ((√((3 : ℕ) / 2 : ℝ) : ℝ) : ℂ) =
      ((√6 / 2 : ℝ) : ℂ) := by rw [← Complex.ofReal_mul, h]
  rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num), ite_eq_right (by norm_num),
    ite_eq_right (by norm_num)]
  rw [Complex.ofReal_mul, ← h', Complex.ofReal_pow]
  ring

/-- **Levels 1 and 3 with equal weights.** With relative phase `θ = 2ωt`,
`⟨x²⟩ = ξ² (5/2 + (√6/2) cos θ)`: half of `ξ²·3/2`, half of `ξ²·7/2`, and the cross term. -/
theorem mean_x_sq_one_three (θ : ℝ) :
    1 / 2 * (Q.ξ ^ 2 * ((1 : ℕ) + 1 / 2)) + 1 / 2 * (Q.ξ ^ 2 * ((3 : ℕ) + 1 / 2)) +
      2 * (1 / 2) * Real.cos θ * (Q.ξ ^ 2 * (√6 / 2)) =
        Q.ξ ^ 2 * (5 / 2 + √6 / 2 * Real.cos θ) := by push_cast; ring

/-! ## D. Estimates and shifts -/

/-- **Zero-point estimate.** `ħ²/(8ms²) + mω²s²/2 ≥ ħω/2` for every spread `s > 0`. -/
theorem zero_point_estimate {ħ m ω s : ℝ} (hm : 0 < m) (hs : 0 < s) :
    ħ * ω / 2 ≤ ħ ^ 2 / (8 * m * s ^ 2) + m * ω ^ 2 * s ^ 2 / 2 := by
  have h : ħ ^ 2 / (8 * m * s ^ 2) + m * ω ^ 2 * s ^ 2 / 2 - ħ * ω / 2 =
      (ħ - 2 * m * ω * s ^ 2) ^ 2 / (8 * m * s ^ 2) := by field_simp; ring
  have h2 : 0 ≤ (ħ - 2 * m * ω * s ^ 2) ^ 2 / (8 * m * s ^ 2) := by positivity
  linarith

/-- The lowest value `ħω/2` is reached at `s² = ħ/(2mω)`. -/
theorem zero_point_minimum {ħ m ω s : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (hω : ω ≠ 0)
    (hs : s ^ 2 = ħ / (2 * m * ω)) :
    ħ ^ 2 / (8 * m * s ^ 2) + m * ω ^ 2 * s ^ 2 / 2 = ħ * ω / 2 := by
  rw [hs]; field_simp; ring

/-- **A constant force.** The potential `mω²x²/2 - Fx` is the same parabola moved to
`x₀ = F/(mω²)` and lowered by `F²/(2mω²)`. -/
theorem linear_force_potential {m ω : ℝ} (hm : m ≠ 0) (hω : ω ≠ 0) (F x : ℝ) :
    1 / 2 * m * ω ^ 2 * x ^ 2 - F * x =
      1 / 2 * m * ω ^ 2 * (x - F / (m * ω ^ 2)) ^ 2 - F ^ 2 / (2 * m * ω ^ 2) := by
  field_simp; ring

/-- **Levels in a constant force.** The moved wave `ψₙ(x - x₀)` has energy `Eₙ - F²/(2mω²)`. -/
theorem linear_force_levels (F : ℝ) (n : ℕ) (x : ℝ) :
    -(ℏ : ℂ) ^ 2 / (2 * Q.m) *
        deriv (deriv fun y => Q.eigenfunction n (y - F / (Q.m * Q.ω ^ 2))) x +
      ((1 / 2 * Q.m * Q.ω ^ 2 * x ^ 2 - F * x : ℝ) : ℂ) *
        Q.eigenfunction n (x - F / (Q.m * Q.ω ^ 2)) =
      ((Q.eigenValue n - F ^ 2 / (2 * Q.m * Q.ω ^ 2) : ℝ) : ℂ) *
        Q.eigenfunction n (x - F / (Q.m * Q.ω ^ 2)) := by
  set x₀ := F / (Q.m * Q.ω ^ 2) with hx₀
  have h1 : deriv (fun y => Q.eigenfunction n (y - x₀)) = fun y =>
      deriv (Q.eigenfunction n) (y - x₀) := funext fun y => deriv_comp_sub_const _ _ _
  have h2 : deriv (fun y => deriv (Q.eigenfunction n) (y - x₀)) x =
      deriv (deriv (Q.eigenfunction n)) (x - x₀) := deriv_comp_sub_const _ _ _
  have h := Q.schrodingerOperator_eigenfunction n (x - x₀)
  rw [HarmonicOscillator.schrodingerOperator] at h
  rw [h1, h2, linear_force_potential Q.m_ne_zero Q.ω_ne_zero F x, ← hx₀]
  push_cast at h ⊢
  linear_combination h

end PhyslibQuantumMechanics.Oscillator
