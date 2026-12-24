/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.OneDimension.InfiniteSquareWellMatrixElements
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Superpositions of levels in the infinite square well: beats and revivals

## Overview

A superposition `Ψ(x,t) = ∑ cₙ e^{-iEₙt/ħ} ψₙ(x)` of finitely many levels of the well `0 ≤ x ≤ L`.
For two levels only the relative phase `θ` matters, and it grows as `(E₂ - E₁)t/ħ`.

## Key results

* `integral_x_two`, `mean_x_one_two` : with weights `c₁²`, `c₂²` on levels 1 and 2 and relative
  phase `θ`, `⟨x⟩ = L/2 - (32L/9π²) c₁c₂ cos θ`.
* `probability_left_one_two` : the left half has probability `1/2 + 2c₁c₂ cos θ · 4/(3π)`.
* `mean_p_one_two`, `abs_mean_p_one_two_le` : `⟨p⟩ = (16ħ/3L) c₁c₂ sin θ`, at most `8ħ/(3L)`.
* `evolve_revival` : every superposition returns to itself after `T = 2πħ/E₁`.
* `evolve_half_revival` : at `T/2` it is minus its mirror image about the centre.
* `evolve_odd_levels` : with odd levels only, the state returns up to a phase after `T/8`.

## Hypotheses

`L > 0`, finitely many levels. Amplitudes of the two-level state are real numbers `c₁`, `c₂` and the
phase is written separately, which is the general case up to a common phase.
-/

namespace PhyslibQuantumMechanics.InfiniteSquareWell

open Real Set intervalIntegral MeasureTheory
open scoped ComplexConjugate

variable {ħ L : ℝ}

/-! ## A. Two levels -/

/-- The state `c₁ ψₘ + c₂ e^{-iθ} ψₙ`. -/
noncomputable def twoLevel (L : ℝ) (m n : ℕ) (c₁ c₂ θ x : ℝ) : ℂ :=
  c₁ * (eigenfunction L m x : ℂ) + c₂ * Complex.exp (-(θ * Complex.I)) * (eigenfunction L n x : ℂ)

/-- Its derivative `c₁ ψₘ' + c₂ e^{-iθ} ψₙ'`. -/
noncomputable def twoLevelDeriv (L : ℝ) (m n : ℕ) (c₁ c₂ θ x : ℝ) : ℂ :=
  c₁ * (eigenfunctionDeriv L m x : ℂ) +
    c₂ * Complex.exp (-(θ * Complex.I)) * (eigenfunctionDeriv L n x : ℂ)

lemma hasDerivAt_twoLevel (m n : ℕ) (c₁ c₂ θ x : ℝ) :
    HasDerivAt (twoLevel L m n c₁ c₂ θ) (twoLevelDeriv L m n c₁ c₂ θ x) x :=
  ((hasDerivAt_eigenfunction' m x).ofReal_comp.const_mul _).add
    ((hasDerivAt_eigenfunction' n x).ofReal_comp.const_mul _)

lemma exp_neg_phase (θ : ℝ) :
    Complex.exp (-(θ * Complex.I)) = ((cos θ : ℝ) : ℂ) - ((sin θ : ℝ) : ℂ) * Complex.I := by
  rw [show -((θ : ℂ) * Complex.I) = (-θ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg]
  push_cast; ring

/-- The density of two levels: `c₁²ψₘ² + c₂²ψₙ² + 2c₁c₂ cos θ ψₘψₙ`. -/
theorem norm_sq_twoLevel (m n : ℕ) (c₁ c₂ θ x : ℝ) :
    ‖twoLevel L m n c₁ c₂ θ x‖ ^ 2 = c₁ ^ 2 * eigenfunction L m x ^ 2 +
      c₂ ^ 2 * eigenfunction L n x ^ 2 +
      2 * c₁ * c₂ * cos θ * (eigenfunction L m x * eigenfunction L n x) := by
  rw [twoLevel, exp_neg_phase, ← Complex.normSq_eq_norm_sq]
  calc Complex.normSq _ = Complex.normSq
        (((c₁ * eigenfunction L m x + c₂ * cos θ * eigenfunction L n x : ℝ) : ℂ) +
          ((-(c₂ * sin θ * eigenfunction L n x) : ℝ) : ℂ) * Complex.I) := by
        congr 1; push_cast; ring
    _ = _ := by
        rw [Complex.normSq_add_mul_I]
        linear_combination (c₂ * eigenfunction L n x) ^ 2 * sin_sq_add_cos_sq θ

/-- The state is normalised when `c₁² + c₂² = 1`. -/
theorem integral_norm_sq_twoLevel (hL : 0 < L) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≠ n)
    (c₁ c₂ θ : ℝ) :
    ∫ x in (0 : ℝ)..L, ‖twoLevel L m n c₁ c₂ θ x‖ ^ 2 = c₁ ^ 2 + c₂ ^ 2 := by
  simp_rw [norm_sq_twoLevel, sq (eigenfunction L _ _)]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul]
  rw [integral_eigenfunction_mul hL hm hm, integral_eigenfunction_mul hL hn hn,
    integral_eigenfunction_mul hL hm hn]
  simp [hmn]

/-- **Mean position of two levels**: `⟨x⟩ = (c₁² + c₂²) L/2 + 2c₁c₂ cos θ ⟨m|x|n⟩`. -/
theorem integral_x_two (hL : 0 < L) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (c₁ c₂ θ : ℝ) :
    ∫ x in (0 : ℝ)..L, x * ‖twoLevel L m n c₁ c₂ θ x‖ ^ 2 =
      (c₁ ^ 2 + c₂ ^ 2) * (L / 2) + 2 * c₁ * c₂ * cos θ * positionElement L m n := by
  have h : ∀ x, x * ‖twoLevel L m n c₁ c₂ θ x‖ ^ 2 =
      c₁ ^ 2 * (eigenfunction L m x * (x * eigenfunction L m x)) +
      c₂ ^ 2 * (eigenfunction L n x * (x * eigenfunction L n x)) +
      2 * c₁ * c₂ * cos θ * (eigenfunction L m x * (x * eigenfunction L n x)) := fun x => by
    rw [norm_sq_twoLevel]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul]
  change c₁ ^ 2 * positionElement L m m + c₂ ^ 2 * positionElement L n n + _ *
    positionElement L m n = _
  rw [positionElement_self hL hm, positionElement_self hL hn]; ring

/-- **Beats of levels 1 and 2.** `⟨x⟩ = L/2 - (32L/9π²) c₁c₂ cos θ`. With `c₁c₂ = √(p(1-p))` this
swings by `32√(p(1-p))/9π²` of the width on each side of the centre. -/
theorem mean_x_one_two (hL : 0 < L) {c₁ c₂ : ℝ} (hc : c₁ ^ 2 + c₂ ^ 2 = 1) (θ : ℝ) :
    ∫ x in (0 : ℝ)..L, x * ‖twoLevel L 1 2 c₁ c₂ θ x‖ ^ 2 =
      L / 2 - 32 * L / (9 * π ^ 2) * (c₁ * c₂) * cos θ := by
  rw [integral_x_two hL le_rfl (by norm_num), hc, positionElement_one_two hL]; ring

/-- **Probability in the left half** for levels 1 and 2: `1/2 + 2c₁c₂ cos θ · 4/(3π)`. -/
theorem probability_left_one_two (hL : 0 < L) {c₁ c₂ : ℝ} (hc : c₁ ^ 2 + c₂ ^ 2 = 1) (θ : ℝ) :
    ∫ x in (0 : ℝ)..(L / 2), ‖twoLevel L 1 2 c₁ c₂ θ x‖ ^ 2 =
      1 / 2 + 2 * c₁ * c₂ * cos θ * (4 / (3 * π)) := by
  simp_rw [norm_sq_twoLevel]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul]
  rw [integral_sq_left_half hL le_rfl, integral_sq_left_half hL (by norm_num),
    integral_overlap_left_half hL]
  linear_combination hc / 2

/-- With equal weights the left-half probability never drops below `1/2 - 4/(3π)`, which lies
between `0.0755` and `0.0757`. -/
theorem min_probability_left :
    0.0755 < 1 / 2 - 4 / (3 * π) ∧ 1 / 2 - 4 / (3 * π) < 0.0757 := by
  have h1 := pi_gt_d4
  have h2 := pi_lt_d4
  have h3 : (0 : ℝ) < 3 * π := by positivity
  constructor
  · rw [lt_sub_comm, div_lt_iff₀ h3]; nlinarith
  · rw [sub_lt_comm, lt_div_iff₀ h3]; nlinarith

/-- **Mean momentum of two levels**, `⟨p⟩ = ∫ conj Ψ (-iħ Ψ')`. -/
theorem integral_p_two (hL : 0 < L) (ħ : ℝ) {m n : ℕ} (c₁ c₂ θ : ℝ) :
    ∫ x in (0 : ℝ)..L, conj (twoLevel L m n c₁ c₂ θ x) *
        (-(Complex.I * ħ) * twoLevelDeriv L m n c₁ c₂ θ x) =
      c₁ * c₂ * (Complex.exp (-(θ * Complex.I)) * momentumElement ħ L m n +
        Complex.exp (θ * Complex.I) * momentumElement ħ L n m) := by
  have hu : Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) = 1 := by
    rw [← Complex.exp_add]; simp
  have h : ∀ x : ℝ, conj (twoLevel L m n c₁ c₂ θ x) *
        (-(Complex.I * ħ) * twoLevelDeriv L m n c₁ c₂ θ x) =
      (-(Complex.I * ħ) * c₁ ^ 2) *
        ((eigenfunction L m x * eigenfunctionDeriv L m x : ℝ) : ℂ) +
      (-(Complex.I * ħ) * c₂ ^ 2) *
        ((eigenfunction L n x * eigenfunctionDeriv L n x : ℝ) : ℂ) +
      (-(Complex.I * ħ) * (c₁ * c₂ * Complex.exp (-(θ * Complex.I)))) *
        ((eigenfunction L m x * eigenfunctionDeriv L n x : ℝ) : ℂ) +
      (-(Complex.I * ħ) * (c₁ * c₂ * Complex.exp (θ * Complex.I))) *
        ((eigenfunction L n x * eigenfunctionDeriv L m x : ℝ) : ℂ) := fun x => by
    have hc : conj (Complex.exp (-(θ * Complex.I))) = Complex.exp (θ * Complex.I) := by
      rw [← Complex.exp_conj]; simp
    simp only [twoLevel, twoLevelDeriv, map_add, map_mul, Complex.conj_ofReal, hc]
    push_cast
    linear_combination (-(Complex.I * ħ) * c₂ ^ 2 * (eigenfunction L n x : ℂ) *
      (eigenfunctionDeriv L n x : ℂ)) * hu
  have hi : ∀ (a : ℂ) (j k : ℕ), IntervalIntegrable
      (fun x => a * ((eigenfunction L j x * eigenfunctionDeriv L k x : ℝ) : ℂ)) volume 0 L :=
    fun a j k => Continuous.intervalIntegrable (by fun_prop) _ _
  simp_rw [h]
  rw [intervalIntegral.integral_add (((hi _ _ _).add (hi _ _ _)).add (hi _ _ _)) (hi _ _ _),
    intervalIntegral.integral_add ((hi _ _ _).add (hi _ _ _)) (hi _ _ _),
    intervalIntegral.integral_add (hi _ _ _) (hi _ _ _)]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  change _ * ((derivElement L m m : ℝ) : ℂ) + _ * ((derivElement L n n : ℝ) : ℂ) +
    _ * ((derivElement L m n : ℝ) : ℂ) + _ * ((derivElement L n m : ℝ) : ℂ) = _
  rw [derivElement_self hL.ne', derivElement_self hL.ne', momentumElement_eq, momentumElement_eq]
  push_cast; ring

/-- For levels 1 and 2, `⟨p⟩ = (16ħ/3L) c₁c₂ sin θ`. -/
theorem mean_p_one_two (hL : 0 < L) (ħ c₁ c₂ θ : ℝ) :
    ∫ x in (0 : ℝ)..L, conj (twoLevel L 1 2 c₁ c₂ θ x) *
        (-(Complex.I * ħ) * twoLevelDeriv L 1 2 c₁ c₂ θ x) =
      ((16 * ħ / (3 * L) * (c₁ * c₂) * sin θ : ℝ) : ℂ) := by
  have h2 : Complex.exp (θ * Complex.I) = ((cos θ : ℝ) : ℂ) + ((sin θ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I]; push_cast; ring
  rw [integral_p_two hL, momentumElement_of_odd hL ħ (by norm_num) (by decide),
    momentumElement_of_odd hL ħ (by norm_num) (by decide), exp_neg_phase, h2]
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  push_cast
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- **The largest mean momentum** of levels 1 and 2 is `8ħ/(3L)`. -/
theorem abs_mean_p_one_two_le (hL : 0 < L) {ħ c₁ c₂ : ℝ} (hħ : 0 ≤ ħ)
    (hc : c₁ ^ 2 + c₂ ^ 2 = 1) (θ : ℝ) :
    |16 * ħ / (3 * L) * (c₁ * c₂) * sin θ| ≤ 8 * ħ / (3 * L) := by
  have h1 : |c₁ * c₂| ≤ 1 / 2 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg (c₁ + c₂)], by nlinarith [sq_nonneg (c₁ - c₂)]⟩
  have h2 := abs_sin_le_one θ
  have h3 : 0 ≤ 16 * ħ / (3 * L) := by positivity
  rw [abs_mul, abs_mul, abs_of_nonneg h3]
  calc 16 * ħ / (3 * L) * |c₁ * c₂| * |sin θ| ≤ 16 * ħ / (3 * L) * (1 / 2) * 1 := by gcongr
    _ = _ := by ring

/-- The bound is reached with equal weights at `θ = π/2`. -/
theorem mean_p_one_two_max (hL : 0 < L) (ħ : ℝ) :
    16 * ħ / (3 * L) * (√(1 / 2) * √(1 / 2)) * sin (π / 2) = 8 * ħ / (3 * L) := by
  rw [mul_self_sqrt (by norm_num), sin_pi_div_two]; field_simp; ring

/-- Amplitudes `0.8` and `0.6 i` on levels 1 and 2 (relative phase `θ = -π/2`) give
`⟨p⟩ = -2.56 ħ/L`. -/
example (hL : 0 < L) (ħ : ℝ) :
    ∫ x in (0 : ℝ)..L, conj (twoLevel L 1 2 0.8 0.6 (-(π / 2)) x) *
        (-(Complex.I * ħ) * twoLevelDeriv L 1 2 0.8 0.6 (-(π / 2)) x) =
      ((-(2.56 * ħ / L) : ℝ) : ℂ) := by
  rw [mean_p_one_two hL, sin_neg, sin_pi_div_two]
  congr 1; field_simp; norm_num; ring

/-! ## B. Real amplitudes on many levels -/

/-- **Mean position of a real superposition**: `⟨x⟩ = ∑ₘ ∑ₙ cₘ cₙ ⟨m|x|n⟩`. -/
theorem integral_x_mul_sum_sq (L : ℝ) (s : Finset ℕ) (c : ℕ → ℝ) :
    ∫ x in (0 : ℝ)..L, x * (∑ n ∈ s, c n * eigenfunction L n x) ^ 2 =
      ∑ m ∈ s, ∑ n ∈ s, c m * c n * positionElement L m n := by
  have h : ∀ x, x * (∑ n ∈ s, c n * eigenfunction L n x) ^ 2 =
      ∑ m ∈ s, ∑ n ∈ s, c m * c n * (eigenfunction L m x * (x * eigenfunction L n x)) :=
    fun x => by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum fun m _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [intervalIntegral.integral_finsetSum fun n _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _]
  exact Finset.sum_congr rfl fun n _ => by
    rw [intervalIntegral.integral_const_mul]; rfl

/-- Levels 1, 2 and 3 with equal amplitudes: `⟨x⟩ = L (1/2 - 1664/(675π²))`, about a quarter of
the width. -/
theorem mean_x_equal_one_two_three (hL : 0 < L) :
    ∫ x in (0 : ℝ)..L, x * (∑ n ∈ {1, 2, 3}, √(1 / 3) * eigenfunction L n x) ^ 2 =
      L * (1 / 2 - 1664 / (675 * π ^ 2)) := by
  have h3 : √((1 : ℝ) / 3) * √(1 / 3) = 1 / 3 := mul_self_sqrt (by norm_num)
  rw [integral_x_mul_sum_sq L {1, 2, 3} fun _ => √(1 / 3)]
  simp only [h3, ← Finset.mul_sum]
  simp only [Finset.sum_insert (show (1 : ℕ) ∉ ({2, 3} : Finset ℕ) by decide),
    Finset.sum_insert (show (2 : ℕ) ∉ ({3} : Finset ℕ) by decide), Finset.sum_singleton]
  rw [positionElement_comm 2 1, positionElement_comm 3 1, positionElement_comm 3 2,
    positionElement_self hL le_rfl, positionElement_self hL (by norm_num : 1 ≤ 2),
    positionElement_self hL (by norm_num : 1 ≤ 3), positionElement_one_two hL,
    positionElement_of_even hL (by norm_num : 1 ≤ 3) (by norm_num : 1 ≠ 3) (by decide),
    positionElement_of_odd hL (by norm_num : 1 ≤ 3) (by decide : Odd (2 + 3))]
  have := pi_ne_zero
  push_cast; field_simp; ring

/-! ## C. Revivals -/

/-- `Ψ(x,t) = ∑_{n ∈ s} cₙ e^{-iEₙt/ħ} ψₙ(x)`. -/
noncomputable def evolveBox (ħ m L : ℝ) (s : Finset ℕ) (c : ℕ → ℂ) (t x : ℝ) : ℂ :=
  ∑ n ∈ s, c n * Complex.exp (-(Complex.I * energy ħ m L n / ħ) * t) * (eigenfunction L n x : ℂ)

/-- The revival time `T = 2πħ/E₁ = h/E₁`. -/
noncomputable def revivalTime (ħ m L : ℝ) : ℝ := 2 * π * ħ / energy ħ m L 1

/-- `T = 4mL²/(πħ)`. -/
theorem revivalTime_eq {m : ℝ} (hħ : ħ ≠ 0) (hL : L ≠ 0) (hm : m ≠ 0) :
    revivalTime ħ m L = 4 * m * L ^ 2 / (π * ħ) := by
  have := pi_ne_zero
  unfold revivalTime energy wavenumber
  push_cast; field_simp; ring

/-- After the fraction `r` of the revival time level `n` has turned by `2πn²r`. -/
lemma phase_revival {m : ℝ} (hħ : ħ ≠ 0) (hL : L ≠ 0) (hm : m ≠ 0) (r : ℝ) (n : ℕ) :
    -(Complex.I * energy ħ m L n / ħ) * ((r * revivalTime ħ m L : ℝ) : ℂ) =
      -((2 * π * n ^ 2 * r : ℝ) * Complex.I) := by
  have h : energy ħ m L n / ħ * (r * revivalTime ħ m L) = 2 * π * n ^ 2 * r := by
    have := pi_ne_zero
    unfold revivalTime energy wavenumber
    push_cast; field_simp
  have h' := congrArg (fun y : ℝ => (y : ℂ)) h
  push_cast at h' ⊢
  linear_combination (-Complex.I) * h'

/-- **Revival.** Every superposition of levels returns to itself after `T = h/E₁`. -/
theorem evolve_revival {m : ℝ} (hħ : ħ ≠ 0) (hL : L ≠ 0) (hm : m ≠ 0) (s : Finset ℕ) (c : ℕ → ℂ)
    (x : ℝ) : evolveBox ħ m L s c (revivalTime ħ m L) x = evolveBox ħ m L s c 0 x := by
  refine Finset.sum_congr rfl fun n _ => ?_
  have h := phase_revival hħ hL hm 1 n
  rw [one_mul] at h
  have h2 : -(((2 * π * n ^ 2 * 1 : ℝ) : ℂ) * Complex.I) = ((-(n : ℤ) ^ 2 : ℤ) : ℂ) *
      (2 * π * Complex.I) := by push_cast; ring
  rw [h, h2, Complex.exp_int_mul_two_pi_mul_I]; simp

/-- **Mirror image at half the revival time.** `Ψ(x, T/2) = -Ψ(L - x, 0)`, so the density is
reflected about the centre. -/
theorem evolve_half_revival {m : ℝ} (hħ : ħ ≠ 0) (hL : L ≠ 0) (hm : m ≠ 0) (s : Finset ℕ)
    (c : ℕ → ℂ) (x : ℝ) :
    evolveBox ħ m L s c (1 / 2 * revivalTime ħ m L) x = -evolveBox ħ m L s c 0 (L - x) := by
  unfold evolveBox
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h2 : -(((2 * π * n ^ 2 * (1 / 2) : ℝ) : ℂ) * Complex.I) =
      ((n ^ 2 : ℕ) : ℂ) * -(π * Complex.I) := by push_cast; ring
  have h3 : Complex.exp (-(π * Complex.I)) = -1 := by
    rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have h4 : ((-1 : ℂ)) ^ (n ^ 2) = (-1) ^ n := by
    rcases Nat.even_or_odd n with hn | hn
    · rw [hn.neg_one_pow, (hn.pow_of_ne_zero two_ne_zero).neg_one_pow]
    · rw [hn.neg_one_pow, hn.pow.neg_one_pow]
  rw [phase_revival hħ hL hm, h2, Complex.exp_nat_mul, h3, h4, eigenfunction_reflect hL]
  push_cast
  simp only [mul_zero, Complex.exp_zero, pow_succ]; ring

/-- **Odd levels only.** After `T/8` the state is back up to the common phase `e^{-iπ/4}`, so its
density repeats eight times per revival. -/
theorem evolve_odd_levels {m : ℝ} (hħ : ħ ≠ 0) (hL : L ≠ 0) (hm : m ≠ 0) {s : Finset ℕ}
    (hs : ∀ n ∈ s, Odd n) (c : ℕ → ℂ) (x : ℝ) :
    evolveBox ħ m L s c (1 / 8 * revivalTime ħ m L) x =
      Complex.exp (-(π / 4 * Complex.I)) * evolveBox ħ m L s c 0 x := by
  unfold evolveBox
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨j, hj⟩ : ∃ j : ℕ, n ^ 2 = 8 * j + 1 := by
    have h1 : n ^ 2 % 8 = 1 := by
      obtain ⟨k, hk⟩ := hs n hn
      have h2 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
      rcases h2 with h2 | h2 | h2 | h2 <;> simp [Nat.pow_mod, h2]
    exact ⟨n ^ 2 / 8, by omega⟩
  have hj' : (n : ℂ) ^ 2 = 8 * j + 1 := by exact_mod_cast hj
  have h2 : -(((2 * π * n ^ 2 * (1 / 8) : ℝ) : ℂ) * Complex.I) =
      -(π / 4 * Complex.I) + ((-(j : ℤ) : ℤ) : ℂ) * (2 * π * Complex.I) := by
    push_cast; rw [hj']; ring
  rw [phase_revival hħ hL hm, h2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]; ring

/-- With odd levels only the density repeats after `T/8 = h/(8E₁)`. -/
theorem norm_evolve_odd_levels {m : ℝ} (hħ : ħ ≠ 0) (hL : L ≠ 0) (hm : m ≠ 0) {s : Finset ℕ}
    (hs : ∀ n ∈ s, Odd n) (c : ℕ → ℂ) (x : ℝ) :
    ‖evolveBox ħ m L s c (1 / 8 * revivalTime ħ m L) x‖ = ‖evolveBox ħ m L s c 0 x‖ := by
  have h : -((π : ℂ) / 4 * Complex.I) = ((-(π / 4) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [evolve_odd_levels hħ hL hm hs, norm_mul, h, Complex.norm_exp_ofReal_mul_I, one_mul]

end PhyslibQuantumMechanics.InfiniteSquareWell
