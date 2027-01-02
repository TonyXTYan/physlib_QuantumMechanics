/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Isotope shifts and the difference of two charge radii

## Overview

Two isotopes of an element have nearly the same electrons but different nuclei. In the difference of
their transition frequencies most of the electron structure cancels. What is left beyond the theory for
point nuclei gives the difference of the squared charge radii, once the hyperfine structure has been
taken out.

## Key results

* `isotope_split`, `radiusDiff_eq` : the size part of an isotope shift in terms of the difference and the
  sum of the squared radii, and its exact inversion.
* `radiusDiff_error` : how errors of the shift and of the two coefficients carry over.
* `centroid_eq` : the mean over the hyperfine levels, weighted by `2F + 1`, removes the first-order
  hyperfine energy for any two spins.
* `centroid_one_half` : for spins 1 and ½ the level `F = 3/2` lies a third of the splitting from the mean.
* `repulsion_upper`, `repulsion_lower`, `repulsion_bounds` : two coupled levels move apart by equal
  amounts, `V²/Δ` up to `V⁴/Δ³`.
* `radius_error` : from a squared radius to a radius.
-/

namespace PhyslibQuantumMechanics.NuclearSize

open Real Finset

/-! ## A. From the shift to the radii -/

/-- **Size part of an isotope shift.** With `C` the mean of the size coefficients of the two isotopes and
`D` half their difference, `F₁R₁ - F₂R₂ = C (R₁ - R₂) + D (R₁ + R₂)`. Here `R` is a mean square
radius. -/
theorem isotope_split (F₁ F₂ R₁ R₂ : ℝ) :
    F₁ * R₁ - F₂ * R₂ = (F₁ + F₂) / 2 * (R₁ - R₂) + (F₁ - F₂) / 2 * (R₁ + R₂) := by ring

/-- The difference of the squared radii for a measured shift `ν`, the shift `ν₀` of point nuclei, the
coefficients `C` and `D` and an approximate sum `T` of the squared radii. -/
noncomputable def radiusDiff (ν ν₀ C D T : ℝ) : ℝ := (ν - ν₀ - D * T) / C

/-- **Exact inversion.** -/
theorem radiusDiff_eq {C : ℝ} (hC : C ≠ 0) {ν ν₀ D R₁ R₂ : ℝ}
    (h : ν = ν₀ + C * (R₁ - R₂) + D * (R₁ + R₂)) : radiusDiff ν ν₀ C D (R₁ + R₂) = R₁ - R₂ := by
  rw [radiusDiff, h]; field_simp; ring

/-- **Errors.** Let the true shift obey `ν = ν₀ + C (R₁ - R₂) + D (R₁ + R₂)`. With a measured shift
within `a`, a theory for point nuclei within `b`, a coefficient `C'` within `c` of `C`, and a product
`D'T` within `d` of `D (R₁ + R₂)`, the difference of the squared radii is found to
`(a + b + d + c |R₁ - R₂|)/|C'|`. -/
theorem radiusDiff_error {C C' : ℝ} (hC' : C' ≠ 0) {ν ν' ν₀ ν₀' D D' T R₁ R₂ a b c d : ℝ}
    (h : ν = ν₀ + C * (R₁ - R₂) + D * (R₁ + R₂)) (ha : |ν' - ν| ≤ a) (hb : |ν₀' - ν₀| ≤ b)
    (hc : |C' - C| ≤ c) (hd : |D' * T - D * (R₁ + R₂)| ≤ d) :
    |radiusDiff ν' ν₀' C' D' T - (R₁ - R₂)| ≤ (a + b + d + c * |R₁ - R₂|) / |C'| := by
  have e : radiusDiff ν' ν₀' C' D' T - (R₁ - R₂) =
      ((ν' - ν) - (ν₀' - ν₀) - (D' * T - D * (R₁ + R₂)) - (C' - C) * (R₁ - R₂)) / C' := by
    rw [radiusDiff, h]; field_simp; ring
  rw [e, abs_div]
  have h1 : |(C' - C) * (R₁ - R₂)| ≤ c * |R₁ - R₂| := by rw [abs_mul]; gcongr
  have h2 : |(ν' - ν) - (ν₀' - ν₀) - (D' * T - D * (R₁ + R₂)) - (C' - C) * (R₁ - R₂)| ≤
      a + b + d + c * |R₁ - R₂| := by
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, ha.1, ha.2, hb.1, hb.2, hd.1, hd.2]
  gcongr

/-- **From squared radius to radius.** `|√a - √b| ≤ |a - b|/(√a + √b)`, in fact an equality. -/
theorem radius_error {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    |√a - √b| = |a - b| / (√a + √b) := by
  have h : 0 < √a + √b := add_pos_of_pos_of_nonneg (sqrt_pos.2 ha) (sqrt_nonneg b)
  have e : (√a - √b) * (√a + √b) = a - b := by
    linear_combination sq_sqrt ha.le - sq_sqrt hb
  rw [eq_div_iff h.ne', ← e, abs_mul, abs_of_pos h]

/-! ## B. The hyperfine mean -/

/-- Twice the mean of the product of two spins `a/2` and `b/2` with total spin `f/2`. -/
noncomputable def spinProduct (a b f : ℝ) : ℝ := (f * (f + 2) - a * (a + 2) - b * (b + 2)) / 4

lemma sum_weight (d : ℝ) (m : ℕ) :
    ∑ k ∈ range m, (d + 2 * k + 1) = m * (d + m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_cube (d : ℝ) (m : ℕ) :
    ∑ k ∈ range m, (d + 2 * k + 1) ^ 3 = m * (d + m) * ((d + m) ^ 2 + m ^ 2 - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

/-- **The hyperfine energies add up to zero.** For spins `a/2` and `b/2` with `b ≤ a` the total spin is
`f/2` with `f = a - b + 2k`, `k = 0, …, b`. Weighted by the number `f + 1` of states, the products of the
two spins sum to zero. -/
theorem sum_spinProduct {a b : ℕ} (h : b ≤ a) :
    ∑ k ∈ range (b + 1), (((a - b : ℕ) : ℝ) + 2 * k + 1) * spinProduct a b (((a - b : ℕ) : ℝ) + 2 * k) =
      0 := by
  set d : ℝ := ((a - b : ℕ) : ℝ) with hd
  have hd' : d = a - b := by rw [hd, Nat.cast_sub h]
  have e : ∀ k : ℕ, (d + 2 * k + 1) * spinProduct a b (d + 2 * k) =
      1 / 4 * (d + 2 * k + 1) ^ 3 - (((a : ℝ) + 1) ^ 2 + ((b : ℝ) + 1) ^ 2 - 1) / 4 * (d + 2 * k + 1) :=
    fun k => by rw [spinProduct]; ring
  simp_rw [e]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_cube, sum_weight, hd']
  push_cast; ring

/-- **The centroid.** If every hyperfine level is `E + A ⟨I·S⟩`, the mean weighted by the number of states
is `E`. -/
theorem centroid_eq {a b : ℕ} (h : b ≤ a) (E A : ℝ) :
    (∑ k ∈ range (b + 1), (((a - b : ℕ) : ℝ) + 2 * k + 1) *
      (E + A * spinProduct a b (((a - b : ℕ) : ℝ) + 2 * k))) /
        ∑ k ∈ range (b + 1), (((a - b : ℕ) : ℝ) + 2 * k + 1) = E := by
  have hw : (0 : ℝ) < ∑ k ∈ range (b + 1), (((a - b : ℕ) : ℝ) + 2 * k + 1) :=
    sum_pos (fun k _ => by positivity) ⟨0, by simp⟩
  rw [div_eq_iff hw.ne']
  have e : ∀ k : ℕ, (((a - b : ℕ) : ℝ) + 2 * k + 1) *
      (E + A * spinProduct a b (((a - b : ℕ) : ℝ) + 2 * k)) =
      E * (((a - b : ℕ) : ℝ) + 2 * k + 1) + A * ((((a - b : ℕ) : ℝ) + 2 * k + 1) *
        spinProduct a b (((a - b : ℕ) : ℝ) + 2 * k)) := fun k => by ring
  simp_rw [e]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_spinProduct h, mul_zero, add_zero]

/-- **Spins 1 and ½.** The levels `F = 3/2` and `F = 1/2` are `E + A/2` and `E - A`. So the upper one lies a
third of the splitting `3A/2` from the mean. -/
theorem centroid_one_half (E A : ℝ) :
    (E + A * spinProduct 2 1 3) - E = ((E + A * spinProduct 2 1 3) - (E + A * spinProduct 2 1 1)) / 3 := by
  norm_num [spinProduct]; ring

/-! ## C. Levels of equal total spin repel -/

/-- How far two levels a distance `Δ` apart move when they are coupled by `V`. -/
noncomputable def repulsion (Δ V : ℝ) : ℝ := (√(Δ ^ 2 + 4 * V ^ 2) - Δ) / 2

lemma repulsion_root (Δ V : ℝ) : repulsion Δ V * (repulsion Δ V + Δ) = V ^ 2 := by
  have h := sq_sqrt (show 0 ≤ Δ ^ 2 + 4 * V ^ 2 by positivity)
  rw [repulsion]; nlinarith

/-- The upper level `E₂` goes up: `E₂ + δ` is a root of the characteristic equation
`(E - E₁)(E - E₂) = V²`. -/
theorem repulsion_upper (E₁ E₂ V : ℝ) :
    (E₂ + repulsion (E₂ - E₁) V - E₁) * (E₂ + repulsion (E₂ - E₁) V - E₂) = V ^ 2 := by
  have h := repulsion_root (E₂ - E₁) V
  linear_combination h

/-- The lower level `E₁` goes down by the same amount. -/
theorem repulsion_lower (E₁ E₂ V : ℝ) :
    (E₁ - repulsion (E₂ - E₁) V - E₁) * (E₁ - repulsion (E₂ - E₁) V - E₂) = V ^ 2 := by
  have h := repulsion_root (E₂ - E₁) V
  linear_combination h

/-- **Size of the repulsion.** It is at most the second-order value `V²/Δ`, and at least
`V²/Δ - V⁴/Δ³`. -/
theorem repulsion_bounds {Δ : ℝ} (hΔ : 0 < Δ) (V : ℝ) :
    V ^ 2 / Δ - V ^ 4 / Δ ^ 3 ≤ repulsion Δ V ∧ repulsion Δ V ≤ V ^ 2 / Δ := by
  have h := repulsion_root Δ V
  have h0 : 0 ≤ repulsion Δ V := by
    have : Δ ≤ √(Δ ^ 2 + 4 * V ^ 2) := le_sqrt_of_sq_le (by nlinarith [sq_nonneg V])
    rw [repulsion]; linarith
  have h1 : repulsion Δ V ≤ V ^ 2 / Δ := by
    rw [le_div_iff₀ hΔ]; nlinarith [mul_self_nonneg (repulsion Δ V)]
  refine ⟨?_, h1⟩
  have h2 : repulsion Δ V = V ^ 2 / Δ - repulsion Δ V ^ 2 / Δ := by field_simp; linarith
  have h3 : repulsion Δ V ^ 2 / Δ ≤ V ^ 4 / Δ ^ 3 := by
    calc repulsion Δ V ^ 2 / Δ ≤ (V ^ 2 / Δ) ^ 2 / Δ := by gcongr
      _ = V ^ 4 / Δ ^ 3 := by field_simp
  linarith

end PhyslibQuantumMechanics.NuclearSize
