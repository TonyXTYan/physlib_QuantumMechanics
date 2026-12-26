/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.LadderTimeStep
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Fixed-point rounding after a Taylor step

## Overview

Keep the initial state exactly. After each full Taylor step round both components
of each amplitude down to the grid with spacing `2⁻⁴⁸`. This is floor division,
including for negative numbers. Each real component changes by less than one
grid spacing, so the Euclidean error on `m` sites is at most `√(2m) / 2⁴⁸`.

## Key results

* `norm_sq_roundCutoff_sub_le` bounds rounding for any number of fractional bits.
* `roundedLadderIterate_step_le` gives a per-step discrepancy of at most `3 × 10⁻¹⁴`
  on the 32 sites from −15 through 16.

## Hypotheses

The polynomial itself is evaluated exactly. Rounding is applied only once per
step, with no overflow, no saturation and no rounding of intermediate terms.
-/

namespace PhyslibQuantumMechanics.Bragg

variable {l u : ℤ}

/-- Floor to a binary grid with `bits` fractional bits. -/
noncomputable def dyadicFloor (bits : ℕ) (r : ℝ) : ℝ :=
  (⌊r * (2 : ℝ) ^ bits⌋ : ℝ) / (2 : ℝ) ^ bits

/-- Rounding downward changes a real coordinate by less than one grid spacing. -/
theorem dyadicFloor_bounds (bits : ℕ) (r : ℝ) :
    dyadicFloor bits r ≤ r ∧ r < dyadicFloor bits r + 1 / (2 : ℝ) ^ bits := by
  unfold dyadicFloor
  have hp : 0 < (2 : ℝ) ^ bits := by positivity
  rw [← add_div]
  exact ⟨(div_le_iff₀ hp).mpr (Int.floor_le _), (lt_div_iff₀ hp).mpr (Int.lt_floor_add_one _)⟩

private lemma sq_dyadicFloor_sub_le (bits : ℕ) (r : ℝ) :
    (dyadicFloor bits r - r) ^ 2 ≤ (1 / (2 : ℝ) ^ bits) ^ 2 := by
  obtain ⟨ha, hb⟩ := dyadicFloor_bounds bits r
  rw [sub_sq_comm]
  exact pow_le_pow_left₀ (sub_nonneg.mpr ha) (by linarith) _

/-- Independently round down the real and imaginary parts of each amplitude. -/
noncomputable def roundCutoff (bits : ℕ) (x : CutoffState l u) : CutoffState l u :=
  fun i => ⟨dyadicFloor bits (x i).re, dyadicFloor bits (x i).im⟩

/-- Each site contributes at most twice the squared spacing to the squared
Euclidean error. -/
theorem norm_sq_roundCutoff_sub_le (bits : ℕ) (x : CutoffState l u) :
    ‖cutoffEmbed (roundCutoff bits x - x)‖ ^ 2 ≤
      ((u + 1 - l).toNat : ℝ) * (2 * (1 / (2 : ℝ) ^ bits) ^ 2) := by
  rw [← (hasSum_norm_sq (cutoffEmbed (roundCutoff bits x - x))).tsum_eq,
    tsum_eq_sum (s := Finset.Icc l u)]
  · refine (Finset.sum_le_sum (g := fun _ => 2 * (1 / (2 : ℝ) ^ bits) ^ 2) ?_).trans_eq ?_
    · intro n hn
      have hi : n ∈ Set.Icc l u := Finset.mem_Icc.mp hn
      rw [cutoffEmbed_apply, dite_eq_left hi, Pi.sub_apply, Complex.sq_norm, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, ← sq, ← sq, two_mul]
      exact add_le_add (sq_dyadicFloor_sub_le bits _) (sq_dyadicFloor_sub_le bits _)
    · rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
  · intro n hn
    have hi : n ∉ Set.Icc l u := fun h => hn (Finset.mem_Icc.mpr h)
    rw [cutoffEmbed_apply, dite_eq_right hi, norm_zero, zero_pow (by decide : 2 ≠ 0)]

/-- Exact polynomial steps followed by downward rounding to 48 fractional bits.
The initial state is supplied directly. -/
noncomputable def roundedLadderIterate (ω : ℤ → ℝ) (Ω φ : ℝ) (p : ℕ) (h : ℝ)
    (x : CutoffState l u) : ℕ → CutoffState l u
  | 0 => x
  | n + 1 => roundCutoff 48 (ladderTaylor ω Ω φ p h (roundedLadderIterate ω Ω φ p h x n))

/-- There is no initial rounding. -/
@[simp] theorem roundedLadderIterate_zero (ω : ℤ → ℝ) (Ω φ : ℝ) (p : ℕ) (h : ℝ)
    (x : CutoffState l u) : roundedLadderIterate ω Ω φ p h x 0 = x := by
  rw [roundedLadderIterate]

/-- Rounding contributes at most `3 × 10⁻¹⁴` to one step on any interval
inside the 32-site calculation, uniformly in the input state and pulse parameters. -/
theorem roundedLadderIterate_step_le (ω : ℤ → ℝ) (Ω φ : ℝ) (p : ℕ) (h : ℝ)
    (x : CutoffState l u) (n : ℕ) (hl : -15 ≤ l) (hu : u ≤ 16) :
    ‖cutoffEmbed (roundedLadderIterate ω Ω φ p h x (n + 1) -
      ladderTaylor ω Ω φ p h (roundedLadderIterate ω Ω φ p h x n))‖ ≤ 3 / 10 ^ 14 := by
  rw [roundedLadderIterate]
  have hm : ((u + 1 - l).toNat : ℝ) ≤ 32 := by
    exact_mod_cast (show (u + 1 - l).toNat ≤ 32 by omega)
  apply le_of_sq_le_sq _ (by positivity)
  refine (norm_sq_roundCutoff_sub_le 48 _).trans
    ((mul_le_mul_of_nonneg_right hm (by positivity)).trans ?_)
  norm_num

end PhyslibQuantumMechanics.Bragg
