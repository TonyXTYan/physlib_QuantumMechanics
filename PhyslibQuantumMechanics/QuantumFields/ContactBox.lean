/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.QuantumFields.ContactCoupling
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# A contact interaction in a cubic box

## Overview

In a cubic box with periodic walls the momenta are `2πħ n/L`, with three whole numbers in `n`. The
kinetic energy of the mode `n` is `κ (n₁² + n₂² + n₃²)`. This file proves the two properties of
these energies that `ContactCoupling` assumes: `∑ 1/e` diverges, and `∑ 1/e²` converges. So its
results hold for two particles in a box.

## Key results

* `summable_box` : `∑ 1/e(n)²` converges.
* `tendsto_box` : `∑ 1/e(n)` grows without bound.
* `box_amplitude` : with the amplitude at rest held fixed, the amplitude in the box has a limit
  without a cut-off.
* `box_repulsive` : **a repulsive contact interaction in the box disappears.**

## Hypotheses

`κ > 0`. For a pair with the reduced mass `m` it is `(2πħ/L)²/(2m)`. The mode at rest, `n = 0`, is
left out. Space has three dimensions. In one dimension the first sum would converge, and in four the
second would diverge.
-/

namespace PhyslibQuantumMechanics.QuantumFields.Contact

open Filter Topology

/-- The modes of the box, without the one at rest. -/
abbrev BoxMode : Type := {n : Fin 3 → ℤ // n ≠ 0}

/-- The kinetic energy of a mode of the box. -/
noncomputable def boxEnergy (κ : ℝ) (n : BoxMode) : ℝ := κ * ∑ i, (n.1 i : ℝ) ^ 2

variable {κ : ℝ}

lemma one_le_sum_sq (n : BoxMode) : (1 : ℝ) ≤ ∑ i, (n.1 i : ℝ) ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 n.2
  have h1 : (1 : ℤ) ≤ (n.1 i) ^ 2 := Int.one_le_abs (pow_ne_zero 2 hi) |>.trans_eq (abs_sq _)
  have h2 : (1 : ℝ) ≤ (n.1 i : ℝ) ^ 2 := by exact_mod_cast h1
  exact h2.trans (Finset.single_le_sum (f := fun i => (n.1 i : ℝ) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

lemma boxEnergy_pos (hκ : 0 < κ) (n : BoxMode) : 0 < boxEnergy κ n :=
  mul_pos hκ (one_pos.trans_le (one_le_sum_sq n))

/-- One of the three factors that bound `1/e²`. -/
noncomputable def factor (a : ℤ) : ℝ := (1 + (a : ℝ) ^ 2) ^ (-(2 / 3) : ℝ)

lemma factor_nonneg (a : ℤ) : 0 ≤ factor a := by unfold factor; positivity

lemma summable_factor : Summable factor := by
  refine Summable.of_norm_bounded_eventually
    (Real.summable_abs_int_rpow (b := 4 / 3) (by norm_num)) ?_
  filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with a ha
  have ha' : (0 : ℝ) < |(a : ℝ)| := abs_pos.2 (by exact_mod_cast ha)
  rw [Real.norm_of_nonneg (factor_nonneg a), factor]
  have h : |(a : ℝ)| ^ (-(4 / 3) : ℝ) = ((a : ℝ) ^ 2) ^ (-(2 / 3) : ℝ) := by
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul ha'.le]; norm_num
  have h0 : 0 < (a : ℝ) ^ 2 := by rw [← sq_abs]; positivity
  rw [h]
  exact Real.rpow_le_rpow_of_nonpos h0 (by linarith) (by norm_num)

lemma inv_sq_le_factor (n : BoxMode) :
    ((∑ i, (n.1 i : ℝ) ^ 2)⁻¹) ^ 2 ≤ 4 * (factor (n.1 0) * (factor (n.1 1) * factor (n.1 2))) := by
  have h1 := one_le_sum_sq n
  set S := ∑ i, (n.1 i : ℝ) ^ 2 with hS
  have hx : ∀ i, 1 + (n.1 i : ℝ) ^ 2 ≤ 2 * S := fun i => by
    have := Finset.single_le_sum (f := fun i => (n.1 i : ℝ) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
    simp only [← hS] at this
    linarith
  have h2 : (2 * S) ^ (-(2 / 3) : ℝ) * ((2 * S) ^ (-(2 / 3) : ℝ) * (2 * S) ^ (-(2 / 3) : ℝ)) =
      ((2 * S) ^ 2)⁻¹ := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_neg (by positivity)]
    norm_num
  have h3 : ∀ i, (2 * S) ^ (-(2 / 3) : ℝ) ≤ factor (n.1 i) := fun i => by
    unfold factor
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (hx i) (by norm_num)
  calc (S⁻¹) ^ 2 = 4 * ((2 * S) ^ 2)⁻¹ := by field_simp; norm_num
    _ ≤ _ := by
      rw [← h2]
      have h0 : 0 ≤ (2 * S) ^ (-(2 / 3) : ℝ) := by positivity
      gcongr
      · exact factor_nonneg _
      · exact h3 0
      · exact factor_nonneg _
      · exact h3 1
      · exact h3 2

/-- **The sum of the inverse squares converges** in three dimensions. -/
theorem summable_box (κ : ℝ) : Summable fun n => ((boxEnergy κ n)⁻¹) ^ 2 := by
  have h0 : Summable fun b : ℤ × ℤ => factor b.1 * factor b.2 :=
    Summable.mul_of_nonneg (f := factor) (g := factor) summable_factor summable_factor
      (fun a => factor_nonneg a) fun a => factor_nonneg a
  have h1 : Summable fun a : ℤ × ℤ × ℤ => factor a.1 * (factor a.2.1 * factor a.2.2) :=
    Summable.mul_of_nonneg (f := factor) (g := fun b : ℤ × ℤ => factor b.1 * factor b.2)
      summable_factor h0 (fun a => factor_nonneg a)
      fun b => mul_nonneg (factor_nonneg b.1) (factor_nonneg b.2)
  have hinj : Function.Injective fun n : BoxMode => (n.1 0, n.1 1, n.1 2) := fun n k h => by
    simp only [Prod.mk.injEq] at h
    ext i
    fin_cases i
    exacts [h.1, h.2.1, h.2.2]
  have h2 := ((h1.comp_injective hinj).mul_left 4).mul_left ((κ⁻¹) ^ 2)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h2
  rw [boxEnergy, mul_inv, mul_pow]
  exact mul_le_mul_of_nonneg_left (inv_sq_le_factor n) (by positivity)

/-- The modes `(k + 1, a, b)` with `a, b ≤ k`. There are `(k + 1)²` of them. -/
def face (x : Σ k : ℕ, Fin (k + 1) × Fin (k + 1)) : BoxMode :=
  ⟨![(x.1 : ℤ) + 1, (x.2.1 : ℕ), (x.2.2 : ℕ)], fun h => by
    have := congrFun h 0
    simp at this
    omega⟩

lemma face_injective : Function.Injective face := by
  rintro ⟨k, a, b⟩ ⟨k', a', b'⟩ h
  have h' := congrArg Subtype.val h
  have h0 := congrFun h' 0
  have h1 := congrFun h' 1
  have h2 := congrFun h' 2
  simp [face] at h0 h1 h2
  subst h0
  simp [Fin.ext_iff, h1, h2]

/-- **The sum of the inverse energies diverges** in three dimensions: each face of the cube adds the
same amount. -/
theorem not_summable_box (hκ : 0 < κ) : ¬ Summable fun n => (boxEnergy κ n)⁻¹ := by
  intro h
  have h1 := (h.comp_injective face_injective).sigma
  have h2 := h1.tendsto_atTop_zero
  have h3 : ∀ k : ℕ, (3 * κ)⁻¹ ≤ ∑' c, (fun n => (boxEnergy κ n)⁻¹) (face ⟨k, c⟩) := by
    intro k
    rw [tsum_fintype]
    have h4 : ∀ c : Fin (k + 1) × Fin (k + 1),
        (3 * κ * ((k : ℝ) + 1) ^ 2)⁻¹ ≤ (boxEnergy κ (face ⟨k, c⟩))⁻¹ := fun c => by
      refine inv_anti₀ (boxEnergy_pos hκ _) ?_
      have ha : ((c.1 : ℕ) : ℝ) ≤ k + 1 := by exact_mod_cast c.1.2.le
      have hb : ((c.2 : ℕ) : ℝ) ≤ k + 1 := by exact_mod_cast c.2.2.le
      have ha2 := pow_le_pow_left₀ (by positivity) ha 2
      have hb2 := pow_le_pow_left₀ (by positivity) hb 2
      have : boxEnergy κ (face ⟨k, c⟩) =
          κ * (((k : ℝ) + 1) ^ 2 + ((c.1 : ℕ) : ℝ) ^ 2 + ((c.2 : ℕ) : ℝ) ^ 2) := by
        simp [boxEnergy, face, Fin.sum_univ_three]
      rw [this]
      nlinarith
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun c _ => h4 c)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    field_simp
  have h5 := ge_of_tendsto' h2 h3
  have : 0 < (3 * κ)⁻¹ := by positivity
  linarith

theorem tendsto_box (hκ : 0 < κ) :
    Tendsto (fun s : Finset BoxMode => ∑ n ∈ s, (boxEnergy κ n)⁻¹) atTop atTop := by
  have h0 : ∀ n, 0 ≤ (boxEnergy κ n)⁻¹ := fun n => (inv_pos.2 (boxEnergy_pos hκ n)).le
  refine tendsto_atTop_atTop_of_monotone
    (fun s t h => Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => h0 i) fun b => ?_
  by_contra hb
  push Not at hb
  exact not_summable_box hκ (summable_of_sum_le h0 fun s => (hb s).le)

/-- **Contact interactions in a box have a limit without a cut-off.** -/
theorem box_amplitude (hκ : 0 < κ) {z : ℂ} (hz : ∀ n, z ≠ boxEnergy κ n) {G : ℝ}
    (h0 : (G : ℂ)⁻¹ - ∑' n, z * ((boxEnergy κ n : ℂ) * (z - boxEnergy κ n))⁻¹ ≠ 0) :
    Tendsto (fun s => amplitude (bare (boxEnergy κ) G s) (bubble (boxEnergy κ) s z)) atTop
      (𝓝 ((G : ℂ)⁻¹ - ∑' n, z * ((boxEnergy κ n : ℂ) * (z - boxEnergy κ n))⁻¹)⁻¹) :=
  tendsto_amplitude (boxEnergy_pos hκ) hz (summable_box κ) (tendsto_box hκ) h0

/-- **A repulsive contact interaction in a box disappears** as the cut-off is removed. -/
theorem box_repulsive (hκ : 0 < κ) {g : Finset BoxMode → ℝ} (hg : ∀ s, 0 ≤ g s) :
    Tendsto (fun s => atRest (boxEnergy κ) (g s) s) atTop (𝓝 0) :=
  tendsto_repulsive (tendsto_box hκ) hg

end PhyslibQuantumMechanics.QuantumFields.Contact
