/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Two identical particles

## Overview

`pair s φ` is the wave `(φ₀(x) φ₁(y) + s φ₁(x) φ₀(y))/√2` of two particles in the states `φ₀` and
`φ₁`, with `s = 1` for the symmetric and `s = -1` for the antisymmetric one. Every mean value needed
here reduces to one-particle integrals `el μ F i j = ∫ φᵢ* F φⱼ`.

## Key results

* `swap_eigenvalue` : a swap that squares to one has only the eigenvalues `±1`.
* `pair_swap`, `pair_diagonal`, `pair_same_state` : exchange symmetry; the antisymmetric wave is
  zero where the particles meet, and vanishes if both states are the same.
* `pair_mean` : the mean of `∑ⱼ cⱼ Fⱼ(x) Gⱼ(y)`.
* `pair_normalised` : the pair is normalised when `φ₀`, `φ₁` are orthonormal.
* `pair_both_in_region` : the chance to find both in a region is `p₀ p₁ + s |S|²`, with `S` the
  overlap integral over the region.
* `pair_distance_sq` : `⟨(x-y)²⟩ = ⟨x²⟩₀ + ⟨x²⟩₁ - 2⟨x⟩₀⟨x⟩₁ - 2s |x₀₁|²`.
-/

namespace PhyslibQuantumMechanics.TwoIdentical

open MeasureTheory
open scoped ComplexConjugate

/-- **Swapping twice does nothing**, so the swap has only the eigenvalues `1` and `-1`. -/
theorem swap_eigenvalue {V : Type*} [AddCommGroup V] [Module ℂ V] {P : V →ₗ[ℂ] V}
    (hP : ∀ v, P (P v) = v) {c : ℂ} {v : V} (hv : v ≠ 0) (h : P v = c • v) : c = 1 ∨ c = -1 := by
  have h1 : (c * c - 1) • v = 0 := by
    rw [sub_smul, one_smul, mul_smul, ← h, ← map_smul, ← h, hP, sub_self]
  have h2 := (smul_eq_zero.mp h1).resolve_right hv
  exact mul_self_eq_one_iff.mp (by linear_combination h2)

variable {α : Type*}

/-- `(φ₀(x) φ₁(y) + s φ₁(x) φ₀(y))/√2`. -/
noncomputable def pair (s : ℝ) (φ : Fin 2 → α → ℂ) (x y : α) : ℂ :=
  (1 / √2 : ℝ) * (φ 0 x * φ 1 y + s * (φ 1 x * φ 0 y))

/-- Exchange multiplies the pair by `s`, when `s² = 1`. -/
theorem pair_swap {s : ℝ} (hs : s ^ 2 = 1) (φ : Fin 2 → α → ℂ) (x y : α) :
    pair s φ y x = s * pair s φ x y := by
  have hs' : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  rw [pair, pair]
  linear_combination (-((1 / √2 : ℝ) : ℂ) * (φ 1 x * φ 0 y)) * hs'

/-- The antisymmetric pair is zero where the particles meet. -/
theorem pair_diagonal (φ : Fin 2 → α → ℂ) (x : α) : pair (-1) φ x x = 0 := by
  rw [pair]; push_cast; ring

/-- **Exclusion.** The antisymmetric pair is zero if both particles are in the same state. -/
theorem pair_same_state {φ : Fin 2 → α → ℂ} (h : φ 0 = φ 1) (x y : α) : pair (-1) φ x y = 0 := by
  rw [pair, h]; push_cast; ring

variable [MeasurableSpace α] (μ : Measure α)

/-- `∫ φᵢ* F φⱼ`. -/
noncomputable def el (φ : Fin 2 → α → ℂ) (F : α → ℂ) (i j : Fin 2) : ℂ :=
  ∫ x, conj (φ i x) * F x * φ j x ∂μ

variable {μ}

/-- **Means of a pair.** For finitely many products `cⱼ Fⱼ(x) Gⱼ(y)`,
`∫∫ (∑ cⱼ Fⱼ Gⱼ) |Ψ|² = ∑ cⱼ ½ (F₀₀G₁₁ + s F₀₁G₁₀ + s F₁₀G₀₁ + s² F₁₁G₀₀)`. -/
theorem pair_mean {ι : Type*} (S : Finset ι) (s : ℝ) (φ : Fin 2 → α → ℂ) (c : ι → ℂ)
    (F G : ι → α → ℂ)
    (hF : ∀ j ∈ S, ∀ a b, Integrable (fun x => conj (φ a x) * F j x * φ b x) μ)
    (hG : ∀ j ∈ S, ∀ a b, Integrable (fun x => conj (φ a x) * G j x * φ b x) μ) :
    ∫ x, ∫ y, (∑ j ∈ S, c j * F j x * G j y) * (conj (pair s φ x y) * pair s φ x y) ∂μ ∂μ =
      ∑ j ∈ S, c j * (1 / 2 * (el μ φ (F j) 0 0 * el μ φ (G j) 1 1 +
        s * (el μ φ (F j) 0 1 * el μ φ (G j) 1 0) + s * (el μ φ (F j) 1 0 * el μ φ (G j) 0 1) +
          s ^ 2 * (el μ φ (F j) 1 1 * el μ φ (G j) 0 0))) := by
  have hr : ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  set f : ι → Fin 2 → Fin 2 → α → ℂ := fun j a b x => conj (φ a x) * F j x * φ b x with hf
  set g : ι → Fin 2 → Fin 2 → α → ℂ := fun j a b x => conj (φ a x) * G j x * φ b x with hg
  have e : ∀ x y, (∑ j ∈ S, c j * F j x * G j y) * (conj (pair s φ x y) * pair s φ x y) =
      ∑ j ∈ S, (c j / 2 * f j 0 0 x * g j 1 1 y + c j / 2 * s * f j 0 1 x * g j 1 0 y +
        c j / 2 * s * f j 1 0 x * g j 0 1 y + c j / 2 * s ^ 2 * f j 1 1 x * g j 0 0 y) :=
    fun x y => by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [pair, hf, hg, map_mul, map_add, Complex.conj_ofReal]
      linear_combination (c j * F j x * G j y * (conj (φ 0 x) * conj (φ 1 y) +
        s * (conj (φ 1 x) * conj (φ 0 y))) * (φ 0 x * φ 1 y + s * (φ 1 x * φ 0 y))) * hr
  have iG : ∀ j ∈ S, ∀ a b (z : ℂ), Integrable (fun y => z * g j a b y) μ := fun j hj a b z =>
    (hG j hj a b).const_mul z
  have iF : ∀ j ∈ S, ∀ a b (z w : ℂ), Integrable (fun x => z * f j a b x * w) μ :=
    fun j hj a b z w => ((hF j hj a b).const_mul z).mul_const w
  have inner : ∀ x, ∫ y, (∑ j ∈ S, c j * F j x * G j y) *
      (conj (pair s φ x y) * pair s φ x y) ∂μ =
      ∑ j ∈ S, (c j / 2 * f j 0 0 x * el μ φ (G j) 1 1 + c j / 2 * s * f j 0 1 x * el μ φ (G j) 1 0 +
        c j / 2 * s * f j 1 0 x * el μ φ (G j) 0 1 +
          c j / 2 * s ^ 2 * f j 1 1 x * el μ φ (G j) 0 0) := fun x => by
    simp_rw [e]
    have i3 : ∀ j ∈ S, Integrable (fun y => c j / 2 * f j 0 0 x * g j 1 1 y +
        c j / 2 * s * f j 0 1 x * g j 1 0 y) μ := fun j hj => (iG j hj _ _ _).add (iG j hj _ _ _)
    have i4 : ∀ j ∈ S, Integrable (fun y => c j / 2 * f j 0 0 x * g j 1 1 y +
        c j / 2 * s * f j 0 1 x * g j 1 0 y + c j / 2 * s * f j 1 0 x * g j 0 1 y) μ :=
      fun j hj => (i3 j hj).add (iG j hj _ _ _)
    have i5 : ∀ j ∈ S, Integrable (fun y => c j / 2 * f j 0 0 x * g j 1 1 y +
        c j / 2 * s * f j 0 1 x * g j 1 0 y + c j / 2 * s * f j 1 0 x * g j 0 1 y +
          c j / 2 * s ^ 2 * f j 1 1 x * g j 0 0 y) μ := fun j hj => (i4 j hj).add (iG j hj _ _ _)
    rw [integral_finsetSum _ i5]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_add (i4 j hj) (iG j hj _ _ _), integral_add (i3 j hj) (iG j hj _ _ _),
      integral_add (iG j hj _ _ _) (iG j hj _ _ _)]
    simp only [integral_const_mul]; rfl
  simp_rw [inner]
  have i3 : ∀ j ∈ S, Integrable (fun x => c j / 2 * f j 0 0 x * el μ φ (G j) 1 1 +
      c j / 2 * s * f j 0 1 x * el μ φ (G j) 1 0) μ :=
    fun j hj => (iF j hj _ _ _ _).add (iF j hj _ _ _ _)
  have i4 : ∀ j ∈ S, Integrable (fun x => c j / 2 * f j 0 0 x * el μ φ (G j) 1 1 +
      c j / 2 * s * f j 0 1 x * el μ φ (G j) 1 0 + c j / 2 * s * f j 1 0 x * el μ φ (G j) 0 1) μ :=
    fun j hj => (i3 j hj).add (iF j hj _ _ _ _)
  have i5 : ∀ j ∈ S, Integrable (fun x => c j / 2 * f j 0 0 x * el μ φ (G j) 1 1 +
      c j / 2 * s * f j 0 1 x * el μ φ (G j) 1 0 + c j / 2 * s * f j 1 0 x * el μ φ (G j) 0 1 +
        c j / 2 * s ^ 2 * f j 1 1 x * el μ φ (G j) 0 0) μ :=
    fun j hj => (i4 j hj).add (iF j hj _ _ _ _)
  rw [integral_finsetSum _ i5]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_add (i4 j hj) (iF j hj _ _ _ _), integral_add (i3 j hj) (iF j hj _ _ _ _),
    integral_add (iF j hj _ _ _ _) (iF j hj _ _ _ _)]
  simp only [integral_mul_const, integral_const_mul]
  have hel : ∀ a b, ∫ x, f j a b x ∂μ = el μ φ (F j) a b := fun a b => rfl
  simp only [hel]; ring

/-- The weight of a pair with no operator: `½ (N₀₀N₁₁ + s N₀₁N₁₀ + s N₁₀N₀₁ + s² N₁₁N₀₀)`. -/
theorem pair_weight (s : ℝ) (φ : Fin 2 → α → ℂ)
    (h : ∀ a b, Integrable (fun x => conj (φ a x) * φ b x) μ) :
    ∫ x, ∫ y, conj (pair s φ x y) * pair s φ x y ∂μ ∂μ =
      1 / 2 * (el μ φ 1 0 0 * el μ φ 1 1 1 + s * (el μ φ 1 0 1 * el μ φ 1 1 0) +
        s * (el μ φ 1 1 0 * el μ φ 1 0 1) + s ^ 2 * (el μ φ 1 1 1 * el μ φ 1 0 0)) := by
  have := pair_mean (μ := μ) {()} s φ (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ _ a b => by simpa using h a b) (fun _ _ a b => by simpa using h a b)
  simpa using this

/-- **Normalisation.** If `φ₀` and `φ₁` are orthonormal and `s² = 1`, the pair has total weight
one. -/
theorem pair_normalised {s : ℝ} (hs : s ^ 2 = 1) (φ : Fin 2 → α → ℂ)
    (h : ∀ a b, Integrable (fun x => conj (φ a x) * φ b x) μ)
    (ho : ∀ a b, el μ φ 1 a b = if a = b then 1 else 0) :
    ∫ x, ∫ y, conj (pair s φ x y) * pair s φ x y ∂μ ∂μ = 1 := by
  have hs' : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  rw [pair_weight s φ h]
  simp [ho, hs']; norm_num

/-- **Both in one region.** With `μ` restricted to the region, `p₀`, `p₁` the one-particle
probabilities and `S = ∫ φ₀* φ₁` over the region, the chance is `p₀ p₁ + s |S|²`. For
`p₀ = p₁ = 1/2` it is `1/4 + s |S|²`. -/
theorem pair_both_in_region {s : ℝ} (hs : s ^ 2 = 1) (φ : Fin 2 → α → ℂ) (R : Set α)
    (h : ∀ a b, Integrable (fun x => conj (φ a x) * φ b x) (μ.restrict R)) :
    ∫ x in R, ∫ y in R, conj (pair s φ x y) * pair s φ x y ∂μ ∂μ =
      el (μ.restrict R) φ 1 0 0 * el (μ.restrict R) φ 1 1 1 +
        s * (el (μ.restrict R) φ 1 0 1 * conj (el (μ.restrict R) φ 1 0 1)) := by
  have hs' : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hc : el (μ.restrict R) φ 1 1 0 = conj (el (μ.restrict R) φ 1 0 1) := by
    rw [el, el, ← integral_conj]; congr 1; funext x; simp [mul_comm]
  rw [pair_weight s φ h, hc, hs']; ring

/-- **Mean square distance.** On the line, for orthonormal `φ₀`, `φ₁`,
`⟨(x-y)²⟩ = ⟨x²⟩₀ + ⟨x²⟩₁ - 2⟨x⟩₀⟨x⟩₁ - 2s |x₀₁|²`: the symmetric pair is closer together than two
different particles, the antisymmetric one farther apart. -/
theorem pair_distance_sq {s : ℝ} (hs : s ^ 2 = 1) (φ : Fin 2 → ℝ → ℂ)
    (h0 : ∀ a b, Integrable (fun x => conj (φ a x) * φ b x))
    (h1 : ∀ a b, Integrable (fun x => conj (φ a x) * (x : ℂ) * φ b x))
    (h2 : ∀ a b, Integrable (fun x => conj (φ a x) * (x : ℂ) ^ 2 * φ b x))
    (ho : ∀ a b, el volume φ 1 a b = if a = b then 1 else 0) :
    ∫ x : ℝ, ∫ y : ℝ, ((x : ℂ) - y) ^ 2 * (conj (pair s φ x y) * pair s φ x y) =
      el volume φ (fun x => (x : ℂ) ^ 2) 0 0 + el volume φ (fun x => (x : ℂ) ^ 2) 1 1 -
        2 * (el volume φ (fun x => (x : ℂ)) 0 0 * el volume φ (fun x => (x : ℂ)) 1 1) -
          2 * s * (el volume φ (fun x => (x : ℂ)) 0 1 *
            conj (el volume φ (fun x => (x : ℂ)) 0 1)) := by
  have hs' : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hc : el volume φ (fun x => (x : ℂ)) 1 0 = conj (el volume φ (fun x => (x : ℂ)) 0 1) := by
    rw [el, el, ← integral_conj]; congr 1; funext x; simp; ring
  have key := pair_mean (μ := volume) (Finset.univ : Finset (Fin 3)) s φ ![1, 1, -2]
    ![fun x => (x : ℂ) ^ 2, 1, fun x => (x : ℂ)] ![1, fun x => (x : ℂ) ^ 2, fun x => (x : ℂ)]
    (fun j _ a b => by
      fin_cases j
      · exact h2 a b
      · simpa using h0 a b
      · exact h1 a b)
    (fun j _ a b => by
      fin_cases j
      · simpa using h0 a b
      · exact h2 a b
      · exact h1 a b)
  have e : ∀ x y : ℝ, ((x : ℂ) - y) ^ 2 = ∑ j : Fin 3, (![1, 1, -2] : Fin 3 → ℂ) j *
      (![fun x => (x : ℂ) ^ 2, 1, fun x => (x : ℂ)] : Fin 3 → ℝ → ℂ) j x *
        (![1, fun x => (x : ℂ) ^ 2, fun x => (x : ℂ)] : Fin 3 → ℝ → ℂ) j y := fun x y => by
    simp [Fin.sum_univ_three]; ring
  simp_rw [e]
  rw [key]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    ho, hs']
  simp
  linear_combination (-2 * s * el volume φ (fun x => (x : ℂ)) 0 1) * hc

end PhyslibQuantumMechanics.TwoIdentical
