/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.States.SpinHalf
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Two-level Hamiltonians

## Overview

Every Hermitian 2×2 matrix is `ε + d·σ` with one real number `ε` and one real vector `d`, so its
energies are `ε ± |d|`. This file gives that decomposition, the eigenvalue equations for two columns of a real two-level
matrix, and small facts on Hermitian and unitary matrices.

## Key results

* `exists_unique_axis` : the numbers `ε`, `d` exist and are unique.
* `eigenvalue_iff` : the energies are exactly `ε + |d|` and `ε - |d|`.
* `real_mulVec_upper`, `real_mulVec_lower` : for `((E₀+δ, g), (g, E₀-δ))` with
  `W² = δ² + g²` the columns `(g, W-δ)` and `(W-δ, -g)` satisfy the equations for `E₀ ± W`. They are eigenvectors when
  `g ≠ 0` or `W ≠ δ`. Otherwise both vanish.
* `eigenvalue_of_hermitian_unitary` : a matrix that is Hermitian and unitary has only the
  eigenvalues `1` and `-1`.
* `complex_mean_of_real_eigenvalues` : real eigenvalues do not make the averages real.
* `normSq_superposition_eq_mixture_add` : a superposition differs from the mixture with the same
  weights by the cross term `2√(p(1-p)) Re(x* y)`.
* `double_angle_coupling` : a coupling `β k² e^{-2iφ}` gives a vector `d` that turns twice when the
  direction of `k` turns once.
-/

namespace PhyslibQuantumMechanics.TwoLevel

open Complex Matrix PhyslibQuantumMechanics.SpinHalf
open scoped ComplexConjugate

/-! ## A. `ε + d·σ` -/

/-- The matrix `ε + x σ₁ + y σ₂ + z σ₃`. -/
noncomputable def shifted (ε x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (ε : ℂ) • 1 + axisMatrix x y z

lemma shifted_eq (ε x y z : ℝ) :
    shifted ε x y z = !![(ε + z : ℂ), x - I * y; x + I * y, ε - z] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shifted, axisMatrix, sub_eq_add_neg]

lemma shifted_isHermitian (ε x y z : ℝ) : (shifted ε x y z).IsHermitian := by
  rw [shifted_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]; ring

/-- **Every Hermitian 2×2 matrix is `ε + d·σ` for exactly one `ε` and one `d`.** -/
theorem exists_unique_axis {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    ∃! p : ℝ × ℝ × ℝ × ℝ, A = shifted p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have h00 : conj (A 0 0) = A 0 0 := hA.apply 0 0
  have h11 : conj (A 1 1) = A 1 1 := hA.apply 1 1
  have h01 : conj (A 1 0) = A 0 1 := hA.apply 0 1
  obtain ⟨a, ha⟩ := Complex.conj_eq_iff_real.mp h00
  obtain ⟨d, hd⟩ := Complex.conj_eq_iff_real.mp h11
  refine ⟨((a + d) / 2, (A 1 0).re, (A 1 0).im, (a - d) / 2), ?_, ?_⟩
  · ext i j
    rw [shifted_eq]
    fin_cases i <;> fin_cases j
    · simp [ha]; ring
    · simp only [Fin.zero_eta, Fin.mk_one, ← h01]
      apply Complex.ext <;> simp
    · apply Complex.ext <;> simp
    · simp [hd]; ring
  · rintro ⟨ε, x, y, z⟩ h
    rw [shifted_eq] at h
    have e00 := congrFun (congrFun h 0) 0
    have e11 := congrFun (congrFun h 1) 1
    have e10 := congrFun (congrFun h 1) 0
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one] at e00 e11 e10
    rw [ha] at e00
    rw [hd] at e11
    have f00 : a = ε + z := by exact_mod_cast e00
    have f11 : d = ε - z := by exact_mod_cast e11
    rw [e10]
    simp only [Prod.mk.injEq]
    refine ⟨by linarith, by simp, by simp, by linarith⟩

lemma det_shifted (ε x y z : ℝ) :
    (shifted ε x y z).det = ((ε ^ 2 - (x ^ 2 + y ^ 2 + z ^ 2) : ℝ) : ℂ) := by
  rw [shifted_eq, det_fin_two_of]
  push_cast
  linear_combination (y : ℂ) ^ 2 * I_sq

/-- **The energies of `ε + d·σ` are exactly `ε ± |d|`.** -/
theorem eigenvalue_iff (ε x y z μ : ℝ) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ shifted ε x y z *ᵥ v = (μ : ℂ) • v) ↔
      μ = ε + √(x ^ 2 + y ^ 2 + z ^ 2) ∨ μ = ε - √(x ^ 2 + y ^ 2 + z ^ 2) := by
  have hs : √(x ^ 2 + y ^ 2 + z ^ 2) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : ∀ v : Fin 2 → ℂ, shifted ε x y z *ᵥ v = (μ : ℂ) • v ↔
      shifted (ε - μ) x y z *ᵥ v = 0 := fun v => by
    have : shifted (ε - μ) x y z *ᵥ v = shifted ε x y z *ᵥ v - (μ : ℂ) • v := by
      simp only [shifted, add_mulVec, smul_mulVec, one_mulVec]
      push_cast; rw [sub_smul]; abel
    rw [this, sub_eq_zero]
  simp_rw [h1]
  rw [exists_mulVec_eq_zero_iff, det_shifted]
  have h2 : (((ε - μ) ^ 2 - (x ^ 2 + y ^ 2 + z ^ 2) : ℝ) : ℂ) = 0 ↔
      (μ - ε - √(x ^ 2 + y ^ 2 + z ^ 2)) * (μ - ε + √(x ^ 2 + y ^ 2 + z ^ 2)) = 0 := by
    rw [Complex.ofReal_eq_zero]
    constructor <;> intro h <;> linarith [hs]
  rw [h2, mul_eq_zero]
  constructor
  · rintro (h | h)
    · left; linarith
    · right; linarith
  · rintro (h | h)
    · left; linarith
    · right; linarith

/-! ## B. Real two-level matrices -/

/-- The matrix `((E₀+δ, g), (g, E₀-δ))`. -/
noncomputable def realHam (E₀ δ g : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((E₀ + δ : ℝ) : ℂ), (g : ℂ); (g : ℂ), ((E₀ - δ : ℝ) : ℂ)]

lemma realHam_eq (E₀ δ g : ℝ) : realHam E₀ δ g = shifted E₀ g 0 δ := by
  rw [shifted_eq, realHam]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The column `(g, W-δ)` satisfies the equation for `E₀ + W` and is an eigenvector if nonzero. -/
theorem real_mulVec_upper {δ g W : ℝ} (hW : W ^ 2 = δ ^ 2 + g ^ 2) (E₀ : ℝ) :
    realHam E₀ δ g *ᵥ ![(g : ℂ), ((W - δ : ℝ) : ℂ)] =
      ((E₀ + W : ℝ) : ℂ) • ![(g : ℂ), ((W - δ : ℝ) : ℂ)] := by
  have hW' : (W : ℂ) ^ 2 = (δ : ℂ) ^ 2 + (g : ℂ) ^ 2 := by exact_mod_cast hW
  ext i
  fin_cases i <;> simp [realHam, mulVec, dotProduct, Fin.sum_univ_two]
  · ring
  · linear_combination -hW'

/-- The column `(W-δ, -g)` satisfies the equation for `E₀ - W` and is an eigenvector if nonzero. -/
theorem real_mulVec_lower {δ g W : ℝ} (hW : W ^ 2 = δ ^ 2 + g ^ 2) (E₀ : ℝ) :
    realHam E₀ δ g *ᵥ ![((W - δ : ℝ) : ℂ), -(g : ℂ)] =
      ((E₀ - W : ℝ) : ℂ) • ![((W - δ : ℝ) : ℂ), -(g : ℂ)] := by
  have hW' : (W : ℂ) ^ 2 = (δ : ℂ) ^ 2 + (g : ℂ) ^ 2 := by exact_mod_cast hW
  ext i
  fin_cases i <;> simp [realHam, mulVec, dotProduct, Fin.sum_univ_two]
  · linear_combination hW'
  · ring

/-- The two columns are orthogonal. -/
theorem amp_upper_lower (δ g W : ℝ) :
    amp ![(g : ℂ), ((W - δ : ℝ) : ℂ)] ![((W - δ : ℝ) : ℂ), -(g : ℂ)] = 0 := by
  simp only [amp, cons_val_zero, cons_val_one, conj_ofReal]; ring

/-- The matrix `((3, 6), (6, -2))` has energies `7` and `-6`, with columns `(3, 2)` and
`(2, -3)`. -/
example : (!![3, 6; 6, -2] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![3, 2] = (7 : ℂ) • ![3, 2] ∧
    (!![3, 6; 6, -2] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![2, -3] = (-6 : ℂ) • ![2, -3] := by
  constructor <;> ext i <;> fin_cases i <;>
    simp [mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- **A coupling that turns twice.** `β k² e^{-2iφ}` off the diagonal is `d·σ` with
`d = βk² (cos 2φ, sin 2φ, 0)`. -/
theorem double_angle_coupling (β k φ : ℝ) :
    axisMatrix (β * k ^ 2 * Real.cos (2 * φ)) (β * k ^ 2 * Real.sin (2 * φ)) 0 =
      !![0, β * k ^ 2 * exp (-(2 * φ * I)); β * k ^ 2 * exp (2 * φ * I), 0] := by
  have h1 : exp (2 * φ * I) = (Real.cos (2 * φ) : ℂ) + (Real.sin (2 * φ) : ℂ) * I := by
    rw [← exp_phase]; push_cast; rfl
  have h2 : exp (-(2 * φ * I)) = (Real.cos (2 * φ) : ℂ) - (Real.sin (2 * φ) : ℂ) * I := by
    rw [show -(2 * (φ : ℂ) * I) = ((-(2 * φ) : ℝ) : ℂ) * I by push_cast; ring, exp_phase]
    rw [Real.cos_neg, Real.sin_neg]; push_cast; ring
  rw [h1, h2, axisMatrix]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- After a quarter turn of `k` the vector `d` is reversed. -/
theorem double_angle_coupling_quarter (β k φ : ℝ) :
    axisMatrix (β * k ^ 2 * Real.cos (2 * (φ + Real.pi / 2)))
        (β * k ^ 2 * Real.sin (2 * (φ + Real.pi / 2))) 0 =
      -axisMatrix (β * k ^ 2 * Real.cos (2 * φ)) (β * k ^ 2 * Real.sin (2 * φ)) 0 := by
  rw [show 2 * (φ + Real.pi / 2) = 2 * φ + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi]
  ext i j; fin_cases i <;> fin_cases j <;> simp [axisMatrix] <;> ring

/-! ## C. Hermitian and unitary matrices -/

/-- **Hermitian and unitary together** leave only the eigenvalues `1` and `-1`. -/
theorem eigenvalue_of_hermitian_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (hU : Aᴴ * A = 1) {v : n → ℂ} (hv : v ≠ 0) {μ : ℂ}
    (h : A *ᵥ v = μ • v) : μ = 1 ∨ μ = -1 := by
  have h1 : A * A = 1 := by rw [hA.eq] at hU; exact hU
  have h2 : (μ * μ) • v = v := by
    calc (μ * μ) • v = A *ᵥ (A *ᵥ v) := by rw [h, mulVec_smul, h, smul_smul]
      _ = v := by rw [mulVec_mulVec, h1, one_mulVec]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have h3 : μ * μ * v i = v i := congrFun h2 i
  have h4 : μ * μ = 1 := mul_right_cancel₀ hi (by rw [h3, one_mul])
  exact mul_self_eq_one_iff.mp h4

/-- **Real eigenvalues are not enough.** `((1, 2), (0, -1))` has the eigenvalues `1` and `-1`, but
its average in the state `(1, i)/√2` is `i`. -/
theorem complex_mean_of_real_eigenvalues :
    (!![1, 2; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 0] = (1 : ℂ) • ![1, 0] ∧
    (!![1, 2; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, -1] = (-1 : ℂ) • ![1, -1] ∧
    amp ![1, I] ((!![1, 2; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, I]) / 2 = I := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  · simp [amp, mulVec, dotProduct, Fin.sum_univ_two]

/-! ## D. Superposition against mixture -/

/-- **Superposition and mixture.** With weights `p`, `1 - p` on two states whose amplitudes for
some result are `x` and `y`, the superposition has the probability of the mixture plus
`2√(p(1-p)) Re(x* y)`. -/
theorem normSq_superposition_eq_mixture_add {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (x y : ℂ) :
    normSq ((√p : ℂ) * x + (√(1 - p) : ℂ) * y) =
      p * normSq x + (1 - p) * normSq y + 2 * √(p * (1 - p)) * (conj x * y).re := by
  have h1 : √p ^ 2 = p := Real.sq_sqrt hp
  have h2 : √(1 - p) ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
  rw [Real.sqrt_mul hp]
  generalize √p = u at *
  generalize √(1 - p) = v at *
  simp [normSq_apply]
  linear_combination (x.re ^ 2 + x.im ^ 2) * h1 + (y.re ^ 2 + y.im ^ 2) * h2

/-- For the two levels themselves the cross term is absent, so energy counts cannot tell the two
apart. -/
theorem energy_counts_same {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    prob ![1, 0] ![(√p : ℂ), (√(1 - p) : ℂ)] = p ∧
      prob ![0, 1] ![(√p : ℂ), (√(1 - p) : ℂ)] = 1 - p := by
  constructor
  · rw [prob_z_up]; simp [normSq_ofReal, Real.mul_self_sqrt hp]
  · rw [prob_z_down]; simp [normSq_ofReal, Real.mul_self_sqrt (sub_nonneg.mpr hp1)]

/-- Weights `1/3`, `2/3` in phase have overlap `(3 + 2√2)/6 ≈ 0.971` with the equal
superposition. -/
theorem overlap_third_two_thirds :
    ((√(1 / 3) + √(2 / 3)) / √2) ^ 2 = (3 + 2 * √2) / 6 := by
  have h1 : √(1 / 3 : ℝ) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have h2 : √(2 / 3 : ℝ) = √2 * √(1 / 3) := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; norm_num
  have h3 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [h2, div_pow, h3]
  linear_combination (1 + √2) ^ 2 / 2 * h1 + h3 / 6

/-- A contraction with complex components: `|⟨f, g⟩|² = 16/81`. -/
example : normSq ((conj 1 * (2 * I) + conj (2 * I) * 1 + conj (-2) * 2) / 9) = 16 / 81 := by
  have : (conj (1 : ℂ) * (2 * I) + conj (2 * I) * 1 + conj (-2) * 2) / 9 = ((-(4 / 9) : ℝ) : ℂ) := by
    simp only [map_one, map_mul, map_neg, conj_I, map_ofNat]; push_cast; ring
  rw [this, normSq_ofReal]; norm_num

end PhyslibQuantumMechanics.TwoLevel
