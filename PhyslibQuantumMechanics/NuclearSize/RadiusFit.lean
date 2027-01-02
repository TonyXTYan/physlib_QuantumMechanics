/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Fitting charge radii to many lines

## Overview

Several measured lines `y` depend linearly on a few unknowns `x`, such as the squared charge radii of
two isotopes: `y = A x + ε`. The entry `A i j` is the size coefficient of line `i` for radius `j`, once the
theory for point nuclei has been subtracted. The errors `ε` of measurement and theory have mean zero and
the covariance matrix `S`, which may link different lines.

## Key results

* `gls_mul`, `gls_covariance` : generalised least squares is unbiased, with covariance `(Aᵀ S⁻¹ A)⁻¹`.
* `mean_error`, `mean_error_mul` : the mean and the covariance of the error of any unbiased linear estimate.
* `gaussMarkov` : no unbiased linear estimate does better.
* `more_lines` : adding lines never makes the fit worse, whatever the correlations.
* `budget` : the covariance splits into one part for each independent source of error.
* `shared_error`, `shared_floor` : an error common to all lines that looks like a change of the radii
  passes to the radii in full and sets a floor, however many lines there are.
* `information_one` : for one radius and independent lines the information is `∑ Fᵢ²/σᵢ²`.
* `shared_cancel` : it drops out of every combination of the radii that it leaves alone, such as the
  difference between two isotopes.

The matrix `S` is an input. Nothing here says that quoted uncertainties are right.
-/

namespace PhyslibQuantumMechanics.NuclearSize

open Matrix MeasureTheory

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-! ## A. Generalised least squares -/

/-- The information matrix `Aᵀ S⁻¹ A` of the lines. -/
noncomputable def information (A : Matrix m n ℝ) (S : Matrix m m ℝ) : Matrix n n ℝ := Aᵀ * S⁻¹ * A

/-- The matrix that takes the lines to the generalised least-squares estimate. -/
noncomputable def gls (A : Matrix m n ℝ) (S : Matrix m m ℝ) : Matrix n m ℝ :=
  (information A S)⁻¹ * Aᵀ * S⁻¹

variable {A : Matrix m n ℝ} {S : Matrix m m ℝ}

omit [Fintype n] [DecidableEq n] in
lemma transpose_inv_of_posDef (hS : S.PosDef) : (S⁻¹)ᵀ = S⁻¹ := by
  have h := hS.inv.isHermitian
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h

omit [DecidableEq n] in
/-- If the lines tell the unknowns apart, the information matrix is positive definite. -/
lemma information_posDef (hS : S.PosDef) (hA : Function.Injective A.mulVec) :
    (information A S).PosDef := by
  have h := hS.inv.conjTranspose_mul_mul_same hA
  rwa [conjTranspose_eq_transpose_of_trivial] at h

/-- **Unbiased.** `G A = 1`, so lines without errors give back the unknowns. -/
theorem gls_mul (hS : S.PosDef) (hA : Function.Injective A.mulVec) : gls A S * A = 1 := by
  have h := (information_posDef hS hA).isUnit
  rw [gls, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, ← information]
  exact nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 h)

/-- The covariance between the estimate and any other unbiased linear estimate `L y`. -/
lemma gls_mul_transpose (hS : S.PosDef) {L : Matrix n m ℝ} (hL : L * A = 1) :
    gls A S * S * Lᵀ = (information A S)⁻¹ := by
  have h1 : S⁻¹ * S = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hS.isUnit)
  rw [gls, Matrix.mul_assoc _ S⁻¹ S, h1, Matrix.mul_one, Matrix.mul_assoc, ← transpose_mul, hL,
    transpose_one, Matrix.mul_one]

/-- **Its covariance** is the inverse of the information matrix. -/
theorem gls_covariance (hS : S.PosDef) (hA : Function.Injective A.mulVec) :
    gls A S * S * (gls A S)ᵀ = (information A S)⁻¹ :=
  gls_mul_transpose hS (gls_mul hS hA)

/-! ## B. What the covariance means -/

section Mean

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

omit [DecidableEq m] [Fintype n] [DecidableEq n] in
/-- **No bias.** With errors of mean zero the estimate `L y` has the mean `x` if `L A = 1`. The error of the
estimate is `L ε`. -/
theorem mean_error {ε : m → Ω → ℝ} (hi : ∀ i, Integrable (ε i) P) (h0 : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (L : Matrix n m ℝ) (j : n) : ∫ ω, (L *ᵥ fun i => ε i ω) j ∂P = 0 := by
  simp only [mulVec, dotProduct]
  rw [integral_finsetSum _ fun i _ => (hi i).const_mul _]
  simp [integral_const_mul, h0]

omit [DecidableEq m] [Fintype n] [DecidableEq n] in
/-- **Covariance of the estimate.** If `⟨εᵢ εₖ⟩ = S i k`, the errors `L ε` of the estimate have the
covariance `L S Lᵀ`. -/
theorem mean_error_mul {ε : m → Ω → ℝ} (hi : ∀ i k, Integrable (fun ω => ε i ω * ε k ω) P)
    (hS : ∀ i k, ∫ ω, ε i ω * ε k ω ∂P = S i k) (L : Matrix n m ℝ) (j l : n) :
    ∫ ω, (L *ᵥ fun i => ε i ω) j * (L *ᵥ fun i => ε i ω) l ∂P = (L * S * Lᵀ) j l := by
  have e : ∀ ω, (L *ᵥ fun i => ε i ω) j * (L *ᵥ fun i => ε i ω) l =
      ∑ k, ∑ i, L j i * L l k * (ε i ω * ε k ω) := fun ω => by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun i _ => (hi i k).const_mul _]
  simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun i _ => (hi i k).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, hS]; ring

end Mean

/-! ## C. The best estimate -/

/-- **Gauss-Markov.** The covariance of any unbiased linear estimate `L y` exceeds that of generalised least
squares by a positive semidefinite matrix. -/
theorem gaussMarkov (hS : S.PosDef) (hA : Function.Injective A.mulVec) {L : Matrix n m ℝ}
    (hL : L * A = 1) : (L * S * Lᵀ - (information A S)⁻¹).PosSemidef := by
  set G := gls A S with hG
  have hT : Sᵀ = S := by
    have h := hS.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  have h1 : G * S * Lᵀ = (information A S)⁻¹ := gls_mul_transpose hS hL
  have h2 : G * S * Gᵀ = (information A S)⁻¹ := gls_covariance hS hA
  have h3 : L * S * Gᵀ = (information A S)⁻¹ := by
    have h := congrArg transpose h1
    rwa [transpose_mul, transpose_mul, transpose_transpose, hT, ← Matrix.mul_assoc,
      transpose_inv_of_posDef (information_posDef hS hA)] at h
  have e : L * S * Lᵀ - (information A S)⁻¹ = (L - G) * S * (L - G)ᵀ := by
    rw [transpose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h1, h2, h3]
    abel
  rw [e, ← conjTranspose_eq_transpose_of_trivial]
  exact hS.posSemidef.mul_mul_conjTranspose_same _

/-- **For each unknown**: no unbiased linear estimate has a smaller variance. -/
theorem gaussMarkov_variance (hS : S.PosDef) (hA : Function.Injective A.mulVec) {L : Matrix n m ℝ}
    (hL : L * A = 1) (j : n) : (information A S)⁻¹ j j ≤ (L * S * Lᵀ) j j := by
  have h := (gaussMarkov hS hA hL).diag_nonneg (i := j)
  rwa [Matrix.sub_apply, sub_nonneg] at h

/-- **More lines never hurt.** Take further lines `B`, with errors that may be correlated with each other and
with the first ones. No unknown gets a larger variance. -/
theorem more_lines {k : Type*} [Fintype k] [DecidableEq k] (hS : S.PosDef)
    (hA : Function.Injective A.mulVec) {B : Matrix k n ℝ} {X : Matrix m k ℝ} {T : Matrix k k ℝ}
    (hT : (fromBlocks S X Xᵀ T).PosDef) (j : n) :
    (information (fromRows A B) (fromBlocks S X Xᵀ T))⁻¹ j j ≤ (information A S)⁻¹ j j := by
  have hA' : Function.Injective (fromRows A B).mulVec := fun x y h => hA <| by
    rw [fromRows_mulVec, fromRows_mulVec] at h
    exact (Sum.elim_eq_iff.1 h).1
  have hL : fromCols (gls A S) (0 : Matrix n k ℝ) * fromRows A B = 1 := by
    rw [fromCols_mul_fromRows, gls_mul hS hA, Matrix.zero_mul, add_zero]
  refine (gaussMarkov_variance hT hA' hL j).trans (le_of_eq ?_)
  rw [fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows, Matrix.zero_mul,
    Matrix.zero_mul, add_zero, add_zero, transpose_zero, Matrix.mul_zero, add_zero,
    gls_covariance hS hA]

/-! ## D. The error budget -/

omit [DecidableEq m] [Fintype n] [DecidableEq n] in
/-- **Budget.** If the errors come from independent sources with covariances `N s`, the covariance of the
estimate is the sum of one part for each source. -/
theorem budget {ι : Type*} (σ : Finset ι) (N : ι → Matrix m m ℝ) (L : Matrix n m ℝ) :
    L * (∑ s ∈ σ, N s) * Lᵀ = ∑ s ∈ σ, L * N s * Lᵀ := by
  rw [Matrix.mul_sum, Matrix.sum_mul]

omit [DecidableEq m] in
/-- **A shared error.** Let all lines share an error that acts like a change of the unknowns along `u`, with
variance `t`. Any unbiased linear estimate hands it on in full: it adds `t u uᵀ`. -/
theorem shared_error {L : Matrix n m ℝ} (hL : L * A = 1) (N : Matrix m m ℝ) (t : ℝ) (u : n → ℝ) :
    L * (N + t • vecMulVec (A *ᵥ u) (A *ᵥ u)) * Lᵀ = L * N * Lᵀ + t • vecMulVec u u := by
  have h : L *ᵥ (A *ᵥ u) = u := by rw [mulVec_mulVec, hL, one_mulVec]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul,
    vecMul_transpose, h]

omit [DecidableEq m] in
/-- **The floor.** So no number of lines brings the variance of unknown `j` below `t uⱼ²`. -/
theorem shared_floor {L : Matrix n m ℝ} (hL : L * A = 1) {N : Matrix m m ℝ} (hN : N.PosSemidef) (t : ℝ)
    (u : n → ℝ) (j : n) :
    t * u j ^ 2 ≤ (L * (N + t • vecMulVec (A *ᵥ u) (A *ᵥ u)) * Lᵀ) j j := by
  have h : (L * N * Lᵀ).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hN.mul_mul_conjTranspose_same L
  have h0 := h.diag_nonneg (i := j)
  rw [shared_error hL, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  nlinarith

omit [DecidableEq m] in
/-- **Where it cancels.** A combination `c · x` of the unknowns that does not change along `u` is free of the
shared error. For two isotopes with the same shared error, `u = (1, 1)`, this is the difference. -/
theorem shared_cancel {L : Matrix n m ℝ} (hL : L * A = 1) (N : Matrix m m ℝ) (t : ℝ) {u c : n → ℝ}
    (hc : c ⬝ᵥ u = 0) :
    c ⬝ᵥ ((L * (N + t • vecMulVec (A *ᵥ u) (A *ᵥ u)) * Lᵀ) *ᵥ c) = c ⬝ᵥ ((L * N * Lᵀ) *ᵥ c) := by
  have h : vecMulVec u u *ᵥ c = 0 := by
    rw [vecMulVec_mulVec, dotProduct_comm u c, hc]; simp
  rw [shared_error hL, add_mulVec, smul_mulVec, h, smul_zero, add_zero]

/-- **One radius from independent lines.** With size coefficients `Fᵢ` and variances `vᵢ` the information adds
up to `∑ Fᵢ²/vᵢ`. A line counts by its size coefficient in units of its error. -/
theorem information_one (F : m → ℝ) {v : m → ℝ} (hv : ∀ i, v i ≠ 0) :
    information (Matrix.of fun i (_ : Unit) => F i) (diagonal v) () () = ∑ i, F i ^ 2 / v i := by
  have h : (diagonal v)⁻¹ = diagonal fun i => (v i)⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (hv i))
  rw [information, h, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diagonal_mul, transpose_apply, Matrix.of_apply]
  ring

end PhyslibQuantumMechanics.NuclearSize
