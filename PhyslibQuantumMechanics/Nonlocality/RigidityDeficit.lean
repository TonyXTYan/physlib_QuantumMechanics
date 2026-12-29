/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.CHSH

/-!
# Two sums of squares for CHSH rigidity

Small deficit from the *positive* bound controls two different errors on the
given state. The first compares Alice's observables with the sum and difference
of Bob's. The second measures the failure of anticommutation within each arm.
Both vanish at saturation. The estimates are state dependent throughout.

We work with commuting arms on any complex inner product space. A binary
projective observable is a linear isometry squaring to the identity. On a
Hilbert space every self-adjoint involution has this form. The score is the
real part of the CHSH expectation in the convention of `CHSH.chsh`.
-/

namespace PhyslibQuantumMechanics.CHSH.Rigidity

noncomputable section
open scoped InnerProductSpace
open Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Two binary observables at one station, in order of their settings. -/
structure Arm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  /-- Observable at setting zero. -/
  first : E →ₗᵢ[ℂ] E
  /-- Observable at setting one. -/
  second : E →ₗᵢ[ℂ] E
  /-- The first reflection squares to the identity. -/
  first_sq : ∀ u, first (first u) = u
  /-- The second reflection squares to the identity. -/
  second_sq : ∀ u, second (second u) = u

/-- A choice of two settings per arm. All operators from opposite arms commute. -/
structure Test (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  /-- Alice’s station. -/
  a : Arm E
  /-- Bob’s station. -/
  b : Arm E
  /-- Commutation at settings 00. -/
  ff : ∀ u, a.first (b.first u) = b.first (a.first u)
  /-- Commutation at settings 01. -/
  fs : ∀ u, a.first (b.second u) = b.second (a.first u)
  /-- Commutation at settings 10. -/
  sf : ∀ u, a.second (b.first u) = b.first (a.second u)
  /-- Commutation at settings 11. -/
  ss : ∀ u, a.second (b.second u) = b.second (a.second u)

section Hilbert
variable [CompleteSpace E]

private def reflection (M : E →L[ℂ] E) (h : IsSelfAdjoint M) (hsq : M * M = 1) :
    E →ₗᵢ[ℂ] E where
  toLinearMap := M.toLinearMap
  norm_map' u := by
    change ‖M u‖ = ‖u‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      ← ContinuousLinearMap.adjoint_inner_left, h.adjoint_eq, ← mul_apply_eq_comp, hsq,
      one_apply_eq_self]

/-- Use precisely the operator hypotheses of `CHSH.norm_inner_chsh_le`. -/
def Test.ofObservables {A₀ A₁ B₀ B₁ : E →L[ℂ] E}
    (sA₀ : IsSelfAdjoint A₀) (sA₁ : IsSelfAdjoint A₁)
    (sB₀ : IsSelfAdjoint B₀) (sB₁ : IsSelfAdjoint B₁)
    (hA₀ : A₀ * A₀ = 1) (hA₁ : A₁ * A₁ = 1)
    (hB₀ : B₀ * B₀ = 1) (hB₁ : B₁ * B₁ = 1)
    (h₀₀ : Commute A₀ B₀) (h₀₁ : Commute A₀ B₁)
    (h₁₀ : Commute A₁ B₀) (h₁₁ : Commute A₁ B₁) : Test E where
  a := ⟨reflection A₀ sA₀ hA₀, reflection A₁ sA₁ hA₁,
    fun u => DFunLike.congr_fun hA₀ u, fun u => DFunLike.congr_fun hA₁ u⟩
  b := ⟨reflection B₀ sB₀ hB₀, reflection B₁ sB₁ hB₁,
    fun u => DFunLike.congr_fun hB₀ u, fun u => DFunLike.congr_fun hB₁ u⟩
  ff u := DFunLike.congr_fun h₀₀.eq u
  fs u := DFunLike.congr_fun h₀₁.eq u
  sf u := DFunLike.congr_fun h₁₀.eq u
  ss u := DFunLike.congr_fun h₁₁.eq u

end Hilbert

/-- Anticommutator evaluated on the supplied vector. -/
def Arm.anti (D : Arm E) (u : E) : E := D.first (D.second u) + D.second (D.first u)

private def Arm.bracket (D : Arm E) (u : E) := D.first (D.second u) - D.second (D.first u)

namespace Test
variable (D : Test E)

/-- The CHSH operator acting on the input. -/
def C (u : E) : E :=
  chsh D.a.first.toLinearMap D.a.second.toLinearMap
    D.b.first.toLinearMap D.b.second.toLinearMap u

/-- Signed CHSH expectation. The vector should have unit norm for the usual score. -/
def score (u : E) : ℝ := (⟪u, D.C u⟫_ℂ).re

/-- Expand the CHSH operator as a signed sum of four products. -/
theorem C_apply (u : E) :
    D.C u = D.a.first (D.b.first u) + D.a.first (D.b.second u) +
      D.a.second (D.b.first u) - D.a.second (D.b.second u) := rfl

private theorem symmetry (A : E →ₗᵢ[ℂ] E) (h : ∀ u, A (A u) = u) (u v : E) :
    ⟪A u, v⟫_ℂ = ⟪u, A v⟫_ℂ := by
  rw [← A.inner_map_map u (A v), h]

private theorem symmetric_product (A B : E →ₗᵢ[ℂ] E)
    (ha : ∀ u, A (A u) = u) (hb : ∀ u, B (B u) = u)
    (h : ∀ u, A (B u) = B (A u)) (u v : E) :
    ⟪A (B u), v⟫_ℂ = ⟪u, A (B v)⟫_ℂ := by
  rw [symmetry A ha, symmetry B hb, h]

private theorem symmetric_C (u v : E) : ⟪D.C u, v⟫_ℂ = ⟪u, D.C v⟫_ℂ := by
  simp only [C_apply, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    symmetric_product _ _ D.a.first_sq D.b.first_sq D.ff,
    symmetric_product _ _ D.a.first_sq D.b.second_sq D.fs,
    symmetric_product _ _ D.a.second_sq D.b.first_sq D.sf,
    symmetric_product _ _ D.a.second_sq D.b.second_sq D.ss]

/-- The two alignment errors account for the entire deficit from the upper bound. -/
theorem alignment (u : E) :
    ‖D.a.first u - s • (D.b.first u + D.b.second u)‖ ^ 2 +
    ‖D.a.second u - s • (D.b.first u - D.b.second u)‖ ^ 2 =
      √2 * (2 * √2 * ‖u‖ ^ 2 - D.score u) := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  have hs : 2 * s = √2 := by rw [s, ← mul_div_assoc, mul_one, Real.div_sqrt]
  have hs' : s ^ 2 = 1 / 2 := by rw [sq, s_sq]
  have ht : D.score u = ⟪D.a.first u, D.b.first u⟫_ℝ +
      ⟪D.a.first u, D.b.second u⟫_ℝ + ⟪D.a.second u, D.b.first u⟫_ℝ -
      ⟪D.a.second u, D.b.second u⟫_ℝ := by
    simp only [score, C_apply, inner_sub_right, inner_add_right, Complex.sub_re, Complex.add_re,
      ← symmetry _ D.a.first_sq, ← symmetry _ D.a.second_sq]
    rfl
  rw [ht, norm_sub_sq_real, norm_sub_sq_real (D.a.second u)]
  simp only [real_inner_smul_right, inner_add_right, inner_sub_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, hs', norm_add_sq_real, norm_sub_sq_real,
    LinearIsometry.norm_map]
  rw [show s = √2 / 2 by linarith only [hs]]
  linear_combination -2 * ‖u‖ ^ 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

/-- A second identity, from the square of the CHSH operator. -/
private theorem C_sq (u : E) :
    D.C (D.C u) = u + u + u + u - D.a.bracket (D.b.bracket u) := by
  have h := chsh_mul_self (A₀ := D.a.first.toLinearMap) (A₁ := D.a.second.toLinearMap)
    (B₀ := D.b.first.toLinearMap) (B₁ := D.b.second.toLinearMap)
    (LinearMap.ext D.a.first_sq) (LinearMap.ext D.a.second_sq)
    (LinearMap.ext D.b.first_sq) (LinearMap.ext D.b.second_sq)
    (LinearMap.ext D.ff) (LinearMap.ext D.fs) (LinearMap.ext D.sf) (LinearMap.ext D.ss)
  rw [show (4 : E →ₗ[ℂ] E) = 1 + 1 + 1 + 1 by norm_num] at h
  exact DFunLike.congr_fun h u

private theorem bracket_inner (u : E) :
    (⟪D.a.bracket u, D.b.bracket u⟫_ℂ).re = ‖D.C u‖ ^ 2 - 4 * ‖u‖ ^ 2 := by
  have he : ⟪D.C u, D.C u⟫_ℂ = ⟪u, D.C (D.C u)⟫_ℂ := D.symmetric_C _ _
  rw [C_sq, inner_sub_right, inner_add_right, inner_add_right, inner_add_right] at he
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), he]
  simp only [RCLike.re_to_complex, Complex.sub_re, Complex.add_re, Arm.bracket, map_sub, inner_sub_left,
    inner_sub_right, symmetry _ D.a.first_sq, symmetry _ D.a.second_sq]
  ring

/-- Both anticommutators are small *on the state*. The other two nonnegative
terms measure the mismatch of commutators and the eigenvector residual. -/
theorem anti_identity (u : E) :
    ‖D.a.anti u‖ ^ 2 + ‖D.b.anti u‖ ^ 2 +
      ‖(D.a.first (D.a.second u) - D.a.second (D.a.first u)) -
        (D.b.first (D.b.second u) - D.b.second (D.b.first u))‖ ^ 2 +
      2 * ‖D.C u - (2 * √2) • u‖ ^ 2 =
      8 * (√2 * (2 * √2 * ‖u‖ ^ 2 - D.score u)) := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  have par (A : Arm E) : ‖A.anti u‖ ^ 2 + ‖A.bracket u‖ ^ 2 = 4 * ‖u‖ ^ 2 := by
    unfold Arm.anti Arm.bracket
    rw [parallelogram_law_with_norm ℂ]
    simp only [LinearIsometry.norm_map]
    ring
  change _ + ‖D.a.bracket u - D.b.bracket u‖ ^ 2 + _ = _
  have hb : ⟪D.a.bracket u, D.b.bracket u⟫_ℝ = ‖D.C u‖ ^ 2 - 4 * ‖u‖ ^ 2 :=
    D.bracket_inner u
  have ht : ⟪D.C u, u⟫_ℝ = D.score u := by rw [real_inner_comm]; rfl
  rw [norm_sub_sq_real, hb, norm_sub_sq_real, real_inner_smul_right, ht, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  linear_combination par D.a + par D.b -
    8 * ‖u‖ ^ 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

/-- State-dependent anticommutation at near-maximal violation. -/
theorem anti_bound (u : E) :
    ‖D.a.anti u‖ ^ 2 + ‖D.b.anti u‖ ^ 2 ≤
      8 * (√2 * (2 * √2 * ‖u‖ ^ 2 - D.score u)) := by
  rw [← D.anti_identity]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (by positivity))

end Test
end
end PhyslibQuantumMechanics.CHSH.Rigidity
