/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# The CHSH inequality and Tsirelson's bound

## Overview

Alice measures one of two `±1`-valued observables `A₀, A₁`, Bob one of `B₀, B₁`. The CHSH
combination is

  `C = A₀ B₀ + A₀ B₁ + A₁ B₀ - A₁ B₁`.

* **Local hidden variables.** If every outcome is a pre-assigned number in `[-1, 1]` (a function of
  a hidden variable `ω`, averaged over any probability measure), then `|⟨C⟩| ≤ 2`.
* **Quantum mechanics.** If the observables are self-adjoint involutions in a C⋆-algebra and Alice's
  commute with Bob's, then `C² = 4 - [A₀, A₁] [B₀, B₁]`, hence `‖C‖ ≤ 2√2` (Tsirelson), and so
  `|⟨ψ, C ψ⟩| ≤ 2√2` for every unit vector `ψ` of a Hilbert space.
* **The bound is attained.** With `A₀ = σ_z`, `A₁ = σ_x`, `B₀ = (σ_z + σ_x)/√2`,
  `B₁ = (σ_z - σ_x)/√2` on two qubits and the Bell state `(|00⟩ + |11⟩)/√2`, the expectation is
  exactly `2√2`.

## Hypotheses

The quantum statements need only the algebraic relations above (`Aᵢ² = 1`, `Bⱼ² = 1`,
`[Aᵢ, Bⱼ] = 0`, self-adjointness); no tensor-product structure is assumed. The local bound allows
indeterministic outcomes in `[-1, 1]`.
-/

namespace PhyslibQuantumMechanics.CHSH

/-! ## A. The CHSH operator in any ring -/

section Ring

variable {R : Type*} [Ring R]

/-- The CHSH combination `A₀ B₀ + A₀ B₁ + A₁ B₀ - A₁ B₁`. -/
def chsh (A₀ A₁ B₀ B₁ : R) : R := A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁

/-- The square of the CHSH operator: `C² = 4 - [A₀, A₁] [B₀, B₁]`, whenever all four observables
square to one and Alice's observables commute with Bob's. -/
theorem chsh_mul_self {A₀ A₁ B₀ B₁ : R}
    (hA₀ : A₀ * A₀ = 1) (hA₁ : A₁ * A₁ = 1) (hB₀ : B₀ * B₀ = 1) (hB₁ : B₁ * B₁ = 1)
    (h₀₀ : Commute A₀ B₀) (h₀₁ : Commute A₀ B₁) (h₁₀ : Commute A₁ B₀) (h₁₁ : Commute A₁ B₁) :
    chsh A₀ A₁ B₀ B₁ * chsh A₀ A₁ B₀ B₁ =
      4 - (A₀ * A₁ - A₁ * A₀) * (B₀ * B₁ - B₁ * B₀) := by
  -- Move every `A` to the left of every `B`, then cancel squares.
  have c₀₀ : ∀ x, B₀ * (A₀ * x) = A₀ * (B₀ * x) := fun x => by
    rw [← mul_assoc, ← h₀₀.eq, mul_assoc]
  have c₀₁ : ∀ x, B₁ * (A₀ * x) = A₀ * (B₁ * x) := fun x => by
    rw [← mul_assoc, ← h₀₁.eq, mul_assoc]
  have c₁₀ : ∀ x, B₀ * (A₁ * x) = A₁ * (B₀ * x) := fun x => by
    rw [← mul_assoc, ← h₁₀.eq, mul_assoc]
  have c₁₁ : ∀ x, B₁ * (A₁ * x) = A₁ * (B₁ * x) := fun x => by
    rw [← mul_assoc, ← h₁₁.eq, mul_assoc]
  have sA₀ : ∀ x, A₀ * (A₀ * x) = x := fun x => by rw [← mul_assoc, hA₀, one_mul]
  have sA₁ : ∀ x, A₁ * (A₁ * x) = x := fun x => by rw [← mul_assoc, hA₁, one_mul]
  have sB₀ : ∀ x, B₀ * (B₀ * x) = x := fun x => by rw [← mul_assoc, hB₀, one_mul]
  have sB₁ : ∀ x, B₁ * (B₁ * x) = x := fun x => by rw [← mul_assoc, hB₁, one_mul]
  rw [show (4 : R) = 1 + 1 + 1 + 1 by norm_num]
  simp only [chsh, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, c₀₀, c₀₁, c₁₀, c₁₁,
    sA₀, sA₁, hB₀, hB₁]
  abel

end Ring

/-! ## B. Local hidden variables: `|⟨C⟩| ≤ 2` -/

/-- For outcomes in `[-1, 1]`, every single run satisfies `|C| ≤ 2`. -/
theorem abs_chsh_le_two {a₀ a₁ b₀ b₁ : ℝ} (ha₀ : |a₀| ≤ 1) (ha₁ : |a₁| ≤ 1)
    (hb₀ : |b₀| ≤ 1) (hb₁ : |b₁| ≤ 1) : |chsh a₀ a₁ b₀ b₁| ≤ 2 := by
  have e : chsh a₀ a₁ b₀ b₁ = a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁) := by unfold chsh; ring
  have h₁ : |a₀ * (b₀ + b₁)| ≤ |b₀ + b₁| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ha₀
  have h₂ : |a₁ * (b₀ - b₁)| ≤ |b₀ - b₁| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ha₁
  have h₃ : |b₀ + b₁| + |b₀ - b₁| ≤ 2 := by
    rw [abs_le] at hb₀ hb₁
    rcases le_total 0 (b₀ + b₁) with h | h <;> rcases le_total 0 (b₀ - b₁) with h' | h' <;>
      simp only [abs_of_nonneg, abs_of_nonpos, h, h'] <;> linarith
  rw [e]
  exact (abs_add_le _ _).trans (by linarith)

open MeasureTheory in
/-- **The CHSH inequality.** In any local hidden-variable model (outcomes `aᵢ ω, bⱼ ω ∈ [-1, 1]`
fixed by a hidden variable `ω` distributed by a probability measure `μ`), the four correlations
satisfy `|E₀₀ + E₀₁ + E₁₀ - E₁₁| ≤ 2`. -/
theorem abs_chsh_correlations_le_two {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {a₀ a₁ b₀ b₁ : Ω → ℝ}
    (ma₀ : AEStronglyMeasurable a₀ μ) (ma₁ : AEStronglyMeasurable a₁ μ)
    (mb₀ : AEStronglyMeasurable b₀ μ) (mb₁ : AEStronglyMeasurable b₁ μ)
    (ha₀ : ∀ ω, |a₀ ω| ≤ 1) (ha₁ : ∀ ω, |a₁ ω| ≤ 1)
    (hb₀ : ∀ ω, |b₀ ω| ≤ 1) (hb₁ : ∀ ω, |b₁ ω| ≤ 1) :
    |(∫ ω, a₀ ω * b₀ ω ∂μ) + (∫ ω, a₀ ω * b₁ ω ∂μ) + (∫ ω, a₁ ω * b₀ ω ∂μ)
        - ∫ ω, a₁ ω * b₁ ω ∂μ| ≤ 2 := by
  have int : ∀ {f g : Ω → ℝ}, AEStronglyMeasurable f μ → AEStronglyMeasurable g μ →
      (∀ ω, |f ω| ≤ 1) → (∀ ω, |g ω| ≤ 1) → Integrable (fun ω => f ω * g ω) μ := by
    intro f g hf hg bf bg
    refine Integrable.of_bound (hf.mul hg) 1 (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |f ω| * |g ω| ≤ 1 * 1 := mul_le_mul (bf ω) (bg ω) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have i₀₀ := int ma₀ mb₀ ha₀ hb₀
  have i₀₁ := int ma₀ mb₁ ha₀ hb₁
  have i₁₀ := int ma₁ mb₀ ha₁ hb₀
  have i₁₁ := int ma₁ mb₁ ha₁ hb₁
  have hsum : ∫ ω, (a₀ ω * b₀ ω + a₀ ω * b₁ ω + a₁ ω * b₀ ω - a₁ ω * b₁ ω) ∂μ =
      (∫ ω, a₀ ω * b₀ ω ∂μ) + (∫ ω, a₀ ω * b₁ ω ∂μ) + (∫ ω, a₁ ω * b₀ ω ∂μ)
        - ∫ ω, a₁ ω * b₁ ω ∂μ := by
    have j₁ : Integrable (fun ω => a₀ ω * b₀ ω + a₀ ω * b₁ ω) μ := i₀₀.add i₀₁
    have j₂ : Integrable (fun ω => a₀ ω * b₀ ω + a₀ ω * b₁ ω + a₁ ω * b₀ ω) μ := j₁.add i₁₀
    rw [integral_sub j₂ i₁₁, integral_add j₁ i₁₀, integral_add i₀₀ i₀₁]
  rw [← hsum, ← Real.norm_eq_abs]
  have hle : ∀ ω, ‖a₀ ω * b₀ ω + a₀ ω * b₁ ω + a₁ ω * b₀ ω - a₁ ω * b₁ ω‖ ≤ 2 := fun ω => by
    rw [Real.norm_eq_abs]
    exact abs_chsh_le_two (ha₀ ω) (ha₁ ω) (hb₀ ω) (hb₁ ω)
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hle)

/-! ## C. Quantum mechanics: Tsirelson's bound `‖C‖ ≤ 2√2` -/

section CStar

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]

lemma norm_one_le_one : ‖(1 : A)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial A with h | h
  · simp [Subsingleton.elim (1 : A) 0]
  · simp

/-- A self-adjoint involution (a `±1`-valued observable) has norm at most one. -/
lemma norm_le_one_of_involution {a : A} (ha : IsSelfAdjoint a) (h : a * a = 1) : ‖a‖ ≤ 1 := by
  have : ‖a‖ * ‖a‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, ha.star_eq, h]; exact norm_one_le_one
  nlinarith [norm_nonneg a]

omit [StarRing A] [CStarRing A] in
lemma norm_commutator_le {a b : A} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b - b * a‖ ≤ 2 := by
  calc ‖a * b - b * a‖ ≤ ‖a * b‖ + ‖b * a‖ := norm_sub_le _ _
    _ ≤ ‖a‖ * ‖b‖ + ‖b‖ * ‖a‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ 1 * 1 + 1 * 1 := by gcongr
    _ = 2 := by norm_num

/-- **Tsirelson's bound.** For self-adjoint involutions `A₀, A₁, B₀, B₁` in a C⋆-algebra with
`[Aᵢ, Bⱼ] = 0`, the CHSH operator has norm at most `2√2`. -/
theorem tsirelson {A₀ A₁ B₀ B₁ : A}
    (sA₀ : IsSelfAdjoint A₀) (sA₁ : IsSelfAdjoint A₁) (sB₀ : IsSelfAdjoint B₀)
    (sB₁ : IsSelfAdjoint B₁)
    (hA₀ : A₀ * A₀ = 1) (hA₁ : A₁ * A₁ = 1) (hB₀ : B₀ * B₀ = 1) (hB₁ : B₁ * B₁ = 1)
    (h₀₀ : Commute A₀ B₀) (h₀₁ : Commute A₀ B₁) (h₁₀ : Commute A₁ B₀) (h₁₁ : Commute A₁ B₁) :
    ‖chsh A₀ A₁ B₀ B₁‖ ≤ 2 * Real.sqrt 2 := by
  set C := chsh A₀ A₁ B₀ B₁ with hC
  have selfC : IsSelfAdjoint C := by
    have h : ∀ {a b : A}, IsSelfAdjoint a → IsSelfAdjoint b → Commute a b →
        IsSelfAdjoint (a * b) := fun ha hb hab => by
      rw [IsSelfAdjoint, star_mul, ha.star_eq, hb.star_eq, hab.eq]
    exact (((h sA₀ sB₀ h₀₀).add (h sA₀ sB₁ h₀₁)).add (h sA₁ sB₀ h₁₀)).sub (h sA₁ sB₁ h₁₁)
  have hsq : ‖C‖ * ‖C‖ ≤ 8 := by
    rw [← CStarRing.norm_star_mul_self, selfC.star_eq, hC,
      chsh_mul_self hA₀ hA₁ hB₀ hB₁ h₀₀ h₀₁ h₁₀ h₁₁]
    have h4 : ‖(4 : A)‖ ≤ 4 := by
      have := Nat.norm_cast_le (α := A) 4
      have h1 := norm_one_le_one (A := A)
      simp only [Nat.cast_ofNat] at this
      nlinarith
    have hcA := norm_commutator_le (norm_le_one_of_involution sA₀ hA₀)
      (norm_le_one_of_involution sA₁ hA₁)
    have hcB := norm_commutator_le (norm_le_one_of_involution sB₀ hB₀)
      (norm_le_one_of_involution sB₁ hB₁)
    calc ‖(4 : A) - (A₀ * A₁ - A₁ * A₀) * (B₀ * B₁ - B₁ * B₀)‖
        ≤ ‖(4 : A)‖ + ‖A₀ * A₁ - A₁ * A₀‖ * ‖B₀ * B₁ - B₁ * B₀‖ :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
      _ ≤ 4 + 2 * 2 := by gcongr
      _ = 8 := by norm_num
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [← h8]
  exact Real.le_sqrt_of_sq_le (by nlinarith)

end CStar

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Tsirelson's bound for states.** For `±1`-valued observables on a Hilbert space, with Alice's
commuting with Bob's, every state has `|⟨ψ, C ψ⟩| ≤ 2√2 ‖ψ‖²`. -/
theorem norm_inner_chsh_le {A₀ A₁ B₀ B₁ : E →L[ℂ] E}
    (sA₀ : IsSelfAdjoint A₀) (sA₁ : IsSelfAdjoint A₁) (sB₀ : IsSelfAdjoint B₀)
    (sB₁ : IsSelfAdjoint B₁)
    (hA₀ : A₀ * A₀ = 1) (hA₁ : A₁ * A₁ = 1) (hB₀ : B₀ * B₀ = 1) (hB₁ : B₁ * B₁ = 1)
    (h₀₀ : Commute A₀ B₀) (h₀₁ : Commute A₀ B₁) (h₁₀ : Commute A₁ B₀) (h₁₁ : Commute A₁ B₁)
    (ψ : E) :
    ‖inner ℂ ψ (chsh A₀ A₁ B₀ B₁ ψ)‖ ≤ 2 * Real.sqrt 2 * ‖ψ‖ ^ 2 := by
  have hT := tsirelson sA₀ sA₁ sB₀ sB₁ hA₀ hA₁ hB₀ hB₁ h₀₀ h₀₁ h₁₀ h₁₁
  calc ‖inner ℂ ψ (chsh A₀ A₁ B₀ B₁ ψ)‖ ≤ ‖ψ‖ * ‖chsh A₀ A₁ B₀ B₁ ψ‖ := norm_inner_le_norm _ _
    _ ≤ ‖ψ‖ * (‖chsh A₀ A₁ B₀ B₁‖ * ‖ψ‖) := by
        gcongr; exact (chsh A₀ A₁ B₀ B₁).le_opNorm ψ
    _ ≤ ‖ψ‖ * (2 * Real.sqrt 2 * ‖ψ‖) := by gcongr
    _ = 2 * Real.sqrt 2 * ‖ψ‖ ^ 2 := by ring

end Hilbert

/-! ## D. The bound is attained by the Bell state -/

section Saturation

open Matrix
open scoped Kronecker

/-- Index set of two qubits. -/
abbrev Q2 := Fin 2 × Fin 2

/-- `σ_z`. -/
def σz : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
/-- `σ_x`. -/
def σx : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- `1/√2`. -/
noncomputable def s : ℝ := 1 / Real.sqrt 2

lemma s_sq : s * s = 1 / 2 := by
  unfold s; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]

/-- Bob's first setting `(σ_z + σ_x)/√2`. -/
noncomputable def b₀ : Matrix (Fin 2) (Fin 2) ℝ := !![s, s; s, -s]
/-- Bob's second setting `(σ_z - σ_x)/√2`. -/
noncomputable def b₁ : Matrix (Fin 2) (Fin 2) ℝ := !![s, -s; -s, -s]

/-- Alice's observable `a ⊗ 1`. -/
def alice (a : Matrix (Fin 2) (Fin 2) ℝ) : Matrix Q2 Q2 ℝ := a ⊗ₖ 1
/-- Bob's observable `1 ⊗ b`. -/
def bob (b : Matrix (Fin 2) (Fin 2) ℝ) : Matrix Q2 Q2 ℝ := 1 ⊗ₖ b

/-- The Bell state `(|00⟩ + |11⟩)/√2`. -/
noncomputable def bell : Q2 → ℝ := fun ij => if ij.1 = ij.2 then s else 0

lemma σz_mul_self : σz * σz = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σz, Matrix.mul_apply, Fin.sum_univ_two]
lemma σx_mul_self : σx * σx = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σx, Matrix.mul_apply, Fin.sum_univ_two]
lemma b₀_mul_self : b₀ * b₀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [b₀, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [s_sq]
lemma b₁_mul_self : b₁ * b₁ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [b₁, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [s_sq]

lemma alice_mul_self {a : Matrix (Fin 2) (Fin 2) ℝ} (h : a * a = 1) : alice a * alice a = 1 := by
  rw [alice, ← mul_kronecker_mul, h, one_mul, one_kronecker_one]

lemma bob_mul_self {b : Matrix (Fin 2) (Fin 2) ℝ} (h : b * b = 1) : bob b * bob b = 1 := by
  rw [bob, ← mul_kronecker_mul, h, one_mul, one_kronecker_one]

lemma commute_alice_bob (a b : Matrix (Fin 2) (Fin 2) ℝ) : Commute (alice a) (bob b) := by
  rw [Commute, SemiconjBy, alice, bob, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul,
    mul_one, one_mul]

lemma bell_norm : bell ⬝ᵥ bell = 1 := by
  simp [bell, dotProduct, Fintype.sum_prod_type]; linarith [s_sq]

/-- **Tsirelson's bound is attained**: on the Bell state, with `A₀ = σ_z`, `A₁ = σ_x`,
`B₀ = (σ_z + σ_x)/√2`, `B₁ = (σ_z - σ_x)/√2`, the CHSH expectation equals `2√2`. -/
theorem bell_chsh :
    bell ⬝ᵥ (chsh (alice σz) (alice σx) (bob b₀) (bob b₁) *ᵥ bell) = 2 * Real.sqrt 2 := by
  have hs : s * Real.sqrt 2 = 1 := by
    unfold s; rw [one_div, inv_mul_cancel₀ (by positivity)]
  have key : bell ⬝ᵥ (chsh (alice σz) (alice σx) (bob b₀) (bob b₁) *ᵥ bell) = 4 * s := by
    simp only [chsh, alice, bob, bell, σz, σx, b₀, b₁, dotProduct, mulVec, Matrix.add_apply,
      Matrix.sub_apply, Matrix.mul_apply, kroneckerMap_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply]
    simp
    ring_nf
    linear_combination (8 * s) * s_sq
  rw [key]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := by positivity
  unfold s
  field_simp
  linarith

end Saturation

end PhyslibQuantumMechanics.CHSH
