/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.MultipartiteGHZ
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Quantum upper bounds and their three-qubit realisation

For three stations with binary projective observables on a common complex
Hilbert space, require commutation across sites. The Mermin expectation is
bounded by four. The Svetlichny operator splits into two CHSH operators,
each bounded by Tsirelson's theorem, for a total bound of 4√2.

The equatorial GHZ experiment realises its Born correlations in this
operator model on an eight-dimensional space. No finite-dimensional
assumption is needed for the upper bounds.
-/

namespace PhyslibQuantumMechanics.Multipartite

noncomputable section

section Bounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Three commuting sites with a common pure state. The two observables
at one site need not commute. -/
structure Realises (E : Corr) (A B C : Bool → H →L[ℂ] H) (ψ : H) : Prop where
  /-- The state has unit norm. -/
  unit : ‖ψ‖ = 1
  /-- Alice measures self-adjoint involutions. -/
  alice : ∀ x, IsSelfAdjoint (A x) ∧ A x * A x = 1
  /-- Bob measures self-adjoint involutions. -/
  bob : ∀ y, IsSelfAdjoint (B y) ∧ B y * B y = 1
  /-- Charlie measures self-adjoint involutions. -/
  charlie : ∀ z, IsSelfAdjoint (C z) ∧ C z * C z = 1
  /-- Alice's and Bob's measurements commute. -/
  ab : ∀ x y, Commute (A x) (B y)
  /-- Alice's and Charlie's measurements commute. -/
  ac : ∀ x z, Commute (A x) (C z)
  /-- Bob's and Charlie's measurements commute. -/
  bc : ∀ y z, Commute (B y) (C z)
  /-- The observables reproduce every triple product. -/
  value : ∀ x y z, inner ℂ ψ ((A x * (B y * C z)) ψ) = (E x y z : ℂ)

variable {E : Corr} {A B C : Bool → H →L[ℂ] H} {ψ : H}

private theorem Realises.response (h : Realises E A B C ψ) (y z : Bool) :
    IsSelfAdjoint (B y * C z) ∧ (B y * C z) * (B y * C z) = 1 := by
  constructor
  · rw [IsSelfAdjoint, star_mul, (h.bob y).1.star_eq, (h.charlie z).1.star_eq,
      (h.bc y z).eq]
  · rw [(h.bc y z).symm.mul_mul_mul_comm, (h.bob y).2, (h.charlie z).2, one_mul]

/-- The product of the three observables has expectation of magnitude at most one. -/
theorem Realises.bounded (h : Realises E A B C ψ) (x y z : Bool) : |E x y z| ≤ 1 := by
  have ha := CHSH.norm_le_one_of_involution (h.alice x).1 (h.alice x).2
  have hd := CHSH.norm_le_one_of_involution (h.response y z).1 (h.response y z).2
  have hn : ‖A x * (B y * C z)‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hd).trans ha)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← h.value]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [h.unit, one_mul]
  refine ((A x * (B y * C z)).le_opNorm ψ).trans ?_
  simpa [h.unit] using hn

/-- Quantum Mermin ceiling. The four correlations can all have unit magnitude. -/
theorem quantum_mermin (h : Realises E A B C ψ) : |mermin E| ≤ 4 := by
  rw [mermin_eq, abs_le]
  constructor <;> linarith [abs_le.mp (h.bounded false false false),
    abs_le.mp (h.bounded false true true), abs_le.mp (h.bounded true false true),
    abs_le.mp (h.bounded true true false)]

/-- Svetlichny's quantum ceiling from two commuting-operator CHSH bounds. -/
theorem quantum_svetlichny (h : Realises E A B C ψ) :
    |svetlichny E| ≤ 4 * Real.sqrt 2 := by
  have hc (x y z) : Commute (A x) (B y * C z) := (h.ab x y).mul_right (h.ac x z)
  have t := CHSH.norm_inner_chsh_le (h.alice false).1 (h.alice true).1
    (h.response false false).1 (h.response false true).1 (h.alice false).2 (h.alice true).2
    (h.response false false).2 (h.response false true).2 (hc _ _ _) (hc _ _ _)
    (hc _ _ _) (hc _ _ _) ψ
  have s := CHSH.norm_inner_chsh_le (h.alice false).1 (h.alice true).1
    (h.response true true).1.neg (h.response true false).1 (h.alice false).2 (h.alice true).2
    (by rw [neg_mul_neg, (h.response true true).2]) (h.response true false).2
    (hc _ _ _).neg_right (hc _ _ _) (hc _ _ _).neg_right (hc _ _ _) ψ
  simp only [CHSH.chsh, mul_neg, sub_apply, add_apply, neg_apply, inner_sub_right,
    inner_add_right, inner_neg_right, h.value, ← Complex.ofReal_neg, ← Complex.ofReal_add,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, h.unit, one_pow, mul_one] at t s
  have he : svetlichny E =
      (E false false false + E false false true + E true false false - E true false true) +
      (-E false true true + E false true false + -E true true true - E true true false) := by
    rw [svetlichny, add_apply, mermin_eq, odd_eq]
    ring
  rw [he]
  exact (abs_add_le ..).trans (by linarith)

end Bounds

/-! ## The three-qubit example as a commuting operator model -/

open Matrix Complex PhyslibQuantumMechanics.Bragg
open scoped Kronecker ComplexConjugate

/-- Three complex qubits with their usual Hilbert norm. -/
abbrev Three := EuclideanSpace ℂ (Bool × Bool × Bool)

/-- Tensor the three local matrices and act on the eight-dimensional space. -/
def tensor (U V W : Matrix Bool Bool ℂ) : Three →L[ℂ] Three :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bool × Bool × Bool) (U ⊗ₖ (V ⊗ₖ W))

private theorem tensor_mul (U V W U' V' W' : Matrix Bool Bool ℂ) :
    tensor U V W * tensor U' V' W' = tensor (U * U') (V * V') (W * W') := by
  simp only [tensor, ← map_mul, ← Matrix.mul_kronecker_mul]

private theorem tensor_star (U V W : Matrix Bool Bool ℂ) :
    star (tensor U V W) = tensor (star U) (star V) (star W) := by
  simp only [tensor, ← map_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]

private theorem tensor_one : tensor 1 1 1 = 1 := by
  simp only [tensor, Matrix.one_kronecker_one, map_one]

/-- The GHZ vector in the tensor-product space. -/
def vector : Three := WithLp.toLp 2 ghz

/-- The component normalisation is also unit Hilbert norm. -/
theorem vector_unit : ‖vector‖ = 1 := by
  have hv : ‖vector‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa only [vector, WithLp.ofLp_toLp, Complex.sq_norm] using ghz_total
  nlinarith [norm_nonneg vector]

/-- Each spin interchanges the two basis vectors with opposite phases.
Their product gives the same triple fringe as the joint probability table. -/
theorem tensor_expectation (α β γ : ℝ) :
    inner ℂ vector (tensor (spin α) (spin β) (spin γ) vector) =
      (Real.cos (α + β + γ) : ℂ) := by
  have h := Complex.add_conj (ph (α + β + γ))
  rw [conj_ph, ph_re, show -(α + β + γ) = -α + -β + -γ by ring] at h
  simp only [ph_add, Complex.ofReal_mul, Complex.ofReal_ofNat] at h
  rw [tensor, vector, Matrix.toEuclideanCLM_toLp, PiLp.inner_apply]
  simp [RCLike.inner_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ghz,
    Matrix.kroneckerMap_apply, spin, conj_coeff, -Complex.ofReal_cos]
  linear_combination (ph α * ph β * ph γ + ph (-α) * ph (-β) * ph (-γ)) * coeff_sq +
    h / 2

/-- Alice's X and Y on the first factor. -/
def alice (x : Bool) : Three →L[ℂ] Three := tensor (spin (turn x)) 1 1

/-- Bob's X and Y on the middle factor. -/
def bob (y : Bool) : Three →L[ℂ] Three := tensor 1 (spin (turn y)) 1

/-- Charlie's two quadratures at an adjustable offset. -/
def charlie (φ : ℝ) (z : Bool) : Three →L[ℂ] Three := tensor 1 1 (spin (φ + turn z))

/-- The pure GHZ experiment realises the stated correlations in exactly
the operator model used for both quantum bounds. -/
theorem ghz_realises (φ : ℝ) :
    Realises (corr (experiment 1 φ)) alice bob (charlie φ) vector := by
  have hs (t : ℝ) := (spin_binary t).1.star_eq
  have hq (t : ℝ) := (spin_binary t).2
  refine ⟨vector_unit, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [alice, IsSelfAdjoint, tensor_star, hs, star_one, tensor_mul, hq, one_mul,
      tensor_one, and_self]
  · intro y
    simp only [bob, IsSelfAdjoint, tensor_star, hs, star_one, tensor_mul, hq, one_mul,
      tensor_one, and_self]
  · intro z
    simp only [charlie, IsSelfAdjoint, tensor_star, hs, star_one, tensor_mul, hq, one_mul,
      tensor_one, and_self]
  · intro x y
    simp only [Commute, SemiconjBy, alice, bob, tensor_mul, one_mul, mul_one]
  · intro x z
    simp only [Commute, SemiconjBy, alice, charlie, tensor_mul, one_mul, mul_one]
  · intro y z
    simp only [Commute, SemiconjBy, bob, charlie, tensor_mul, one_mul, mul_one]
  · intro x y z
    simp only [alice, bob, charlie, tensor_mul, one_mul, mul_one, tensor_expectation,
      experiment_corr]
    cases x <;> cases y <;> cases z <;>
      simp [fringe, turn, Real.cos_add, Real.sin_add]

end
end PhyslibQuantumMechanics.Multipartite
