/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.Horodecki
import PhyslibQuantumMechanics.Nonlocality.FinePolytope
import PhyslibQuantumMechanics.States.SpinHalf
import Mathlib.Analysis.Matrix.Order

/-!
# From a two-qubit density matrix to binary records

A local measurement has projectors (I ± a·σ)/2 for a unit vector a.
The four joint probabilities involve two marginal Bloch vectors and
one real correlation tensor. `born` gives this expansion and `valid`
checks positivity by sandwiching the state between the projectors.
-/

namespace PhyslibQuantumMechanics.TwoQubit

open Matrix InnerProductSpace
open scoped ComplexOrder Kronecker

noncomputable section

abbrev Q := Matrix (Fin 2) (Fin 2) ℂ
abbrev Pair := Fin 2 × Fin 2
abbrev PairOp := Matrix Pair Pair ℂ

/-- A physical two-qubit density matrix, in Alice then Bob order. -/
structure State where
  ρ : PairOp
  positive : ρ.PosSemidef
  normalised : ρ.trace = 1

theorem length_sq (a : Axis) : ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, star_trivial, sq]

/-- The Pauli observable is linear in the axis even off the sphere. -/
def pauli : Axis →ₗ[ℝ] Q where
  toFun a := SpinHalf.axisMatrix (a 0) (a 1) (a 2)
  map_add' a b := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [SpinHalf.axisMatrix] <;> ring
  map_smul' r a := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [SpinHalf.axisMatrix, Complex.real_smul] <;> ring

theorem pauli_apply (a : Axis) : pauli a = SpinHalf.axisMatrix (a 0) (a 1) (a 2) := rfl

theorem pauli_star (a : Axis) : (pauli a)ᴴ = pauli a :=
  SpinHalf.axisMatrix_isHermitian _ _ _

theorem pauli_trace (a : Axis) : (pauli a).trace = 0 := by
  simp [pauli_apply, SpinHalf.axisMatrix, trace, Fin.sum_univ_two]

theorem pauli_det (a : Axis) : (pauli a).det = -(‖a‖ ^ 2 : ℝ) := by
  rw [det_fin_two, length_sq]
  apply Complex.ext <;> simp [pauli_apply, SpinHalf.axisMatrix, sq] <;> ring

theorem pauli_square {a : Axis} (ha : ‖a‖ = 1) : pauli a * pauli a = 1 := by
  have h := length_sq a
  rw [ha, one_pow] at h
  ext i j ; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauli_apply, SpinHalf.axisMatrix] <;> nlinarith

/-- Bit false denotes the +1 eigenspace. -/
def sign (s : Bool) : ℝ := if s then -1 else 1

def projector (a : Axis) (s : Bool) : Q := (1/2 : ℝ) • (1 + sign s • pauli a)

theorem projector_star (a : Axis) (s : Bool) : (projector a s)ᴴ = projector a s := by
  simp [projector, pauli_star]

theorem projector_square {a : Axis} (ha : ‖a‖ = 1) (s : Bool) :
    projector a s * projector a s = projector a s := by
  unfold projector
  rw [smul_mul_assoc, mul_smul_comm, add_mul, one_mul, mul_add, mul_one,
    smul_mul_assoc, mul_smul_comm, pauli_square ha]
  cases s <;> simp only [sign, Bool.false_eq_true, ↓reduceIte] <;> module

/-- Real part of the expectation of a product operator. -/
def expect (D : State) (A B : Q) : ℝ := (D.ρ * (A ⊗ₖ B)).trace.re

theorem expect_add_left (D : State) (A B C : Q) :
    expect D (A+B) C = expect D A C + expect D B C := by
  simp [expect, add_kronecker, mul_add]

theorem expect_add_right (D : State) (A B C : Q) :
    expect D A (B+C) = expect D A B + expect D A C := by
  simp [expect, kronecker_add, mul_add]

theorem expect_smul_left (D : State) (r : ℝ) (A B : Q) :
    expect D (r • A) B = r * expect D A B := by
  simp [expect, smul_kronecker, trace_smul]

theorem expect_smul_right (D : State) (r : ℝ) (A B : Q) :
    expect D A (r • B) = r * expect D A B := by
  simp [expect, kronecker_smul, trace_smul]

theorem expect_one (D : State) : expect D 1 1 = 1 := by
  simp [expect, D.normalised]

private def vector (f : Axis →ₗ[ℝ] ℝ) : Axis :=
  (toDual ℝ Axis).symm f.toContinuousLinearMap

private theorem dot_vector (f : Axis →ₗ[ℝ] ℝ) (a : Axis) : ⟪a, vector f⟫_ℝ = f a := by
  rw [real_inner_comm, vector, toDual_symm_apply]
  rfl

/-- Alice's three spin averages weighted by a given Bob observable. -/
def weighted (D : State) (B : Q) : Axis :=
  vector {
    toFun := fun a => expect D (pauli a) B
    map_add' := by simp [expect_add_left]
    map_smul' := by simp [expect_smul_left] }

theorem dot_weighted (D : State) (a : Axis) (B : Q) :
    ⟪a, weighted D B⟫_ℝ = expect D (pauli a) B := dot_vector _ _

/-- Correlation tensor with the Bob index in the column. -/
def tensor (D : State) : Tensor where
  toFun b := weighted D (pauli b)
  map_add' b d := by
    apply ext_inner_left ℝ
    intro a
    rw [inner_add_right, dot_weighted, dot_weighted, dot_weighted, map_add, expect_add_right]
  map_smul' r b := by
    apply ext_inner_left ℝ
    intro a
    simp [real_inner_smul_right, dot_weighted, expect_smul_right]

theorem dot_tensor (D : State) (a b : Axis) :
    ⟪a, tensor D b⟫_ℝ = expect D (pauli a) (pauli b) := dot_weighted _ _ _

def alice (D : State) : Axis := weighted D 1

def bob (D : State) : Axis :=
  vector {
    toFun := fun b => expect D 1 (pauli b)
    map_add' := by simp [expect_add_right]
    map_smul' := by simp [expect_smul_right] }

theorem dot_bob (D : State) (b : Axis) : ⟪b, bob D⟫_ℝ = expect D 1 (pauli b) := dot_vector _ _

/-- The Born probability for the pair of projectors. -/
def prob (D : State) (a b : Axis) (s t : Bool) : ℝ :=
  expect D (projector a s) (projector b t)

theorem born (D : State) (a b : Axis) (s t : Bool) :
    prob D a b s t = (1 + sign s * ⟪a, alice D⟫_ℝ + sign t * ⟪b, bob D⟫_ℝ +
      sign s * sign t * ⟪a, tensor D b⟫_ℝ) / 4 := by
  simp only [prob, projector, expect_smul_left, expect_smul_right, expect_add_left,
    expect_add_right, expect_one, alice, dot_weighted, dot_bob, dot_tensor]
  ring

theorem prob_nonneg (D : State) {a b : Axis} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (s t : Bool) : 0 ≤ prob D a b s t := by
  have h := (D.positive.mul_mul_conjTranspose_same (projector a s ⊗ₖ projector b t)).trace_nonneg
  rw [conjTranspose_kronecker, projector_star, projector_star, trace_mul_cycle,
    ← mul_kronecker_mul, projector_square ha, projector_square hb, trace_mul_comm] at h
  exact (Complex.nonneg_iff.mp h).1

theorem marginal_left (D : State) (a b : Axis) (s : Bool) :
    ∑ t, prob D a b s t = (1 + sign s * ⟪a, alice D⟫_ℝ) / 2 := by
  simp only [Fintype.sum_bool, born, sign, Bool.false_eq_true, ↓reduceIte]
  ring

theorem marginal_right (D : State) (a b : Axis) (t : Bool) :
    ∑ s, prob D a b s t = (1 + sign t * ⟪b, bob D⟫_ℝ) / 2 := by
  simp only [Fintype.sum_bool, born, sign, Bool.false_eq_true, ↓reduceIte]
  ring

def table (D : State) (A B : Bool → Axis) : Fine.Table := fun x y => prob D (A x) (B y)

theorem valid (D : State) {A B : Bool → Axis} (ha : ∀ x, ‖A x‖ = 1) (hb : ∀ y, ‖B y‖ = 1) :
    Fine.Valid (table D A B) := by
  refine ⟨fun x y => prob_nonneg D (ha x) (hb y), fun x y => ?_⟩
  simp_rw [table, marginal_left]
  simp only [Fintype.sum_bool, sign, Bool.false_eq_true, ↓reduceIte]
  ring

theorem noSignalling (D : State) (A B : Bool → Axis) : Fine.NoSignalling (table D A B) := by
  constructor <;> intros <;> simp only [table, marginal_left, marginal_right]

theorem corr (D : State) (A B : Bool → Axis) (x y : Bool) :
    Fine.corr (table D A B) x y = ⟪A x, tensor D (B y)⟫_ℝ := by
  simp only [Fine.corr, table, born, sign, Bool.false_eq_true, ↓reduceIte]
  ring

theorem table_score (D : State) (A B : Bool → Axis) :
    Fine.score (table D A B) false false = score (tensor D) (A false) (A true) (B false) (B true) := by
  simp only [Fine.score, corr, Bool.not_false, score]

end
end PhyslibQuantumMechanics.TwoQubit
