/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.QubitBorn

/-!
# Pure pairs and the determinant of the amplitude matrix

Write a pure pair as a matrix C with Alice's index in the row.
A product measurement A,B has mean Re tr(C Bᵀ C† A). The determinant
of the Hermitian matrix C Bᵀ C† then controls the length of the
corresponding vector of spin averages. No choice of Schmidt basis
or assumption about real amplitudes is needed.
-/

namespace PhyslibQuantumMechanics.TwoQubit

open Matrix InnerProductSpace
open scoped ComplexOrder Kronecker

noncomputable section

/-- The vector of (unnormalised) spin averages of a Hermitian matrix. -/
def arrow (K : Q) : Axis :=
  !₂[2 * (K 1 0).re, 2 * (K 1 0).im, (K 0 0).re - (K 1 1).re]

private theorem diag_im {K : Q} (hk : K.IsHermitian) (i : Fin 2) : (K i i).im = 0 := by
  have h := congrArg Complex.im (hk.apply i i)
  simp at h
  linarith

theorem dot_arrow {K : Q} (hk : K.IsHermitian) (a : Axis) :
    ⟪a, arrow K⟫_ℝ = (K * pauli a).trace.re := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, pauli_apply]
  simp [arrow, SpinHalf.axisMatrix, dotProduct, Fin.sum_univ_three,
    trace, Fin.sum_univ_two, Matrix.mul_apply, ← hk.apply 0 1]
  ring

theorem arrow_sq {K : Q} (hk : K.IsHermitian) :
    ‖arrow K‖ ^ 2 = K.trace.re ^ 2 - 4 * K.det.re := by
  rw [length_sq, det_fin_two]
  simp [arrow, trace, Fin.sum_univ_two, ← hk.apply 0 1, diag_im hk]
  ring

/-- A traceless Hermitian matrix is already a Pauli observable up to scale. -/
theorem pauli_arrow {K : Q} (hk : K.IsHermitian) (ht : K.trace = 0) :
    pauli ((1/2 : ℝ) • arrow K) = K := by
  have h := congrArg Complex.re ht
  simp [trace, Fin.sum_univ_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauli_apply, SpinHalf.axisMatrix, arrow, ← hk.apply 0 1, diag_im hk] <;> linarith

/-- Normalised amplitude matrix of a pure pair. -/
structure Ket where
  C : Q
  unit : (C * Cᴴ).trace = 1

namespace Ket

def amp (v : Ket) : Pair → ℂ := fun ij => v.C ij.1 ij.2

/-- Pure projector in the computational basis. -/
def state (v : Ket) : State where
  ρ := vecMulVec v.amp (star v.amp)
  positive := posSemidef_vecMulVec_self_star _
  normalised := by
    rw [trace_vecMulVec, ← v.unit]
    simp [dotProduct, Fintype.sum_prod_type, trace, Matrix.mul_apply, amp]

/-- Transpose on Bob's side comes from the coefficient ordering. -/
def steer (v : Ket) (B : Q) : Q := v.C * Bᵀ * v.Cᴴ

theorem steer_star (v : Ket) {B : Q} (hb : B.IsHermitian) : (v.steer B).IsHermitian := by
  unfold IsHermitian steer
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    hb.transpose.eq, Matrix.mul_assoc]

theorem mean (v : Ket) (A B : Q) :
    expect v.state A B = (v.steer B * A).trace.re := by
  unfold expect state steer
  congr 1
  simp [trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, amp, vecMulVec_apply]
  ring

theorem tensor_apply (v : Ket) (b : Axis) :
    tensor v.state b = arrow (v.steer (pauli b)) := by
  apply ext_inner_left ℝ
  intro a
  rw [dot_tensor, mean, dot_arrow (v.steer_star (pauli_star b))]

/-- Four times the squared modulus of the determinant, the squared
concurrence of a pure two-qubit state. -/
def tangle (v : Ket) : ℝ := 4 * Complex.normSq v.C.det

private theorem steer_det (v : Ket) (B : Q) :
    (v.steer B).det.re = Complex.normSq v.C.det * B.det.re := by
  rw [steer, det_mul, det_mul, det_transpose, det_conjTranspose, mul_right_comm,
    Complex.star_def, Complex.mul_conj, Complex.re_ofReal_mul]

theorem image_sq (v : Ket) (b : Axis) :
    ‖tensor v.state b‖ ^ 2 = ⟪b, bob v.state⟫_ℝ ^ 2 + v.tangle * ‖b‖ ^ 2 := by
  rw [tensor_apply, arrow_sq (v.steer_star (pauli_star b)), steer_det, pauli_det,
    dot_bob, mean, mul_one, tangle]
  simp only [Complex.neg_re, Complex.ofReal_re]
  ring

theorem marginal_sq (v : Ket) : ‖bob v.state‖ ^ 2 = 1 - v.tangle := by
  have he : bob v.state = arrow (v.Cᵀ * (v.Cᵀ)ᴴ) := by
    apply ext_inner_left ℝ
    intro a
    have hh : (v.Cᵀ * (v.Cᵀ)ᴴ).IsHermitian := by
      unfold IsHermitian
      simp
    rw [dot_arrow hh, dot_bob, mean, mul_one, steer, ← trace_transpose, transpose_mul,
      transpose_mul, transpose_transpose, ← Matrix.mul_assoc,
      trace_mul_cycle]
    rfl
  rw [he, arrow_sq (by unfold IsHermitian; simp)]
  have ht : (v.Cᵀ * (v.Cᵀ)ᴴ).trace = 1 := by
    rw [← trace_transpose, transpose_mul, transpose_transpose, trace_mul_comm]
    exact v.unit
  rw [ht, det_mul, det_conjTranspose, det_transpose, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re, Complex.one_re, one_pow, tangle]

end Ket

end
end PhyslibQuantumMechanics.TwoQubit
