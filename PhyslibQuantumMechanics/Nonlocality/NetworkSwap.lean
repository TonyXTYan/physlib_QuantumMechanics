/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.NetworkTable
import Mathlib.Tactic.Module

/-!
# Two Bell pairs and entanglement swapping

The sources independently emit `Φ⁺` on qubits 1,2 and 3,4. The middle
station measures qubits 2,3 in the Bell basis. Its output bits record
parity and phase. Each branch leaves the corresponding Bell state
on qubits 1,4 with amplitude factor 1/2. The two outer stations
measure `(Z + X)/√2` or `(Z − X)/√2` on their separate systems.

All amplitudes here are real. We calculate the joint probabilities from
projectors on the four-qubit product state, with every middle result kept.
-/

namespace PhyslibQuantumMechanics.Network.Swap

noncomputable section
open CHSH Matrix
open scoped Kronecker

/-- Product of the two input Bell states, indexed by qubit pairs 12 and 34. -/
def incoming (p : Bits × Bits) : ℝ := bell p.1 * bell p.2

/-- The independent input state has unit squared norm. -/
theorem incoming_norm : incoming ⬝ᵥ incoming = 1 := by
  simp only [dotProduct, incoming, Fintype.sum_prod_type (α₁ := Bits) (α₂ := Bits)]
  have h (a b : ℝ) : a * b * (a * b) = a * a * (b * b) := by ring
  simp only [h, ← Finset.mul_sum, ← Finset.sum_mul]
  exact show bell ⬝ᵥ bell * (bell ⬝ᵥ bell) = (1 : ℝ) by rw [bell_norm, mul_one]

/-- Bell basis indexed by parity then phase. The parity bit selects
equal or opposite computational indices. The phase bit chooses the sign. -/
def ket (b : Bits) (ij : Bits) : ℝ :=
  if ij.1 = 0 then (if ij.2 = b.1 then s else 0)
  else if ij.2 = b.1 then 0 else sign b.2 * s

/-- The middle station has four orthonormal measurement vectors. -/
theorem ket_dot (b b' : Bits) : ket b ⬝ᵥ ket b' = if b = b' then 1 else 0 := by
  rcases b with ⟨p, q⟩
  rcases b' with ⟨r, t⟩
  fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases t <;>
    simp [dotProduct, ket, Fintype.sum_prod_type, Fin.sum_univ_two, s_sq] <;> norm_num

/-- One Bell measurement projector. -/
def projector (b : Bits) : Matrix Bits Bits ℝ := vecMulVec (ket b) (ket b)

/-- The Bell projectors are symmetric. -/
theorem projector_symm (b : Bits) : (projector b)ᵀ = projector b :=
  transpose_vecMulVec _ _

/-- Bell projectors are idempotent and pairwise orthogonal. -/
theorem projector_mul (b b' : Bits) :
    projector b * projector b' = if b = b' then projector b else 0 := by
  rw [projector, projector, vecMulVec_mul_vecMulVec, ket_dot]
  split
  · subst b'; simp
  · ext i j; simp

/-- No subspace of the two middle qubits is omitted. -/
theorem projector_complete : ∑ b, projector b = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [projector, Matrix.sum_apply, vecMulVec_apply, ket,
      Fintype.sum_prod_type, Fin.sum_univ_two, s_sq] <;> norm_num

/-- Partial inner product of the input with a Bell ket on qubits 2,3.
The output is the unnormalised vector on qubits 1,4. -/
def conditional (b : Bits) (ac : Bits) : ℝ :=
  ∑ ij : Bits, ket b ij * incoming ((ac.1, ij.1), (ij.2, ac.2))

/-- Applying the middle projector to the full input factors out its
Bell ket, with the conditional amplitude on the other two qubits. -/
theorem post_measurement (b ac jk : Bits) :
    (projector b *ᵥ fun ij => incoming ((ac.1, ij.1), (ij.2, ac.2))) jk =
      ket b jk * conditional b ac := by
  simp only [projector, mulVec, dotProduct, vecMulVec_apply, conditional,
    ← mul_assoc, Finset.mul_sum]

/-- **Entanglement swapping.** Each branch prepares the corresponding
Bell vector on the two previously independent outer systems. -/
theorem swap (b ac : Bits) : conditional b ac = ket b ac / 2 := by
  rcases ac with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [conditional, incoming, bell, Fintype.sum_prod_type, s_sq] <;>
    ring

/-- The squared norm of each unnormalised branch is one quarter. -/
theorem branch_weight (b : Bits) : conditional b ⬝ᵥ conditional b = 1 / 4 := by
  have h : conditional b ⬝ᵥ conditional b = (ket b ⬝ᵥ ket b) / 4 := by
    simp only [dotProduct, swap, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro ij _
    ring
  simp [h, ket_dot]

/-- Edge observable. The setting selects the sign of X in (Z ± X)/√2. -/
def tilt (x : Bit) : Matrix Bit Bit ℝ := !![s, sign x * s; sign x * s, -s]

/-- Both edge choices are symmetric. -/
theorem tilt_symm (x : Bit) : (tilt x)ᵀ = tilt x := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The two edge choices coincide with the optimal observables of `CHSH`. -/
theorem tilt_eq (x : Bit) : tilt x = if x = 0 then b₀ else b₁ := by
  fin_cases x <;> simp [tilt, b₀, b₁]

/-- The edge observables square to the identity. -/
theorem tilt_sq (x : Bit) : tilt x * tilt x = 1 := by
  rw [tilt_eq]
  split
  · exact b₀_mul_self
  · exact b₁_mul_self

/-- Project onto the eigenspace of the reported sign. -/
def effect (x a : Bit) : Matrix Bit Bit ℝ :=
  (1 / 2 : ℝ) • (1 + sign a • tilt x)

/-- Edge projectors are symmetric. -/
theorem effect_symm (x a : Bit) : (effect x a)ᵀ = effect x a := by
  simp [effect, transpose_smul, tilt_symm]

/-- Edge projectors are idempotent. -/
theorem effect_sq (x a : Bit) : effect x a * effect x a = effect x a := by
  rw [effect, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, mul_add, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, tilt_sq,
    smul_smul (sign a), ← sq (sign a), sign_sq]
  simp only [one_mul, mul_one, one_smul]
  module

/-- Both outcomes together form a complete measurement. -/
theorem effect_complete (x : Bit) : ∑ a, effect x a = 1 := by
  simp [Fin.sum_univ_two, effect]
  module


/-- Product projector on the outer systems. -/
def joint (x z a c : Bit) : Matrix Bits Bits ℝ := effect x a ⊗ₖ effect z c

/-- The joint projector is symmetric. -/
theorem joint_symm (x z a c : Bit) : (joint x z a c)ᵀ = joint x z a c := by
  have h : (joint x z a c)ᵀ = (effect x a)ᵀ ⊗ₖ (effect z c)ᵀ := rfl
  rw [h, effect_symm, effect_symm]
  rfl

/-- The joint projector is idempotent. -/
theorem joint_sq (x z a c : Bit) : joint x z a c * joint x z a c = joint x z a c := by
  rw [joint, ← mul_kronecker_mul, effect_sq, effect_sq]

/-- Born probability of the three registered outcomes `a,b,c`.
The conditional vector includes the probability weight of the middle result. -/
def born : Table := fun x z a b c =>
  conditional b ⬝ᵥ (joint x z a c *ᵥ conditional b)

/-- The Born formula is exactly the squared norm after projection. -/
theorem born_norm (x z a : Bit) (b : Bits) (c : Bit) :
    born x z a b c = ∑ ac, ((joint x z a c *ᵥ conditional b) ac) ^ 2 := by
  have h : (joint x z a c *ᵥ conditional b) ⬝ᵥ (joint x z a c *ᵥ conditional b) =
      born x z a b c := by
    nth_rw 1 [← vecMul_transpose]
    rw [← dotProduct_mulVec, mulVec_mulVec, joint_symm, joint_sq]
    rfl
  rw [← h]
  simp only [dotProduct, sq]

private theorem born_formula (x z a : Bit) (b : Bits) (c : Bit) :
    born x z a b c = family 1 x z a b c := by
  rcases b with ⟨p,q⟩
  have hs : s ^ 2 = 1 / 2 := by rw [sq, s_sq]
  have hs' : s ^ 4 = 1 / 4 := by rw [show 4 = 2 * 2 by rfl, pow_mul, hs]; norm_num
  fin_cases p <;> fin_cases q <;>
    simp [born, swap, joint, effect, tilt, mulVec, dotProduct, ket, family, parity,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply] <;>
    ring_nf <;> rw [hs, hs'] <;> ring

/-- The full observed distribution of the two independent pairs and the
central Bell measurement coincides with the unit-visibility table. -/
theorem born_eq : born = family 1 := by
  funext x z a b c
  exact born_formula x z a b c

/-- The unconditioned experiment returns a valid probability law. -/
theorem born_law : IsLaw born := by
  rw [born_eq]
  exact family_law zero_le_one le_rfl

/-- The ideal experiment is no-signalling. -/
theorem born_noSignalling : NoSignalling born := by
  rw [born_eq]
  exact family_noSignalling 1

/-- The nonlinear witness equals √2 in this experiment. -/
theorem witness_eq : witness born = Real.sqrt 2 := by
  rw [born_eq, family_witness zero_le_one, mul_one]

/-- The complete quantum table cannot arise from finite independent local sources. -/
theorem not_bilocal : ¬IsBilocal born := by
  intro h
  have hi := h.witness_le
  rw [born_eq] at hi
  exact (not_lt.mpr hi) ((family_violation zero_le_one).mpr (by norm_num))

end
end PhyslibQuantumMechanics.Network.Swap
