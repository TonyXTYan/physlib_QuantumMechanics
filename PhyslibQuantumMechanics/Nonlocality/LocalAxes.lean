/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.PurePair

/-!
# Local changes of basis

Moving a local unitary from the state to the measurement preserves the
complete Born table. In particular the set of achievable scores depends
only on the state up to independent local changes of basis.
-/

namespace PhyslibQuantumMechanics.TwoQubit

open Matrix InnerProductSpace
open scoped ComplexOrder Kronecker

noncomputable section

abbrev Gate := unitaryGroup (Fin 2) ℂ

private theorem inv_mul (U : Gate) : (U : Q)ᴴ * U.val = 1 := U.property.1
private theorem mul_inv (U : Gate) : (U : Q) * U.valᴴ = 1 := U.property.2

/-- Local unitary evolution in the Schrödinger picture. -/
def rotate (D : State) (U V : Gate) : State where
  ρ := (U.val ⊗ₖ V.val) * D.ρ * (U.val ⊗ₖ V.val)ᴴ
  positive := D.positive.mul_mul_conjTranspose_same _
  normalised := by
    rw [trace_mul_cycle, conjTranspose_kronecker, ← mul_kronecker_mul,
      inv_mul, inv_mul, one_kronecker_one, one_mul, D.normalised]

theorem undo (D : State) (U V : Gate) :
    rotate (rotate D U V) (star U) (star V) = D := by
  have h : (U.val ⊗ₖ V.val)ᴴ * (U.val ⊗ₖ V.val) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, inv_mul, inv_mul, one_kronecker_one]
  have hs : ((star U).val ⊗ₖ (star V).val) = (U.val ⊗ₖ V.val)ᴴ := by
    rw [conjTranspose_kronecker]
    rfl
  apply show ∀ {X Y : State}, X.ρ = Y.ρ → X = Y from by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; cases h; rfl
  unfold rotate
  simp only [hs, conjTranspose_conjTranspose, ← Matrix.mul_assoc, h, one_mul]
  rw [Matrix.mul_assoc, h, mul_one]

/-- Pull an axis back through the local gate in the Heisenberg picture. -/
def pull (U : Gate) (a : Axis) : Axis := (1/2 : ℝ) • arrow (U.valᴴ * pauli a * U.val)

theorem pull_pauli (U : Gate) (a : Axis) :
    pauli (pull U a) = U.valᴴ * pauli a * U.val := by
  apply pauli_arrow
  · unfold IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, pauli_star, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  · rw [trace_mul_cycle, mul_inv, one_mul, pauli_trace]

theorem pull_norm (U : Gate) (a : Axis) : ‖pull U a‖ = ‖a‖ := by
  have h := congrArg Matrix.det (pull_pauli U a)
  rw [pauli_det, det_mul, det_mul, mul_right_comm, ← det_mul, inv_mul, det_one,
    one_mul, pauli_det] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective (neg_inj.mp h))

theorem pull_projector (U : Gate) (a : Axis) (s : Bool) :
    projector (pull U a) s = U.valᴴ * projector a s * U.val := by
  simp only [projector, pull_pauli, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
    mul_one, inv_mul]

theorem rotate_mean (D : State) (U V : Gate) (A B : Q) :
    expect (rotate D U V) A B =
      expect D (U.valᴴ * A * U.val) (V.valᴴ * B * V.val) := by
  unfold expect rotate
  simp only [mul_kronecker_mul, ← conjTranspose_kronecker]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm (U.val ⊗ₖ V.val),
    Matrix.mul_assoc, Matrix.mul_assoc]

theorem rotate_prob (D : State) (U V : Gate) (a b : Axis) (s t : Bool) :
    prob (rotate D U V) a b s t = prob D (pull U a) (pull V b) s t := by
  rw [prob, prob, rotate_mean, pull_projector, pull_projector]

theorem rotate_score (D : State) (U V : Gate) (a c b d : Axis) :
    score (tensor (rotate D U V)) a c b d =
      score (tensor D) (pull U a) (pull U c) (pull V b) (pull V d) := by
  simp only [score, dot_tensor, rotate_mean, pull_pauli]

private theorem subset (D : State) (U V : Gate) :
    scores (tensor (rotate D U V)) ⊆ scores (tensor D) := by
  rintro _ ⟨a,c,b,d,ha,hc,hb,hd,rfl⟩
  exact ⟨_,_,_,_, (pull_norm U a).trans ha, (pull_norm U c).trans hc,
    (pull_norm V b).trans hb, (pull_norm V d).trans hd, congrArg abs (rotate_score D U V a c b d).symm⟩

/-- Local unitaries preserve the entire set of projective CHSH scores. -/
theorem local_invariance (D : State) (U V : Gate) :
    scores (tensor (rotate D U V)) = scores (tensor D) := by
  apply Set.Subset.antisymm (subset D U V)
  simpa only [undo] using subset (rotate D U V) (star U) (star V)

end
end PhyslibQuantumMechanics.TwoQubit
