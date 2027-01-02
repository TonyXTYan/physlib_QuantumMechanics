/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.Gisin
import PhyslibQuantumMechanics.Nonlocality.LocalAxes

/-!
# White noise, Werner states and controls

Depolarisation retains a fraction v of the input pair and otherwise
prepares the maximally mixed state. The optimal absolute score scales
by v for projective spin measurements. The singlet mixture violates CHSH
precisely above 1/√2. At equality the maximum is two.
-/

namespace PhyslibQuantumMechanics.TwoQubit

open Matrix InnerProductSpace Real
open scoped ComplexOrder Kronecker

noncomputable section

/-- The maximally mixed pair. -/
def white : State where
  ρ := (1/4 : ℝ) • 1
  positive := PosSemidef.one.smul (by norm_num)
  normalised := by norm_num [trace_smul, trace_one, Pair, Complex.real_smul]

/-- Global depolarising channel, parameterised by the retained fraction. -/
def depolarise (D : State) (v : Set.Icc (0 : ℝ) 1) : State where
  ρ := v.val • D.ρ + (1-v.val) • white.ρ
  positive := (D.positive.smul v.property.1).add
    (white.positive.smul (sub_nonneg.mpr v.property.2))
  normalised := by rw [trace_add, trace_smul, trace_smul, D.normalised, white.normalised,
    ← add_smul, add_sub_cancel, one_smul]

theorem white_mean (A B : Q) : expect white A B = (A.trace * B.trace).re / 4 := by
  simp [expect, white, trace_smul, trace_kronecker]
  ring

theorem white_prob (a b : Axis) (s t : Bool) : prob white a b s t = 1/4 := by
  simp [prob, white_mean, projector, trace_smul, trace_add, pauli_trace, Complex.real_smul]

theorem depolarise_mean (D : State) (v : Set.Icc (0 : ℝ) 1) (A B : Q) :
    expect (depolarise D v) A B = v.val * expect D A B + (1-v.val) * expect white A B := by
  simp [depolarise, expect, add_mul, trace_smul]

theorem depolarise_prob (D : State) (v : Set.Icc (0 : ℝ) 1) (a b : Axis) (s t : Bool) :
    prob (depolarise D v) a b s t = v.val * prob D a b s t + (1-v.val) / 4 := by
  rw [prob, depolarise_mean]
  change _ + (1-v.val) * prob white a b s t = _
  rw [white_prob, prob]
  ring

theorem depolarise_dot (D : State) (v : Set.Icc (0 : ℝ) 1) (a b : Axis) :
    ⟪a, tensor (depolarise D v) b⟫_ℝ = v.val * ⟪a, tensor D b⟫_ℝ := by
  rw [dot_tensor, depolarise_mean, white_mean, pauli_trace, dot_tensor]
  simp

theorem score_scale (D : State) (v : Set.Icc (0 : ℝ) 1) (a c b d : Axis) :
    |score (tensor (depolarise D v)) a c b d| = v.val * |score (tensor D) a c b d| := by
  rw [← abs_of_nonneg v.property.1, ← abs_mul]
  simp only [score, depolarise_dot]
  congr 1
  ring

theorem depolarise_max {D : State} {s : ℝ} (h : IsGreatest (scores (tensor D)) s)
    (v : Set.Icc (0 : ℝ) 1) :
    IsGreatest (scores (tensor (depolarise D v))) (v.val * s) := by
  constructor
  · obtain ⟨a,c,b,d,ha,hc,hb,hd,hs⟩ := h.1
    exact ⟨a,c,b,d,ha,hc,hb,hd, by rw [score_scale, hs]⟩
  · rintro _ ⟨a,c,b,d,ha,hc,hb,hd,rfl⟩
    rw [score_scale]
    exact mul_le_mul_of_nonneg_left (h.2 ⟨a,c,b,d,ha,hc,hb,hd,rfl⟩) v.property.1

theorem depolarise_iff (D : State) (v : Set.Icc (0 : ℝ) 1) :
    (∃ s ∈ scores (tensor (depolarise D v)), 2 < s) ↔
      1 < v.val * √(squaredGain (tensor D) 0 + squaredGain (tensor D) 1) := by
  have h := depolarise_max (D := D) (horodecki _) v
  constructor
  · rintro ⟨s,hs,h2⟩
    linarith [h.2 hs]
  · intro h2
    exact ⟨_, h.1, by linarith⟩

def zeroPair : Ket where
  C := !![1,0;0,0]
  unit := by simp only [trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_two]; simp

theorem zeroPair_max : IsGreatest (scores (tensor zeroPair.state)) 2 := by
  simpa [Ket.tangle, zeroPair, det_fin_two] using zeroPair.maximum

theorem zeroPair_corr (a b : Axis) : ⟪a, tensor zeroPair.state b⟫_ℝ = a 2 * b 2 := by
  rw [dot_tensor, Ket.mean]
  simp only [Ket.steer, trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, conjTranspose_apply]
  simp [zeroPair, pauli_apply, SpinHalf.axisMatrix]
  ring


/-- Antisymmetric pure state (|01⟩ − |10⟩)/√2. -/
def singlet : Ket where
  C := !![0, ↑(√2 / 2); -↑(√2 / 2), 0]
  unit := by
    simp only [trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
    apply Complex.ext <;> simp; nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem singlet_steer (b : Axis) :
    singlet.steer (pauli b) = (-(1/2) : ℝ) • pauli b := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp only [Ket.steer, Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, conjTranspose_apply] <;>
    simp [singlet, pauli_apply, SpinHalf.axisMatrix] <;> ring_nf <;> norm_num <;> ring

theorem singlet_tensor (b : Axis) : tensor singlet.state b = -b := by
  rw [Ket.tensor_apply, singlet_steer]
  ext i
  fin_cases i <;> simp [arrow, pauli_apply, SpinHalf.axisMatrix]; ring

/-- Werner mixture of the singlet and the maximally mixed pair. -/
def werner (v : Set.Icc (0 : ℝ) 1) := depolarise singlet.state v

theorem werner_tensor (v : Set.Icc (0 : ℝ) 1) (b : Axis) :
    tensor (werner v) b = -(v.val • b) := by
  apply ext_inner_left ℝ
  intro a
  rw [werner, depolarise_dot, singlet_tensor, inner_neg_right, inner_neg_right,
    real_inner_smul_right, mul_neg]

theorem werner_max (v : Set.Icc (0 : ℝ) 1) :
    IsGreatest (scores (tensor (werner v))) (2 * √2 * v.val) := by
  have h := horodecki (tensor singlet.state)
  rw [gain_eq, gain_eq, singlet_tensor, singlet_tensor, norm_neg, norm_neg,
    (frame _).orthonormal.1, (frame _).orthonormal.1, one_pow, one_add_one_eq_two] at h
  rw [mul_comm]
  exact depolarise_max (D := singlet.state) h v

/-- The boundary v = 1/√2 does not suffice for strict violation. -/
theorem werner_iff (v : Set.Icc (0 : ℝ) 1) :
    (∃ s ∈ scores (tensor (werner v)), 2 < s) ↔ 1 / √2 < v.val := by
  rw [div_lt_iff₀ (by positivity : 0 < √2)]
  constructor
  · rintro ⟨s,h,h2⟩
    linarith [(werner_max v).2 h]
  · intro h
    exact ⟨_, (werner_max v).1, by linarith⟩

theorem white_max : IsGreatest (scores (tensor white)) 0 := by
  have hz : ∀ b, tensor white b = 0 := by
    intro b
    apply ext_inner_left ℝ
    intro a
    simp [dot_tensor, white_mean, pauli_trace]
  simpa [gain_eq, hz] using horodecki (tensor white)

private theorem singlet_partial :
    singlet.C * singlet.Cᴴ = (1/2 : ℝ) • (1 : Q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] <;>
    simp [singlet] <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem singlet_cell (a b : Axis) (s t : Bool) :
    prob singlet.state a b s t = (1 - sign s * sign t * ⟪a,b⟫_ℝ) / 4 := by
  rw [born, alice, dot_weighted, dot_bob, Ket.mean, Ket.mean, singlet_steer,
    singlet_tensor, inner_neg_right]
  simp only [Ket.steer, transpose_one, mul_one, singlet_partial, smul_mul_assoc,
    one_mul, trace_smul, pauli_trace, smul_zero, Complex.zero_re]
  ring

theorem werner_cell (v : Set.Icc (0 : ℝ) 1) (a b : Axis) (s t : Bool) :
    prob (werner v) a b s t = (1 - v.val * sign s * sign t * ⟪a,b⟫_ℝ) / 4 := by
  rw [werner, depolarise_prob, singlet_cell]
  ring

end
end PhyslibQuantumMechanics.TwoQubit
