/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.States.SpinHalf
import PhyslibQuantumMechanics.Nonlocality.FineBoxes

/-!
# Stern–Gerlach analysers on a pair of spins

Take one spin half at each station. An ideal Stern–Gerlach magnet
resolves the two eigenspaces of the Pauli operator along its axis.
Output 0 has spin +1 in units of ħ/2. The state in the incoming
ports is specified in the common z basis.

* `prob_eq` derives every entry of the joint table from the two
  spin eigenvectors, for arbitrary polar and azimuthal angles.
* `corr_eq` gives minus the scalar product for the singlet. The
  three symmetric Bell states change the signs of two components.
* `singlet_plane` and `singlet_score` specialise to the xz plane.
-/

namespace PhyslibQuantumMechanics.SpinBell

open SpinHalf Matrix Complex
open scoped ComplexConjugate Kronecker

noncomputable section

/-- Bell basis. The last two states are superpositions of the two
fully aligned triplets. -/
inductive Kind
  | singlet | tripletZero | phiPlus | phiMinus

/-- Unnormalised coefficients in Alice row, Bob column order. -/
def coeff : Kind → Matrix (Fin 2) (Fin 2) ℂ
  | .singlet => !![0, 1; -1, 0]
  | .tripletZero => !![0, 1; 1, 0]
  | .phiPlus => !![1, 0; 0, 1]
  | .phiMinus => !![1, 0; 0, -1]

/-- Unit pair state, with a common phase convention. -/
def pair (k : Kind) : Bell.PairState :=
  fun ij => ((Real.sqrt 2 / 2 : ℝ) : ℂ) * coeff k ij.1 ij.2

theorem normalised (k : Kind) : ∑ ij, normSq (pair k ij) = 1 := by
  cases k <;> norm_num [pair, coeff, Fintype.sum_prod_type, Fin.sum_univ_two,
    normSq_mul, normSq_ofReal, -Complex.ofReal_div, Bell.half_sq]

theorem exchange (k : Kind) (i j : Fin 2) :
    pair k (j,i) = (match k with | .singlet => -1 | _ => 1) * pair k (i,j) := by
  cases k <;> fin_cases i <;> fin_cases j <;> simp [pair, coeff]

/-- Stern–Gerlach output eigenvector. -/
def port (θ φ : ℝ) (i : Fin 2) : State :=
  if i = 0 then up θ φ else down θ φ

/-- The rows are the measurement bras. -/
def analyser (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  .of (fun i j => conj (port θ φ i j))

theorem port_spin (θ φ : ℝ) (i : Fin 2) :
    spinAlong θ φ *ᵥ port θ φ i = if i = 0 then port θ φ i else -port θ φ i := by
  unfold port
  split
  · exact axisMatrix_mulVec_up _ _
  · exact axisMatrix_mulVec_down _ _

/-- The joint probability computed by multiplying out the tensor product. -/
def prob (k : Kind) (θ φ η ψ : ℝ) : Fin 2 → Fin 2 → ℝ :=
  Bell.outProb (analyser θ φ) (analyser η ψ) (pair k)

/-- The bilinear correlation of two Bloch vectors. -/
def tensor (k : Kind) (x y z u v w : ℝ) : ℝ :=
  match k with
    | .singlet => -(x * u + y * v + z * w)
    | .tripletZero => x * u + y * v - z * w
    | .phiPlus => x * u - y * v + z * w
    | .phiMinus => -x * u + y * v + z * w

/-- Evaluate the tensor on the two magnet directions. -/
def E (k : Kind) (θ φ η ψ : ℝ) : ℝ :=
  tensor k (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) (Real.cos θ)
    (Real.sin η * Real.cos ψ) (Real.sin η * Real.sin ψ) (Real.cos η)

private lemma born (k : Kind) (a b : State) :
    normSq (∑ m : Fin 2 × Fin 2, conj (a m.1) * conj (b m.2) * pair k m) =
      (nsq a * nsq b + tensor k (sx a) (sy a) (sz a) (sx b) (sy b) (sz b)) / 4 := by
  have fact : ∑ m : Fin 2 × Fin 2, conj (a m.1) * conj (b m.2) * pair k m =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ∑ m : Fin 2 × Fin 2,
        conj (a m.1) * conj (b m.2) * coeff k m.1 m.2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold pair
    ring
  rw [fact, normSq_mul, normSq_ofReal, Bell.half_sq]
  cases k <;> simp [coeff, tensor, Fintype.sum_prod_type, Fin.sum_univ_two,
    nsq, sx, sy, sz, normSq_apply] <;> ring

private lemma port_stats (θ φ : ℝ) (i : Fin 2) :
    nsq (port θ φ i) = 1 ∧
    sx (port θ φ i) = (if i = 0 then 1 else -1) * (Real.sin θ * Real.cos φ) ∧
    sy (port θ φ i) = (if i = 0 then 1 else -1) * (Real.sin θ * Real.sin φ) ∧
    sz (port θ φ i) = (if i = 0 then 1 else -1) * Real.cos θ := by
  have h : normSq (exp (φ * I)) = 1 := by
    rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
  unfold port
  split
  · simp [nsq_up, sx_up, sy_up, sz_up]
  · refine ⟨nsq_down _ _, ?_, ?_, ?_⟩
    · rw [sin_eq_half θ]
      simp [sx, down, exp_phase, -Complex.ofReal_sin, -Complex.ofReal_cos]; ring
    · rw [sin_eq_half θ]
      simp [sy, down, exp_phase, -Complex.ofReal_sin, -Complex.ofReal_cos]; ring
    · rw [cos_eq_half θ]
      simp only [sz, down, cons_val_zero, cons_val_one, normSq_neg, normSq_mul, h, normSq_ofReal]
      ring

/-- Every joint probability for the two independent magnet settings. -/
theorem prob_eq (k : Kind) (θ φ η ψ : ℝ) (i j : Fin 2) :
    prob k θ φ η ψ i j = (1 + (if i = j then 1 else -1) * E k θ φ η ψ) / 4 := by
  have eq : (if i = j then (1 : ℝ) else -1) =
      (if i = 0 then 1 else -1) * (if j = 0 then 1 else -1) := by
    fin_cases i <;> fin_cases j <;> norm_num
  obtain ⟨n,x,y,z⟩ := port_stats θ φ i
  obtain ⟨m,u,v,w⟩ := port_stats η ψ j
  simp only [prob, Bell.outProb, Matrix.mulVec, dotProduct, kroneckerMap_apply,
    analyser, Matrix.of_apply]
  rw [born, n, m, x, y, z, u, v, w, eq]
  cases k <;> simp only [E, tensor] <;> ring

theorem nonneg (k : Kind) (θ φ η ψ : ℝ) (i j : Fin 2) :
    0 ≤ prob k θ φ η ψ i j := normSq_nonneg _

/-- Both local distributions are fair for every distant choice. -/
theorem marginals (k : Kind) (θ φ η ψ : ℝ) (i : Fin 2) :
    (∑ j, prob k θ φ η ψ i j) = 1 / 2 ∧ (∑ j, prob k θ φ η ψ j i) = 1 / 2 := by
  fin_cases i <;> constructor <;> norm_num [Fin.sum_univ_two, prob_eq] <;> ring

theorem corr_eq (k : Kind) (θ φ η ψ : ℝ) :
    Bell.corr (prob k θ φ η ψ) = E k θ φ η ψ := by
  norm_num [Bell.corr, prob_eq]; ring

/-- Orientations in the xz plane. Angles are measured from +z towards +x. -/
theorem singlet_plane (θ η : ℝ) (i j : Fin 2) :
    prob .singlet θ 0 η 0 i j = (1 - (if i = j then 1 else -1) * Real.cos (θ - η)) / 4 := by
  rw [prob_eq]; split <;> simp [E, tensor, Real.cos_sub] <;> ring

/-- Alice uses Z and X. Bob uses the bisectors of Z with X and −X. -/
def singletTable : Fine.Table := fun x y a b =>
  prob .singlet (if x then Real.pi / 2 else 0) 0
    (if y then -(Real.pi / 4) else Real.pi / 4) 0
    (if a then 1 else 0) (if b then 1 else 0)

/-- The sign of the game parameter is negative for these settings. -/
theorem singlet_isotropic : singletTable = Fine.isotropic (-(Real.sqrt 2 / 2)) := by
  funext x y a b
  have h₁ : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
  have h₂ : Real.pi / 2 - -(Real.pi / 4) = Real.pi - Real.pi / 4 := by ring
  cases x <;> cases y <;> cases a <;> cases b <;>
    norm_num [singletTable, singlet_plane, Fine.isotropic, CHSH.win, h₁,
      ← sub_neg_eq_add, h₂, Real.cos_pi_sub]

theorem singlet_score : Fine.score singletTable false false = -(2 * Real.sqrt 2) := by
  rw [singlet_isotropic, Fine.score_isotropic]
  simp
  ring

/-- Reversing just Bob's answer gives the entire ideal Bragg table. -/
theorem relabel (x y a b : Bool) :
    singletTable x y a (!b) = Fine.isotropic (Real.sqrt 2 / 2) x y a b := by
  rw [singlet_isotropic]
  cases x <;> cases y <;> cases a <;> cases b <;>
    simp [Fine.isotropic, CHSH.win] <;> ring

/-- The remaining magnetic sublevels of the triplet, prepared with
both spins up (m = +1) or both down (m = −1) along z. -/
def aligned (r : Fin 2) : Bell.PairState := fun ij => if ij = (r,r) then 1 else 0

/-- The Stern–Gerlach distribution now factors into two biased marginals. -/
theorem aligned_prob (r : Fin 2) (θ φ η ψ : ℝ) (i j : Fin 2) :
    Bell.outProb (analyser θ φ) (analyser η ψ) (aligned r) i j =
      (1 + (if i = r then 1 else -1) * Real.cos θ) / 2 *
      ((1 + (if j = r then 1 else -1) * Real.cos η) / 2) := by
  have one (t p : ℝ) (k : Fin 2) : normSq (analyser t p k r) =
      (1 + (if k = r then 1 else -1) * Real.cos t) / 2 := by
    have hn := (port_stats t p k).1
    have hz := (port_stats t p k).2.2.2
    simp only [nsq] at hn
    simp only [sz] at hz
    simp only [analyser, Matrix.of_apply, normSq_conj]
    fin_cases r <;> fin_cases k <;> norm_num at * <;> linarith
  simp [Bell.outProb, Matrix.mulVec, dotProduct, kroneckerMap_apply, aligned,
    normSq_mul, one]

/-- Neither aligned state violates CHSH for any four magnet directions. -/
theorem aligned_local (r : Fin 2) (φ₀ φ₁ ψ₀ ψ₁ a₀ a₁ b₀ b₁ : ℝ) :
    |Bell.corr (Bell.outProb (analyser a₀ φ₀) (analyser b₀ ψ₀) (aligned r)) +
      Bell.corr (Bell.outProb (analyser a₀ φ₀) (analyser b₁ ψ₁) (aligned r)) +
      Bell.corr (Bell.outProb (analyser a₁ φ₁) (analyser b₀ ψ₀) (aligned r)) -
      Bell.corr (Bell.outProb (analyser a₁ φ₁) (analyser b₁ ψ₁) (aligned r))| ≤ 2 := by
  have corr (a φ b ψ : ℝ) : Bell.corr (Bell.outProb (analyser a φ) (analyser b ψ)
      (aligned r)) = Real.cos a * Real.cos b := by
    fin_cases r <;> norm_num [Bell.corr, aligned_prob] <;> ring
  simp only [corr]
  exact CHSH.abs_chsh_le_two (Real.abs_cos_le_one a₀) (Real.abs_cos_le_one a₁)
    (Real.abs_cos_le_one b₀) (Real.abs_cos_le_one b₁)

end
end PhyslibQuantumMechanics.SpinBell
