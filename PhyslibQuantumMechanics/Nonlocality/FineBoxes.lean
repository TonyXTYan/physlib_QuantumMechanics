/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.Fine
import PhyslibQuantumMechanics.Nonlocality.CHSHTrial
import PhyslibQuantumMechanics.Nonlocality.BellPulses

/-!
# The Popescu–Rohrlich box and the noisy CHSH family

The isotropic family has fair marginals and correlations `v,v,v,−v`.
At `v = 0` it is white noise. The Popescu–Rohrlich box at `v = 1` wins
at every setting pair while revealing nothing locally about the other
station's setting.

* `isotropic_local_iff` gives the exact local interval `|v| ≤ 1/2`.
* `quantum_score_le` applies the Hilbert-space Tsirelson bound to
  correlations of commuting binary observables at opposite stations.
* `isotropic_bragg` obtains the complete table at `v = √2/2` from
  the ideal Bragg splitters and a momentum-entangled pair.
* `pr_not_quantum` excludes a quantum representation of the PR correlations.
-/

namespace PhyslibQuantumMechanics.Fine

noncomputable section

/-- Each winning output pair has weight `(1+v)/4` and each losing
pair has weight `(1−v)/4`. For `v ≥ 0` this mixes PR with white noise. -/
def isotropic (v : ℝ) : Table := fun x y a b =>
  if CHSH.win x y a b then (1 + v) / 4 else (1 - v) / 4

/-- Popescu–Rohrlich probabilities for `a xor b = x and y`. -/
def pr : Table := isotropic 1

/-- All four row and column marginals are fair. -/
theorem isotropic_marginals (v : ℝ) (x y c : Bool) :
    (∑ b, isotropic v x y c b) = 1 / 2 ∧ (∑ a, isotropic v x y a c) = 1 / 2 := by
  simp only [Fintype.sum_bool]
  cases x <;> cases y <;> cases c <;> simp [isotropic, CHSH.win] <;> ring

/-- Exact range of valid isotropic tables. -/
theorem isotropic_valid_iff (v : ℝ) : Valid (isotropic v) ↔ |v| ≤ 1 := by
  rw [abs_le]
  constructor
  · intro hv
    have h₀ := hv.1 false false false false
    have h₁ := hv.1 false false false true
    simp [isotropic, CHSH.win] at h₀ h₁
    constructor <;> linarith
  · intro h
    constructor
    · intro x y a b
      unfold isotropic
      split <;> linarith
    · intro x y
      rw [Fintype.sum_bool, (isotropic_marginals v x y true).1,
        (isotropic_marginals v x y false).1]
      norm_num

/-- Changing either setting leaves the remote marginal fixed. -/
theorem isotropic_noSignalling (v : ℝ) : NoSignalling (isotropic v) := by
  constructor
  · intro x y z a
    exact (isotropic_marginals v x y a).1.trans (isotropic_marginals v x z a).1.symm
  · intro x z y b
    exact (isotropic_marginals v x y b).2.trans (isotropic_marginals v z y b).2.symm

/-- The fourth setting pair has the opposite correlation to the first three. -/
theorem corr_isotropic (v : ℝ) (x y : Bool) :
    corr (isotropic v) x y = if x && y then -v else v := by
  cases x <;> cases y <;> simp [corr, isotropic, CHSH.win] <;> ring

/-- Only one of the four signed CHSH expressions can be nonzero. -/
theorem score_isotropic (v : ℝ) (x y : Bool) :
    score (isotropic v) x y = if x || y then 0 else 4 * v := by
  cases x <;> cases y <;> simp [score, corr_isotropic]
  ring

/-- Sharp white-noise threshold for the local polytope. -/
theorem isotropic_local_iff (v : ℝ) : isotropic v ∈ localPolytope ↔ |v| ≤ 1 / 2 := by
  rw [mem_localPolytope_iff]
  constructor
  · intro h
    have hs := h.2.2 false false
    norm_num [score_isotropic, abs_mul] at hs
    linarith
  · intro hv
    refine ⟨(isotropic_valid_iff v).2 (by linarith), isotropic_noSignalling v, ?_⟩
    intro x y
    rw [score_isotropic]
    split
    · norm_num
    · rw [abs_mul, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
      linarith

/-- The PR table is valid and no-signalling but admits no joint law.
Its signed CHSH score is four. -/
theorem pr_separation : Valid pr ∧ NoSignalling pr ∧ score pr false false = 4 ∧ ¬HasJoint pr := by
  rw [← local_iff_joint]
  exact ⟨(isotropic_valid_iff _).2 (by norm_num), isotropic_noSignalling _,
    by norm_num [pr, score_isotropic], by norm_num [pr, isotropic_local_iff]⟩

/-! ## The algebraic maximum -/

private theorem corr_bound {p : Table} (hv : Valid p) (x y : Bool) : |corr p x y| ≤ 1 := by
  have ht := hv.2 x y
  simp only [Fintype.sum_bool] at ht
  rw [abs_le, corr]
  constructor
  · linarith [hv.1 x y false false, hv.1 x y true true]
  · linarith [hv.1 x y false true, hv.1 x y true false]

/-- The algebraic bound holds even when the marginals are inconsistent. -/
theorem score_le_four {p : Table} (hv : Valid p) (x y : Bool) : |score p x y| ≤ 4 := by
  have h₀ := abs_le.mp (corr_bound hv x y)
  have h₁ := abs_le.mp (corr_bound hv x (!y))
  have h₂ := abs_le.mp (corr_bound hv (!x) y)
  have h₃ := abs_le.mp (corr_bound hv (!x) (!y))
  rw [abs_le, score]
  constructor <;> linarith

private theorem diag {p : Table} (hv : Valid p) {x y : Bool} (h : corr p x y = 1) :
    p x y false true = 0 ∧ p x y true false = 0 ∧
    p x y false false + p x y true true = 1 := by
  have ht := hv.2 x y
  simp only [Fintype.sum_bool] at ht
  unfold corr at h
  have ha := hv.1 x y false true
  have hb := hv.1 x y true false
  refine ⟨?_, ?_, ?_⟩ <;> linarith

private theorem offDiag {p : Table} (hv : Valid p) {x y : Bool} (h : corr p x y = -1) :
    p x y false false = 0 ∧ p x y true true = 0 ∧
    p x y false true + p x y true false = 1 := by
  have ht := hv.2 x y
  simp only [Fintype.sum_bool] at ht
  unfold corr at h
  have ha := hv.1 x y false false
  have hb := hv.1 x y true true
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- At score four the first three pairs always agree and the fourth
always disagrees. Consistency of the one-site marginals then forces
each bit to be fair and fixes every cell of the table. -/
theorem pr_unique {p : Table} (hv : Valid p) (hn : NoSignalling p)
    (hs : score p false false = 4) : p = pr := by
  have h₀ := (abs_le.mp (corr_bound hv false false)).2
  have h₁ := (abs_le.mp (corr_bound hv false true)).2
  have h₂ := (abs_le.mp (corr_bound hv true false)).2
  have h₃ := (abs_le.mp (corr_bound hv true true)).1
  simp only [score, Bool.not_false] at hs
  have d₀ := diag hv (show corr p false false = 1 by linarith)
  have d₁ := diag hv (show corr p false true = 1 by linarith)
  have d₂ := diag hv (show corr p true false = 1 by linarith)
  have d₃ := offDiag hv (show corr p true true = -1 by linarith)
  have r₀ := hn.1 false false true true
  have r₁ := hn.1 true false true true
  have c₀ := hn.2 false true false true
  have c₁ := hn.2 false true true true
  simp only [Fintype.sum_bool] at r₀ r₁ c₀ c₁
  funext x y a b
  cases x <;> cases y <;> cases a <;> cases b <;> norm_num [pr, isotropic, CHSH.win] <;>
    linarith only [d₀, d₁, d₂, d₃, r₀, r₁, c₀, c₁]

section Quantum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A unit vector and opposite-site commuting self-adjoint involutions
reproduce the four correlations. This requires only the correlations
to match, so failure also rules out reproducing every cell. -/
def Reproduces (p : Table) (A B : Bool → E →L[ℂ] E) (ψ : E) : Prop :=
  ‖ψ‖ = 1 ∧ (∀ x, IsSelfAdjoint (A x)) ∧ (∀ y, IsSelfAdjoint (B y)) ∧
  (∀ x, A x * A x = 1) ∧ (∀ y, B y * B y = 1) ∧ (∀ x y, Commute (A x) (B y)) ∧
  ∀ x y, inner ℂ ψ ((A x * B y) ψ) = (corr p x y : ℂ)

/-- Every such quantum model obeys the Tsirelson bound in each orientation. -/
theorem quantum_score_le {p : Table} {A B : Bool → E →L[ℂ] E} {ψ : E}
    (h : Reproduces p A B ψ) (x y : Bool) : |score p x y| ≤ 2 * Real.sqrt 2 := by
  obtain ⟨hu, ha, hb, hi, hj, hc, he⟩ := h
  have ht := CHSH.norm_inner_chsh_le (ha x) (ha (!x)) (hb y) (hb (!y))
    (hi _) (hi _) (hj _) (hj _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) ψ
  simpa only [CHSH.chsh, sub_apply, add_apply,
    inner_sub_right, inner_add_right, he, ← Complex.ofReal_add, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, score, hu, one_pow, mul_one] using ht

/-- The magnitude of the isotropic correlation cannot exceed `√2/2` in
a quantum representation. -/
theorem isotropic_quantum_le {v : ℝ} {A B : Bool → E →L[ℂ] E} {ψ : E}
    (h : Reproduces (isotropic v) A B ψ) : |v| ≤ Real.sqrt 2 / 2 := by
  have ht := quantum_score_le h false false
  norm_num [score_isotropic, abs_mul] at ht
  linarith

/-- Even matching only the correlations of the PR box is impossible. -/
theorem pr_not_quantum (A B : Bool → E →L[ℂ] E) (ψ : E) : ¬Reproduces pr A B ψ := by
  intro h
  have hl := isotropic_quantum_le h
  have hu : Real.sqrt 2 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  rw [abs_one] at hl
  linarith

end Quantum

open Bragg

/-- The ideal momentum pair and four Bragg phases realise exactly the
isotropic table at the quantum boundary. Both outputs are recorded. -/
theorem isotropic_bragg (α : ℝ) (x y a b : Bool) :
    isotropic (Real.sqrt 2 / 2) x y a b =
      Bell.outProb (splitter (if x then α + Real.pi / 2 else α))
        (splitter (if y then 5 * Real.pi / 4 else 3 * Real.pi / 4))
        (Bell.momentumPair α) (if a then 1 else 0) (if b then 1 else 0) := by
  have h₀₀ : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [← Real.cos_pi_div_four, ← Real.cos_pi_sub]; congr 1; ring
  have h₀₁ : Real.cos (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [← Real.cos_pi_div_four, ← Real.cos_add_pi]; congr 1; ring
  have h₁₀ : Real.cos (α + Real.pi / 2 + 3 * Real.pi / 4 - α) = -(Real.sqrt 2 / 2) := by
    rw [← Real.cos_pi_div_four, ← Real.cos_add_pi]; congr 1; ring
  have h₁₁ : Real.cos (α + Real.pi / 2 + 5 * Real.pi / 4 - α) = Real.sqrt 2 / 2 := by
    rw [← Real.cos_pi_div_four, ← Real.cos_two_pi_sub]; congr 1; ring
  rw [Bell.outProb_splitter]
  cases x <;> cases y <;> cases a <;> cases b <;>
    norm_num [isotropic, CHSH.win, h₀₀, h₀₁, h₁₀, h₁₁]

/-- The ideal Bragg table lies strictly outside the local polytope. -/
theorem bragg_nonlocal : isotropic (Real.sqrt 2 / 2) ∉ localPolytope := by
  rw [isotropic_local_iff, abs_of_nonneg (by positivity)]
  have h : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith

end
end PhyslibQuantumMechanics.Fine
