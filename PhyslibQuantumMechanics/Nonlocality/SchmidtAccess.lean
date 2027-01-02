/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.SchmidtPair
import PhyslibQuantumMechanics.Nonlocality.NumberLocal

/-!
# Exactly when pure mode entanglement can violate CHSH

Take a Schmidt expansion in local number eigenbases. In a fixed-total
state this amounts to choosing Schmidt bases separately in each pair of
complementary sectors. The expansion is input data.

A pair of nonzero coefficients in one joint number sector suffices.
Conversely, without such a pair every allowed binary POVM gives a local
table. The witness uses all trials, even for arbitrarily small pair weight.
-/

namespace PhyslibQuantumMechanics.NumberSSR.Schmidt

open Matrix TwoQubit Real InnerProductSpace

noncomputable section

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {c : ι → ℝ} {i j : ι} {n m : ι → ℕ}

/-- The two-dimensional contribution and the deterministic complement
exhaust each cell of the original Born table. -/
theorem probability (hc : ∑ r, c r ^ 2 = 1) (h : i ≠ j) (hn : n i = n j) (hm : m i = m j)
    (hp : 0 < c i ^ 2 + c j ^ 2)
    {A B : Bool → Axis} (ha : ∀ x, ‖A x‖ = 1) (hb : ∀ y, ‖B y‖ = 1)
    (x y a b : Bool) :
    NumberSSR.table (pure c) (test h hn A ha) (test h hm B hb) x y a b =
    (c i ^ 2 + c j ^ 2) * TwoQubit.table (pair (c i) (c j) hp).state A B x y a b +
      if a = false ∧ b = false then 1 - (c i ^ 2 + c j ^ 2) else 0 := by
  simp only [NumberSSR.table, test, lift_mean hc h, block_mean _ _ hp,
    TwoQubit.table, prob, expect]
  cases a <;> cases b <;> simp [outside, ← Complex.ofReal_pow]; ring

theorem score (hc : ∑ r, c r ^ 2 = 1) (h : i ≠ j) (hn : n i = n j) (hm : m i = m j)
    (hp : 0 < c i ^ 2 + c j ^ 2)
    {A B : Bool → Axis} (ha : ∀ x, ‖A x‖ = 1) (hb : ∀ y, ‖B y‖ = 1) :
    Fine.score (NumberSSR.table (pure c) (test h hn A ha) (test h hm B hb)) false false =
      2 + (c i ^ 2 + c j ^ 2) *
        (Fine.score (TwoQubit.table (pair (c i) (c j) hp).state A B) false false - 2) := by
  simp only [Fine.score, Fine.corr, probability hc h hn hm hp ha hb,
    Bool.true_eq_false, and_self, and_false, false_and, ↓reduceIte]
  ring

/-- Orient the two-qubit optimiser to give a positive signed score.
This matters because the unused states already contribute +2. -/
theorem attaining (v : Ket) :
    ∃ A B : Bool → Axis, (∀ x, ‖A x‖ = 1) ∧ (∀ y, ‖B y‖ = 1) ∧
      Fine.score (TwoQubit.table v.state A B) false false = 2 * √(1 + v.tangle) := by
  obtain ⟨a, c, b, d, ha, hc, hb, hd, he⟩ := v.maximum.1
  rw [← he]
  rcases le_total 0 (TwoQubit.score (tensor v.state) a c b d) with hs | hs
  · exact ⟨fun x => if x then c else a, fun y => if y then d else b,
      by intro x; cases x <;> assumption, by intro y; cases y <;> assumption,
      by rw [table_score, abs_of_nonneg hs]; rfl⟩
  · refine ⟨fun x => if x then -c else -a, fun y => if y then d else b,
      by intro x; cases x <;> simp [ha,hc], by intro y; cases y <;> assumption, ?_⟩
    rw [table_score, abs_of_nonpos hs]
    simp [TwoQubit.score]
    ring

/-- Any pair in a common sector can be tested. This is an attained
score, with no claim of global optimality in higher Schmidt rank. -/
theorem witness (hc : ∑ r, c r ^ 2 = 1) (h : i ≠ j) (hn : n i = n j) (hm : m i = m j)
    (hp : 0 < c i ^ 2 + c j ^ 2) :
    ∃ (A : Test n) (B : Test m), Fine.score (NumberSSR.table (pure c) A B) false false =
      2 + (c i ^ 2 + c j ^ 2) * (2 * √(1 + (pair (c i) (c j) hp).tangle) - 2) := by
  obtain ⟨A,B,ha,hb,he⟩ := attaining (pair (c i) (c j) hp)
  exact ⟨test h hn A ha, test h hm B hb, by rw [score hc h hn hm hp, he]⟩

/-- A repeated joint number label on the nonzero Schmidt support. -/
def accessible (c : ι → ℝ) (n m : ι → ℕ) : Prop :=
  ∃ i j, i ≠ j ∧ n i = n j ∧ m i = m j ∧ c i ≠ 0 ∧ c j ≠ 0

theorem local_of_inaccessible (hc : ∑ r, c r ^ 2 = 1) (h : ¬ accessible c n m)
    (A : Test n) (B : Test m) :
    NumberSSR.table (pure c) A B ∈ Fine.localPolytope := by
  refine local_of_dephase_diagonal (positive c) (normalised hc) A B ?_
  rintro ⟨i,k⟩ ⟨j,l⟩ hij
  simp only [dephase, of_apply, pure, vecMulVec_apply, Pi.star_apply, amplitude]
  split_ifs with he hi hj
  · subst k l
    have hz : c i = 0 ∨ c j = 0 := by
      by_contra! ht
      exact h ⟨i,j,fun e => hij (by rw [e]), he.1, he.2, ht⟩
    rcases hz with hz|hz <;> simp [hz]
  all_goals simp

/-- Sharp existence criterion over *all* local binary measurements
commuting with the number operators. -/
theorem violation_iff (hc : ∑ r, c r ^ 2 = 1) (n m : ι → ℕ) :
    (∃ (A : Test n) (B : Test m), 2 < Fine.score (NumberSSR.table (pure c) A B) false false) ↔
      accessible c n m := by
  constructor
  · rintro ⟨A,B,hs⟩
    by_contra h
    have hu := (Fine.local_constraints (local_of_inaccessible hc h A B)).2.2 false false
    exact hs.not_ge ((le_abs_self _).trans hu)
  · rintro ⟨i,j,h,hn,hm,hi,hj⟩
    have hp : 0 < c i ^ 2 + c j ^ 2 := by positivity
    obtain ⟨A,B,he⟩ := witness hc h hn hm hp
    refine ⟨A,B,?_⟩
    rw [he, lt_add_iff_pos_right]
    apply mul_pos hp
    have hd : (pair (c i) (c j) hp).C.det ≠ 0 := by
      simp [pair, det_fin_two, hi, hj, (sqrt_pos.mpr hp).ne']
    have ht : 0 < (pair (c i) (c j) hp).tangle :=
      mul_pos (by norm_num) (Complex.normSq_pos.mpr hd)
    have hr := Real.sq_sqrt (show 0 ≤ 1 + (pair (c i) (c j) hp).tangle by positivity)
    nlinarith [Real.sqrt_nonneg (1 + (pair (c i) (c j) hp).tangle)]

end
end PhyslibQuantumMechanics.NumberSSR.Schmidt
