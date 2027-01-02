/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.SchmidtAccess

/-!
# Two coherent copies as a number reference for one another

Two copies occupy separate sets of modes. On each side the conserved
quantity is their sum. Swapping two different Schmidt labels leaves
both local totals unchanged. Testing just that pair suffices at any
Schmidt rank. This requires joint local control over both copies and
the pure tensor product before local number dephasing.
-/

namespace PhyslibQuantumMechanics.NumberSSR.Schmidt

open TwoQubit Matrix Real

noncomputable section

variable {ι : Type*}

/-- Schmidt coefficients of the tensor square in local copy order. -/
def twice (c : ι → ℝ) (p : ι × ι) := c p.1 * c p.2

/-- The local number measured across both sets of modes. -/
def total (n : ι → ℕ) (p : ι × ι) := n p.1 + n p.2

theorem twice_unit [Fintype ι] {c : ι → ℝ} (hc : ∑ r, c r ^ 2 = 1) :
    ∑ p, twice c p ^ 2 = 1 := by
  simp [twice, Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, hc]

theorem swap_iff (c : ι → ℝ) (n m : ι → ℕ) :
    accessible (twice c) (total n) (total m) ↔ ∃ i j, i ≠ j ∧ c i ≠ 0 ∧ c j ≠ 0 := by
  constructor
  · rintro ⟨⟨i,k⟩,⟨j,l⟩,h,_,_,hi,hj⟩
    simp only [twice, ne_eq, mul_eq_zero, not_or] at hi hj
    by_cases e : i = j
    · exact ⟨k,l,fun ek => h (Prod.ext e ek),hi.2,hj.2⟩
    exact ⟨i,j,e,hi.1,hj.1⟩
  · rintro ⟨i,j,h,hi,hj⟩
    exact ⟨(i,j),(j,i),fun e => h (congrArg Prod.fst e),add_comm ..,add_comm ..,
      mul_ne_zero hi hj,mul_ne_zero hj hi⟩

variable [DecidableEq ι] [Fintype ι] {c : ι → ℝ}

/-- Two pure copies admit CHSH violation precisely at Schmidt rank at
least two, even if one copy has nondegenerate occupation labels. -/
theorem two_copy_iff (hc : ∑ r, c r ^ 2 = 1) (n m : ι → ℕ) :
    (∃ (A : Test (total n)) (B : Test (total m)),
      2 < Fine.score (table (pure (twice c)) A B) false false) ↔
    ∃ i j, i ≠ j ∧ c i ≠ 0 ∧ c j ≠ 0 :=
  (violation_iff (twice_unit hc) ..).trans (swap_iff ..)

private theorem equal_tangle (a : ℝ) (hp : 0 < a ^ 2 + a ^ 2) :
    (pair a a hp).tangle = 1 := by
  simp [Ket.tangle, pair, det_fin_two, Complex.normSq_mul, Complex.normSq_ofReal]
  have h := Real.sq_sqrt hp.le
  have hn := Real.sqrt_pos.mpr hp
  generalize √(a ^ 2 + a ^ 2) = z at *
  field_simp
  linear_combination -(a ^ 2 * 2 + z ^ 2) * h

/-- With weights p and q on any two distinct Schmidt labels, their
swapped pair gives the all-trial score 2 + 4pq(√2 − 1). -/
theorem swap_score (hc : ∑ r, c r ^ 2 = 1) (n m : ι → ℕ)
    {i j : ι} (h : i ≠ j) (hi : c i ≠ 0) (hj : c j ≠ 0) :
    ∃ (A : Test (total n)) (B : Test (total m)),
      Fine.score (table (pure (twice c)) A B) false false =
        2 + 4 * c i ^ 2 * c j ^ 2 * (√2 - 1) := by
  have hn : total n (i,j) = total n (j,i) := add_comm ..
  have hm : total m (i,j) = total m (j,i) := add_comm ..
  have hp : 0 < twice c (i,j) ^ 2 + twice c (j,i) ^ 2 := by unfold twice; dsimp; positivity
  obtain ⟨A,B,he⟩ := witness (twice_unit hc) (fun e => h (congrArg Prod.fst e)) hn hm hp
  refine ⟨A,B,?_⟩
  rw [he]
  have eq : twice c (j,i) = twice c (i,j) := mul_comm ..
  simp only [eq, equal_tangle, one_add_one_eq_two]
  simp only [twice]
  ring

end
end PhyslibQuantumMechanics.NumberSSR.Schmidt
