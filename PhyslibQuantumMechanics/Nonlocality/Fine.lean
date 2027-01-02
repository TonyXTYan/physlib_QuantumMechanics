/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.FinePolytope

/-!
# Fine's theorem for two binary settings on each side

For each setting y of Bob, first construct a triple law for both of
Alice's answers and Bob's answer to y. Its two measured marginals are
fixed. Its remaining free parameter after summing over Bob is the chance
that both of Alice's answers are true.

The two feasible intervals for this chance overlap by the eight CHSH
inequalities. Pick a common value, then conditionally couple Bob's two
answers given Alice's pair. Zero-probability slices are allowed throughout.
The resulting four-answer law recovers every measured probability, even
with biased one-station marginals.
-/

namespace PhyslibQuantumMechanics.Fine

noncomputable section

variable {p : Table}

/-! ## Bounds on the unobserved overlap -/

private def alice (p : Table) (x : Bool) : ℝ := ∑ b, p x false true b

private def bob (p : Table) (y b : Bool) : ℝ := ∑ a, p false y a b

private theorem row (hn : NoSignalling p) (x y : Bool) :
    p x y true true + p x y true false = alice p x := by
  simpa only [alice, Fintype.sum_bool] using hn.1 x y false true

private theorem col (hn : NoSignalling p) (x y b : Bool) :
    p x y true b + p x y false b = bob p y b := by
  simpa only [bob, Fintype.sum_bool] using hn.2 x false y b

private theorem bob_total (hv : Valid p) (y : Bool) :
    bob p y true + bob p y false = 1 := by
  have h := hv.2 false y
  simp only [bob, Fintype.sum_bool] at h ⊢
  linarith

private theorem corr_eq (hv : Valid p) (hn : NoSignalling p) (x y : Bool) :
    corr p x y = 1 - 2 * (alice p x + bob p y true) + 4 * p x y true true := by
  have h := hv.2 x y
  simp only [Fintype.sum_bool] at h
  unfold corr
  linarith [row hn x y, col hn x y true]

-- Given Bob's answer, the two marginals determine the Fréchet bounds
-- for the pair of true answers on Alice's side, in unnormalised units.
private def excess (p : Table) (y b : Bool) : ℝ :=
  p false y true b + p true y true b - bob p y b

private def lower (p : Table) (y b : Bool) : ℝ := max 0 (excess p y b)

private def upper (p : Table) (y b : Bool) : ℝ :=
  min (p false y true b) (p true y true b)

private theorem interval (hv : Valid p) (hn : NoSignalling p) (y b : Bool) :
    lower p y b ≤ upper p y b := by
  unfold lower upper excess
  refine max_le (le_min (hv.1 _ _ _ _) (hv.1 _ _ _ _)) (le_min ?_ ?_)
  · linarith [col hn true y b, hv.1 true y false b]
  · linarith [col hn false y b, hv.1 false y false b]

private theorem excess_total (hv : Valid p) (hn : NoSignalling p) (y : Bool) :
    excess p y true + excess p y false = alice p false + alice p true - 1 := by
  unfold excess
  linarith [row hn false y, row hn true y, bob_total hv y]

-- These are precisely the cross terms when comparing the two intervals.
-- Each choice of b,d uses one sign of one CHSH inequality.
private theorem cross (hv : Valid p) (hn : NoSignalling p) (hf : Facets p) (y b d : Bool) :
    excess p y b ≤ p false (!y) true d + p true (!y) true (!d) := by
  have h₀ := abs_le.mp (hf false y)
  have h₁ := abs_le.mp (hf true y)
  simp only [score, Bool.not_true, Bool.not_false, corr_eq hv hn] at h₀ h₁
  have r₀ := row hn false y
  have r₁ := row hn true y
  have r₂ := row hn false (!y)
  have r₃ := row hn true (!y)
  have s := bob_total hv y
  cases b <;> cases d <;> simp only [excess, Bool.not_true, Bool.not_false] <;> linarith

private theorem excess_bound (hv : Valid p) (hn : NoSignalling p) (hf : Facets p) (y b : Bool) :
    excess p y b ≤ upper p (!y) true + upper p (!y) false := by
  have h := (le_max_right 0 _).trans (interval hv hn y b)
  have h₀ := h.trans (min_le_left _ _)
  have h₁ := h.trans (min_le_right _ _)
  unfold upper
  rw [min_add, add_min, add_min]
  refine le_min (le_min ?_ (cross hv hn hf y b true)) (le_min ?_ ?_)
  · rw [row hn, ← row hn false y]
    cases b <;> linarith [hv.1 false y true false, hv.1 false y true true]
  · rw [add_comm]
    exact cross hv hn hf y b false
  · rw [row hn, ← row hn true y]
    cases b <;> linarith [hv.1 true y true false, hv.1 true y true true]

private theorem overlap (hv : Valid p) (hn : NoSignalling p) (hf : Facets p) (y z : Bool) :
    lower p y true + lower p y false ≤ upper p z true + upper p z false := by
  by_cases he : z = y
  · subst z
    exact add_le_add (interval hv hn y true) (interval hv hn y false)
  have he' : z = !y := by cases z <;> cases y <;> first | rfl | contradiction
  subst z
  have hi := add_le_add (interval hv hn (!y) true) (interval hv hn (!y) false)
  unfold lower
  rw [max_add, add_max, add_max, zero_add, zero_add, add_zero]
  refine max_le (max_le ?_ (excess_bound hv hn hf y false))
    (max_le (excess_bound hv hn hf y true) ?_)
  · exact (add_nonneg (le_max_left _ _) (le_max_left _ _)).trans hi
  · rw [excess_total hv hn, ← excess_total hv hn (!y)]
    exact (add_le_add (le_max_right _ _) (le_max_right _ _)).trans hi

private theorem split_interval {l u : Bool → ℝ} {t : ℝ}
    (h : ∀ b, l b ≤ u b) (lo : l true + l false ≤ t) (hi : t ≤ u true + u false) :
    ∃ v : Bool → ℝ, (∀ b, l b ≤ v b ∧ v b ≤ u b) ∧ v true + v false = t := by
  let r := max (l true) (t - u false)
  have hr : r ≤ u true := max_le (h true) (by linarith)
  have hs : r ≤ t - l false := max_le (by linarith) (by linarith [h false])
  refine ⟨fun b => if b then r else t - r, ?_, by simp⟩
  intro b
  cases b
  · change l false ≤ t - r ∧ t - r ≤ u false
    constructor
    · linarith
    · have : t - u false ≤ r := le_max_right _ _
      linarith
  · exact ⟨le_max_left _ _, hr⟩

/-! ## Two compatible triples -/

-- Binary pair with marginals a,c, total mass m and overlap v.
private def couple (v a c m : ℝ) (i : Answers) : ℝ :=
  if i.1 then (if i.2 then v else a - v) else (if i.2 then c - v else m + v - a - c)

private def slice (p : Table) (y : Bool) (v : Bool → ℝ) (i : Answers) (b : Bool) : ℝ :=
  couple (v b) (p false y true b) (p true y true b) (bob p y b) i

private theorem slice_nonneg {y : Bool} {v : Bool → ℝ}
    (h : ∀ b, lower p y b ≤ v b ∧ v b ≤ upper p y b) (i : Answers) (b : Bool) :
    0 ≤ slice p y v i b := by
  have h₀ := (le_max_left _ _).trans (h b).1
  have h₁ := (le_max_right _ _).trans (h b).1
  have h₂ := (h b).2.trans (min_le_left _ _)
  have h₃ := (h b).2.trans (min_le_right _ _)
  unfold excess at h₁
  rcases i with ⟨u, w⟩
  cases u <;> cases w <;> simp [slice, couple] <;> linarith

private theorem slice_measured (hn : NoSignalling p) (y : Bool) (v : Bool → ℝ) (x a b : Bool) :
    (∑ i, if answer i x = a then slice p y v i b else 0) = p x y a b := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  cases x <;> cases a <;> simp [slice, answer, couple] <;>
    linarith [col hn false y b, col hn true y b]

private theorem slice_pair (hv : Valid p) (hn : NoSignalling p) {v : Bool → ℝ} {t : ℝ}
    (ht : v true + v false = t) (y : Bool) (i : Answers) :
    slice p y v i true + slice p y v i false =
      couple t (alice p false) (alice p true) 1 i := by
  rcases i with ⟨u, w⟩
  cases u <;> cases w <;> simp [slice, couple] <;>
    linarith [row hn false y, row hn true y, bob_total hv y]

private theorem triples (hv : Valid p) (hn : NoSignalling p) (hf : Facets p) :
    ∃ (t : ℝ) (T : Bool → Answers → Bool → ℝ),
      (∀ y i b, 0 ≤ T y i b) ∧
      (∀ x y a b, (∑ i, if answer i x = a then T y i b else 0) = p x y a b) ∧
      ∀ y i, T y i true + T y i false = couple t (alice p false) (alice p true) 1 i := by
  let t := max (lower p false true + lower p false false) (lower p true true + lower p true false)
  have lo (y : Bool) : lower p y true + lower p y false ≤ t := by
    cases y
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hi (y : Bool) : t ≤ upper p y true + upper p y false :=
    max_le (overlap hv hn hf false y) (overlap hv hn hf true y)
  choose v hvt htt using fun y => split_interval (interval hv hn y) (lo y) (hi y)
  exact ⟨t, fun y => slice p y (v y), fun y => slice_nonneg (hvt y),
    fun x y => slice_measured hn y (v y) x, fun y => slice_pair hv hn (htt y) y⟩

/-! ## Coupling the two triples -/

-- On a slice of mass zero, all entries vanish and Lean's total division
-- returns zero. On every other slice this is a conditional product.
private def glue (r s : Bool → ℝ) (j : Answers) : ℝ :=
  r j.1 * s j.2 / (r true + r false)

private theorem glue_marginal {r s : Bool → ℝ} (hr : ∀ b, 0 ≤ r b) (hs : ∀ b, 0 ≤ s b)
    (ht : r true + r false = s true + s false) (y b : Bool) :
    (∑ j, if answer j y = b then glue r s j else 0) = if y then s b else r b := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  by_cases hz : r true + r false = 0
  · have r₀ : r false = 0 := by linarith [hr true, hr false]
    have r₁ : r true = 0 := by linarith
    have s₀ : s false = 0 := by linarith [hs true, hs false]
    have s₁ : s true = 0 := by linarith
    cases b <;> simp [glue, r₀, r₁, s₀, s₁]
  · cases y
    · cases b <;> simp [answer, glue, ← add_div, ← mul_add, ← ht, mul_div_cancel_right₀ _ hz]
    · cases b <;> simp [answer, glue, ← add_div, ← add_mul, mul_div_cancel_left₀ _ hz]

private theorem glue_total {r s : Bool → ℝ} (hr : ∀ b, 0 ≤ r b) (hs : ∀ b, 0 ≤ s b)
    (ht : r true + r false = s true + s false) :
    ∑ j, glue r s j = r true + r false := by
  have h₀ := glue_marginal hr hs ht false false
  have h₁ := glue_marginal hr hs ht false true
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at h₀ h₁ ⊢
  simp [answer] at h₀ h₁
  rw [h₀, h₁]

/-- The eight CHSH inequalities suffice to extend a consistent family
of binary pair distributions to a joint distribution of four answers. -/
theorem joint_of_facets (hv : Valid p) (hn : NoSignalling p) (hf : Facets p) : HasJoint p := by
  obtain ⟨t, T, hT, hm, ht⟩ := triples hv hn hf
  have same (i) : T false i true + T false i false = T true i true + T true i false :=
    (ht false i).trans (ht true i).symm
  refine ⟨fun q => glue (T false q.1) (T true q.1) q.2, ?_, ?_, ?_⟩
  · intro q
    exact div_nonneg (mul_nonneg (hT _ _ _) (hT _ _ _)) (add_nonneg (hT _ _ _) (hT _ _ _))
  · rw [Fintype.sum_prod_type]
    calc
      _ = ∑ i : Answers, couple t (alice p false) (alice p true) 1 i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (glue_total (hT false i) (hT true i) (same i)).trans (ht false i)
      _ = 1 := by
        simp only [Fintype.sum_prod_type, Fintype.sum_bool]
        simp [couple]
        ring
  · intro x y a b
    rw [← hm x y a b, Fintype.sum_prod_type (γ := ℝ) (α₁ := Answers)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
      glue_marginal (hT false i) (hT true i) (same i)]
    cases y <;> rfl

/-- **Fine's theorem.** With valid pair distributions and compatible
one-station marginals, a joint law exists exactly when every CHSH
inequality holds. No condition is placed on the biases of the outputs. -/
theorem fine (hv : Valid p) (hn : NoSignalling p) : HasJoint p ↔ Facets p :=
  ⟨fun h => (local_constraints h.mem_localPolytope).2.2, joint_of_facets hv hn⟩

/-- A full description of the local polytope by linear constraints. -/
theorem mem_localPolytope_iff :
    p ∈ localPolytope ↔ Valid p ∧ NoSignalling p ∧ Facets p :=
  ⟨local_constraints, fun ⟨hv, hn, hf⟩ => (joint_of_facets hv hn hf).mem_localPolytope⟩

/-- Membership in the convex hull and extension to a single joint
distribution on the four possible answers coincide. -/
theorem local_iff_joint : p ∈ localPolytope ↔ HasJoint p := by
  rw [mem_localPolytope_iff]
  exact ⟨fun ⟨hv, hn, hf⟩ => joint_of_facets hv hn hf,
    fun h => local_constraints h.mem_localPolytope⟩

end
end PhyslibQuantumMechanics.Fine
