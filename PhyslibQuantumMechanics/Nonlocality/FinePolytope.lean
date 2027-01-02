/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.CHSH
import Mathlib.Analysis.Convex.Combination

/-!
# The binary local polytope

Each of two stations has two settings and two possible outputs. A table
gives all sixteen conditional probabilities, including the local marginals.
A local plan fixes the answers to both settings at both stations. A joint
distribution on plans gives a point in the convex hull of the sixteen
deterministic tables.

* `HasJoint.mem_localPolytope` sends a joint law to this convex hull.
* `local_constraints` proves positivity, normalisation, no signalling
  and all eight CHSH inequalities for every point in it.

The same mixing weights are used at every setting pair. No trials are
discarded. The converse is Fine's theorem, proved in `Fine.lean`.
-/

namespace PhyslibQuantumMechanics.Fine

noncomputable section

/-- `p x y a b` is the probability of outputs `a,b` for settings `x,y`. -/
abbrev Table := Bool → Bool → Bool → Bool → ℝ

/-- Nonnegative, normalised probabilities separately at each setting pair. -/
def Valid (p : Table) : Prop :=
  (∀ x y a b, 0 ≤ p x y a b) ∧ ∀ x y, ∑ a, ∑ b, p x y a b = 1

/-- Each station's output distribution is independent of the remote setting. -/
def NoSignalling (p : Table) : Prop :=
  (∀ x y z a, ∑ b, p x y a b = ∑ b, p x z a b) ∧
  (∀ x z y b, ∑ a, p x y a b = ∑ a, p z y a b)

/-- Expected product of the signs obtained by assigning +1 to false and −1 to true. -/
def corr (p : Table) (x y : Bool) : ℝ :=
  p x y false false + p x y true true - p x y false true - p x y true false

/-- Signed CHSH expression with the minus sign at `(!x,!y)`. -/
def score (p : Table) (x y : Bool) : ℝ :=
  corr p x y + corr p x (!y) + corr p (!x) y - corr p (!x) (!y)

/-- The four choices of the negative term and the two overall signs. -/
def Facets (p : Table) : Prop := ∀ x y, |score p x y| ≤ 2

/-- Ordered pair of answers at settings false, true. -/
abbrev Answers := Bool × Bool

/-- Read one of the two prescribed answers. -/
def answer (i : Answers) (x : Bool) : Bool := if x then i.2 else i.1

/-- The four answers `((A₀,A₁),(B₀,B₁))` fixing a deterministic local strategy. -/
abbrev Plan := Answers × Answers

/-- The conditional probability table of one local strategy. -/
def deterministic (q : Plan) : Table := fun x y a b =>
  if answer q.1 x = a ∧ answer q.2 y = b then 1 else 0

/-- Convex hull in the space of full conditional probabilities. -/
def localPolytope : Set Table := convexHull ℝ (Set.range deterministic)

/-- A single joint probability law on all four answers has exactly the
four given pair marginals. -/
def HasJoint (p : Table) : Prop :=
  ∃ w : Plan → ℝ, (∀ q, 0 ≤ w q) ∧ ∑ q, w q = 1 ∧
    ∀ x y a b, p x y a b =
      ∑ q, if answer q.1 x = a ∧ answer q.2 y = b then w q else 0

/-- A joint distribution is a convex mixture of deterministic local strategies. -/
theorem HasJoint.mem_localPolytope {p : Table} (h : HasJoint p) : p ∈ localPolytope := by
  obtain ⟨w, hw, ht, hp⟩ := h
  refine mem_convexHull_of_exists_fintype w deterministic hw ht (fun q => ⟨q, rfl⟩) ?_
  funext x y a b
  rw [hp]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, deterministic, mul_ite, mul_one,
    mul_zero]

/-- Every deterministic strategy has a valid no-signalling table. -/
theorem deterministic_law (q : Plan) : Valid (deterministic q) ∧ NoSignalling (deterministic q) := by
  refine ⟨⟨fun x y a b => by unfold deterministic; split <;> norm_num, ?_⟩, ?_, ?_⟩
  · intro x y
    simp only [Fintype.sum_bool]
    cases ha : answer q.1 x <;> cases hb : answer q.2 y <;> simp [deterministic, ha, hb]
  · intro x y z a
    simp only [Fintype.sum_bool]
    cases hy : answer q.2 y <;> cases hz : answer q.2 z <;> simp [deterministic, hy, hz]
  · intro x z y b
    simp only [Fintype.sum_bool]
    cases hx : answer q.1 x <;> cases hz : answer q.1 z <;> simp [deterministic, hx, hz]

private def sign (a : Bool) : ℝ := if a then -1 else 1

private theorem corr_deterministic (q : Plan) (x y : Bool) :
    corr (deterministic q) x y = sign (answer q.1 x) * sign (answer q.2 y) := by
  cases ha : answer q.1 x <;> cases hb : answer q.2 y <;>
    norm_num [sign, corr, deterministic, ha, hb]

/-- Each local strategy satisfies every CHSH inequality. -/
theorem deterministic_facets (q : Plan) : Facets (deterministic q) := by
  have bound (a : Bool) : |sign a| ≤ 1 := by cases a <;> norm_num [sign]
  intro x y
  simp only [score, corr_deterministic]
  exact CHSH.abs_chsh_le_two (bound _) (bound _) (bound _) (bound _)

private theorem mixture_law {ι : Type*} [Fintype ι] (w : ι → ℝ) (p : ι → Table)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hl : ∀ i, Valid (p i) ∧ NoSignalling (p i)) :
    Valid (∑ i, w i • p i) ∧ NoSignalling (∑ i, w i • p i) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y a b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) ((hl i).1.1 x y a b)
  · intro x y
    simp only [Fintype.sum_bool, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ← Finset.sum_add_distrib, ← mul_add]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ht
    have h := (hl i).1.2 x y
    simp only [Fintype.sum_bool] at h
    rw [h, mul_one]
  · intro x y z a
    simp only [Fintype.sum_bool, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := (hl i).2.1 x y z a
    simp only [Fintype.sum_bool] at h
    rw [h]
  · intro x z y b
    simp only [Fintype.sum_bool, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := (hl i).2.2 x z y b
    simp only [Fintype.sum_bool] at h
    rw [h]

private theorem mixture_facets {ι : Type*} [Fintype ι] (w : ι → ℝ) (p : ι → Table)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (hf : ∀ i, Facets (p i)) :
    Facets (∑ i, w i • p i) := by
  intro x y
  have eq : score (∑ i, w i • p i) x y = ∑ i, w i * score (p i) x y := by
    simp only [score, corr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [eq]
  calc
    _ ≤ ∑ i, |w i * score (p i) x y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, w i * 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (hf i x y) (hw i)
    _ = 2 := by rw [← Finset.sum_mul, ht, one_mul]

/-- Necessary conditions for membership in the binary local polytope. -/
theorem local_constraints {p : Table} (h : p ∈ localPolytope) :
    Valid p ∧ NoSignalling p ∧ Facets p := by
  obtain ⟨ι, _, w, z, hw, ht, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.mp h
  have hl (i : ι) : Valid (z i) ∧ NoSignalling (z i) := by
    obtain ⟨q, eq⟩ := hz i
    rw [← eq]
    exact deterministic_law q
  have hf (i : ι) : Facets (z i) := by
    obtain ⟨q, eq⟩ := hz i
    rw [← eq]
    exact deterministic_facets q
  exact ⟨(mixture_law w z hw ht hl).1, (mixture_law w z hw ht hl).2, mixture_facets w z hw ht hf⟩

end
end PhyslibQuantumMechanics.Fine
