/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.MultipartiteLaw

/-!
# Exactly which quadrature fringes admit local and hybrid models?

With orthogonal equatorial settings at every station, a GHZ fringe has
full correlations u, v, −u, −v as the number of second settings goes
from zero to three. Every pair of outputs is uniform.

For this entire two-parameter family, the Mermin and Svetlichny bounds
characterise the respective sets of models. Each converse constructs
a finite model for the full output distribution.

* `fringe_local_iff` gives the square |u| ≤ 1/2 and |v| ≤ 1/2.
  Two shared bits choose the sign patterns at Alice and Bob. A stochastic
  response at Charlie produces the required product expectation.
* `fringe_hybrid_iff` gives the diamond |u| + |v| ≤ 1.
  One shared bit selects Charlie's sign pattern and a joint response
  at Alice and Bob. Even allowing arbitrary mixtures of cuts cannot
  enlarge this region.

The shared sign masks in `MultipartiteLaw` remove all the one-site and
two-site biases of these models while leaving their triple products intact.
-/

namespace PhyslibQuantumMechanics.Multipartite

noncomputable section

/-- Full correlation at a phase offset with a quarter turn per second setting. -/
def fringe (u v : ℝ) : Corr
  | false, false, false => u
  | false, false, true | false, true, false | true, false, false => v
  | false, true, true | true, false, true | true, true, false => -u
  | true, true, true => -v

/-- Even and odd tests pick out the two quadratures. -/
theorem fringe_scores (u v : ℝ) :
    mermin (fringe u v) = 4 * u ∧ odd (fringe u v) = 4 * v ∧
    svetlichny (fringe u v) = 4 * (u + v) := by
  simp only [svetlichny, add_apply, mermin_eq, odd_eq, fringe]
  constructor
  · ring
  · constructor <;> ring

private def pattern (i x : Bool) : ℝ := if i && x then -1 else 1

private theorem pattern_bound (i x : Bool) : |pattern i x| ≤ 1 := by
  cases i <;> cases x <;> norm_num [pattern]

private def third (u v : ℝ) (i j z : Bool) : ℝ :=
  if i == j then (if i then -2 else 2) * (if z then -u else v)
  else 2 * (if z then v else u)

private def localPlan (u v : ℝ) (p : Bool × Bool) : Corr := fun x y z =>
  pattern p.1 x * pattern p.2 y * third u v p.1 p.2 z

private theorem local_plan {u v : ℝ} (hu : |u| ≤ 1 / 2) (hv : |v| ≤ 1 / 2)
    (p : Bool × Bool) : Product (localPlan u v p) := by
  refine ⟨pattern p.1, pattern p.2, third u v p.1 p.2, pattern_bound _, pattern_bound _,
    fun z => ?_, fun _ _ _ => rfl⟩
  rcases p with ⟨i, j⟩
  cases i <;> cases j <;> cases z <;> norm_num [third, abs_mul] <;> linarith

private theorem local_average (u v : ℝ) : fringe u v = average (localPlan u v) := by
  funext x y z
  cases x <;> cases y <;> cases z <;>
    simp [average, Fintype.sum_prod_type, localPlan, pattern, third, fringe] <;> ring

private def joined (u v : ℝ) (i x y : Bool) : ℝ :=
  fringe u v x y false + pattern i true * fringe u v x y true

private def hybridPlan (u v : ℝ) (i : Bool) : Corr :=
  Cut.charlie.response (pattern i) (joined u v i)

private theorem hybrid_plan {u v : ℝ} (h : |u| + |v| ≤ 1) (i : Bool) :
    Split (hybridPlan u v i) := by
  refine ⟨.charlie, pattern i, joined u v i, pattern_bound _, fun x y => ?_, rfl⟩
  apply (abs_add_le _ _).trans
  cases i <;> cases x <;> cases y <;>
    simp [pattern, fringe] <;> linarith

private theorem hybrid_average (u v : ℝ) : fringe u v = average (hybridPlan u v) := by
  funext x y z
  cases z <;> simp [average, hybridPlan, Cut.response, joined, pattern] <;> ring

/-- The exact fully local region for the eight product expectations. -/
theorem fringe_local_corr_iff (u v : ℝ) :
    Local (fringe u v) ↔ |u| ≤ 1 / 2 ∧ |v| ≤ 1 / 2 := by
  constructor
  · intro h
    have hm := mermin_local h
    rw [(fringe_scores u v).1, (fringe_scores u v).2.1, abs_mul, abs_mul,
      abs_of_pos (show (0 : ℝ) < 4 by norm_num)] at hm
    constructor <;> linarith
  · rintro ⟨hu, hv⟩
    rw [local_average]
    exact Mixture.uniform _ (local_plan hu hv)

/-- The exact hybrid region for the eight product expectations. -/
theorem fringe_hybrid_corr_iff (u v : ℝ) :
    Hybrid (fringe u v) ↔ |u| + |v| ≤ 1 := by
  constructor
  · intro h
    have hs := svetlichny_hybrid h
    rw [(fringe_scores u v).1, (fringe_scores u v).2.1, abs_mul, abs_mul,
      abs_of_pos (show (0 : ℝ) < 4 by norm_num)] at hs
    linarith
  · intro h
    rw [hybrid_average]
    exact Mixture.uniform _ (hybrid_plan h)

/-- A local model for all sixty-four conditional probabilities exists
precisely inside the Mermin square, including its boundary. -/
theorem fringe_local_iff (u v : ℝ) :
    LocalLaw (balanced (fringe u v)) ↔ |u| ≤ 1 / 2 ∧ |v| ≤ 1 / 2 := by
  constructor
  · intro h
    have hc := h.local_corr
    rw [corr_balanced] at hc
    exact (fringe_local_corr_iff u v).mp hc
  · rintro ⟨hu, hv⟩
    rw [local_average]
    exact local_balanced _ (local_plan hu hv)

/-- A hybrid model for the entire distribution exists precisely inside
the Svetlichny diamond, including its boundary. -/
theorem fringe_hybrid_iff (u v : ℝ) :
    HybridLaw (balanced (fringe u v)) ↔ |u| + |v| ≤ 1 := by
  constructor
  · intro h
    have hc := h.hybrid_corr
    rw [corr_balanced] at hc
    exact (fringe_hybrid_corr_iff u v).mp hc
  · intro h
    rw [hybrid_average]
    exact hybrid_balanced _ (hybrid_plan h)

end
end PhyslibQuantumMechanics.Multipartite
