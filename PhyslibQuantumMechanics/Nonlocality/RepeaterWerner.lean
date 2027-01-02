/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.RepeaterChain

/-!
# Werner links and the role of independence

Use the Werner family in the Φ⁺ convention, related to the singlet
convention by a fixed local half-turn. The white component is uniform
over all four labels. The visibility is therefore (4F − 1)/3 for
squared-overlap fidelity F. Independent swapping multiplies the
visibilities rather than the fidelities.

The `same_marginals` control shows why checking each elementary
link in isolation does not certify the product law.
-/

namespace PhyslibQuantumMechanics.Repeater

open Network
noncomputable section

/-- White replacement with probability 1−v. In this Bell frame the
distinguished state is Φ⁺. -/
def werner (v : Set.Icc (0 : ℝ) 1) : Law where
  mass e := (if e = 0 then v.val else 0) + (1 - v.val) / 4
  nonneg _ := add_nonneg (by split; exact v.property.1; exact le_rfl)
    (div_nonneg (sub_nonneg.mpr v.property.2) (by norm_num))
  total := by
    rw [Finset.sum_add_distrib]
    norm_num [Bits, Bit]
    ring

theorem werner_fidelity (v : Set.Icc (0 : ℝ) 1) :
    fidelity (werner v) = (1 + 3*v.val) / 4 := by
  simp [fidelity_eq, werner]
  ring

theorem werner_one : werner 1 = perfect := by
  apply law_ext
  intro e
  simp [werner, perfect]

private theorem join_mass (P Q : Law) (e : Bits) :
    (join P Q).mass e = ∑ u, P.mass u * Q.mass (e - u) := by
  simp only [join, swapped, Weights.product, Fintype.sum_prod_type
    (α₁ := Bits) (α₂ := Bits)]
  exact Finset.sum_congr rfl fun u _ => by simp [← sub_eq_iff_eq_add']

/-- The announced bits are corrected before measurements at the ends.
The two input label draws are independent. -/
theorem join_werner (v w : Set.Icc (0 : ℝ) 1) :
    join (werner v) (werner w) = werner (v*w) := by
  apply law_ext
  intro e
  rw [join_mass]
  have hw (u : Bits) : (werner w).mass (e - u) =
      (if e = u then w.val else 0) + (1 - w.val)/4 := by simp [werner, sub_eq_zero]
  simp only [hw, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, ← Finset.sum_mul,
    Weights.total, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [werner, Set.Icc.coe_mul]
  split <;> ring

/-- Output law for any finite list of independent, possibly unequal
links. Empty products give the error-free channel. -/
theorem chain_werner (vs : List (Set.Icc (0 : ℝ) 1)) :
    chain (vs.map werner) = werner vs.prod := by
  induction vs with
  | nil => exact werner_one.symm
  | cons v vs ih => rw [List.map_cons, chain, ih, join_werner, List.prod_cons]

/-- Explicit fidelity in terms of the individual link fidelities. -/
theorem fidelity_product (vs : List (Set.Icc (0 : ℝ) 1)) :
    fidelity (chain (vs.map werner)) =
      (1 + 3 * (vs.map fun v => (4 * fidelity (werner v) - 1) / 3).prod) / 4 := by
  rw [chain_werner, werner_fidelity]
  have h : vs.prod.val = (vs.map fun v => (4 * fidelity (werner v) - 1) / 3).prod := by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      rw [List.prod_cons, List.map_cons, List.prod_cons, werner_fidelity, ← ih]
      change v.val * vs.prod.val = _
      ring
  rw [h]

/-- The same two individually white links can yield a white pair, or
a perfect pair if both errors are copied from the same random label. -/
theorem same_marginals :
    (∀ u, ∑ v, (tied (werner 0)).mass (u,v) = (werner 0).mass u ∧
      ∑ v, (tied (werner 0)).mass (v,u) = (werner 0).mass u) ∧
    fidelity (join (werner 0) (werner 0)) = 1/4 ∧
    fidelity (swapped (tied (werner 0))) = 1 := by
  refine ⟨tied_marginals _, ?_, ?_⟩
  · rw [join_werner, werner_fidelity]; norm_num
  · rw [tied_cancel, ← werner_one, werner_fidelity]; norm_num

end
end PhyslibQuantumMechanics.Repeater
