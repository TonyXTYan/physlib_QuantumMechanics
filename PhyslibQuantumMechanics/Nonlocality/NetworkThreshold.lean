/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.NetworkDependence

/-!
# Exact dependence cost of the full swapping table

With probability t the two sources share their mode bit. Otherwise
they choose modes independently. The two signs are always independent.
The resulting dependence is t/2 and both source marginals stay uniform.

For the symmetric swapping table of visibility v in [0,1], the minimum
total variation from independence among finite local source models is
max(0, v − 1/2). This statement uses all middle outcomes, without
conditioning on a herald or applying feedforward.
-/

namespace PhyslibQuantumMechanics.Network

open Weights
noncomputable section

/-- A finite common-source simulation within d of the product of its
source marginals. The stations use local stochastic responses. -/
def Within (d : ℝ) (P : Table) : Prop :=
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (M : Model ι κ)
    (p : Weights (ι × κ)), M.Marginals p ∧ M.dependence p ≤ d ∧ M.coupled p = P

theorem IsBilocal.within {d : ℝ} (hd : 0 ≤ d) {P : Table} (h : IsBilocal P) :
    Within d P := by
  obtain ⟨ι,κ,i,j,M,rfl⟩ := h
  exact ⟨ι,κ,i,j,M,M.left.product M.right,M.product_marginals,
    M.product_zero.trans_le hd, M.coupled_product _ (fun _ _ => rfl)⟩

/-- Necessary dependence for any complete table. -/
theorem Within.bound {P : Table} {d : ℝ} (h : Within d P) :
    2 * min |score P 0| |score P 1| ≤ 1/2 + d := by
  obtain ⟨_,_,_,_,M,p,hm,hd,rfl⟩ := h
  exact (M.balanced_bound p hm).trans (by linarith)

namespace Simulation

/-- Full central bias with the response laws of the independent model. -/
def stations := independent 1 ⟨zero_le_one, le_rfl⟩

variable (t : Set.Icc (0 : ℝ) 1)

/-- Lock just the modes with probability t. -/
def partialLock : Weights (Bits × Bits) where
  mass ij := (1-t.val) * (source.product source).mass ij + t.val * locked.mass ij
  nonneg ij := add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2)
    ((source.product source).nonneg _)) (mul_nonneg t.property.1 (locked.nonneg _))
  total := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, total, total]; ring

/-- Both individual source distributions are unchanged. -/
theorem partial_marginals : stations.Marginals (partialLock t) := by
  have h := stations.product_marginals
  change (∀ i, ∑ j, (source.product source).mass (i,j) = source.mass i) ∧
    (∀ j, ∑ i, (source.product source).mass (i,j) = source.mass j) at h
  constructor
  · intro i
    change ∑ j, (partialLock t).mass (i,j) = source.mass i
    simp only [partialLock, Finset.sum_add_distrib, ← Finset.mul_sum, h.1 i, (locked_marginals i).1]
    ring
  · intro j
    change ∑ i, (partialLock t).mass (i,j) = source.mass j
    simp only [partialLock, Finset.sum_add_distrib, ← Finset.mul_sum, h.2 j, (locked_marginals j).2]
    ring

/-- Each of the sixteen hidden cells has absolute deviation t/16. -/
theorem partial_cost : stations.dependence (partialLock t) = t.val / 2 := by
  have hc (ij : Bits × Bits) :
      |(partialLock t).mass ij - (stations.left.product stations.right).mass ij| = t.val/16 := by
    change |(partialLock t).mass ij - (source.product source).mass ij| = _
    simp only [partialLock, locked, product, source]
    split
    · rw [abs_of_nonneg (by linarith [t.property.1])]; ring
    · rw [abs_of_nonpos (by linarith [t.property.1])]; ring
  simp only [Model.dependence, hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  norm_num [Bits, Bit]
  ring

/-- The mixture simulates every cell, not only the witness value. -/
theorem partial_table :
    stations.coupled (partialLock t) = family ((1 + t.val) / 2) := by
  have hm : stations.coupled (partialLock t) =
      fun x z a b c => (1-t.val) * stations.table x z a b c +
        t.val * stations.coupled locked x z a b c := by
    rw [← stations.coupled_product (source.product source) (fun _ _ => rfl)]
    funext x z a b c
    simp only [Model.coupled, mean, partialLock, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ij _ => by ring
  rw [hm]
  unfold stations
  rw [independent_table, locked_table]
  funext x z a b c
  simp only [family]
  ring

end Simulation

/-- A simulation with at most d dependence exists exactly up to
visibility 1/2 + d, for this family and finite hidden spaces. -/
theorem within_family {v d : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) (hd : 0 ≤ d) :
    Within d (family v) ↔ v ≤ 1/2 + d := by
  constructor
  · intro h
    have h' := h.bound
    rw [(family_scores v).1, (family_scores v).2, min_self,
      abs_of_nonneg (div_nonneg hv.1 (by norm_num))] at h'
    linarith
  · intro h
    by_cases hs : v ≤ 1/2
    · exact ((family_bilocal_iff hv.1).mpr hs).within hd
    let t : Set.Icc (0:ℝ) 1 := ⟨2*v - 1, by constructor <;> linarith [hv.2]⟩
    refine ⟨Bits,Bits,inferInstance,inferInstance,Simulation.stations,Simulation.partialLock t,
      Simulation.partial_marginals t,?_,?_⟩
    · rw [Simulation.partial_cost]
      dsimp [t]
      linarith
    · rw [Simulation.partial_table, show (1 + t.val)/2 = v by dsimp [t]; ring]

/-- Least amount of dependence needed to explain all output probabilities. -/
theorem minimum_dependence {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) :
    IsLeast {d : ℝ | 0 ≤ d ∧ Within d (family v)} (max 0 (v - 1/2)) := by
  have hm := le_max_left (0:ℝ) (v-1/2)
  refine ⟨⟨hm, (within_family hv hm).mpr (by linarith [le_max_right (0:ℝ) (v-1/2)])⟩,?_⟩
  rintro d ⟨hd,h⟩
  exact max_le hd (by linarith [(within_family hv hd).mp h])

/-- Separate random-replacement channels on the two edge outputs. -/
theorem Swap.coupled_iff {r t d : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hd : 0 ≤ d) :
    Within d (noisy r t Swap.born) ↔ r * t ≤ 1/2 + d := by
  rw [Swap.born_eq, noisy_family, one_mul]
  exact within_family ⟨mul_nonneg hr.1 ht.1,
    (mul_le_of_le_one_right hr.1 ht.2).trans hr.2⟩ hd

end
end PhyslibQuantumMechanics.Network
