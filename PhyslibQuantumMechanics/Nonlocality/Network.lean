/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.NetworkReduction
import PhyslibQuantumMechanics.Nonlocality.NetworkSwap

/-!
# Sharp visibility threshold for the swapping experiment

A bilocal witness violation rules out independent local sources. The
converse need not hold for arbitrary data. For this particular family we
can construct the matching model at *every* visibility up to one half.

Each source sends a mode and a random sign, independently. Mode zero
uses the sign as it stands. Mode one flips it at the second setting.
When the two modes agree, the middle station uses the product of the
two signs to bias the corresponding middle bit. When they disagree,
it reports two fair bits. This reproduces visibility `r/2` for a central
bias `r`.

Finally keep both source marginals and every station response unchanged,
but lock the two modes together. At full bias this local model reproduces
the entire pure quantum table. Thus the violation depends on source
independence, even when each source in isolation looks exactly right.
-/

namespace PhyslibQuantumMechanics.Network

noncomputable section
open Real

/-- Average the same three response laws against an arbitrary joint
source distribution, allowing dependence between the sources. -/
def Model.coupled {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Model ι κ) (p : Weights (ι × κ)) : Table := fun x z a b c =>
  p.mean fun ij => (M.alice x ij.1).mass a * (M.bob ij.1 ij.2).mass b *
    (M.charlie z ij.2).mass c

/-- Independent joint weights recover the original bilocal model. -/
theorem Model.coupled_product {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Model ι κ) (p : Weights (ι × κ))
    (h : ∀ i j, p.mass (i, j) = M.left.mass i * M.right.mass j) :
    M.coupled p = M.table := by
  funext x z a b c
  simp only [coupled, table, Weights.mean, Fintype.sum_prod_type, h, Finset.mul_sum, mul_assoc]

namespace Simulation

/-- A uniformly random mode and sign. -/
def source : Weights Bits where
  mass _ := 1 / 4
  nonneg _ := by norm_num
  total := by norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Mode one flips the sign on the second setting. -/
def phase (m x : Bit) : ℝ := if m = 0 then 1 else sign x

/-- The mode controls whether to use the incoming sign or its opposite. -/
def edge (x : Bit) (i : Bits) : Weights Bit where
  mass a := (1 + sign a * sign i.2 * phase i.1 x) / 2
  nonneg a := by
    have h : |sign a * sign i.2 * phase i.1 x| = 1 := by
      simp only [abs_mul, abs_sign, phase]
      split <;> simp
    exact div_nonneg (by linarith only [(abs_le.mp h.le).1]) (by norm_num)
  total := by simp [Fin.sum_univ_two]; ring

/-- The centre correlates bit `m` with the incoming signs with bias `r`.
The other bit is independent and fair. -/
def centre (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (m p q : Bit) : Weights Bits where
  mass b := (1 + r * sign p * sign q * sign (middle b m)) / 4
  nonneg b := by
    have h : |r * sign p * sign q * sign (middle b m)| ≤ 1 := by
      simp only [abs_mul, abs_sign, abs_of_nonneg hr.1, mul_one]
      exact hr.2
    exact div_nonneg (by linarith only [(abs_le.mp h).1]) (by norm_num)
  total := by
    fin_cases m <;> simp [middle, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

private def strength (r : ℝ) (m n : Bit) : ℝ := if m = n then r else 0

private theorem strength_mem {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (m n : Bit) :
    strength r m n ∈ Set.Icc (0 : ℝ) 1 := by
  unfold strength
  split
  · exact hr
  · exact ⟨le_rfl, zero_le_one⟩

/-- The two independent sources each need only four hidden states.
The middle station uses the biased response exactly when the modes match. -/
def independent (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) : Model Bits Bits where
  left := source
  right := source
  alice := edge
  charlie := edge
  bob i j := centre (strength r i.1 j.1) (strength_mem hr i.1 j.1) i.1 i.2 j.2

private def fixedModes (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (m n x z a : Bit) (b : Bits) (c : Bit) : ℝ :=
  ∑ p, ∑ q, (edge x (m,p)).mass a * (centre r hr m p q).mass b * (edge z (n,q)).mass c / 4

private theorem fixed_formula (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (m n x z a : Bit) (b : Bits) (c : Bit) :
    fixedModes r hr m n x z a b c =
      (1 + r * sign a * sign c * phase m x * phase n z * sign (middle b m)) / 16 := by
  simp [fixedModes, Fin.sum_univ_two, edge, centre]
  ring

private theorem regroup (f : Bit → Bit → ℝ) (g : Bits → Bits → ℝ) :
    (∑ i : Bits, ∑ j : Bits, f i.1 j.1 / 4 * g i j) =
    ∑ m, ∑ n, f m n * ∑ p, ∑ q, g (m,p) (n,q) / 4 := by
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

private theorem mixture (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (p : Weights (Bits × Bits)) (f : Bit → Bit → ℝ)
    (h : ∀ i j : Bits, p.mass (i,j) = f i.1 j.1 / 4)
    (x z a : Bit) (b : Bits) (c : Bit) :
    (independent r hr).coupled p x z a b c =
    ∑ m, ∑ n, f m n * ((1 + strength r m n * sign a * sign c *
      phase m x * phase n z * sign (middle b m)) / 16) := by
  simp only [Model.coupled, Weights.mean, Fintype.sum_prod_type (α₁ := Bits) (α₂ := Bits), h]
  rw [regroup]
  simp only [← fixed_formula _ (strength_mem hr _ _)]
  rfl

private def product : Weights (Bits × Bits) where
  mass _ := 1 / 16
  nonneg _ := by norm_num
  total := by norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]

/-- The model with independent sources exactly reproduces every one
of the sixteen cells, for each of the four setting pairs. -/
theorem independent_table (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (independent r hr).table = family (r / 2) := by
  rw [← Model.coupled_product _ product (by intros; norm_num [product, independent, source])]
  funext x z a b c
  rw [mixture r hr product (fun _ _ => 1 / 4) (by intros; norm_num [product])]
  simp [Fin.sum_univ_two, strength, phase, middle, family, parity]
  ring

/-- Keep each bit pair uniform but correlate the two mode bits perfectly. -/
def locked : Weights (Bits × Bits) where
  mass ij := if ij.1.1 = ij.2.1 then 1 / 8 else 0
  nonneg ij := by split <;> norm_num
  total := by norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Both source marginals look just like those of the independent model. -/
theorem locked_marginals (i : Bits) :
    ∑ j, locked.mass (i,j) = source.mass i ∧ ∑ j, locked.mass (j,i) = source.mass i := by
  rcases i with ⟨m,p⟩
  fin_cases m <;> norm_num [locked, source, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- A single two-source cell distinguishes the coupling from independence. -/
theorem locked_dependent :
    locked.mass ((0,0),(1,0)) ≠ source.mass (0,0) * source.mass (1,0) := by
  norm_num [locked, source]

/-- With shared modes the very same local responses attain twice the visibility. -/
theorem locked_table (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (independent r hr).coupled locked = family r := by
  funext x z a b c
  have h (i j : Bits) : locked.mass (i,j) = (if i.1 = j.1 then 1 / 2 else 0) / 4 := by
    simp only [locked]
    split <;> norm_num
  rw [mixture r hr locked (fun m n => if m = n then 1 / 2 else 0) h]
  simp [Fin.sum_univ_two, strength, phase, middle, family, parity]
  ring

/-- With perfectly shared modes a local common-cause model simulates
the *full* quantum experiment, including all middle outcomes. -/
theorem locked_quantum :
    (independent 1 ⟨zero_le_one, le_rfl⟩).coupled locked = Swap.born := by
  rw [locked_table, Swap.born_eq]

/-- At full central bias the finite independent model attains the bilocal bound. -/
theorem saturates : witness (independent 1 ⟨zero_le_one, le_rfl⟩).table = 1 := by
  rw [independent_table, family_witness (by norm_num)]
  norm_num

end Simulation

/-- **Exact bilocality threshold.** This equivalence is specific to
the visibility family. The constructive direction uses four states per source. -/
theorem family_bilocal_iff {v : ℝ} (h : 0 ≤ v) : IsBilocal (family v) ↔ v ≤ 1 / 2 := by
  constructor
  · intro hm
    exact not_lt.mp ((family_violation h).not.mp (not_lt.mpr hm.witness_le))
  · intro hv
    have hr : 2 * v ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by linarith only [hv]⟩
    refine ⟨Bits, Bits, inferInstance, inferInstance, Simulation.independent (2 * v) hr, ?_⟩
    rw [Simulation.independent_table, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Independent random replacement of the two edge outputs has an exact
product threshold. No trials or central outcomes are discarded. -/
theorem Swap.noisy_bilocal_iff {r t : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsBilocal (noisy r t Swap.born) ↔ r * t ≤ 1 / 2 := by
  rw [Swap.born_eq, noisy_family, one_mul, family_bilocal_iff (mul_nonneg hr.1 ht.1)]

/-- The same threshold holds for arbitrary measurable hidden spaces.
The noise model is local replacement by a fair bit, with probabilities
1 − r and 1 − t, independent across the edges. -/
theorem Swap.noisy_sources_iff {r t : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasSources (noisy r t Swap.born) ↔ r * t ≤ 1 / 2 := by
  rw [hasSources_iff, Swap.noisy_bilocal_iff hr ht]

/-- With clean readout, every independent-source model of the stated form
is excluded, even on arbitrary probability spaces. -/
theorem Swap.no_sources : ¬HasSources Swap.born :=
  (hasSources_iff _).not.mpr Swap.not_bilocal

end
end PhyslibQuantumMechanics.Network
