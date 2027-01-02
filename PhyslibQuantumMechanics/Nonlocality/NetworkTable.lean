/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.NetworkBilocal

/-!
# The full entanglement-swapping table

The visibility parameter `v` multiplies the three-party correlations.
The conditional law keeps every middle result. All pairs of stations
have uniform marginals, even at unit visibility. This gives a direct
no-signalling check and fixes the effect of replacing either edge
output by an independent fair bit.

The pure table is derived from two Bell pairs and three projective
measurements in `NetworkSwap`.
-/

namespace PhyslibQuantumMechanics.Network

noncomputable section
open Real

/-- The two parity terms of the visibility family. -/
def parity (x z : Bit) (b : Bits) : ℝ :=
  (sign b.1 + sign x * sign z * sign b.2) / 2

/-- Full table on sixteen outputs at visibility `v`. -/
def family (v : ℝ) : Table := fun x z a b c =>
  (1 + v * sign a * sign c * parity x z b) / 16

/-- All four edge outputs are equiprobable after forgetting the middle result. -/
theorem edge_marginal (v : ℝ) (x z a c : Bit) :
    ∑ b, family v x z a b c = 1 / 4 := by
  simp [family, parity, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

/-- Alice and the middle station have a uniform joint distribution. -/
theorem left_marginal (v : ℝ) (x z a : Bit) (b : Bits) :
    ∑ c, family v x z a b c = 1 / 8 := by
  simp [family, Fin.sum_univ_two]
  ring

/-- Charlie and the middle station have a uniform joint distribution. -/
theorem right_marginal (v : ℝ) (x z : Bit) (b : Bits) (c : Bit) :
    ∑ a, family v x z a b c = 1 / 8 := by
  simp [family, Fin.sum_univ_two]
  ring

/-- Each of the four results at the middle station occurs on a quarter of the trials. -/
theorem middle_marginal (v : ℝ) (x z : Bit) (b : Bits) :
    ∑ a, ∑ c, family v x z a b c = 1 / 4 := by
  simp only [left_marginal]
  norm_num [Fin.sum_univ_two]

/-- The visibility family is normalised and nonnegative on the physical interval. -/
theorem family_law {v : ℝ} (h₀ : 0 ≤ v) (h₁ : v ≤ 1) : IsLaw (family v) := by
  constructor
  · intro x z a b c
    have hp : |parity x z b| ≤ 1 := by
      rw [parity, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h := abs_add_le (sign b.1) (sign x * sign z * sign b.2)
      simp only [abs_mul, abs_sign] at h
      linarith only [h]
    have hb : |v * sign a * sign c * parity x z b| ≤ 1 := by
      simp only [abs_mul, abs_of_nonneg h₀, abs_sign, mul_one]
      exact (mul_le_of_le_one_right h₀ hp).trans h₁
    exact div_nonneg (by linarith only [(abs_le.mp hb).1]) (by norm_num)
  · intro x z
    simp only [left_marginal]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Every physical visibility gives no-signalling statistics. -/
theorem family_noSignalling (v : ℝ) : NoSignalling (family v) := by
  constructor
  · intro x z z' a b
    rw [left_marginal, left_marginal]
  · intro x x' z b c
    rw [right_marginal, right_marginal]

private theorem edge_corr (v : ℝ) (k x z : Bit) (b : Bits) :
    ∑ a, ∑ c, family v x z a b c * (sign a * sign (middle b k) * sign c) =
      v * sign (middle b k) * parity x z b / 4 := by
  simp [family, Fin.sum_univ_two]
  ring

/-- Correlation of the first middle bit with both edges. -/
theorem family_corr_zero (v : ℝ) (x z : Bit) : corr (family v) 0 x z = v / 2 := by
  rw [corr, Finset.sum_comm]
  simp only [edge_corr]
  simp [middle, parity, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

/-- Correlation of the second middle bit with both edges. -/
theorem family_corr_one (v : ℝ) (x z : Bit) :
    corr (family v) 1 x z = sign x * sign z * v / 2 := by
  rw [corr, Finset.sum_comm]
  simp only [edge_corr]
  simp [middle, parity, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

/-- The two signed averages each have value `v / 2`. -/
theorem family_scores (v : ℝ) :
    score (family v) 0 = v / 2 ∧ score (family v) 1 = v / 2 := by
  constructor <;> simp [score, family_corr_zero, family_corr_one] <;> ring

/-- The witness is the square root of twice the visibility. -/
theorem family_witness {v : ℝ} (h : 0 ≤ v) : witness (family v) = √(2 * v) := by
  rw [witness, (family_scores v).1, (family_scores v).2, abs_of_nonneg (by positivity)]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [← two_mul, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  ring

/-- The nonlinear witness detects a violation exactly above one half. -/
theorem family_violation {v : ℝ} (h : 0 ≤ v) : 1 < witness (family v) ↔ 1 / 2 < v := by
  rw [family_witness h, Real.lt_sqrt (by norm_num)]
  constructor <;> intro h' <;> linarith only [h']

/-- Keep the input bit with probability r. Otherwise generate a fresh fair bit. -/
def readout (r : ℝ) (input output : Bit) : ℝ :=
  (if output = input then r else 0) + (1 - r) / 2

/-- This replacement rule defines a binary channel. -/
theorem readout_law {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1) (a : Bit) :
    (∀ b, 0 ≤ readout r a b) ∧ ∑ b, readout r a b = 1 := by
  constructor
  · intro b
    unfold readout
    split <;> linarith only [h₀, h₁]
  · simp [readout, Finset.sum_add_distrib]
    ring

/-- Apply independent replacement channels at Alice and Charlie. -/
def noisy (r t : ℝ) (P : Table) : Table := fun x z a b c =>
  ∑ i, ∑ j, readout r i a * readout t j c * P x z i b j

/-- Independent local replacement multiplies the visibilities. -/
theorem noisy_family (r t v : ℝ) : noisy r t (family v) = family (v * (r * t)) := by
  funext x z a b c
  fin_cases a <;> fin_cases c <;>
    simp [noisy, family, readout, Fin.sum_univ_two] <;> ring

end
end PhyslibQuantumMechanics.Network
