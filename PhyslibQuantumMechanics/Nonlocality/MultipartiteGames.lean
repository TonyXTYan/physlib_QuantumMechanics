/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.MultipartiteTests

/-!
# Win probabilities in the GHZ and Svetlichny games

The GHZ game samples the four even setting triples uniformly. A win
requires a positive product for XXX and a negative product at the other
three settings. The Svetlichny game samples all eight triples uniformly.
The target product is positive for at most one second setting and negative
otherwise.

With the setting distributions specified, both local ceilings are 3/4.
The first concerns fully local responses, the second the larger class of
hybrid responses. The optimal quantum probabilities are 1 and (2 + √2)/4
respectively. These statements concern one trial with three scored outputs.
-/

namespace PhyslibQuantumMechanics.Multipartite

open MeasureTheory

noncomputable section

/-- The probability that the product of the three signs equals t. -/
def success (P : Table) (x y z : Bool) (t : ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, if parity a b c = t then P x y z a b c else 0

/-- Uniform over the even setting triples. -/
def ghzWin (P : Table) : ℝ :=
  (success P false false false 1 + success P false true true (-1) +
    success P true false true (-1) + success P true true false (-1)) / 4

/-- Uniform over all setting triples, using the complementary Mermin
test on the odd settings. -/
def svetWin (P : Table) : ℝ :=
  (4 * ghzWin P + success P false false true 1 + success P false true false 1 +
    success P true false false 1 + success P true true true (-1)) / 8

/-- Normalisation at every setting triple. -/
def Normalised (P : Table) : Prop := ∀ x y z, ∑ a, ∑ b, ∑ c, P x y z a b c = 1

private def mass (x y z : Bool) : Table →L[ℝ] ℝ :=
  { toFun := fun P => ∑ a, ∑ b, ∑ c, P x y z a b c
    map_add' := by intro P Q; simp only [Pi.add_apply, Finset.sum_add_distrib]
    map_smul' := by
      intro r P
      simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    cont := by fun_prop }

private theorem normalised_of_mixture {P : Table} {accept : Table → Prop}
    (h : Mixture accept P) (hn : ∀ T, accept T → Normalised T) : Normalised P := by
  obtain ⟨Ω, m, μ, hμ, T, hi, ht, rfl⟩ := h
  intro x y z
  change mass x y z (∫ ω, T ω ∂μ) = 1
  rw [← (mass x y z).integral_comp_comm hi]
  have he (ω) : mass x y z (T ω) = 1 := hn _ (ht ω) x y z
  simp [he]

/-- Each conditional product law has total mass one, as does its mixture. -/
theorem LocalLaw.normalised {P : Table} (h : LocalLaw P) : Normalised P := by
  apply normalised_of_mixture h
  rintro _ ⟨f, g, k, hf, hg, hk, rfl⟩ x y z
  simp only [productLaw, ← Finset.mul_sum, (binary_valid (hk z)).2, mul_one,
    (binary_valid (hg y)).2, (binary_valid (hf x)).2]

/-- Every cut has total mass one even if the joint pair can signal. -/
theorem HybridLaw.normalised {P : Table} (h : HybridLaw P) : Normalised P := by
  apply normalised_of_mixture h
  rintro _ ⟨k, f, d, hf, hd, rfl⟩ x y z
  cases k
  · simp only [Cut.law, ← Finset.mul_sum, hd.2, mul_one, (binary_valid (hf x)).2]
  · rw [Finset.sum_comm]
    simp only [Cut.law, ← Finset.mul_sum, hd.2, mul_one, (binary_valid (hf y)).2]
  · simp only [Cut.law, ← Finset.sum_mul, (binary_valid (hf z)).2, one_mul, hd.2]

private theorem success_pos {P : Table} (h : Normalised P) (x y z : Bool) :
    success P x y z 1 = (1 + corr P x y z) / 2 := by
  have hn := h x y z
  simp only [Fintype.sum_bool] at hn
  norm_num [success, corr_eq, parity, sign]
  linarith

private theorem success_neg {P : Table} (h : Normalised P) (x y z : Bool) :
    success P x y z (-1) = (1 - corr P x y z) / 2 := by
  have hn := h x y z
  simp only [Fintype.sum_bool] at hn
  norm_num [success, corr_eq, parity, sign]
  linarith

/-- Conversion of the GHZ game into the even Mermin expression. -/
theorem ghzWin_eq {P : Table} (h : Normalised P) :
    ghzWin P = 1 / 2 + mermin (corr P) / 8 := by
  simp only [ghzWin, success_pos h, success_neg h, mermin_eq]
  ring

/-- Conversion of the eight-setting game into the Svetlichny expression. -/
theorem svetWin_eq {P : Table} (h : Normalised P) :
    svetWin P = 1 / 2 + svetlichny (corr P) / 16 := by
  simp only [svetWin, ghzWin_eq h, success_pos h, success_neg h, svetlichny, add_apply, odd_eq]
  ring

/-- The fully local win ceiling in the four-setting game. -/
theorem ghzWin_local {P : Table} (h : LocalLaw P) : ghzWin P ≤ 3 / 4 := by
  rw [ghzWin_eq h.normalised]
  linarith [(abs_le.mp (mermin_local h.local_corr).1).2]

/-- The hybrid win ceiling in the eight-setting game. -/
theorem svetWin_hybrid {P : Table} (h : HybridLaw P) : svetWin P ≤ 3 / 4 := by
  rw [svetWin_eq h.normalised]
  linarith [(abs_le.mp (svetlichny_le h.hybrid_corr)).2]

/-- Quantum ceilings under the same setting distributions. -/
theorem quantum_game_limits {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {P : Table} (hp : Normalised P)
    {A B C : Bool → H →L[ℂ] H} {ψ : H} (h : Realises (corr P) A B C ψ) :
    ghzWin P ≤ 1 ∧ svetWin P ≤ (2 + Real.sqrt 2) / 4 := by
  rw [ghzWin_eq hp, svetWin_eq hp]
  constructor
  · linarith [(abs_le.mp (quantum_mermin h)).2]
  · linarith [(abs_le.mp (quantum_svetlichny h)).2]

/-- The two exhibited pure experiments win with probabilities one
and (2 + √2)/4. -/
theorem game_values :
    ghzWin (experiment 1 0) = 1 ∧ svetWin (experiment 1 tilted) = (2 + Real.sqrt 2) / 4 := by
  have h (φ : ℝ) : Normalised (experiment 1 φ) :=
    fun x y z => (experiment_valid (by simp) φ x y z).2
  rw [ghzWin_eq (h _), svetWin_eq (h _), mermin_attained.2.1, svetlichny_attained.2.1]
  constructor <;> ring

end
end PhyslibQuantumMechanics.Multipartite
