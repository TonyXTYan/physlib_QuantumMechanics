/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.CHSHWeights
import PhyslibQuantumMechanics.Nonlocality.CHSHPower

/-!
# From a four-setting table to a monitored CHSH experiment

The input can be any conditional probability table for two binary
outputs and two binary settings per party. Sample the settings uniformly.
The record includes both outputs for every pair of settings.

* `records_score` computes the one-shot win probability.
* `miss_le` bounds the probability of no threshold crossing in a fixed
  number of independent repetitions.
* `false_alarm` controls all inspections under the separate local null
  with conditionally uniform settings, allowing arbitrary memory.
-/

namespace PhyslibQuantumMechanics

open MeasureTheory CHSH

noncomputable section

/-- Mean reciprocal multiplier when a win pays b/4 and a loss costs 3b/4.
Here p denotes the probability of winning the game. -/
def Circuit.moment (p b : ℝ) : ℝ :=
  p * (1 + b / 4)⁻¹ + (1 - p) * (1 - 3 * b / 4)⁻¹

namespace Fine.Valid

variable {p : Table} (h : Valid p)

private def mass (p : Table) (z : Record) : ℝ := p z.1.1 z.1.2 z.2.1 z.2.2 / 4

include h in
private theorem mass_nonneg (z : Record) : 0 ≤ mass p z :=
  div_nonneg (h.1 ..) (by norm_num)

include h in
private theorem mass_total : ∑ z, mass p z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [mass, Fintype.sum_prod_type, ← Finset.sum_div, h.2]
  norm_num

private def pmf : PMF Record :=
  PMF.ofFintype (fun z => ENNReal.ofReal (mass p z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => h.mass_nonneg z), h.mass_total,
      ENNReal.ofReal_one])

/-- Joint law of uniformly sampled settings and the two recorded bits. -/
def records : Measure Record := h.pmf.toMeasure

instance records_probability : IsProbabilityMeasure h.records :=
  PMF.toMeasure.isProbabilityMeasure h.pmf

/-- Every cell carries one quarter of its conditional mass. -/
theorem records_atom (x y a b : Bool) :
    h.records.real {((x,y),a,b)} = p x y a b / 4 := by
  rw [records, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp only [pmf, PMF.ofFintype_apply, ENNReal.toReal_ofReal (h.mass_nonneg _)]
  rfl

/-- The measured win indicator has the same expectation as the uniform game. -/
theorem records_score : (∫ z, CHSH.score z ∂h.records) = Settings.uniform.game p := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
  simp only [Settings.game, Settings.uniform, chance, Fintype.sum_prod_type,
    h.records_atom, CHSH.score, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split <;> ring

/-- One step of the reciprocal-product test. -/
theorem reciprocal (b : ℝ) :
    (∫ z, (1 + b * advantage (1 / 4) z)⁻¹ ∂h.records) =
      Circuit.moment (Settings.uniform.game p) b := by
  have he (z) : (1 + b * advantage (1 / 4) z)⁻¹ =
      CHSH.score z * (1 + b / 4)⁻¹ + (1 - CHSH.score z) * (1 - 3 * b / 4)⁻¹ := by
    unfold advantage CHSH.score
    split <;> ring_nf
  simp_rw [he]
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_mul_const,
    integral_mul_const, integral_sub Integrable.of_finite Integrable.of_finite, h.records_score]
  simp [Circuit.moment]

/-- Independent shots of the specified table and a constant stake below one.
No symmetry or independence of the two outputs is required. -/
theorem miss_le {b c : ℝ} (hb : b ∈ Set.Ico (0 : ℝ) 1) (hc : 0 < c) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => h.records)).real
      {ω | ∀ i ≤ n, (readStream (measurable_id (α := Record))).evidence
        (constantStake (past Record) b ⟨hb.1, hb.2.le⟩) (advantage (1 / 4)) i ω < c}
      ≤ c * (Circuit.moment (Settings.uniform.game p) b)^n := by
  have hx := advantage_abs (ℓ := 1 / 4) (by norm_num)
  refine stream_power h.records measurable_id hx hb hc ?_ (h.reciprocal b).le n
  rw [← h.reciprocal]
  exact integral_nonneg fun z =>
    inv_nonneg.mpr ((sub_pos.mpr hb.2).le.trans (factor_lower hx hb.1 z))

end Fine.Valid

/-- An arbitrary local sequence with conditional setting floor 1/4.
The hypothesis is separate from the preparation and gate model. -/
theorem Circuit.false_alarm {Ω : Type*} [m : MeasurableSpace Ω]
    {F : Filtration ℕ m} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (R : Run F) (h : R.Local μ (1 / 4)) :
    μ.real {ω | ∃ n, 20 ≤ R.evidence
      (constantStake F (3 / 10) (by norm_num)) (advantage (1 / 4)) n ω} ≤ 1 / 20 :=
  R.anytime _ (by norm_num) h (by norm_num)

end
end PhyslibQuantumMechanics
