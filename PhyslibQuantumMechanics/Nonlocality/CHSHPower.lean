/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.CHSHAnytime

/-!
# Power of a monitored Bell test

This part concerns an alternative source law, with a single fixed stake
strictly below one. No independence of the trials is needed if at every
step the conditional mean reciprocal factor is at most r. A missed signal
by n requires a small product at n, so its probability is at most c rⁿ.

For independent inputs with a fixed readout this reduces to one integral
under the one-trial law. No alternative assumptions enter the false-alarm
bound.
-/

namespace PhyslibQuantumMechanics.CHSH
open MeasureTheory Filter
noncomputable section

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℕ m}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Record → ℝ}
  {b c r : ℝ}

/-- Every factor is at least 1 − b, strictly positive for b below one. -/
theorem factor_lower (hx : ∀ z, |X z| ≤ 1) (hb : 0 ≤ b) (z : Record) :
    1 - b ≤ 1 + b * X z := by
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (hx z)).1 hb]

/-- The probability of no crossing by n, under a conditional bound on
the reciprocal of the next factor. The score and fraction are fixed.
The distribution of records may change with the past. -/
theorem Run.power (R : Run F) (hx : ∀ z, |X z| ≤ 1) (hb : b ∈ Set.Ico (0 : ℝ) 1)
    (hc : 0 < c) (hr : 0 ≤ r)
    (h : ∀ i, μ[fun ω => (1 + b * X (R.read i ω))⁻¹ | F i] ≤ᵐ[μ] fun _ => r)
    (n : ℕ) :
    μ.real {ω | ∀ i ≤ n, R.evidence (constantStake F b ⟨hb.1, hb.2.le⟩) X i ω < c} ≤
      c * r^n := by
  let f (i : ℕ) (ω : Ω) := 1 + b * X (R.read i ω)
  have ht : 0 < 1 - b := sub_pos.mpr hb.2
  have hp (i) (ω) : 0 < f i ω := ht.trans_le (factor_lower hx hb.1 _)
  refine miss_by (F := F) hc hr hp ⟨?_, fun i ω => (inv_pos.mpr (hp i ω)).le, ?_⟩ h n
  · intro i
    exact (measurable_of_finite (fun z => (1 + b * X z)⁻¹)).comp (R.known i)
  · refine ⟨(1 - b)⁻¹, fun i ω => ?_⟩
    simpa only [one_div] using one_div_le_one_div_of_le ht (factor_lower hx hb.1 (R.read i ω))

variable {α : Type*} [MeasurableSpace α]

/-- Apply the same local readout to each new input. -/
def readStream {g : α → Record} (hg : Measurable g) : Run (past α) where
  read i u := g (u i)
  known i := hg.comp (past_measurable (Nat.lt_succ_self i))

/-- Independent trials need only a bound on one integral. This specialises
the monitored test to a stationary source and a fixed readout. -/
theorem stream_power (ν : Measure α) [IsProbabilityMeasure ν] {g : α → Record}
    (hg : Measurable g) (hx : ∀ z, |X z| ≤ 1) (hb : b ∈ Set.Ico (0 : ℝ) 1)
    (hc : 0 < c) (hr : 0 ≤ r)
    (h : (∫ a, (1 + b * X (g a))⁻¹ ∂ν) ≤ r) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => ν)).real
      {ω | ∀ i ≤ n, (readStream hg).evidence
        (constantStake (past α) b ⟨hb.1, hb.2.le⟩) X i ω < c} ≤ c * r^n := by
  refine (readStream hg).power hx hb hc hr (fun i => ?_) n
  have hm := (measurable_of_finite (fun z => (1 + b * X z)⁻¹)).comp hg
  filter_upwards [fresh_mean ν i hm] with ω hω
  exact hω.le.trans h

end
end PhyslibQuantumMechanics.CHSH
