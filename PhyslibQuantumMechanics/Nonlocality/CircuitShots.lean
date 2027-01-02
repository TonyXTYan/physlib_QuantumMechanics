/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.CircuitReadout

/-!
# A monitored CHSH circuit with a certified shot count

For independent repetitions under the specified alternative, the
chance of no crossing of 20 is at most five per cent by shot 349
with the ideal circuit and stake 3/10, or shot 1129 with the example
noise and stake 1/6. No fixed stake in [0,1) gives this particular
reciprocal-moment certificate at a smaller count in either case.
These are sufficient counts for the test itself.
-/

namespace PhyslibQuantumMechanics.Circuit

open MeasureTheory CHSH Real
noncomputable section

/-- The one-step reciprocal mean is below this rational bound. -/
theorem moment_upper : moment (Settings.uniform.game ideal) (3 / 10) ≤ 0.98297 := by
  rw [Settings.uniform_game valid, ideal_score]
  have h : 1.41421 < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  norm_num [moment]
  linarith

/-- Uniform lower bound across all allowed fixed stakes. -/
theorem moment_lower {b : ℝ} (hb : b ∈ Set.Ico (0 : ℝ) 1) :
    0.98296 ≤ moment (Settings.uniform.game ideal) b := by
  have hp : Settings.uniform.game ideal ≤ 0.853554 := by
    rw [Settings.uniform_game valid, ideal_score]
    have h : √2 < 1.414216 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
    linarith
  have h₀ : 0 < 4 + b := by linarith [hb.1]
  have h₁ : 0 < 4 - b * 3 := by linarith [hb.2]
  unfold moment
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hp hb.1,
    sq_nonneg (0.36861 * b - 0.112074)]

private theorem budget_upper {r u : ℝ} {j k : ℕ}
    (hr : 0 ≤ r) (h : r^j ≤ u) (hu : 20 * (u^k * r) ≤ 1 / 20) :
    20 * r^(j * k + 1) ≤ 1 / 20 := by
  rw [pow_succ, pow_mul]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h k) hr)
    (by norm_num : (0 : ℝ) ≤ 20)).trans hu

private theorem too_few {n j k : ℕ} {r l a : ℝ}
    (hl : l ∈ Set.Icc (0 : ℝ) 1) (hr : l ≤ r) (hn : n ≤ j * k)
    (ha : 0 ≤ a) (h : a ≤ l^j) (hm : 1 / 20 < 20 * a^k) : 1 / 20 < 20 * r^n := by
  have hp := pow_le_pow_of_le_one hl.1 hl.2 hn
  rw [pow_mul] at hp
  exact hm.trans_le (mul_le_mul_of_nonneg_left
    (((pow_le_pow_left₀ ha h k).trans hp).trans (pow_le_pow_left₀ hl.1 hr n))
    (by norm_num : (0 : ℝ) ≤ 20))

/-- Any smaller shot count fails the reciprocal-moment criterion with the
same threshold 20, error budget 1/20 and constant stake below one. -/
theorem minimum {n : ℕ} {b : ℝ} (hb : b ∈ Set.Ico (0 : ℝ) 1)
    (h : 20 * moment (Settings.uniform.game ideal) b ^ n ≤ 1 / 20) : 349 ≤ n := by
  by_contra! hn
  exact not_lt_of_ge h (too_few (j := 29) (k := 12) (a := 0.60748) (by norm_num)
    (moment_lower hb) (by omega) (by norm_num) (by norm_num) (by norm_num))

/-- Independent shots of the ideal circuit with uniform setting pairs. -/
theorem miss :
    (Measure.infinitePi (fun _ : ℕ => valid.records)).real
      {ω | ∀ i ≤ 349, (readStream (measurable_id (α := Record))).evidence
        (constantStake (past Record) (3 / 10) (by norm_num)) (advantage (1 / 4)) i ω < 20}
        ≤ 1 / 20 := by
  have hp := moment_lower (b := 3 / 10) (by norm_num)
  refine (valid.miss_le (b := 3 / 10) (by norm_num) (by norm_num) 349).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    ((by norm_num : (0 : ℝ) ≤ 0.98296).trans hp) moment_upper 349)
    (by norm_num : (0 : ℝ) ≤ 20)).trans ?_
  exact budget_upper (j := 29) (k := 12) (u := 0.60767)
    (by norm_num) (by norm_num) (by norm_num)

namespace Noise

/-- Independent example channels on both wires. The probabilities are
1.99% decay, 1% phase flip, 1% depolarisation and 1% or 2% readout
confusion according to the input bit. -/
def sample : Noise := ⟨0.0199, 0.01, 0.99, 0.01, 0.02, by norm_num⟩

/-- An enclosure tight enough to determine the certified shot count. -/
theorem sample_game : Settings.uniform.game (table sample sample) ∈
    Set.Icc (0.810214 : ℝ) 0.810215 := by
  have hs : √(1 - 0.0199) = 0.99 := by
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).2
    norm_num
  have lo : 1.414213 < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hi : √2 < 1.414214 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  rw [Settings.uniform_game (valid sample sample), score_eq]
  simp [sample, gain, offset, longitudinal, transverse, hs, cos_pi_div_four, sin_pi_div_four]
  constructor <;> linarith

/-- The noisy score still violates the classical bound. -/
theorem sample_violation : 2.48 < Fine.score (table sample sample) false false := by
  have hp := sample_game.1
  rw [Settings.uniform_game (valid sample sample)] at hp
  linarith

/-- A local control. Replacing the first qubit by the maximally mixed
state gives white noise with ideal readout and a clean second wire. -/
theorem white_control :
    table ⟨0, 0, 0, 0, 0, by norm_num⟩ clean ∈ Fine.localPolytope := by
  rw [contrast_iff _ clean rfl rfl rfl rfl rfl rfl]
  simp [gain]
  positivity

private theorem sample_floor {b : ℝ} (hb : b ∈ Set.Ico (0 : ℝ) 1) :
    0.9947027 ≤ moment (Settings.uniform.game (table sample sample)) b := by
  have h₀ : 0 < 4 + b := by linarith [hb.1]
  have h₁ : 0 < 4 - b * 3 := by linarith [hb.2]
  unfold moment
  field_simp
  linarith only [mul_le_mul_of_nonneg_right sample_game.2 hb.1,
    sq_nonneg (0.3730135125 * b - 0.06286365)]

/-- The reciprocal criterion for this noisy circuit cannot certify a
smaller shot count at any fixed allowed stake. -/
theorem sample_minimum {n : ℕ} {b : ℝ} (hb : b ∈ Set.Ico (0 : ℝ) 1)
    (h : 20 * moment (Settings.uniform.game (table sample sample)) b ^ n ≤ 1 / 20) :
    1129 ≤ n := by
  by_contra! hn
  exact not_lt_of_ge h (too_few (j := 24) (k := 47) (a := 0.880317) (by norm_num)
    (sample_floor hb) (by omega) (by norm_num) (by norm_num) (by norm_num))

/-- Use a smaller stake to account for the lower win probability. -/
theorem sample_miss :
    (Measure.infinitePi (fun _ : ℕ => (valid sample sample).records)).real
      {ω | ∀ i ≤ 1129, (readStream (measurable_id (α := Record))).evidence
        (constantStake (past Record) (1 / 6) (by norm_num)) (advantage (1 / 4)) i ω < 20}
        ≤ 1 / 20 := by
  have hp := sample_floor (b := 1 / 6) (by norm_num)
  have hu : moment (Settings.uniform.game (table sample sample)) (1 / 6) ≤ 0.994705 := by
    norm_num [moment]
    linarith [sample_game.1]
  refine ((valid sample sample).miss_le (b := 1 / 6) (by norm_num) (by norm_num) 1129).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    ((by norm_num : (0 : ℝ) ≤ 0.9947027).trans hp) hu 1129)
    (by norm_num : (0 : ℝ) ≤ 20)).trans ?_
  exact budget_upper (j := 24) (k := 47) (u := 0.88037)
    (by norm_num) (by norm_num) (by norm_num)

/-- A separate local experiment can carry memory across trials.
Prespecify either this stake or 3/10 before inspecting the run. -/
theorem sample_false_alarm {Ω : Type*} [m : MeasurableSpace Ω]
    {F : Filtration ℕ m} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (R : Run F) (h : R.Local μ (1 / 4)) :
    μ.real {ω | ∃ n, 20 ≤ R.evidence
      (constantStake F (1 / 6) (by norm_num)) (advantage (1 / 4)) n ω} ≤ 1 / 20 :=
  R.anytime _ (by norm_num) h (by norm_num)

end Noise

end
end PhyslibQuantumMechanics.Circuit
