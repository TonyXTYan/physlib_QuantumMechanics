/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.QubitBorn
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# A two-body Bell inequality for any number of particles

The Tura inequality uses one single-particle sum and three sums over
ordered pairs of *distinct* particles. The two settings give binary
signs. Conditional on the hidden variable each particle has one answer
per setting, independent of the other particles' settings.

`local_bound` allows the number of particles to fluctuate, even in
correlation with their responses. The same hidden law applies to all
the sums. The count in the score is then the mean number of particles.
`weighted_bound` also permits unnormalised nonnegative weights.

`station_counterexample` separates this locality assumption from
locality between two laboratories containing three particles in total.
-/

namespace PhyslibQuantumMechanics.Collective

open MeasureTheory TwoQubit

noncomputable section

/-- Tura's two-body Bell expression, shifted to a local lower bound of zero. -/
def score (N S0 S00 S01 S11 : ℝ) : ℝ :=
  -2 * S0 + S00 / 2 - S01 + S11 / 2 + 2 * N

section Sums

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Both orders of each pair occur, with no diagonal terms. -/
def ordered (E : ι → ι → ℝ) : ℝ := ∑ i, ∑ j ∈ Finset.univ.erase i, E i j

/-- Recover the ordered sum from the full square by subtracting the diagonal. -/
theorem ordered_eq (E : ι → ι → ℝ) :
    ordered E = (∑ i, ∑ j, E i j) - ∑ i, E i i := by
  simp [ordered, Finset.sum_erase_eq_sub, Finset.sum_sub_distrib]

/-- The number of ordered pairs is N(N−1), including for zero and one particle. -/
theorem ordered_const (r : ℝ) : ordered (fun _ _ : ι => r) =
    (Fintype.card ι : ℝ) * (Fintype.card ι - 1) * r := by
  rw [ordered_eq]
  simp
  ring

/-- Sum of the single-site signs, with false denoting +1. -/
def singles (a : ι → Bool) : ℝ := ∑ i, sign (a i)

/-- Conditional pair sum when each particle's answer depends on its own setting. -/
def pairs (a b : ι → Bool) : ℝ := ordered fun i j => sign (a i) * sign (b j)

theorem pairs_eq (a b : ι → Bool) :
    pairs a b = singles a * singles b - ∑ i, sign (a i) * sign (b i) := by
  simp only [pairs, ordered_eq, singles]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem pairs_self (a : ι → Bool) : pairs a a = singles a ^ 2 - Fintype.card ι := by
  have hs (x : Bool) : sign x * sign x = 1 := by cases x <;> norm_num [sign]
  simp [pairs_eq, hs, sq]

/-- The excess of (+,−) particles over (−,+) particles is an integer. -/
def imbalance (a b : ι → Bool) : ℤ :=
  ∑ i, ((if b i then 1 else 0) - (if a i then 1 else 0) : ℤ)

omit [DecidableEq ι] in
theorem twice_imbalance (a b : ι → Bool) :
    2 * (imbalance a b : ℝ) = singles a - singles b := by
  unfold imbalance singles
  rw [Int.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases a i <;> cases b i <;> norm_num [sign]

/-- Exact slack. A particle answering −1 at both settings contributes four
to the final sum. The first term vanishes at imbalance zero and one. -/
theorem score_eq (a b : ι → Bool) :
    score (Fintype.card ι) (singles a) (pairs a a) (pairs a b) (pairs b b) =
      2 * (imbalance a b : ℝ) * (imbalance a b - 1) +
        ∑ i, (1 - sign (a i)) * (1 - sign (b i)) := by
  have h : (imbalance a b : ℝ) = (singles a - singles b) / 2 := by
    linarith only [twice_imbalance a b]
  rw [score, pairs_self, pairs_self, pairs_eq, h]
  simp only [singles, sub_mul, mul_sub, one_mul, mul_one, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Deterministic particle-local bound. No exchange symmetry is required. -/
theorem deterministic_bound (a b : ι → Bool) :
    0 ≤ score (Fintype.card ι) (singles a) (pairs a a) (pairs a b) (pairs b b) := by
  rw [score_eq]
  apply add_nonneg
  · have h : 0 ≤ 2 * imbalance a b * (imbalance a b - 1) := by
      by_cases hd : 1 ≤ imbalance a b
      · exact mul_nonneg (by omega) (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    exact_mod_cast h
  · refine Finset.sum_nonneg fun i _ => ?_
    cases a i <;> cases b i <;> norm_num [sign]

end Sums

section Mixtures

/-- One law of hidden instructions, including the number of particles.
Only the five reported statistics must be integrable. The two answers
of every particle are specified on every trial, also for varying count. -/
def ParticleLocal (N S0 S00 S01 S11 : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (n : Ω → ℕ) (a b : ∀ ω, Fin (n ω) → Bool),
    Integrable (fun ω => (n ω : ℝ)) μ ∧
    Integrable (fun ω => singles (a ω)) μ ∧
    Integrable (fun ω => pairs (a ω) (a ω)) μ ∧
    Integrable (fun ω => pairs (a ω) (b ω)) μ ∧
    Integrable (fun ω => pairs (b ω) (b ω)) μ ∧
    N = (∫ ω, (n ω : ℝ) ∂μ) ∧ S0 = (∫ ω, singles (a ω) ∂μ) ∧
    S00 = (∫ ω, pairs (a ω) (a ω) ∂μ) ∧ S01 = (∫ ω, pairs (a ω) (b ω) ∂μ) ∧
    S11 = ∫ ω, pairs (b ω) (b ω) ∂μ

/-- Particle-local Bell bound on the five separately averaged statistics. -/
theorem local_bound {N S0 S00 S01 S11 : ℝ} (h : ParticleLocal N S0 S00 S01 S11) :
    0 ≤ score N S0 S00 S01 S11 := by
  obtain ⟨Ω, m, μ, hμ, n, a, b, hn, h0, h00, h01, h11, rfl, rfl, rfl, rfl, rfl⟩ := h
  have hb : 0 ≤ ∫ ω, score (n ω) (singles (a ω)) (pairs (a ω) (a ω))
      (pairs (a ω) (b ω)) (pairs (b ω) (b ω)) ∂μ := by
    apply integral_nonneg
    intro ω
    simpa only [Fintype.card_fin, Pi.zero_apply] using deterministic_bound (a ω) (b ω)
  have hi := ((h0.const_mul (-2)).add (h00.div_const 2)).sub h01
  rw [score]
  unfold score at hb
  erw [integral_add (hi.add (h11.div_const 2)) (hn.const_mul 2),
    integral_add hi (h11.div_const 2),
    integral_sub ((h0.const_mul (-2)).add (h00.div_const 2)) h01,
    integral_add (h0.const_mul (-2)) (h00.div_const 2),
    integral_const_mul, integral_div, integral_div, integral_const_mul] at hb
  exact hb

/-- A common nonnegative reweighting preserves the bound without
normalisation. In particular the count term receives the same weights. -/
theorem weighted_bound {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (n : Ω → ℕ) (a b : ∀ ω, Fin (n ω) → Bool) :
    0 ≤ score (∑ ω, w ω * n ω) (∑ ω, w ω * singles (a ω))
      (∑ ω, w ω * pairs (a ω) (a ω)) (∑ ω, w ω * pairs (a ω) (b ω))
      (∑ ω, w ω * pairs (b ω) (b ω)) := by
  have h := Finset.sum_nonneg (s := Finset.univ)
    (fun ω _ => mul_nonneg (hw ω) (deterministic_bound (a ω) (b ω)))
  simp only [score, Fintype.card_fin, Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] at h ⊢
  refine h.trans_eq (Finset.sum_congr rfl fun ω _ => ?_)
  ring

/-- The all-positive strategy attains the bound for every count. -/
theorem sharp (n : ℕ) :
    ∃ S0 S00 S01 S11 : ℝ, ParticleLocal n S0 S00 S01 S11 ∧
      score n S0 S00 S01 S11 = 0 := by
  let a : Fin n → Bool := fun _ => false
  refine ⟨singles a, pairs a a, pairs a a, pairs a a, ?_, ?_⟩
  · refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance,
      fun _ => n, fun _ => a, fun _ => a, ?_⟩
    simp
  · simpa [a, sign, imbalance] using
      (score_eq a a)

end Mixtures

/-! ## A station may process two settings jointly -/

/-- The first station returns both bits using both of its settings.
The second station returns one bit using just its own setting. -/
def stationResponse (A : Bool → Bool → Bool × Bool) (B : Bool → Bool)
    (x : Fin 3 → Bool) : Fin 3 → Bool :=
  ![(A (x 0) (x 1)).1, (A (x 0) (x 1)).2, B (x 2)]

/-- To measure one ordered pair, set its spectator to setting zero. -/
def stationPairs (R : (Fin 3 → Bool) → Fin 3 → Bool) (x y : Bool) : ℝ :=
  ordered fun i j =>
    let r := R fun k => if k = i then x else if k = j then y else false
    sign (r i) * sign (r j)

/-- Two separate laboratories can beat the particle-local bound. The
first laboratory flips its second sign precisely at local settings 11.
No setting crosses laboratories. There is signalling within the first. -/
theorem station_counterexample :
    ∃ (A : Bool → Bool → Bool × Bool) (B : Bool → Bool),
      let R := stationResponse A B
      score 3 (singles (R fun _ => false)) (stationPairs R false false)
        (stationPairs R false true) (stationPairs R true true) = -2 := by
  refine ⟨fun x y => (false, x && y), fun _ => false, ?_⟩
  norm_num [score, singles, stationPairs, ordered_eq, Fin.sum_univ_three, stationResponse, sign]

end
end PhyslibQuantumMechanics.Collective
