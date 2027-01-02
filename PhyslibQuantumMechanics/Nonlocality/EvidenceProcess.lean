/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.Ville
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Products of conditional evidence factors

Factor i is available after trial i, at time i + 1. The product at time
zero is one. A uniform upper bound on the factors gives integrability at
each finite time. If each factor has conditional mean at most one, the
products form a nonnegative supermartingale. An alternative law can give
a separate bound on the chance of missing a signal by a given horizon,
using the conditional means of the reciprocal factors.
-/

namespace PhyslibQuantumMechanics

open MeasureTheory Filter
noncomputable section

variable {Ω : Type*}

/-- Product after exactly n trials. The next factor has index n. -/
def capital (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∏ i ∈ Finset.range n, f i ω

/-- Initial wealth, independent of the outcome. -/
@[simp] theorem capital_zero (f : ℕ → Ω → ℝ) (ω : Ω) : capital f 0 ω = 1 := by
  simp [capital]

/-- Multiplicative update by a single trial. -/
theorem capital_succ (f : ℕ → Ω → ℝ) (n : ℕ) :
    capital f (n+1) = capital f n * f n := by
  funext ω
  exact Finset.prod_range_succ _ _

variable [m : MeasurableSpace Ω] {F : Filtration ℕ m} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : ℕ → Ω → ℝ}

/-- Uniformly bounded nonnegative factors, each observable after its trial.
This property does not restrict the law of the observations. -/
structure Factors (F : Filtration ℕ m) (f : ℕ → Ω → ℝ) : Prop where
  /-- No use of future observations in a factor. -/
  known : ∀ n, Measurable[F (n+1)] (f n)
  /-- Factors cannot make wealth negative. -/
  nonneg : ∀ n ω, 0 ≤ f n ω
  /-- One common finite upper bound. -/
  bound : ∃ C : ℝ, ∀ n ω, f n ω ≤ C

namespace Factors

variable (hf : Factors F f)
include hf

/-- The product is observable from the information at time n. -/
theorem adapted : StronglyAdapted F (capital f) := by
  intro n
  exact (Finset.measurable_prod (f := f) (Finset.range n) fun i hi =>
    (hf.known i).mono (F.mono (Finset.mem_range.mp hi)) le_rfl).stronglyMeasurable

/-- A nonnegative product on every path. -/
theorem capital_nonneg (n : ℕ) (ω : Ω) : 0 ≤ capital f n ω :=
  Finset.prod_nonneg fun i _ => hf.nonneg i ω

/-- Each factor is integrable for every probability law on the space. -/
theorem integrable (n : ℕ) : Integrable (f n) μ := by
  obtain ⟨C, hc⟩ := hf.bound
  refine Integrable.of_bound ((hf.known n).mono (F.le _) le_rfl).aestronglyMeasurable C ?_
  exact ae_of_all μ fun ω => by rw [Real.norm_of_nonneg (hf.nonneg n ω)]; exact hc n ω

/-- At each finite time the product is integrable. No infinite product is taken. -/
theorem capital_integrable (n : ℕ) : Integrable (capital f n) μ := by
  obtain ⟨C, hc⟩ := hf.bound
  refine Integrable.of_bound ((hf.adapted n).mono (F.le n)).aestronglyMeasurable (C^n) ?_
  refine ae_of_all μ fun ω => ?_
  rw [Real.norm_of_nonneg (hf.capital_nonneg n ω)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [capital_succ, Pi.mul_apply, pow_succ]
    exact mul_le_mul ih (hc n ω) (hf.nonneg n ω) ((hf.capital_nonneg n ω).trans ih)

/-- Given the past, the next mean wealth is at most the current wealth
times the conditional upper bound on the mean multiplier. -/
theorem capital_step (n : ℕ) {r : ℝ} (h : μ[f n | F n] ≤ᵐ[μ] fun _ => r) :
    μ[capital f (n+1) | F n] ≤ᵐ[μ] fun ω => capital f n ω * r := by
  have hi := hf.capital_integrable (μ := μ) (n+1)
  rw [capital_succ] at hi ⊢
  filter_upwards [h, condExp_mul_of_stronglyMeasurable_left (hf.adapted n) hi
    (hf.integrable n)] with ω hω he
  rw [he, Pi.mul_apply]
  exact mul_le_mul_of_nonneg_left hω (hf.capital_nonneg n ω)

/-- Conditional control at every step suffices for a supermartingale,
even with arbitrary dependence on the past. -/
theorem supermartingale (h : ∀ n, μ[f n | F n] ≤ᵐ[μ] 1) :
    Supermartingale (capital f) F μ := by
  refine supermartingale_nat hf.adapted hf.capital_integrable fun n => ?_
  simpa only [mul_one] using hf.capital_step (μ := μ) n (r := 1) (h n)

/-- The probability of ever reaching c is at most its reciprocal. -/
theorem anytime (h : ∀ n, μ[f n | F n] ≤ᵐ[μ] 1) {c : ℝ} (hc : 0 < c) :
    μ.real {ω | ∃ n, c ≤ capital f n ω} ≤ 1 / c :=
  ville (hf.supermartingale h) (capital_zero f) hf.capital_nonneg hc

/-- A common upper bound r on conditional means gives r raised to the
number of trials as an upper bound on the mean product. -/
theorem mean_le {r : ℝ} (hr : 0 ≤ r) (h : ∀ n, μ[f n | F n] ≤ᵐ[μ] fun _ => r)
    (n : ℕ) : (∫ ω, capital f n ω ∂μ) ≤ r^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← integral_condExp (F.le n)]
    refine (integral_mono_ae integrable_condExp ((hf.capital_integrable n).mul_const r)
      (hf.capital_step n (h n))).trans ?_
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right ih hr

end Factors

/-- Power under a separate alternative. Positive multipliers with bounded
reciprocals and conditional reciprocal mean at most r give a miss probability
at most c rⁿ by time n. This is useful for r < 1. -/
theorem miss_by {r c : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (hp : ∀ n ω, 0 < f n ω) (hf : Factors F (fun n ω => (f n ω)⁻¹))
    (h : ∀ n, μ[fun ω => (f n ω)⁻¹ | F n] ≤ᵐ[μ] fun _ => r) (n : ℕ) :
    μ.real {ω | ∀ i ≤ n, capital f i ω < c} ≤ c * r^n := by
  let g := fun n ω => (f n ω)⁻¹
  have he : {ω | ∀ i ≤ n, capital f i ω < c} ⊆ {ω | c⁻¹ ≤ capital g n ω} := by
    intro ω hω
    change c⁻¹ ≤ capital g n ω
    simp only [capital, g, Finset.prod_inv_distrib]
    simpa only [one_div, capital] using one_div_le_one_div_of_le (show 0 < capital f n ω from
      Finset.prod_pos fun i _ => hp i ω) (hω n le_rfl).le
  refine (measureReal_mono he).trans ?_
  rw [← inv_mul_le_iff₀ hc]
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all μ (hf.capital_nonneg n))
    (hf.capital_integrable n) _).trans (hf.mean_le hr h n)

end
end PhyslibQuantumMechanics
