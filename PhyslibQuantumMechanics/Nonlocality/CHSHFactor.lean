/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.CHSHConditional

/-!
# The evidence from one CHSH trial

Subtract the local win ceiling from the win indicator and multiply the
difference by a stake in [0,1] chosen from the past. Adding one gives a
nonnegative factor of conditional mean at most one. The stake can depend
on earlier settings and outcomes. The bound would not justify choosing
it after seeing the current pair of settings.
-/

namespace PhyslibQuantumMechanics.CHSH

open MeasureTheory Filter
noncomputable section

/-- Win indicator minus the local win ceiling at floor ℓ. -/
def advantage (ℓ : ℝ) (z : Record) : ℝ := score z - (1 - ℓ)

/-- The advantage lies in the unit ball, so even staking one cannot
make the product negative. -/
theorem advantage_abs {ℓ : ℝ} (hℓ : ℓ ∈ Set.Icc (0 : ℝ) (1/4)) (z : Record) :
    |advantage ℓ z| ≤ 1 := by
  obtain ⟨h₀, h₁⟩ := hℓ
  obtain ⟨h₂, h₃⟩ := score_mem z
  unfold advantage
  rw [abs_le]
  constructor <;> linarith

variable {Ω : Type*} {H : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℓ : ℝ} {z : Ω → Record}

/-- Conditional advantage is nonpositive, allowing arbitrary shared memory. -/
theorem LocalAt.cond_advantage_le (h : LocalAt μ H ℓ z) (hz : Measurable z) :
    μ[advantage ℓ ∘ z | H] ≤ᵐ[μ] 0 := by
  have hH : H ≤ mΩ := by
    obtain ⟨_, _, _, h₁, h₂, _⟩ := h
    exact h₁.trans h₂
  change μ[score ∘ z - (fun _ => 1 - ℓ) | H] ≤ᵐ[μ] 0
  filter_upwards [h.cond_score_le hz,
    condExp_sub (score_integrable (μ := μ) hz) (integrable_const (1 - ℓ)) H] with ω hω he
  rwa [he, Pi.sub_apply, condExp_const hH, Pi.zero_apply, sub_nonpos]

/-- A fraction of current wealth selected using the available history. -/
structure Stake (H : MeasurableSpace Ω) where
  /-- Fraction to stake on this trial. -/
  value : Ω → ℝ
  /-- Choosing the stake uses no information outside H. -/
  known : Measurable[H] value
  /-- No short selling or leverage. -/
  range : ∀ ω, value ω ∈ Set.Icc (0 : ℝ) 1

/-- Constant stake, permitted at every history. -/
def Stake.fixed (H : MeasurableSpace Ω) (b : ℝ) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    Stake H := ⟨fun _ => b, measurable_const, fun _ => hb⟩

/-- The multiplier is one plus the staked fraction times the signed score. -/
def Stake.factor (b : Stake H) (X : Ω → ℝ) : Ω → ℝ :=
  fun ω => 1 + b.value ω * X ω

variable {X : Ω → ℝ}

omit mΩ in
/-- A factor lies between zero and two for every score in [−1,1]. -/
theorem Stake.factor_mem (b : Stake H) (hX : ∀ ω, |X ω| ≤ 1) (ω : Ω) :
    b.factor X ω ∈ Set.Icc (0 : ℝ) 2 := by
  have h : |b.value ω * X ω| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (b.range ω).1]
    exact (mul_le_of_le_one_right (b.range ω).1 (hX ω)).trans (b.range ω).2
  obtain ⟨h₀, h₁⟩ := abs_le.mp h
  unfold factor
  constructor <;> linarith

/-- The stake can be brought outside the conditional expectation. -/
theorem Stake.cond_factor (b : Stake H) (hH : H ≤ mΩ) (hX : Integrable X μ) :
    μ[b.factor X | H] =ᵐ[μ] b.factor μ[X | H] := by
  have hnorm : ∀ᵐ ω ∂μ, ‖b.value ω‖ ≤ 1 := ae_of_all μ fun ω => by
    rw [Real.norm_of_nonneg (b.range ω).1]
    exact (b.range ω).2
  have hi : Integrable (b.value * X) μ :=
    hX.bdd_mul (b.known.mono hH le_rfl).aestronglyMeasurable hnorm
  change μ[(fun _ => (1 : ℝ)) + b.value * X | H] =ᵐ[μ] _
  filter_upwards [condExp_add (integrable_const (1 : ℝ)) hi H,
    condExp_mul_of_stronglyMeasurable_left b.known.stronglyMeasurable hi hX] with ω ha hm
  rw [ha, Pi.add_apply, hm, condExp_const hH]
  rfl

/-- Any integrable score of nonpositive conditional mean gives a multiplier
of conditional mean at most one. -/
theorem Stake.cond_factor_le (b : Stake H) (hH : H ≤ mΩ) (hX : Integrable X μ)
    (h : μ[X | H] ≤ᵐ[μ] 0) : μ[b.factor X | H] ≤ᵐ[μ] 1 := by
  filter_upwards [b.cond_factor hH hX, h] with ω he hω
  rw [he]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (b.range ω).1 hω)

/-- One step of the local test at setting floor ℓ with a predictable stake. -/
theorem LocalAt.cond_factor_le (h : LocalAt μ H ℓ z) (hz : Measurable z) (b : Stake H) :
    μ[b.factor (advantage ℓ ∘ z) | H] ≤ᵐ[μ] 1 := by
  have hH : H ≤ mΩ := by
    obtain ⟨_, _, _, h₁, h₂, _⟩ := h
    exact h₁.trans h₂
  exact b.cond_factor_le hH ((score_integrable hz).sub (integrable_const _))
    (h.cond_advantage_le hz)

end
end PhyslibQuantumMechanics.CHSH
