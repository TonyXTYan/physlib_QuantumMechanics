/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.CHSHConditional

/-!
# A score for trials with rare detections

Subtract the win indicator of two constant positive answers at the
actual settings. An agreement now contributes zero, so a double miss
scored as two positive answers leaves the product unchanged. No trial
is removed. Uniform conditional settings give a nonpositive local mean.
At a lower setting floor ℓ, the general upper bound is 1 − 4ℓ.
-/

namespace PhyslibQuantumMechanics.CHSH
open MeasureTheory Filter
noncomputable section

/-- Change from always reporting false at both stations. A false binary
output denotes a positive sign in the correlator. -/
def change (z : Record) : ℝ := score z - score (z.1, false, false)

/-- Outcomes that agree, including two misses scored alike, contribute zero. -/
theorem change_agree (s : Bool × Bool) (a : Bool) :
    change (s, a, a) = 0 := by simp [change, score, win]

/-- Only a disagreement can change the score, by one in either direction. -/
theorem change_values (z : Record) :
    change z = -1 ∨ change z = 0 ∨ change z = 1 := by
  unfold change score
  split <;> split <;> norm_num

/-- Every change is in the unit ball. -/
theorem change_abs (z : Record) : |change z| ≤ 1 := by
  rcases change_values z with h|h|h <;> norm_num [h]

variable {Ω : Type*} {H : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℓ : ℝ} {z : Ω → Record}

/-- A conditional lower bound on setting probabilities given the hidden
information persists when only the observed past is retained. -/
theorem LocalAt.cond_selected (h : LocalAt μ H ℓ z) (s : Bool × Bool) :
    ∀ᵐ ω ∂μ, ℓ ≤ μ[selected s ∘ z | H] ω := by
  obtain ⟨G, _, _, h₁, h₂, _, _, _, hp⟩ := h
  let _ : MeasurableSpace Ω := mΩ
  have hu := condExp_mono (m := H) (μ := μ) (integrable_const ℓ)
    integrable_condExp (show (fun _ => ℓ) ≤ᵐ[μ] μ[selected s ∘ z | G] from hp s)
  rw [condExp_const (h₁.trans h₂)] at hu
  exact hu.trans_eq (condExp_condExp_of_le h₁ h₂)

/-- A local bound on the gain over constant answers under imperfect randomness.
For the three settings where the constant answers win, each costs at least ℓ. -/
theorem LocalAt.cond_change_le (h : LocalAt μ H ℓ z) (hz : Measurable z) :
    μ[change ∘ z | H] ≤ᵐ[μ] fun _ => 1 - 4 * ℓ := by
  let a (s) := selected s ∘ z
  have hi (s) : Integrable (a s) μ := by
    refine Integrable.of_bound ((measurable_of_finite (selected s)).comp hz).aestronglyMeasurable 1 ?_
    exact ae_of_all μ fun ω => by unfold a; simp [selected]; split <;> simp
  let p := (false, false)
  let q := (false, true)
  let r := (true, false)
  have he : change ∘ z = score ∘ z - (a p + a q + a r) := by
    funext ω
    simp only [Function.comp_apply, change, Pi.sub_apply, Pi.add_apply, a, selected]
    rcases (z ω).1 with ⟨_|_, _|_⟩ <;> norm_num [score, win, p, q, r]
  rw [he]
  have hpq := (hi p).add (hi q)
  filter_upwards [h.cond_score_le hz, h.cond_selected p, h.cond_selected q, h.cond_selected r,
    condExp_sub (score_integrable (μ := μ) hz) (hpq.add (hi r)) H,
    condExp_add hpq (hi r) H, condExp_add (hi p) (hi q) H] with ω h₀ h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₄, Pi.sub_apply, h₅, Pi.add_apply, h₆, Pi.add_apply]
  unfold a
  linarith

/-- With uniform conditional settings the local mean change is nonpositive. -/
theorem LocalAt.fair_change (h : LocalAt μ H (1/4) z) (hz : Measurable z) :
    μ[change ∘ z | H] ≤ᵐ[μ] 0 := by
  filter_upwards [h.cond_change_le hz] with ω hω
  norm_num at hω
  exact hω

end
end PhyslibQuantumMechanics.CHSH
