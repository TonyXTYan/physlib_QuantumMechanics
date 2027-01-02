/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.CHSHTrial
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# CHSH conditional on the past and the hidden state

Each trial has two settings and two binary outputs. The observer knows the
past. A larger σ-algebra also fixes the two local response tables, which can
use arbitrary memory and shared randomness. Each setting pair still has
conditional probability at least ℓ given this larger σ-algebra. Marginal
frequencies alone do not imply this hypothesis.

For each setting pair, the event that the tables would lose there is known
in the larger σ-algebra. On that event a win costs at least that pair's
probability. At least one such event occurs. Conditioning back on just the
past gives the same upper bound without a finite hidden space or independent
trials.
-/

namespace PhyslibQuantumMechanics.CHSH

open MeasureTheory Filter
noncomputable section

/-- The pair of settings followed by the two scored outputs. -/
abbrev Record := (Bool × Bool) × (Bool × Bool)

/-- One for a win and zero for a loss. -/
def score (z : Record) : ℝ :=
  if win z.1.1 z.1.2 z.2.1 z.2.2 then 1 else 0

/-- Indicator that the selected pair of settings is s. -/
def selected (s : Bool × Bool) (z : Record) : ℝ := if z.1 = s then 1 else 0

variable {Ω : Type*} {G H : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- The responses may depend on the hidden information G and the local setting.
The floor on the four conditional probabilities is imposed *after* conditioning
on G, including the past H. No independence of the two setting bits is required. -/
def LocalAt (μ : Measure Ω) (H : MeasurableSpace Ω) (ℓ : ℝ) (z : Ω → Record) : Prop :=
  ∃ (G : MeasurableSpace Ω) (A B : Bool → Ω → Bool),
    H ≤ G ∧ G ≤ mΩ ∧ (∀ x, Measurable[G] (A x)) ∧ (∀ y, Measurable[G] (B y)) ∧
    (∀ᵐ ω ∂μ, (z ω).2 = (A (z ω).1.1 ω, B (z ω).1.2 ω)) ∧
    ∀ s, ∀ᵐ ω ∂μ, ℓ ≤ μ[selected s ∘ z | G] ω

/-- The score lies between zero and one, including on a trial with no clicks. -/
theorem score_mem (z : Record) : score z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold score
  split <;> simp

variable [IsProbabilityMeasure μ] {z : Ω → Record} {ℓ : ℝ}

/-- A measurable record has an integrable score on every probability space. -/
theorem score_integrable (hz : Measurable[mΩ] z) : Integrable (score ∘ z) μ := by
  refine Integrable.of_bound ((measurable_of_finite score).comp hz).aestronglyMeasurable 1 ?_
  exact ae_of_all μ fun ω => by
    rw [Function.comp_apply, Real.norm_of_nonneg (score_mem _).1]
    exact (score_mem _).2

/-- On any G-measurable event where setting s loses, the conditional win
probability plus the conditional probability of s is at most one. -/
private theorem loses_on (hG : G ≤ mΩ) (hz : Measurable[mΩ] z)
    (s : Bool × Bool) {D : Set Ω} (hD : MeasurableSet[G] D)
    (hloss : ∀ᵐ ω ∂μ, ω ∈ D → (z ω).1 = s → score (z ω) = 0) :
    ∀ᵐ ω ∂μ, ω ∈ D → μ[score ∘ z | G] ω ≤ 1 - μ[selected s ∘ z | G] ω := by
  have hi : Integrable (selected s ∘ z) μ := by
    refine Integrable.of_bound ((measurable_of_finite (selected s)).comp hz).aestronglyMeasurable 1 ?_
    exact ae_of_all μ fun ω => by simp [selected]; split <;> simp
  have hd := hi.indicator (hG _ hD)
  have hle : score ∘ z ≤ᵐ[μ] (fun _ => (1 : ℝ)) - D.indicator (selected s ∘ z) := by
    filter_upwards [hloss] with ω hω
    by_cases hw : ω ∈ D
    · rw [Pi.sub_apply, Set.indicator_of_mem hw, Function.comp_apply, Function.comp_apply]
      by_cases hs : (z ω).1 = s
      · simp [hω hw hs, selected, hs]
      · simpa [selected, hs] using (score_mem (z ω)).2
    · simpa [hw] using (score_mem (z ω)).2
  have hc := condExp_mono (m := G) (score_integrable (μ := μ) hz) ((integrable_const (1 : ℝ)).sub hd) hle
  filter_upwards [hc, condExp_sub (integrable_const (1 : ℝ)) hd G,
    condExp_indicator hi hD] with ω h₁ h₂ h₃ hω
  rwa [h₂, Pi.sub_apply, condExp_const hG, h₃, Set.indicator_of_mem hω] at h₁

/-- The local win ceiling under conditioning on the observed history.
G can contain a continuous hidden state and randomness retained from earlier trials. -/
theorem LocalAt.cond_score_le (h : LocalAt μ H ℓ z) (hz : Measurable[mΩ] z) :
    ∀ᵐ ω ∂μ, μ[score ∘ z | H] ω ≤ 1 - ℓ := by
  obtain ⟨G, A, B, hH, hG, hA, hB, heq, hp⟩ := h
  let _ : MeasurableSpace Ω := mΩ
  let D (s : Bool × Bool) := {ω | win s.1 s.2 (A s.1 ω) (B s.2 ω) = false}
  have hd (s) : MeasurableSet[G] (D s) := by
    have hm : Measurable[G] (fun ω => win s.1 s.2 (A s.1 ω) (B s.2 ω)) :=
      (measurable_of_finite fun p : Bool × Bool => win s.1 s.2 p.1 p.2).comp
        ((hA s.1).prodMk (hB s.2))
    exact measurableSet_eq_fun hm measurable_const
  have hl (s) : ∀ᵐ ω ∂μ, ω ∈ D s → μ[score ∘ z | G] ω ≤ 1 - ℓ := by
    have he : ∀ᵐ ω ∂μ, ω ∈ D s → (z ω).1 = s → score (z ω) = 0 := by
      filter_upwards [heq] with ω hω ha hs
      change win s.1 s.2 (A s.1 ω) (B s.2 ω) = false at ha
      simp [score, hω, hs, ha]
    filter_upwards [loses_on hG hz s (hd s) he, hp s] with ω hω hs ha
    exact (hω ha).trans (sub_le_sub_left hs _)
  have hu : μ[score ∘ z | G] ≤ᵐ[μ] (fun _ => 1 - ℓ) := by
    filter_upwards [ae_all_iff.mpr hl] with ω hω
    obtain ⟨s, hs⟩ := exists_loss (fun x => A x ω) (fun y => B y ω)
    exact hω s hs
  have ht := condExp_mono (m := H) integrable_condExp (integrable_const _) hu
  rw [condExp_const (hH.trans hG)] at ht
  exact (condExp_condExp_of_le hH hG).symm.trans_le ht

end
end PhyslibQuantumMechanics.CHSH
