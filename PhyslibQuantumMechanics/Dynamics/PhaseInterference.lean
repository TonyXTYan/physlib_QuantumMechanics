/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.OscillatoryRemainder

/-!
# Interference between integrated phases

## Overview

When several first-order amplitudes feed the same vector on the next
application of the interaction, their complex coefficients add before
taking a norm. Summing their individual norms can overestimate that
norm even when each individual oscillation is evaluated exactly.

At sufficiently small positive times the sinc factors of any two chosen
modes are positive. Their integrated phases then point in the same
direction only if their energy gaps coincide. This gives a strict
triangle inequality on part of every positive time interval as soon
as the family contains two distinct gaps.

## Key results

* `continuous_phaseIntegral` gives continuity in the observation time.
* `integral_norm_phaseIntegral_le` bounds one integrated norm by its phase weight.
* `integral_norm_sum_phaseIntegral_le` compares the coherent sum with
  the sum of the individual norms.
* `integral_norm_sum_phaseIntegral_lt_iff` characterises strict improvement.

## Hypotheses

The energy gaps are real and form a finite family, possibly empty or
with repetitions. The strict comparison requires positive ħ and positive
time. The comparison concerns the time integral of the norm, so it allows
isolated times when different modes happen to align.
-/

namespace PhyslibQuantumMechanics.Dynamics.Transitions

open Complex (I)
open Filter Set
open scoped Real Topology

noncomputable section

/-- The integrated phase of one free mode varies continuously in time. -/
theorem continuous_phaseIntegral (ħ Δ : ℝ) : Continuous fun s => phaseIntegral ħ s Δ := by
  simp_rw [phaseIntegral, integral_phase]
  fun_prop

/-- A mode with zero gap contributes the full linear term. -/
@[simp] theorem phaseIntegral_zero_gap (ħ t : ℝ) :
    phaseIntegral ħ t 0 = -(I / ħ) * t := by
  simp [phaseIntegral]

variable {ħ s t : ℝ}

/-- The phase bound is unchanged when the sign of the gap is reversed. -/
@[simp] theorem phaseBound_neg (ħ t Δ : ℝ) : phaseBound ħ t (-Δ) = phaseBound ħ t Δ := by
  simp [phaseBound]

/-- Extending the time interval can only increase the phase bound. -/
theorem phaseBound_mono (hħ : 0 < ħ) (Δ : ℝ) : Monotone fun t => phaseBound ħ t Δ := by
  intro s t h
  have hst := div_le_div_of_nonneg_right h hħ.le
  by_cases hΔ : Δ = 0
  · simpa only [hΔ, phaseBound_zero] using hst
  simp only [phaseBound, ite_eq_right hΔ]
  exact min_le_min hst le_rfl

/-- The integrated norm for a single mode is at most the observation
time times the phase bound evaluated at the midpoint. -/
theorem integral_norm_phaseIntegral_le (hħ : 0 < ħ) (ht : 0 ≤ t) (Δ : ℝ) :
    (∫ s in (0 : ℝ)..t, ‖phaseIntegral ħ s Δ‖) ≤ t * phaseBound ħ (t / 2) Δ :=
  (intervalIntegral.integral_mono_on ht
    ((continuous_phaseIntegral ħ Δ).norm.intervalIntegrable _ _)
    ((continuous_phaseBound ħ Δ).intervalIntegrable _ _)
    (fun _ hs => norm_phaseIntegral_le hħ ⟨hs.1, le_rfl⟩ Δ)).trans (integral_phaseBound_le ħ ht Δ)

/-- With a positive sinc factor the normalised phase is the midpoint
phase rotated by a quarter turn. -/
private lemma phase_direction (hħ : 0 < ħ) (hs : 0 < s) (Δ : ℝ)
    (hx : |Δ / ħ * s / 2| < π) :
    phaseIntegral ħ s Δ =
      ‖phaseIntegral ħ s Δ‖ • (-I * Complex.exp (((Δ / ħ * s / 2 : ℝ) : ℂ) * I)) := by
  rw [norm_phaseIntegral hħ hs.le, show Δ * s / (2 * ħ) = Δ / ħ * s / 2 by ring,
    abs_of_pos (Real.sinc_pos hx), phaseIntegral, integral_phase, Complex.real_smul]
  push_cast
  ring

private lemma phase_ne_zero (hħ : 0 < ħ) (hs : 0 < s) {Δ : ℝ}
    (hx : |Δ / ħ * s / 2| < π) : phaseIntegral ħ s Δ ≠ 0 := by
  rw [← norm_pos_iff, norm_phaseIntegral hħ hs.le,
    show Δ * s / (2 * ħ) = Δ / ħ * s / 2 by ring, abs_of_pos (Real.sinc_pos hx)]
  exact mul_pos (div_pos hs hħ) (Real.sinc_pos hx)

private lemma phase_pair_lt (hħ : 0 < ħ) (hs : 0 < s) {Δ Γ : ℝ} (hne : Δ ≠ Γ)
    (hx : |Δ / ħ * s / 2| < π) (hy : |Γ / ħ * s / 2| < π) :
    ‖phaseIntegral ħ s Δ + phaseIntegral ħ s Γ‖ <
      ‖phaseIntegral ħ s Δ‖ + ‖phaseIntegral ħ s Γ‖ := by
  refine (norm_add_le _ _).lt_of_ne fun he => hne ?_
  have h := norm_add_eq_iff_real.mp he
  have hp := mul_pos (norm_pos_iff.mpr (phase_ne_zero hħ hs hy))
    (norm_pos_iff.mpr (phase_ne_zero hħ hs hx))
  conv_lhs at h => rhs; rw [phase_direction hħ hs Δ hx]
  conv_rhs at h => rhs; rw [phase_direction hħ hs Γ hy]
  rw [smul_smul, smul_smul, mul_comm ‖phaseIntegral ħ s Δ‖] at h
  have heq := mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero)
    (smul_right_injective ℂ hp.ne' h)
  obtain ⟨ha, hb⟩ := abs_lt.mp hx
  obtain ⟨hc, hd⟩ := abs_lt.mp hy
  have hxy := Complex.exp_inj_of_neg_pi_lt_of_le_pi (by simpa using ha)
    (by simpa using hb.le) (by simpa using hc) (by simpa using hd.le) heq
  have he' : Δ / ħ * s / 2 = Γ / ħ * s / 2 := by
    simpa using congrArg Complex.im hxy
  exact (div_left_inj₀ hħ.ne').mp (mul_right_cancel₀ hs.ne' ((div_left_inj₀ two_ne_zero).mp he'))

variable {ι : Type*} [Fintype ι]

private lemma phase_sum_strict_at (hħ : 0 < ħ) (ht : 0 < t) (Δ : ι → ℝ)
    {j k : ι} (hne : Δ j ≠ Δ k) :
    ∃ s ∈ Icc 0 t, ‖∑ i, phaseIntegral ħ s (Δ i)‖ < ∑ i, ‖phaseIntegral ħ s (Δ i)‖ := by
  classical
  have small (δ : ℝ) : ∀ᶠ s in 𝓝[>] (0 : ℝ), |δ / ħ * s / 2| < π := by
    have hc : Continuous fun s : ℝ => |δ / ħ * s / 2| := by fun_prop
    exact (hc.continuousWithinAt (x := 0)).eventually
      (gt_mem_nhds (by simpa using Real.pi_pos))
  obtain ⟨s, hs, hx, hy⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT ht)).and
    ((small (Δ j)).and (small (Δ k)))).exists
  refine ⟨s, ⟨hs.1.le, hs.2⟩, ?_⟩
  have hjk : j ≠ k := fun h => hne (congrArg Δ h)
  have hsub : ({j, k} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub, Finset.sum_pair hjk,
    Finset.sum_pair hjk]
  exact (norm_add_le _ _).trans_lt
    (add_lt_add_of_le_of_lt (norm_sum_le _ _) (phase_pair_lt hħ hs.1 hne hx hy))

/-- Combining the amplitudes before taking a norm can only reduce
the time-integrated bound. -/
theorem integral_norm_sum_phaseIntegral_le (ħ : ℝ) (ht : 0 ≤ t) (Δ : ι → ℝ) :
    (∫ s in (0 : ℝ)..t, ‖∑ j, phaseIntegral ħ s (Δ j)‖) ≤
      ∑ j, ∫ s in (0 : ℝ)..t, ‖phaseIntegral ħ s (Δ j)‖ := by
  have hc := fun j => continuous_phaseIntegral ħ (Δ j)
  rw [← intervalIntegral.integral_finsetSum (fun j _ => (hc j).norm.intervalIntegrable _ _)]
  exact intervalIntegral.integral_mono_on ht
    ((continuous_finsetSum _ (fun j _ => hc j)).norm.intervalIntegrable _ _)
    ((continuous_finsetSum _ (fun j _ => (hc j).norm)).intervalIntegrable _ _)
    (fun _ _ => norm_sum_le _ _)

/-- **Strict interference criterion.** The time integral of the norm
of the sum is strictly below the sum of the individual integrals
exactly when two energy gaps differ. Identical gaps give equality
even when their common value is nonzero. -/
theorem integral_norm_sum_phaseIntegral_lt_iff (hħ : 0 < ħ) (ht : 0 < t) (Δ : ι → ℝ) :
    (∫ s in (0 : ℝ)..t, ‖∑ j, phaseIntegral ħ s (Δ j)‖) <
      (∑ j, ∫ s in (0 : ℝ)..t, ‖phaseIntegral ħ s (Δ j)‖) ↔ ∃ j k, Δ j ≠ Δ k := by
  have hc := fun j => continuous_phaseIntegral ħ (Δ j)
  rw [← intervalIntegral.integral_finsetSum (fun j _ => (hc j).norm.intervalIntegrable _ _)]
  constructor
  · intro hl
    by_contra! he
    rcases isEmpty_or_nonempty ι with h | h
    · simp at hl
    obtain ⟨i⟩ := h
    apply hl.ne
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp_rw [fun j => he j i, Finset.sum_const, nsmul_eq_mul]
    simp
  · rintro ⟨j, k, hne⟩
    exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ht
      (continuous_finsetSum _ (fun j _ => hc j)).norm.continuousOn
      (continuous_finsetSum _ (fun j _ => (hc j).norm)).continuousOn
      (fun _ _ => norm_sum_le _ _) (phase_sum_strict_at hħ ht Δ hne)

end

end PhyslibQuantumMechanics.Dynamics.Transitions
