/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.OscillatoryRemainder

/-!
# Phase bounds from counts in energy windows

## Overview

In a finite family of modes, count the gaps in each interval of radius r
about zero. If each count is at most C r + D, summing the absolute phase
bounds costs a logarithm of the ratio between the largest and smallest
radii. For the squares of the bounds, the term proportional to C grows
only linearly in the observation time.

The proof integrates over the reciprocal radius s. A mode with gap Δ
contributes at every positive s up to half its phase bound, since then
|Δ| ≤ 1/s. The part before 1/U is charged to the full number of modes.
The count is only needed from radius ħ/t to U.

## Key results

* `sum_phaseBound_le_of_count` estimates the sum of the phase bounds.
* `sum_phaseBound_sq_le_of_count` estimates their sum of squares.

## Hypotheses

The observation time t and ħ are positive and U ≥ ħ/t. The constants
C and D are nonnegative. The gaps may repeat or vanish. The count
includes the endpoints of each energy window and counts modes with
multiplicity.
-/

namespace PhyslibQuantumMechanics.Dynamics.Transitions

open MeasureTheory Real Set

variable {ι : Type*} {ħ t U C D : ℝ}

private lemma sum_le_layers (A : Finset ι) (gap : ι → ℝ)
    (hħ : 0 < ħ) (ht : 0 < t) (hU : ħ / t ≤ U)
    (hc : ∀ r ∈ Icc (ħ / t) U, ((A.filter fun j => |gap j| ≤ r).card : ℝ) ≤ C * r + D)
    (F f : ℝ → ℝ) (hF : MonotoneOn F (Ici 0)) (hf : Continuous f)
    (hn : ∀ s, 0 ≤ s → 0 ≤ f s)
    (hp : ∀ a b, F b = F a + ∫ s in a..b, f s) :
    ∑ j ∈ A, F (phaseBound ħ t (gap j) / 2) ≤
      A.card * F (1 / U) + ∫ s in (1 / U)..(t / ħ), (C * (1 / s) + D) * f s := by
  have hpos := (div_pos hħ ht).trans_le hU
  have ha : 0 < 1 / U := by positivity
  have hab : 1 / U ≤ t / ħ := by
    simpa only [one_div_div] using one_div_le_one_div_of_le (div_pos hħ ht) hU
  let g := fun j => {s : ℝ | |gap j| ≤ 1 / s}.indicator f
  have hi (j : ι) (_ : j ∈ A) : IntervalIntegrable (g j) volume (1 / U) (t / ħ) := by
    rw [intervalIntegrable_iff]
    exact (intervalIntegrable_iff.mp (hf.intervalIntegrable _ _)).indicator
      (measurableSet_le measurable_const (measurable_const.div measurable_id))
  have hg (j : ι) (s : ℝ) (hs : 0 ≤ s) : 0 ≤ g j s := by
    simp only [g, indicator, mem_ofPred_eq]
    split
    · exact hn s hs
    · exact le_rfl
  have layer (j : ι) (hj : j ∈ A) :
      F (phaseBound ħ t (gap j) / 2) ≤ F (1 / U) + ∫ s in (1 / U)..(t / ħ), g j s := by
    let u := phaseBound ħ t (gap j) / 2
    have hu : 0 ≤ u := div_nonneg (phaseBound_nonneg hħ ht.le _) zero_le_two
    have hub : u ≤ t / ħ := (half_le_self (phaseBound_nonneg hħ ht.le _)).trans
      (phaseBound_le_time _ _ _)
    have hd : |gap j| * u ≤ 1 := by
      by_cases hz : gap j = 0
      · simp [hz]
      have h := (le_div_iff₀ (abs_pos.mpr hz)).mp (phaseBound_le_gap ħ t hz)
      unfold u
      linarith
    change F u ≤ _
    rcases le_total u (1 / U) with h | h
    · exact (hF hu ha.le h).trans (le_add_of_nonneg_right
        (intervalIntegral.integral_nonneg hab fun s hs => hg j s (ha.le.trans hs.1)))
    rw [hp (1 / U) u]
    refine add_le_add le_rfl (le_trans (le_of_eq ?_) (intervalIntegral.integral_mono_interval
      le_rfl h hub ?_ (hi j hj)))
    · refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le h] at hs
      exact (indicator_of_mem (show s ∈ {s : ℝ | |gap j| ≤ 1 / s} from
        (le_div_iff₀ (ha.trans_le hs.1)).mpr
          ((mul_le_mul_of_nonneg_left hs.2 (abs_nonneg _)).trans hd)) f).symm
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hg j s (ha.le.trans hs.1.le)
  refine (Finset.sum_le_sum layer).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← intervalIntegral.integral_finsetSum hi]
  refine add_le_add le_rfl (intervalIntegral.integral_mono_on hab ?_ ?_ ?_)
  · convert IntervalIntegrable.sum A hi using 1
    ext s
    rw [Finset.sum_apply]
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact ((continuousOn_const.mul (continuousOn_const.div continuousOn_id
      (fun s (hs : s ∈ Icc (1 / U) (t / ħ)) => (ha.trans_le hs.1).ne'))).add
      continuousOn_const).mul hf.continuousOn
  intro s hs
  have hs' := ha.trans_le hs.1
  have hr : 1 / s ∈ Icc (ħ / t) U := by
    constructor
    · simpa only [one_div_div] using one_div_le_one_div_of_le hs' hs.2
    · simpa only [one_div_div, div_one] using one_div_le_one_div_of_le ha hs.1
  simp only [g, indicator, mem_ofPred_eq]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hc _ hr) (hn _ hs'.le)

/-- **Sum of the phase bounds.** The term proportional to the slope C
of the counting estimate depends logarithmically on the ratio of radii.
The offset D allows a cluster of coincident energies at resonance. -/
theorem sum_phaseBound_le_of_count (A : Finset ι) (gap : ι → ℝ) {ħ t U C D : ℝ}
    (hħ : 0 < ħ) (ht : 0 < t) (hU : ħ / t ≤ U) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hc : ∀ r ∈ Icc (ħ / t) U, ((A.filter fun j => |gap j| ≤ r).card : ℝ) ≤ C * r + D) :
    ∑ j ∈ A, phaseBound ħ t (gap j) ≤
      2 * A.card / U + 2 * C * log (U / (ħ / t)) + 2 * D * (t / ħ) := by
  have hpos := (div_pos hħ ht).trans_le hU
  have ha : 0 < 1 / U := by positivity
  have hab : 1 / U ≤ t / ħ := by
    simpa only [one_div_div] using one_div_le_one_div_of_le (div_pos hħ ht) hU
  have hi : IntervalIntegrable (fun s : ℝ => C * (1 / s)) volume (1 / U) (t / ħ) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_const.mul (continuousOn_const.div continuousOn_id
      fun s hs => (ha.trans_le hs.1).ne')
  have h := sum_le_layers A gap hħ ht hU hc (fun s => 2 * s) (fun _ => 2)
    (fun _ _ _ _ h => mul_le_mul_of_nonneg_left h zero_le_two)
    continuous_const (fun _ _ => zero_le_two) (by
      intro a b
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring)
  simp only [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_add hi intervalIntegrable_const, intervalIntegral.integral_const_mul,
    integral_one_div_of_pos ha (div_pos ht hħ), intervalIntegral.integral_const, smul_eq_mul] at h
  have hl : C * log (t / ħ / (1 / U)) ≤ C * log (U / (ħ / t)) :=
    mul_le_mul_of_nonneg_left (le_of_eq (congrArg log (by field_simp))) hC
  linear_combination h + 2 * hl + 2 * mul_nonneg ha.le hD

/-- **Sum of the squared phase bounds.** Linear growth of the window
count gives a term linear in t. A constant contribution to the count
costs a term quadratic in t. -/
theorem sum_phaseBound_sq_le_of_count (A : Finset ι) (gap : ι → ℝ) {ħ t U C D : ℝ}
    (hħ : 0 < ħ) (ht : 0 < t) (hU : ħ / t ≤ U) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hc : ∀ r ∈ Icc (ħ / t) U, ((A.filter fun j => |gap j| ≤ r).card : ℝ) ≤ C * r + D) :
    ∑ j ∈ A, phaseBound ħ t (gap j) ^ 2 ≤
      4 * A.card / U ^ 2 + 8 * C * (t / ħ) + 4 * D * (t / ħ) ^ 2 := by
  have hpos := (div_pos hħ ht).trans_le hU
  have ha : 0 < 1 / U := by positivity
  have hab : 1 / U ≤ t / ħ := by
    simpa only [one_div_div] using one_div_le_one_div_of_le (div_pos hħ ht) hU
  have h := sum_le_layers A gap hħ ht hU hc (fun s => 4 * s ^ 2) (fun s => 8 * s)
    (fun _ ha _ _ h => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha h 2) (by norm_num))
    (by fun_prop) (fun _ h => by positivity) (by
      intro a b
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring)
  have he : (∫ s in (1 / U)..(t / ħ), (C * (1 / s) + D) * (8 * s)) =
      ∫ s in (1 / U)..(t / ħ), 8 * C + 8 * D * s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hab] at hs
    have hs' := ha.trans_le hs.1
    field_simp
  have hi : IntervalIntegrable (fun s : ℝ => 8 * D * s) volume (1 / U) (t / ħ) :=
    (by fun_prop : Continuous fun s : ℝ => 8 * D * s).intervalIntegrable _ _
  simp only [show ∀ x : ℝ, 4 * (x / 2) ^ 2 = x ^ 2 from fun x => by ring] at h
  rw [he, intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    integral_id] at h
  linear_combination h + 8 * mul_nonneg ha.le hC + 4 * mul_nonneg (sq_nonneg (1 / U)) hD

end PhyslibQuantumMechanics.Dynamics.Transitions
