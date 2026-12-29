/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.OscillatoryRemainder

/-!
# A resolvent estimate for a finite family of modes

## Overview

A rank-one perturbation couples free modes through one scalar amplitude.
Suppose bⱼ are the components of a perturbed eigenstate, with sum u,
and that (y − Δⱼ)bⱼ = aⱼu. Here y is the perturbed energy gap, Δⱼ is
a free gap and aⱼ describes the coupling to mode j.

At time t the imaginary shift iħ/t in the free resolvent keeps every
denominator away from zero. Summing the component equations relates
the resolvent at the perturbed gap to a weighted sum over the free gaps.
When the weighted coupling is small, the latter controls the amplitude
even if y is unknown.

## Key results

* `norm_modeResolvent_le` compares the free resolvent to the phase bound.
* `modeResolvent_sum_eq` gives the exact identity for the sum.
* `phaseBound_mul_norm_le_resolvent` bounds the weighted amplitude at the
  perturbed gap by six times the norm of the free resolvent sum.

## Hypotheses

Time and ħ are positive. The family is finite, the energy gaps are real
and the amplitudes and couplings may be complex. The bound assumes
that the sum of the coupling magnitudes weighted by the free phase
bounds is at most one half. The identity requires no smallness assumption.
-/

namespace PhyslibQuantumMechanics.Dynamics.Transitions

open Complex (I)

/-- Resolvent of a single mode with energy resolution ħ/t. -/
noncomputable def modeResolvent (ħ t x : ℝ) : ℂ :=
  ((x : ℂ) + I * ((ħ / t : ℝ) : ℂ))⁻¹

variable {ħ t : ℝ}

private lemma shift_le_norm (hħ : 0 < ħ) (ht : 0 < t) (x : ℝ) :
    ħ / t ≤ ‖(x : ℂ) + I * ((ħ / t : ℝ) : ℂ)‖ := by
  simpa [abs_of_pos (div_pos hħ ht)] using
    Complex.abs_im_le_norm ((x : ℂ) + I * ((ħ / t : ℝ) : ℂ))

/-- The imaginary shift bounds the resolvent by t/ħ. The real gap
also bounds it by the inverse gap magnitude away from resonance. -/
theorem norm_modeResolvent_le (hħ : 0 < ħ) (ht : 0 < t) (x : ℝ) :
    ‖modeResolvent ħ t x‖ ≤ phaseBound ħ t x := by
  have htime := inv_anti₀ (div_pos hħ ht) (shift_le_norm hħ ht x)
  rw [inv_div] at htime
  rw [modeResolvent, norm_inv, phaseBound]
  split
  · exact htime
  · rename_i hx
    have hgap : |x| ≤ ‖(x : ℂ) + I * ((ħ / t : ℝ) : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm ((x : ℂ) + I * ((ħ / t : ℝ) : ℂ))
    refine le_min htime ((inv_anti₀ (abs_pos.mpr hx) hgap).trans ?_)
    rw [← one_div]
    exact div_le_div_of_nonneg_right one_le_two (abs_nonneg _)

private lemma phaseBound_mul_norm_shift_le (hħ : 0 < ħ) (ht : 0 < t) (x : ℝ) :
    phaseBound ħ t x * ‖(x : ℂ) + I * ((ħ / t : ℝ) : ℂ)‖ ≤ 3 := by
  have htime : phaseBound ħ t x * (ħ / t) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (phaseBound_le_time _ _ _) (div_pos hħ ht).le).trans_eq ?_
    field_simp
  have hgap : phaseBound ħ t x * |x| ≤ 2 := by
    by_cases hx : x = 0
    · simp [hx]
    exact (le_div_iff₀ (abs_pos.mpr hx)).mp (phaseBound_le_gap _ _ hx)
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (phaseBound_nonneg hħ ht.le x)).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos hħ ht), mul_add]
  exact (add_le_add hgap htime).trans_eq (by norm_num)

variable {ι : Type*} [Fintype ι] {b a : ι → ℂ} {Δ : ι → ℝ} {y : ℝ} {u : ℂ}

/-- **Resolvent identity for a common amplitude.** Multiply each
component equation by its free resolvent and sum. The complex
couplings enter through one scalar factor on the left. -/
theorem modeResolvent_sum_eq (hħ : 0 < ħ) (ht : 0 < t) (hsum : u = ∑ j, b j)
    (hshift : ∀ j, ((y : ℂ) - (Δ j : ℂ)) * b j = a j * u) :
    (1 + ∑ j, modeResolvent ħ t (Δ j) * a j) * u =
      ((y : ℂ) + I * ((ħ / t : ℝ) : ℂ)) * ∑ j, modeResolvent ħ t (Δ j) * b j := by
  have h (j : ι) :
      ((y : ℂ) + I * ((ħ / t : ℝ) : ℂ)) * (modeResolvent ħ t (Δ j) * b j) =
        b j + modeResolvent ħ t (Δ j) * a j * u := by
    have hi : ((Δ j : ℂ) + I * ((ħ / t : ℝ) : ℂ)) * modeResolvent ħ t (Δ j) = 1 :=
      mul_inv_cancel₀ (norm_pos_iff.mp ((div_pos hħ ht).trans_le (shift_le_norm hħ ht _)))
    calc
      _ = ((Δ j : ℂ) + I * ((ħ / t : ℝ) : ℂ)) * modeResolvent ħ t (Δ j) * b j +
          modeResolvent ħ t (Δ j) * (((y : ℂ) - (Δ j : ℂ)) * b j) := by ring
      _ = _ := by rw [hi, one_mul, hshift, mul_assoc]
  rw [Finset.mul_sum]
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← hsum, add_mul, one_mul]

/-- **Control of the amplitude at the perturbed gap.** Under the
weighted coupling condition the factor on the left of the resolvent
identity has norm at least one half. This gives a bound independent
of the location of y relative to the free gaps. -/
theorem phaseBound_mul_norm_le_resolvent (hħ : 0 < ħ) (ht : 0 < t) (hsum : u = ∑ j, b j)
    (hshift : ∀ j, ((y : ℂ) - (Δ j : ℂ)) * b j = a j * u)
    (hsmall : ∑ j, ‖a j‖ * phaseBound ħ t (Δ j) ≤ 1 / 2) :
    phaseBound ħ t y * ‖u‖ ≤ 6 * ‖∑ j, modeResolvent ħ t (Δ j) * b j‖ := by
  let A := ∑ j, modeResolvent ħ t (Δ j) * a j
  have hA : ‖A‖ ≤ 1 / 2 := by
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum ?_) hsmall)
    intro j _
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_modeResolvent_le hħ ht _) (norm_nonneg _)
  have hlo : 1 / 2 ≤ ‖1 + A‖ := by
    have h := norm_sub_le (1 + A) A
    rw [add_sub_cancel_right, norm_one] at h
    linarith
  have he := congrArg norm (modeResolvent_sum_eq hħ ht hsum hshift)
  rw [norm_mul, norm_mul] at he
  calc
    _ = 2 * phaseBound ħ t y * (1 / 2 * ‖u‖) := by ring
    _ ≤ 2 * phaseBound ħ t y * (‖1 + A‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlo (norm_nonneg _))
        (mul_nonneg zero_le_two (phaseBound_nonneg hħ ht.le _))
    _ = 2 * (phaseBound ħ t y * ‖(y : ℂ) + I * ((ħ / t : ℝ) : ℂ)‖) *
        ‖∑ j, modeResolvent ħ t (Δ j) * b j‖ := by unfold A; rw [he]; ring
    _ ≤ 2 * 3 * ‖∑ j, modeResolvent ħ t (Δ j) * b j‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (phaseBound_mul_norm_shift_le hħ ht _) zero_le_two)
        (norm_nonneg _)
    _ = _ := by norm_num

end PhyslibQuantumMechanics.Dynamics.Transitions
