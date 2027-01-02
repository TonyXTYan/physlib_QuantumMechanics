/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.PhaseInterference

/-!
# Differences of integrated phases

## Overview

In a transition through an intermediate mode, the outer time integral
compares the free and perturbed energies. Write φ(x) for the integral
of the phase at gap −x, including the factor −i/ħ. Multiplication by
x gives the phase at the endpoint minus one. Subtracting two such
identities exposes the oscillation at the difference of the gaps.

The resulting bound on φ(y) − φ(x) has an explicit factor |y − x|.
The other factors account for the three gaps y, x and y − x. Each
can be bounded by time divided by ħ, even at exact resonance.

## Key results

* `mul_phaseIntegral_neg` gives the endpoint identity without dividing
  by the energy gap.
* `norm_phaseIntegral_sub_le_half` bounds the difference using the
  three phase bounds, with a factor of one half.

## Hypotheses

Both gaps are real. The estimate takes positive ħ and nonnegative time.
It includes repeated gaps and gaps of either sign.
-/

namespace PhyslibQuantumMechanics.Dynamics.Transitions

open Complex (I)
open MeasureTheory

/-- Multiplying an integrated return phase by the gap gives the change
in phase over the observation interval. This holds at zero gap too. -/
theorem mul_phaseIntegral_neg (ħ t Δ : ℝ) :
    (Δ : ℂ) * phaseIntegral ħ t (-Δ) =
      Complex.exp (I * (((-Δ / ħ : ℝ) : ℂ)) * t) - 1 := by
  by_cases hz : Δ = 0
  · simp [hz]
  by_cases hħ : ħ = 0
  · simp [hħ, phaseIntegral]
  have hw : I * (((-Δ / ħ : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero (neg_ne_zero.mpr hz) hħ))
  rw [phaseIntegral, integral_exp_mul_complex hw, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    ← mul_assoc, show (Δ : ℂ) * -(I / ħ) = I * (((-Δ / ħ : ℝ) : ℂ)) by push_cast; ring,
    mul_div_cancel₀ _ hw]

private lemma norm_exp_sub (ħ t y x : ℝ) :
    ‖Complex.exp (I * (((-y / ħ : ℝ) : ℂ)) * t) -
      Complex.exp (I * (((-x / ħ : ℝ) : ℂ)) * t)‖ =
      |y - x| * ‖phaseIntegral ħ t (-(y - x))‖ := by
  have he : Complex.exp (I * (((-y / ħ : ℝ) : ℂ)) * t) =
      Complex.exp (I * (((-x / ħ : ℝ) : ℂ)) * t) *
        Complex.exp (I * (((-(y - x) / ħ : ℝ) : ℂ)) * t) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he, ← mul_sub_one, ← mul_phaseIntegral_neg, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  simp

variable {ħ t : ℝ}

private lemma norm_phase_return_le (hħ : 0 < ħ) (ht : 0 ≤ t) (x : ℝ) :
    ‖phaseIntegral ħ t (-x)‖ ≤ phaseBound ħ t x := by
  simpa only [phaseBound_neg] using norm_phaseIntegral_le hħ ⟨ht, le_rfl⟩ (-x)

private lemma phase_sub_time (hħ : 0 < ħ) (ht : 0 ≤ t) (y x : ℝ) :
    ‖phaseIntegral ħ t (-y) - phaseIntegral ħ t (-x)‖ ≤
      |y - x| * (t / ħ) * (t / ħ) / 2 := by
  have hi (a : ℝ) : IntervalIntegrable (fun s : ℝ =>
      Complex.exp (I * (((-a / ħ : ℝ) : ℂ)) * s)) volume 0 t :=
    (by fun_prop : Continuous fun s : ℝ =>
      Complex.exp (I * (((-a / ħ : ℝ) : ℂ)) * s)).intervalIntegrable _ _
  rw [phaseIntegral, phaseIntegral, ← mul_sub, ← intervalIntegral.integral_sub (hi y) (hi x),
    norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hħ]
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (g := fun s =>
      |y - x| * ‖phaseIntegral ħ s (-(y - x))‖) ht
    (ae_of_all _ fun s _ => (norm_exp_sub ħ s y x).le)
    ((continuous_const.mul (continuous_phaseIntegral _ _).norm).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h
  have hu := (integral_norm_phaseIntegral_le hħ ht (-(y - x))).trans
    (mul_le_mul_of_nonneg_left (phaseBound_le_time _ _ _) ht)
  refine (mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_left hu (abs_nonneg _))) (by positivity : 0 ≤ 1 / ħ)).trans_eq ?_
  ring

private lemma phase_sub_gap (hħ : 0 < ħ) (ht : 0 ≤ t) (y x : ℝ) :
    |y| * ‖phaseIntegral ħ t (-y) - phaseIntegral ħ t (-x)‖ ≤
      |y - x| * (phaseBound ħ t x + phaseBound ħ t (y - x)) := by
  have he : (y : ℂ) * (phaseIntegral ħ t (-y) - phaseIntegral ħ t (-x)) =
      (y : ℂ) * phaseIntegral ħ t (-y) - (x : ℂ) * phaseIntegral ħ t (-x) -
      ((y - x : ℝ) : ℂ) * phaseIntegral ħ t (-x) := by push_cast; ring
  rw [← Real.norm_eq_abs y, ← Complex.norm_real, ← norm_mul, he, mul_phaseIntegral_neg,
    mul_phaseIntegral_neg, sub_sub_sub_cancel_right]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_exp_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_add, add_comm]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (norm_phase_return_le hħ ht _) (norm_phase_return_le hħ ht _)) (abs_nonneg _)

private lemma time_or_gap (ħ t z : ℝ) :
    phaseBound ħ t z = t / ħ ∨ |z| * phaseBound ħ t z = 2 := by
  by_cases hz : z = 0
  · exact Or.inl (by simp [hz])
  rw [phaseBound, ite_eq_right hz]
  rcases le_total (t / ħ) (2 / |z|) with h | h
  · exact Or.inl (min_eq_left h)
  · exact Or.inr (by rw [min_eq_right h, mul_div_cancel₀ _ (abs_ne_zero.mpr hz)])

/-- **Bound for the divided difference.** The factor |y − x| is kept
on the right so that the estimate still applies when the gaps coincide.
Each phase bound retains the inverse-gap decay away from resonance. -/
theorem norm_phaseIntegral_sub_le_half (hħ : 0 < ħ) (ht : 0 ≤ t) (y x : ℝ) :
    ‖phaseIntegral ħ t (-y) - phaseIntegral ħ t (-x)‖ ≤
      |y - x| * (phaseBound ħ t y * (phaseBound ħ t x + phaseBound ħ t (y - x))) / 2 := by
  have hpx := phaseBound_nonneg hħ ht x
  have hpy := phaseBound_nonneg hħ ht y
  rcases time_or_gap ħ t y with hy | hy
  · rw [hy]
    rcases time_or_gap ħ t (y - x) with hd | hd
    · rw [hd, ← mul_assoc |y - x|]
      exact (phase_sub_time hħ ht y x).trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hpx) (by positivity)) zero_le_two)
    refine ((norm_sub_le _ _).trans
      (add_le_add (norm_phase_return_le hħ ht y) (norm_phase_return_le hħ ht x))).trans ?_
    have hd' : 2 ≤ |y - x| * (t / ħ) :=
      hd.ge.trans (mul_le_mul_of_nonneg_left (phaseBound_le_time _ _ _) (abs_nonneg _))
    rw [hy, le_div_iff₀ zero_lt_two]
    calc
      _ = (t / ħ) * 2 + 2 * phaseBound ħ t x := by ring
      _ ≤ (t / ħ) * (|y - x| * phaseBound ħ t (y - x)) + |y - x| * (t / ħ) * phaseBound ħ t x :=
        add_le_add (by rw [hd]) (mul_le_mul_of_nonneg_right hd' hpx)
      _ = _ := by ring
  · rw [le_div_iff₀ zero_lt_two]
    calc
      _ = |y| * ‖phaseIntegral ħ t (-y) - phaseIntegral ħ t (-x)‖ * phaseBound ħ t y := by
        rw [mul_right_comm, hy, mul_comm]
      _ ≤ |y - x| * (phaseBound ħ t x + phaseBound ħ t (y - x)) * phaseBound ħ t y :=
        mul_le_mul_of_nonneg_right (phase_sub_gap hħ ht y x) hpy
      _ = _ := by ring

end PhyslibQuantumMechanics.Dynamics.Transitions
