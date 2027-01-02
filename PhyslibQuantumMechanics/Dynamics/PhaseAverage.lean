/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.PhaseInterference

/-!
# Phase weights from a rate bound

## Overview

The integrated phase for a transition of energy gap Δ is at most
the smaller of t/ħ and 2/|Δ|. At zero gap use t/ħ. A sum of these
bounds can overestimate the effect of a large group of modes close to
resonance. A bound on their total transition probability as a function
of time limits the number that can remain close.

For each gap the squared sinc stays at least 1/4 up to a time
proportional to its phase weight. Integrate the leading probability
divided by the square of time from r to t. The part before r costs
at most a constant times r per mode. If the sum of probabilities grows
at most linearly between r and t, the remaining cost is at most a
constant times log(t/r).

A complementary lower estimate uses the real part of the integrated
phase. For positive gaps the sign of this projection is fixed. The
projected contributions of many such modes can therefore add even
when their imaginary parts cancel.

## Key results

* `phaseBound_le_integral` recovers a phase weight from the line shape.
* `sum_phaseBound_le_of_rate` gives the logarithmic bound for a finite family.
* `neg_re_phaseIntegral_neg` computes the projection for a nonzero gap.
* `integral_neg_re_phaseIntegral_neg_ge` gives a lower bound for a positive gap.
* `integral_norm_sum_phaseIntegral_ge` includes all modes in the coherent sum,
  allowing a set of exceptional gaps of either sign.

## Hypotheses

Take ħ positive and real energy gaps. The rate bound uses unit squared
matrix elements for a finite family and is assumed throughout a time
interval with 0 < r ≤ t. The projection uses the phase at the negative
of the gap, as in free propagation back to the interaction. Its lower
estimate takes Δ positive with tΔ ≥ 2ħ.
-/

namespace PhyslibQuantumMechanics.Dynamics.Transitions

open Real Set MeasureTheory
open Complex (I)

variable {ħ t r Δ : ℝ}

private lemma line_integrable (hr : 0 < r) (hrt : r ≤ t) (ħ Δ : ℝ) :
    IntervalIntegrable (fun s => firstProbability ħ s Δ 1 / s ^ 2) volume r t := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hrt]
  refine ContinuousOn.div (f := fun s : ℝ => firstProbability ħ s Δ 1)
    (g := fun s : ℝ => s ^ 2) ?_ (by fun_prop) (fun s hs => pow_ne_zero 2 (hr.trans_le hs.1).ne')
  unfold firstProbability
  have hc : Continuous (fun s : ℝ => sinc (Δ * s / (2 * ħ))) :=
    continuous_sinc.comp (show Continuous (fun s : ℝ => Δ * s / (2 * ħ)) by fun_prop)
  exact ((by fun_prop : Continuous fun s : ℝ => 1 * (s / ħ) ^ 2).mul (hc.pow 2)).continuousOn

private lemma line_lower (hħ : 0 < ħ) {s : ℝ} (hs : 0 < s) (hd : |Δ| * s ≤ ħ) :
    1 / (4 * ħ ^ 2) ≤ firstProbability ħ s Δ 1 / s ^ 2 := by
  let x := Δ * s / (2 * ħ)
  have hx : |x| ≤ 1 / 2 := by
    unfold x
    rw [abs_div, abs_mul, abs_of_pos hs, abs_of_pos (by positivity : 0 < 2 * ħ),
      div_le_iff₀ (by positivity)]
    linarith
  have hcos := Real.cos_le_sinc (hx.trans_lt (by linarith [Real.two_le_pi]))
  have hsinc : 1 / 2 ≤ sinc x := by
    refine le_trans ?_ ((Real.one_sub_sq_div_two_le_cos).trans hcos)
    nlinarith [sq_abs x, pow_le_pow_left₀ (abs_nonneg x) hx 2]
  calc
    _ ≤ sinc x ^ 2 / ħ ^ 2 := by
      field_simp
      nlinarith
    _ = _ := by unfold firstProbability x; field_simp

/-- **A phase weight controlled by squared amplitudes.** The estimate
includes resonance. The interval before the first sampled time r is
paid for by the term 2r/ħ. -/
theorem phaseBound_le_integral (hħ : 0 < ħ) (hr : 0 < r) (hrt : r ≤ t) (Δ : ℝ) :
    phaseBound ħ t Δ ≤ 2 * r / ħ +
      8 * ħ * ∫ s in r..t, firstProbability ħ s Δ 1 / s ^ 2 := by
  let u := ħ * phaseBound ħ t Δ / 2
  have hut : u ≤ t := by
    have hp := (le_div_iff₀ hħ).mp (phaseBound_le_time ħ t Δ)
    unfold u
    nlinarith
  have hdu : |Δ| * u ≤ ħ := by
    by_cases hz : Δ = 0
    · simpa [hz] using hħ.le
    have hp := (le_div_iff₀ (abs_pos.mpr hz)).mp (phaseBound_le_gap ħ t hz)
    unfold u
    nlinarith [mul_le_mul_of_nonneg_left hp hħ.le]
  have hi : (u - r) * (1 / (4 * ħ ^ 2)) ≤
      ∫ s in r..t, firstProbability ħ s Δ 1 / s ^ 2 := by
    by_cases hru : r ≤ u
    · rw [← smul_eq_mul, ← intervalIntegral.integral_const]
      refine (intervalIntegral.integral_mono_on hru intervalIntegrable_const
        (line_integrable hr hru ħ Δ) fun s hs =>
          line_lower hħ (hr.trans_le hs.1)
            ((mul_le_mul_of_nonneg_left hs.2 (abs_nonneg _)).trans hdu)).trans ?_
      exact intervalIntegral.integral_mono_interval le_rfl hru hut
        (ae_of_all _ fun s => by simp only [Pi.zero_apply, firstProbability]; positivity)
        (line_integrable hr hrt ħ Δ)
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hru)) (by positivity)).trans
        (intervalIntegral.integral_nonneg hrt fun s _ => by unfold firstProbability; positivity)
  grw [← hi]
  unfold u
  apply le_of_eq
  field_simp
  ring

/-- **A sum of phase weights from a rate bound.** If the sum of
leading probabilities with unit matrix element is at most M times
the observation time throughout [r,t], the cost beyond time r is
at most 8ħM log(t/r). No separation of the gaps is assumed. -/
theorem sum_phaseBound_le_of_rate {ι : Type*} (A : Finset ι) (gap : ι → ℝ)
    (hħ : 0 < ħ) (hr : 0 < r) (hrt : r ≤ t) {M : ℝ}
    (hM : ∀ s ∈ Icc r t, ∑ j ∈ A, firstProbability ħ s (gap j) 1 ≤ M * s) :
    ∑ j ∈ A, phaseBound ħ t (gap j) ≤
      A.card * (2 * r / ħ) + 8 * ħ * (M * Real.log (t / r)) := by
  have hi (j : ι) (_ : j ∈ A) := line_integrable hr hrt ħ (gap j)
  have hc : IntervalIntegrable (fun s : ℝ => M * (1 / s)) volume r t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hrt]
    exact continuousOn_const.mul (continuousOn_const.div continuousOn_id
      fun s hs => (hr.trans_le hs.1).ne')
  refine (Finset.sum_le_sum fun j _ => phaseBound_le_integral hħ hr hrt (gap j)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    ← intervalIntegral.integral_finsetSum hi, ← integral_one_div_of_pos hr (hr.trans_le hrt),
    ← intervalIntegral.integral_const_mul M]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine intervalIntegral.integral_mono_on hrt ?_ hc ?_
  · convert IntervalIntegrable.sum A hi using 1
    ext s
    rw [Finset.sum_apply]
  intro s hs
  have hs' := hr.trans_le hs.1
  rw [← Finset.sum_div]
  exact (div_le_div_of_nonneg_right (hM s hs) (sq_nonneg s)).trans_eq (by field_simp)

/-- **Real projection of the return phase.** For a positive excitation
energy Δ the negative real part is nonnegative at every time. -/
theorem neg_re_phaseIntegral_neg (hħ : 0 < ħ) (t : ℝ) (hΔ : Δ ≠ 0) :
    -(phaseIntegral ħ t (-Δ)).re = (1 - Real.cos (Δ / ħ * t)) / Δ := by
  have hw : I * (((-Δ / ħ : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero (neg_ne_zero.mpr hΔ) hħ.ne'))
  have he : phaseIntegral ħ t (-Δ) =
      (Complex.exp (((-(Δ / ħ * t) : ℝ) : ℂ) * I) - 1) / Δ := by
    rw [phaseIntegral, integral_exp_mul_complex hw]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [show I * (((-Δ / ħ : ℝ) : ℂ)) * t = (((-(Δ / ħ * t) : ℝ) : ℂ) * I) by push_cast; ring]
    have hne := Complex.ofReal_ne_zero.mpr hħ.ne'
    push_cast
    field_simp
  rw [he, Complex.div_ofReal_re, Complex.sub_re, Complex.exp_ofReal_mul_I_re,
    Complex.one_re, Real.cos_neg]
  ring

/-- **Projection after time averaging.** Each positive gap with
tΔ ≥ 2ħ contributes at least t/(2Δ) to the integrated projection. -/
theorem integral_neg_re_phaseIntegral_neg_ge (hħ : 0 < ħ) (hΔ : 0 < Δ)
    (h : 2 * ħ ≤ t * Δ) :
    t / (2 * Δ) ≤ ∫ s in (0 : ℝ)..t, -(phaseIntegral ħ s (-Δ)).re := by
  have hi : IntervalIntegrable (fun s : ℝ => Real.cos (Δ / ħ * s)) volume 0 t :=
    (by fun_prop : Continuous fun s : ℝ => Real.cos (Δ / ħ * s)).intervalIntegrable _ _
  simp_rw [neg_re_phaseIntegral_neg hħ _ hΔ.ne']
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
    intervalIntegral.integral_comp_mul_left Real.cos (div_pos hΔ hħ).ne', integral_cos,
    mul_zero, Real.sin_zero, sub_zero, smul_eq_mul, inv_div]
  have hsin := mul_le_of_le_one_right (div_pos hħ hΔ).le (Real.sin_le_one (Δ / ħ * t))
  have hd : ħ / Δ ≤ t / 2 := by rw [div_le_div_iff₀ hΔ zero_lt_two]; linarith
  rw [div_le_div_iff₀ (by positivity) hΔ]
  nlinarith [mul_le_mul_of_nonneg_right (hsin.trans hd) hΔ.le]

/-- **A group of positive gaps in a coherent sum.** Outside the
exceptional set N all gaps are positive. Each mode in B contributes at
least t/(2Δ) to the integrated projection. The other positive gaps
cannot decrease this projection. The weights on N bound the possible
loss even when its gaps have either sign. -/
theorem integral_norm_sum_phaseIntegral_ge {ι : Type*} [DecidableEq ι]
    {A N B : Finset ι} (gap : ι → ℝ) (hħ : 0 < ħ) (ht : 0 ≤ t)
    (hB : B ⊆ A \ N) (hp : ∀ j ∈ A \ N, 0 < gap j)
    (hlarge : ∀ j ∈ B, 2 * ħ ≤ t * gap j) :
    ∑ j ∈ B, t / (2 * gap j) ≤
      (∫ s in (0 : ℝ)..t, ‖∑ j ∈ A, phaseIntegral ħ s (-gap j)‖) +
        t * ∑ j ∈ A ∩ N, phaseBound ħ (t / 2) (gap j) := by
  let f := fun j s => phaseIntegral ħ s (-gap j)
  let p := fun j s => -(f j s).re
  have hc (j) : Continuous (f j) := continuous_phaseIntegral _ _
  have hr (j) : Continuous (p j) := (Complex.continuous_re.comp (hc j)).neg
  have hu : ∑ j ∈ B, t / (2 * gap j) ≤
      ∑ j ∈ A \ N, ∫ s in (0 : ℝ)..t, p j s := by
    refine (Finset.sum_le_sum fun j hj =>
      integral_neg_re_phaseIntegral_neg_ge hħ (hp j (hB hj)) (hlarge j hj)).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg hB fun j hj _ => ?_
    apply intervalIntegral.integral_nonneg ht
    intro s _
    rw [neg_re_phaseIntegral_neg hħ _ (hp j hj).ne']
    exact div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (hp j hj).le
  have hs : (∑ j ∈ A, ∫ s in (0 : ℝ)..t, p j s) ≤
      ∫ s in (0 : ℝ)..t, ‖∑ j ∈ A, f j s‖ := by
    rw [← intervalIntegral.integral_finsetSum (fun j _ => (hr j).intervalIntegrable _ _)]
    refine intervalIntegral.integral_mono_on ht
      ((continuous_finsetSum A (fun j _ => hr j)).intervalIntegrable _ _)
      ((continuous_finsetSum A (fun j _ => hc j)).norm.intervalIntegrable _ _) ?_
    intro s _
    simp only [p, Finset.sum_neg_distrib, ← Complex.re_sum]
    exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have hn : -(t * ∑ j ∈ A ∩ N, phaseBound ħ (t / 2) (gap j)) ≤
      ∑ j ∈ A ∩ N, ∫ s in (0 : ℝ)..t, p j s := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hm := integral_norm_phaseIntegral_le hħ ht (-gap j)
    rw [phaseBound_neg] at hm
    refine (neg_le_neg hm).trans ?_
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_mono_on ht ((hc j).norm.neg.intervalIntegrable _ _)
      ((hr j).intervalIntegrable _ _) (fun s _ => neg_le_neg (Complex.re_le_norm (f j s)))
  rw [← Finset.sum_inter_add_sum_sdiff A N] at hs
  exact sub_le_iff_le_add.mp (by rw [sub_eq_neg_add]; exact (add_le_add hn hu).trans hs)

end PhyslibQuantumMechanics.Dynamics.Transitions
