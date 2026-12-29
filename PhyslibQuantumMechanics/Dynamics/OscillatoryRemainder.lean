/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.IncomingState

/-!
# Cancellation in the first Dyson correction

## Overview

Suppose a constant perturbation V sends a free eigenstate x to a finite
sum of free eigenvectors wⱼ. In the interaction picture each term oscillates
at the frequency given by its energy difference Δⱼ from x divided by ħ.
The first Dyson correction integrates these phases before the perturbation
acts again. At nonzero gap the integrated coefficient has norm bounded
by both t/ħ and 2/|Δⱼ|. At resonance the time bound remains valid.

Using the first correction as part of a trial state, we bound the error
by the integral of the residual. Its estimate involves the individual
norms ‖Vwⱼ‖, allowing for different strengths of coupling in each mode.
Integrating the time bound gives the weight t/(2ħ) after averaging
over the observation interval. At a nonzero gap one can use the smaller
of this weight and the inverse-gap bound.

## Key results

* `phaseBound` gives an envelope valid throughout the observation interval.
* `integral_phaseBound_le` bounds its average by its value at the midpoint.
* `firstTerm_modes` resolves the first Dyson correction into free eigenvectors.
* `interaction_error_modes_le` bounds the error by a weighted sum over modes.
* `transition_error_modes_le` bounds the error in the squared sinc formula.

## Hypotheses

Take bounded self-adjoint H₀ and V on a complex Hilbert space, positive ħ
and nonnegative observation time. The initial state and the summands of Vx
satisfy the free eigenvalue equations with real energies. The summands
can be zero, need not be orthogonal and may have repeated energies.
The transition estimate takes an orthogonal unit final eigenstate. The
usual probability interpretation assumes a unit initial state.
-/

namespace PhyslibQuantumMechanics.Dynamics.Transitions

open Complex (I)
open Set
open scoped InnerProductSpace Real
noncomputable section

/-- Uniform bound up to time t on the coefficient of a mode of gap Δ.
The value at zero gap includes the full resonant growth. -/
def phaseBound (ħ t Δ : ℝ) : ℝ :=
  if Δ = 0 then t / ħ else min (t / ħ) (2 / |Δ|)

/-- At resonance the phase is constant. -/
@[simp] theorem phaseBound_zero (ħ t : ℝ) : phaseBound ħ t 0 = t / ħ := by
  simp [phaseBound]

/-- The time bound applies at all gaps. -/
theorem phaseBound_le_time (ħ t Δ : ℝ) : phaseBound ħ t Δ ≤ t / ħ := by
  unfold phaseBound
  split
  · exact le_rfl
  · exact min_le_left _ _

/-- The inverse gap gives a time-independent bound away from resonance. -/
theorem phaseBound_le_gap (ħ t : ℝ) {Δ : ℝ} (hΔ : Δ ≠ 0) :
    phaseBound ħ t Δ ≤ 2 / |Δ| := by
  rw [phaseBound, ite_eq_right hΔ]
  exact min_le_right _ _

variable {ħ t s : ℝ}

/-- Both bounds are nonnegative for nonnegative times and positive ħ. -/
theorem phaseBound_nonneg (hħ : 0 < ħ) (ht : 0 ≤ t) (Δ : ℝ) : 0 ≤ phaseBound ħ t Δ := by
  unfold phaseBound
  split <;> positivity

/-- For a fixed gap the envelope varies continuously in time. -/
theorem continuous_phaseBound (ħ Δ : ℝ) : Continuous fun s => phaseBound ħ s Δ := by
  by_cases h : Δ = 0
  · simp only [h, phaseBound_zero]
    fun_prop
  · simp only [phaseBound, ite_eq_right h]
    exact (continuous_id.div_const ħ).min continuous_const

/-- **Integrated phase bound.** The mean weight on the interval is at
most the midpoint value. The time bound averages to t/(2ħ) while the
inverse-gap bound stays constant. -/
theorem integral_phaseBound_le (ħ : ℝ) (ht : 0 ≤ t) (Δ : ℝ) :
    (∫ s in (0 : ℝ)..t, phaseBound ħ s Δ) ≤ t * phaseBound ħ (t / 2) Δ := by
  have h := (continuous_phaseBound ħ Δ).intervalIntegrable (μ := MeasureTheory.volume) 0 t
  have htime : (∫ s in (0 : ℝ)..t, phaseBound ħ s Δ) ≤ t * (t / 2 / ħ) := by
    refine (intervalIntegral.integral_mono_on ht h ((continuous_id.div_const ħ).intervalIntegrable _ _)
      (fun s _ => phaseBound_le_time ħ s Δ)).trans_eq ?_
    simp only [intervalIntegral.integral_div, id_eq, integral_id]
    ring
  by_cases hg : Δ = 0
  · simpa only [hg, phaseBound_zero] using htime
  · rw [show phaseBound ħ (t / 2) Δ = min (t / 2 / ħ) (2 / |Δ|) from ite_eq_right hg,
      mul_min_of_nonneg _ _ ht]
    refine le_min htime ?_
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
      intervalIntegral.integral_mono_on ht h (continuous_const.intervalIntegrable _ _)
        (fun s _ => phaseBound_le_gap ħ s hg)

/-- The scalar multiplying a free eigenvector of energy gap Δ in the
first Dyson correction, including the factor −i/ħ from the generator. -/
def phaseIntegral (ħ t Δ : ℝ) : ℂ :=
  -(I / ħ) * ∫ u in (0 : ℝ)..t, Complex.exp (I * ((Δ / ħ : ℝ) : ℂ) * u)

/-- The absolute sinc envelope of the integrated phase. -/
theorem norm_phaseIntegral (hħ : 0 < ħ) (ht : 0 ≤ t) (Δ : ℝ) :
    ‖phaseIntegral ħ t Δ‖ = t / ħ * |Real.sinc (Δ * t / (2 * ħ))| := by
  rw [phaseIntegral, integral_phase, norm_mul, norm_neg, norm_div, Complex.norm_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hħ, norm_mul, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht,
    show Δ / ħ * t / 2 = Δ * t / (2 * ħ) by ring]
  ring

/-- **Uniform cancellation at nonzero gap.** The estimate holds at every
intermediate time s, including zero, and also covers a vanishing gap. -/
theorem norm_phaseIntegral_le (hħ : 0 < ħ) (hs : s ∈ Icc 0 t) (Δ : ℝ) :
    ‖phaseIntegral ħ s Δ‖ ≤ phaseBound ħ t Δ := by
  rw [norm_phaseIntegral hħ hs.1, phaseBound]
  have htime : s / ħ * |Real.sinc (Δ * s / (2 * ħ))| ≤ t / ħ :=
    (mul_le_of_le_one_right (div_nonneg hs.1 hħ.le) (Real.abs_sinc_le_one _)).trans
      (div_le_div_of_nonneg_right hs.2 hħ.le)
  split
  · exact htime
  · rename_i hg
    refine le_min htime ((le_div_iff₀ (abs_pos.mpr hg)).mpr ?_)
    let u := Δ * s / (2 * ħ)
    have he : u * Real.sinc u = Real.sin u := by
      by_cases hu : u = 0
      · simp [hu]
      · rw [Real.sinc_of_ne_zero hu, mul_div_cancel₀ _ hu]
    have h := Real.abs_sin_le_one u
    rw [← he, abs_mul] at h
    calc
      _ = 2 * (|u| * |Real.sinc u|) := by
        unfold u
        rw [abs_div, abs_mul Δ, abs_of_nonneg hs.1, abs_of_pos (by positivity : 0 < 2 * ħ)]
        ring
      _ ≤ 2 := by linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {H₀ V : E →L[ℂ] E} {x : E} {e : ℝ} {ι : Type*} [Fintype ι]
  {w : ι → E} {energy : ι → ℝ}

/-- **First correction resolved by energy gap.** Decomposing Vx into
free eigenvectors yields one integrated phase for each summand. -/
theorem firstTerm_modes (hx : H₀ x = (e : ℂ) • x)
    (hw : ∀ j, H₀ (w j) = (energy j : ℂ) • w j) (hsum : V x = ∑ j, w j) (ħ t : ℝ) :
    Dyson.term ħ (heisenberg ħ H₀ V) x 1 t =
      ∑ j, phaseIntegral ħ t (energy j - e) • w j := by
  let f := fun j (s : ℝ) =>
    (-(I / ħ) * Complex.exp (I * (((energy j - e) / ħ : ℝ) : ℂ) * s)) • w j
  have he (s : ℝ) : gen ħ (heisenberg ħ H₀ V s) x = ∑ j, f j s := by
    rw [gen, smul_apply, heisenberg, clm_mul_apply, clm_mul_apply,
      evol_apply_eigenvector ħ H₀ hx, ContinuousLinearMap.map_smul,
      ContinuousLinearMap.map_smul, hsum, map_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold f
    rw [evol_apply_eigenvector ħ H₀ (hw j), smul_smul, smul_smul, mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  have hc (j : ι) : Continuous (f j) := by unfold f; fun_prop
  rw [Dyson.term_succ]
  simp_rw [Dyson.term_zero, he]
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hc j).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold f
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul, phaseIntegral]

/-- **Second application of the perturbation.** At any intermediate
time the bound retains the oscillatory cancellation in each mode before
estimating the norm of V applied to it. -/
theorem firstTerm_residual_le (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀)
    (hx : H₀ x = (e : ℂ) • x) (hw : ∀ j, H₀ (w j) = (energy j : ℂ) • w j)
    (hsum : V x = ∑ j, w j) (hs : s ∈ Icc 0 t) :
    ‖heisenberg ħ H₀ V s (Dyson.term ħ (heisenberg ħ H₀ V) x 1 s)‖ ≤
      ∑ j, phaseBound ħ t (energy j - e) * ‖V (w j)‖ := by
  rw [firstTerm_modes hx hw hsum, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [ContinuousLinearMap.map_smul, norm_smul, norm_heisenberg_apply_eigen hH (hw j)]
  exact mul_le_mul_of_nonneg_right (norm_phaseIntegral_le hħ hs _) (norm_nonneg _)

/-- **Dyson remainder with energy gaps.** For any finite decomposition
of Vx into free eigenvectors, the error after the first correction is
bounded by t/ħ times a sum of norms weighted by the mean phase bounds.
Each nonzero gap Δ permits a weight at most 2/|Δ|, independently of
time. A resonant term uses the weight t/(2ħ). -/
theorem interaction_error_modes_le (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (hx : H₀ x = (e : ℂ) • x)
    (hw : ∀ j, H₀ (w j) = (energy j : ℂ) • w j) (hsum : V x = ∑ j, w j)
    (ht : 0 ≤ t) :
    ‖interaction ħ H₀ V x t - (x + Dyson.term ħ (heisenberg ħ H₀ V) x 1 t)‖ ≤
      t / ħ * ∑ j, phaseBound ħ (t / 2) (energy j - e) * ‖V (w j)‖ := by
  have hc := continuous_heisenberg ħ H₀ V
  have h := Stability.first_remainder_le_integral hħ ht hc
    (isSelfAdjoint_heisenberg hH hV ħ) (hasDerivAt_interaction ħ H₀ V x)
  rw [interaction_zero] at h
  refine h.trans ?_
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hħ.le
  have hd := (hc.clm_apply (Dyson.continuous_term hc ħ x 1)).norm
  let f := fun j (s : ℝ) => phaseBound ħ s (energy j - e) * ‖V (w j)‖
  have hf (j : ι) : Continuous (f j) := (continuous_phaseBound ħ _).mul continuous_const
  have hs := continuous_finsetSum Finset.univ (fun j _ => hf j)
  refine (intervalIntegral.integral_mono_on ht (hd.intervalIntegrable _ _)
    (hs.intervalIntegrable _ _) (fun s hs =>
      firstTerm_residual_le hħ hH hx hw hsum ⟨hs.1, le_rfl⟩)).trans ?_
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hf j).intervalIntegrable _ _),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold f
  rw [intervalIntegral.integral_mul_const, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (integral_phaseBound_le ħ ht _) (norm_nonneg _)

/-- **Transition error with energy gaps.** The squared sinc line shape
uses the energy difference of the chosen final and initial states. The
remainder estimate uses the gaps of all the summands of Vx. -/
theorem transition_error_modes_le {y : E} {e' : ℝ} (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (hx : H₀ x = (e : ℂ) • x) (hy : H₀ y = (e' : ℂ) • y)
    (ny : ‖y‖ = 1) (horth : ⟪y, x⟫_ℂ = 0)
    (hw : ∀ j, H₀ (w j) = (energy j : ℂ) • w j) (hsum : V x = ∑ j, w j) (ht : 0 ≤ t) :
    let P₁ := firstProbability ħ t (e' - e) (‖⟪y, V x⟫_ℂ‖ ^ 2)
    let δ := t / ħ * ∑ j, phaseBound ħ (t / 2) (energy j - e) * ‖V (w j)‖
    |‖⟪y, evol ħ (H₀ + V) t x⟫_ℂ‖ ^ 2 - P₁| ≤ δ * (2 * √P₁ + δ) :=
  transition_error_of_state hH hx hy ny horth (interaction_error_modes_le hħ hH hV hx hw hsum ht)

end

end PhyslibQuantumMechanics.Dynamics.Transitions
