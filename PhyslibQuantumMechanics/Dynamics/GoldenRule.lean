/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.Transitions
import PhyslibQuantumMechanics.Dynamics.SincIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fermi's golden rule for a continuum of final energies

## Overview

Let W(E) be the density of final states times the squared transition matrix element.
For a perturbation acting for time t, integrate the leading probability over final
energies and divide by t. The squared sinc narrows around the initial energy E₀.
Its area after rescaling gives the factor 2π/ħ.

## Key results

* `rate_rescaled` changes from energy to dimensionless detuning.
* `rate_flat` gives the exact area at every positive time.
* `tendsto_firstRate` needs continuity of the spectral weight only at the initial energy.
* `goldenRule` gives the rate `(2π/ħ) ρ(E₀) |V(E₀)|²`.

## Hypotheses

The spectral weight is bounded, measurable and continuous at E₀, with ħ positive.
Extend a density by zero outside its band. The integral represents the leading
term in perturbation theory for a continuum of final states. At fixed coupling
the long-time limit here concerns this term alone.
-/

namespace PhyslibQuantumMechanics.Dynamics.Transitions

open Filter MeasureTheory Real
open scoped Topology

noncomputable section

variable {ħ t E₀ C : ℝ} {W : ℝ → ℝ}

/-- Leading transition probability, integrated over the final energy and divided
by the observation time. W includes the density of final states. -/
def firstRate (ħ E₀ : ℝ) (W : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ E, firstProbability ħ t (E - E₀) (W E)) / t

/-- A bounded spectral weight gives a finite integral at each positive time. -/
theorem integrable_firstProbability (hħ : 0 < ħ) (ht : 0 < t) (E₀ : ℝ)
    (hm : Measurable W) (hb : ∀ E, |W E| ≤ C) :
    Integrable (fun E => firstProbability ħ t (E - E₀) (W E)) := by
  have hi := (integrable_sinc_sq.comp_mul_left'
    (show t / (2 * ħ) ≠ 0 by positivity)).comp_sub_right E₀
  have h := (hi.const_mul ((t / ħ) ^ 2)).bdd_mul hm.aestronglyMeasurable
    (ae_of_all _ (fun E => show ‖W E‖ ≤ C by rw [Real.norm_eq_abs]; exact hb E))
  refine h.congr (ae_of_all _ fun E => ?_)
  simp only [firstProbability, mul_assoc, show t / (2 * ħ) * (E - E₀) =
    (E - E₀) * t / (2 * ħ) by ring]

/-- Changing variables to u = (E − E₀)t/(2ħ) leaves a fixed, integrable kernel.
All time dependence is now in the argument of W. -/
theorem rate_rescaled (hħ : 0 < ħ) (ht : 0 < t) (E₀ : ℝ) (W : ℝ → ℝ) :
    firstRate ħ E₀ W t = 2 / ħ * ∫ u, W (E₀ + 2 * ħ * u / t) * sinc u ^ 2 := by
  let F := fun u => W (E₀ + 2 * ħ * u / t) * sinc u ^ 2
  let a := t / (2 * ħ)
  have ha : 0 < a := by unfold a; positivity
  have hf (E : ℝ) :
      firstProbability ħ t (E - E₀) (W E) = (t / ħ) ^ 2 * F (a * (E - E₀)) := by
    have he : E₀ + 2 * ħ * (a * (E - E₀)) / t = E := by
      unfold a
      field_simp
      ring
    unfold F firstProbability
    rw [he, show a * (E - E₀) = (E - E₀) * t / (2 * ħ) by unfold a; ring]
    ring
  unfold firstRate
  simp_rw [hf]
  rw [integral_const_mul, integral_sub_right_eq_self (fun u => F (a * u)),
    Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr ha), smul_eq_mul]
  change _ = 2 / ħ * ∫ u, F u
  unfold a
  field_simp

/-- The rate for a constant spectral weight is independent of time. -/
theorem rate_flat (hħ : 0 < ħ) (ht : 0 < t) (E₀ c : ℝ) :
    firstRate ħ E₀ (fun _ => c) t = 2 * π / ħ * c := by
  rw [rate_rescaled hħ ht, integral_const_mul, integral_sinc_sq]
  ring

/-- **Continuum limit.** Under the rescaled integral W approaches its value
at the initial energy and the squared sinc provides an integrable bound. -/
theorem tendsto_firstRate (hħ : 0 < ħ) (hm : Measurable W) (hb : ∀ E, |W E| ≤ C)
    (hc : ContinuousAt W E₀) :
    Tendsto (firstRate ħ E₀ W) atTop (𝓝 (2 * π / ħ * W E₀)) := by
  let F (t u : ℝ) := W (E₀ + 2 * ħ * u / t) * sinc u ^ 2
  have hmeas (t : ℝ) : Measurable (F t) := by
    exact (hm.comp (show Measurable (fun u => E₀ + 2 * ħ * u / t) by fun_prop)).mul
      (continuous_sinc.pow 2).measurable
  have hbound (t u : ℝ) : ‖F t u‖ ≤ C * sinc u ^ 2 := by
    unfold F
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb _) (sq_nonneg _)
  have hlim (u : ℝ) : Tendsto (fun t => F t u) atTop (𝓝 (W E₀ * sinc u ^ 2)) := by
    have he : Tendsto (fun t : ℝ => E₀ + 2 * ħ * u / t) atTop (𝓝 E₀) := by
      simpa using (tendsto_const_nhds (x := E₀)).add
        ((tendsto_const_nhds (x := 2 * ħ * u)).div_atTop tendsto_id)
    exact (hc.tendsto.comp he).mul_const _
  have h := tendsto_integral_filter_of_dominated_convergence (F := F)
    (f := fun u => W E₀ * sinc u ^ 2) (fun u => C * sinc u ^ 2)
    (Eventually.of_forall fun t => (hmeas t).aestronglyMeasurable)
    (Eventually.of_forall fun t => ae_of_all _ (hbound t))
    (integrable_sinc_sq.const_mul C) (ae_of_all _ hlim)
  rw [integral_const_mul, integral_sinc_sq] at h
  rw [show 2 * π / ħ * W E₀ = 2 / ħ * (W E₀ * π) by ring]
  exact (h.const_mul (2 / ħ)).congr' ((eventually_gt_atTop 0).mono fun _ ht =>
    (rate_rescaled hħ ht E₀ W).symm)

/-- **Fermi's golden rule.** ρ counts final states per unit energy and V is
the transition matrix element. Only their combined weight needs to be bounded. -/
theorem goldenRule (hħ : 0 < ħ) (ρ : ℝ → ℝ) (V : ℝ → ℂ) (hρ : Measurable ρ)
    (hV : Measurable V) (hpos : ∀ E, 0 ≤ ρ E) (hb : ∀ E, ρ E * ‖V E‖ ^ 2 ≤ C)
    (hc : ContinuousAt (fun E => ρ E * ‖V E‖ ^ 2) E₀) :
    Tendsto (firstRate ħ E₀ (fun E => ρ E * ‖V E‖ ^ 2)) atTop
      (𝓝 (2 * π / ħ * ρ E₀ * ‖V E₀‖ ^ 2)) := by
  rw [mul_assoc (2 * π / ħ)]
  exact tendsto_firstRate hħ
    (hρ.mul (hV.norm.pow_const 2))
    (fun E => by rw [abs_of_nonneg (mul_nonneg (hpos E) (sq_nonneg _))]; exact hb E) hc

end
end PhyslibQuantumMechanics.Dynamics.Transitions
