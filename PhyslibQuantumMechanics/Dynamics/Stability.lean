/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.Dyson

/-!
# Stability of Schrödinger evolution

## Overview

An approximate wave can be tested by substituting it into the equation of motion.
The error in its time derivative, integrated in norm, bounds the error in the state.
In particular, an omitted interaction need only be estimated on the reference
trajectory. Self-adjointness makes the part of the motion due to the common
Hamiltonian drop out of the derivative of the squared distance.

## Key results

* `trial_error_le` bounds the distance to an exact solution by the initial error
  plus the integrated residual in units of inverse time.
* `first_remainder_le_integral` and `first_remainder_le_of_residual` control
  the state error by the Hamiltonian acting on the first correction.
* `first_remainder_le` estimates the Dyson remainder using the actual size of
  the first correction throughout the interval.
* `perturbation_le` compares two evolutions using the difference of Hamiltonians
  applied to the second state.
* `solution_distance_le` bounds the error by the integrated operator norm.
* `evol_distance_le` specialises the estimate to time-independent Hamiltonians.

## Hypotheses

The states lie in a complex Hilbert space. The reference equation for the error
uses a bounded self-adjoint Hamiltonian at each time. The trial estimate needs
derivatives on the comparison interval and a continuous residual. The statements
for two evolutions take positive ħ and norm-continuous Hamiltonians.
-/

namespace PhyslibQuantumMechanics.Dynamics.Stability

open Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ħ a b t : ℝ} {H K : ℝ → E →L[ℂ] E} {ψ φ r : ℝ → E}

private lemma gen_orthogonal {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (ħ : ℝ) (x : E) :
    (Inner.rclikeToReal ℂ E).inner x (gen ħ A x) = 0 := by
  have hi : (⟪x, A x⟫_ℂ).im = 0 := hA.isSymmetric.im_inner_self_apply x
  rw [real_inner_eq_re_inner ℂ, gen, smul_apply, inner_smul_right]
  change ((-(Complex.I / (ħ : ℂ))) * ⟪x, A x⟫_ℂ).re = 0
  simp [Complex.mul_re, Complex.div_ofReal_re, hi]

-- The square-root estimate in TimeDependent bounds the earlier endpoint.
-- Reverse the interval so that the initial error appears on the right.
private lemma forced_le (hab : a ≤ b) (hH : ∀ s ∈ Icc a b, IsSelfAdjoint (H s))
    (hr : Continuous r)
    (hd : ∀ s ∈ Icc a b, HasDerivAt φ (gen ħ (H s) (φ s) + r s) s) :
    ‖φ b‖ ≤ ‖φ a‖ + ∫ s in a..b, ‖r s‖ := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  have hmem (s : ℝ) (hs : s ∈ Icc (-b) (-a)) : -s ∈ Icc a b :=
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have d (s : ℝ) (hs : s ∈ Icc (-b) (-a)) :
      HasDerivAt (fun u => ‖φ (-u)‖ ^ 2) (-(2 * ⟪φ (-s), r (-s)⟫_ℝ)) s := by
    have hm := hmem s hs
    have h := (hd (-s) hm).norm_sq.comp s (hasDerivAt_id' s).neg
    simpa only [Function.comp_def, inner_add_right, gen_orthogonal (hH _ hm),
      zero_add, mul_neg, mul_one] using h
  have h := sqrt_le_add_integral (F := fun s => ‖φ (-s)‖ ^ 2) (g := fun s => ‖r (-s)‖)
    (neg_le_neg hab) (fun s => sq_nonneg _) d (hr.comp continuous_neg).norm
    (fun s => norm_nonneg _) (fun s _ => by
      rw [abs_neg, abs_mul, abs_two, Real.sqrt_sq (norm_nonneg _), mul_assoc, mul_comm ‖r (-s)‖]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num))
  rw [intervalIntegral.integral_comp_neg (fun x => ‖r x‖)] at h
  simpa only [neg_neg, Real.sqrt_sq (norm_nonneg _)] using h

/-- If a differentiable trial state φ solves the equation up to an additive
residual r in its derivative, its distance to an exact wave ψ grows by at
most the integral of the norm of r. The starting states can differ. -/
theorem trial_error_le (hab : a ≤ b) (hH : ∀ s ∈ Icc a b, IsSelfAdjoint (H s))
    (hψ : ∀ s ∈ Icc a b, HasDerivAt ψ (gen ħ (H s) (ψ s)) s)
    (hφ : ∀ s ∈ Icc a b, HasDerivAt φ (gen ħ (H s) (φ s) + r s) s) (hr : Continuous r) :
    ‖φ b - ψ b‖ ≤ ‖φ a - ψ a‖ + ∫ s in a..b, ‖r s‖ := by
  refine forced_le (φ := fun s => φ s - ψ s) (ħ := ħ) hab hH hr (fun s hs => ?_)
  exact ((hφ s hs).fun_sub (hψ s hs)).congr_deriv (by rw [map_sub]; abel)

/-- **Error of the first Dyson approximation.** Integrate the norm of
H(s) acting on the first correction. This retains cancellation within
the correction and allows a time-dependent bound on the residual. -/
theorem first_remainder_le_integral (hħ : 0 < ħ) (ht : 0 ≤ t) (cH : Continuous H)
    (hH : ∀ s, IsSelfAdjoint (H s)) (hψ : ∀ s, HasDerivAt ψ (gen ħ (H s) (ψ s)) s) :
    ‖ψ t - (ψ 0 + Dyson.term ħ H (ψ 0) 1 t)‖ ≤
      (∫ s in (0 : ℝ)..t, ‖H s (Dyson.term ħ H (ψ 0) 1 s)‖) / ħ := by
  let v := Dyson.term ħ H (ψ 0) 1
  let r := fun s => -(gen ħ (H s) (v s))
  have cv : Continuous v := Dyson.continuous_term cH ħ _ _
  have cr : Continuous r := by unfold r gen; fun_prop
  have hd (s : ℝ) (_ : s ∈ Icc 0 t) : HasDerivAt (fun u => ψ 0 + v u)
      (gen ħ (H s) (ψ 0 + v s) + r s) s := by
    refine ((Dyson.hasDerivAt_term cH ħ (ψ 0) 0 s).const_add (ψ 0)).congr_deriv ?_
    rw [map_add, Dyson.term_zero, add_neg_cancel_right]
  have h := trial_error_le ht (fun s _ => hH s) (fun s _ => hψ s) hd cr
  have hv : v 0 = 0 := by simp [v, Dyson.term_succ]
  rw [hv, add_zero, sub_self, norm_zero, zero_add, norm_sub_rev] at h
  rw [← intervalIntegral.integral_div]
  simpa only [r, v, norm_neg, gen, smul_apply, norm_smul, norm_div, Complex.norm_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hħ, one_div, inv_mul_eq_div] using h

/-- **Residual of the first Dyson approximation.** If H(s) acting on the
first correction has norm at most D throughout the interval, the error
in the trial state is at most tD/ħ. This allows the second application of
the Hamiltonian to be estimated directly. -/
theorem first_remainder_le_of_residual (hħ : 0 < ħ) (ht : 0 ≤ t) (cH : Continuous H)
    (hH : ∀ s, IsSelfAdjoint (H s)) (hψ : ∀ s, HasDerivAt ψ (gen ħ (H s) (ψ s)) s)
    {D : ℝ} (hD : ∀ s ∈ Icc 0 t, ‖H s (Dyson.term ħ H (ψ 0) 1 s)‖ ≤ D) :
    ‖ψ t - (ψ 0 + Dyson.term ħ H (ψ 0) 1 t)‖ ≤ t * (D / ħ) := by
  refine (first_remainder_le_integral hħ ht cH hH hψ).trans ?_
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hħ.le
  have hc := (cH.clm_apply (Dyson.continuous_term cH ħ (ψ 0) 1)).norm
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
    intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht (hc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) hD

/-- Use the first Dyson approximation as the trial wave. If its correction
has norm at most D over the interval, the error is at most t B D / ħ for
an operator bound B. This retains cancellation in the first integral. -/
theorem first_remainder_le (hħ : 0 < ħ) (ht : 0 ≤ t) (cH : Continuous H)
    (hH : ∀ s, IsSelfAdjoint (H s)) (hψ : ∀ s, HasDerivAt ψ (gen ħ (H s) (ψ s)) s)
    {B D : ℝ} (hB : ∀ s ∈ Icc 0 t, ‖H s‖ ≤ B)
    (hD : ∀ s ∈ Icc 0 t, ‖Dyson.term ħ H (ψ 0) 1 s‖ ≤ D) :
    ‖ψ t - (ψ 0 + Dyson.term ħ H (ψ 0) 1 t)‖ ≤ t * (B * D / ħ) := by
  refine first_remainder_le_of_residual hħ ht cH hH hψ (fun s hs => ?_)
  exact ((H s).le_opNorm _).trans
    (mul_le_mul (hB s hs) (hD s hs) (norm_nonneg _) ((norm_nonneg _).trans (hB s hs)))

/-- Compare an evolution under H with one under K. The perturbation acts
only on the wave φ evolved under K. -/
theorem perturbation_le (hħ : 0 < ħ) (hab : a ≤ b) (cH : Continuous H) (cK : Continuous K)
    (hH : ∀ s, IsSelfAdjoint (H s))
    (hψ : ∀ s, HasDerivAt ψ (gen ħ (H s) (ψ s)) s)
    (hφ : ∀ s, HasDerivAt φ (gen ħ (K s) (φ s)) s) :
    ‖ψ b - φ b‖ ≤ ‖ψ a - φ a‖ + ∫ s in a..b, ‖(H s - K s) (φ s)‖ / ħ := by
  let R := fun s => -(gen ħ (H s - K s) (φ s))
  have cφ : Continuous φ := continuous_iff_continuousAt.mpr fun s => (hφ s).continuousAt
  have cR : Continuous R := by unfold R gen; fun_prop
  have h (s : ℝ) (_ : s ∈ Icc a b) :
      HasDerivAt φ (gen ħ (H s) (φ s) + R s) s := by
    refine (hφ s).congr_deriv ?_
    simp only [R, gen, smul_apply, sub_apply, smul_sub]
    abel
  have n (s : ℝ) : ‖R s‖ = ‖(H s - K s) (φ s)‖ / ħ := by
    unfold R
    rw [norm_neg, gen, smul_apply, norm_smul, norm_neg, norm_div, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hħ]
    ring
  rw [norm_sub_rev, norm_sub_rev (ψ a)]
  simpa only [n] using trial_error_le hab (fun s _ => hH s) (fun s _ => hψ s) h cR

/-- For two norm-continuous self-adjoint Hamiltonians the integral of their
operator-norm difference controls the change of state at nonnegative time. -/
theorem solution_distance_le (hħ : 0 < ħ) (ht : 0 ≤ t) (cH : Continuous H) (cK : Continuous K)
    (hH : ∀ s, IsSelfAdjoint (H s)) (hK : ∀ s, IsSelfAdjoint (K s)) (x y : E) :
    ‖Dyson.solution hħ cH hH x t - Dyson.solution hħ cK hK y t‖ ≤
      ‖x - y‖ + (∫ s in (0 : ℝ)..t, ‖H s - K s‖ / ħ) * ‖y‖ := by
  have d := Dyson.hasDerivAt_solution hħ cK hK y
  have c : Continuous (Dyson.solution hħ cK hK y) :=
    continuous_iff_continuousAt.mpr fun s => (d s).continuousAt
  have h := perturbation_le hħ ht cH cK hH (Dyson.hasDerivAt_solution hħ cH hH x) d
  rw [Dyson.solution_zero, Dyson.solution_zero] at h
  refine h.trans (add_le_add_right ?_ _)
  rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on ht
    ((by fun_prop : Continuous fun s => ‖(H s - K s) (Dyson.solution hħ cK hK y s)‖ / ħ).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun s => ‖H s - K s‖ / ħ * ‖y‖).intervalIntegrable _ _) (fun s _ => ?_)
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hħ.le
  simpa only [Dyson.norm_eq hK d s, Dyson.solution_zero] using
    (H s - K s).le_opNorm (Dyson.solution hħ cK hK y s)

/-- For two constant Hamiltonians and a common initial state the perturbation
bound grows at most linearly with elapsed time. -/
theorem evol_distance_le {A B : E →L[ℂ] E} (hħ : 0 < ħ) (ht : 0 ≤ t)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (x : E) :
    ‖evol ħ A t x - evol ħ B t x‖ ≤ t * (‖A - B‖ / ħ) * ‖x‖ := by
  have he (C : E →L[ℂ] E) (hC : IsSelfAdjoint C) :
      Dyson.solution (H := fun _ => C) hħ continuous_const (fun _ => hC) x t = evol ħ C t x := by
    simpa only [Dyson.solution_zero] using eq_evol_of_hasDerivAt ħ C
      (Dyson.hasDerivAt_solution hħ continuous_const (fun _ => hC) x) t
  simpa only [he A hA, he B hB, sub_self, norm_zero, zero_add, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] using solution_distance_le (H := fun _ => A) (K := fun _ => B)
      hħ ht continuous_const continuous_const (fun _ => hA) (fun _ => hB) x x

end PhyslibQuantumMechanics.Dynamics.Stability
