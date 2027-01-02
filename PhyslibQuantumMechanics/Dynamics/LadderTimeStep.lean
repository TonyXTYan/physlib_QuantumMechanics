/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.NestedCutoff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Taylor time steps for a finite Bragg ladder

## Overview

One step applies the finite generator repeatedly to the input state and adds the
Taylor terms through degree `p`. For `p = 4` this is the classical fourth-order
Runge–Kutta polynomial for a constant linear system. Integrating the remainder
recursively gives the factorial in the error bound. Unitarity of the exact
evolution keeps errors from earlier steps from growing.

## Key results

* `norm_sub_ladderTaylor_le` bounds the local error of one step.
* `norm_sub_ladderTaylor_steps_le` bounds the accumulated error, including a
  possible discrepancy `δ` in each computed step.
* `norm_sub_ladderIterate_le` specialises the bound to exact polynomial steps.

## Hypotheses

The finite generator is constant in time and has Euclidean operator norm at most
`K`. The step size is non-negative. The global estimate assumes a bound `M` on
the norms of the inputs to the steps. Arithmetic in `ladderTaylor` is exact.
A bound on any implementation error must be supplied separately.
-/

namespace PhyslibQuantumMechanics.Bragg

open PhyslibQuantumMechanics.Dynamics

variable {l u : ℤ} {ω : ℤ → ℝ} {Ω φ h K M δ : ℝ} {p N : ℕ}

/-- The Taylor polynomial through degree `p` applied to the state `x` for one time step. -/
noncomputable def ladderTaylor (ω : ℤ → ℝ) (Ω φ : ℝ) (p : ℕ) (h : ℝ)
    (x : CutoffState l u) : CutoffState l u :=
  ∑ j ∈ Finset.range (p + 1), (h ^ j / (j.factorial : ℝ)) •
    ((gen 1 (cutoffHamiltonian ω Ω φ) ^ j) x)

/-- The sequence of states after successive polynomial steps of duration `h`. -/
noncomputable def ladderIterate (ω : ℤ → ℝ) (Ω φ : ℝ) (p : ℕ) (h : ℝ)
    (x : CutoffState l u) : ℕ → CutoffState l u
  | 0 => x
  | n + 1 => ladderTaylor ω Ω φ p h (ladderIterate ω Ω φ p h x n)

private lemma norm_evol_cutoff (ω : ℤ → ℝ) (Ω φ t : ℝ) (x : CutoffState l u) :
    ‖cutoffEmbed (evol 1 (cutoffHamiltonian ω Ω φ) t x)‖ = ‖cutoffEmbed x‖ := by
  simpa only [evol_zero, one_apply_eq_self] using
    norm_cutoff_eq (isCutoffSolution_evol ω Ω φ x) t

-- Taking zero terms makes the base case of the remainder just the exact flow.
private noncomputable def remainder (H : CutoffState l u →L[ℂ] CutoffState l u)
    (m : ℕ) (x : CutoffState l u) (t : ℝ) : Ladder :=
  cutoffEmbed (evol 1 H t x) - cutoffEmbed
    (∑ j ∈ Finset.range m, (t ^ j / (j.factorial : ℝ)) • ((gen 1 H ^ j) x))

private lemma remainder_zero (H : CutoffState l u →L[ℂ] CutoffState l u)
    (m : ℕ) (x : CutoffState l u) : remainder H (m + 1) x 0 = 0 := by
  rw [remainder, Finset.sum_range_succ']
  simp

private lemma hasDerivAt_remainder (H : CutoffState l u →L[ℂ] CutoffState l u)
    (m : ℕ) (x : CutoffState l u) (t : ℝ) :
    HasDerivAt (remainder H (m + 1) x) (remainder H m (gen 1 H x) t) t := by
  let G := gen 1 H
  have he : HasDerivAt (fun s => evol 1 H s x) (evol 1 H t (G x)) t := by
    rw [← clm_mul_apply, ← (commute_gen_evol 1 H t).eq, clm_mul_apply]
    exact hasDerivAt_evol_apply 1 H x t
  have hs (j : ℕ) (_ : j ∈ Finset.range m) :
      HasDerivAt (fun s : ℝ => (s ^ (j + 1) / ((j + 1).factorial : ℝ)) •
        ((G ^ (j + 1)) x)) ((t ^ j / (j.factorial : ℝ)) • ((G ^ j) (G x))) t := by
    refine (((hasDerivAt_pow (j + 1) t).div_const _).smul_const _).congr_deriv ?_
    rw [pow_succ G, clm_mul_apply, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    congr 1
    field_simp
  have hp := (HasDerivAt.fun_sum hs).add_const ((t ^ 0 / ((0 : ℕ).factorial : ℝ)) •
    ((G ^ 0) x))
  unfold remainder
  simp_rw [Finset.sum_range_succ' _ m]
  simpa only [G, pow_zero, Function.comp_def] using!
    ((cutoffEmbed.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t he).sub
      ((cutoffEmbed.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hp)

private lemma continuous_remainder (H : CutoffState l u →L[ℂ] CutoffState l u)
    (m : ℕ) (x : CutoffState l u) : Continuous (remainder H m x) := by
  cases m with
  | zero =>
    unfold remainder
    simp only [Finset.range_zero, Finset.sum_empty, map_zero, sub_zero]
    exact cutoffEmbed.continuous.comp (continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_evol_apply 1 H x s).continuousAt)
  | succ m =>
    exact continuous_iff_continuousAt.mpr fun t => (hasDerivAt_remainder H m x t).continuousAt

private lemma norm_remainder_le (m : ℕ) (x : CutoffState l u)
    (hK₀ : 0 ≤ K) (hK : ∀ z : CutoffState l u,
      ‖cutoffEmbed (gen 1 (cutoffHamiltonian ω Ω φ) z)‖ ≤ K * ‖cutoffEmbed z‖) (hh : 0 ≤ h) :
    ‖remainder (cutoffHamiltonian ω Ω φ) m x h‖ ≤
      (h * K) ^ m / (m.factorial : ℝ) * ‖cutoffEmbed x‖ := by
  induction m generalizing x h with
  | zero => simp [remainder, norm_evol_cutoff]
  | succ m ih =>
    let H := cutoffHamiltonian (l := l) (u := u) ω Ω φ
    let z := gen 1 H x
    have hc := continuous_remainder H m z
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_remainder H m x t) (hc.intervalIntegrable 0 h)
    rw [remainder_zero, sub_zero] at hft
    rw [← hft]
    have hb : Continuous fun s : ℝ =>
        (s * K) ^ m / (m.factorial : ℝ) * (K * ‖cutoffEmbed x‖) := by fun_prop
    refine (intervalIntegral.norm_integral_le_integral_norm hh).trans
      ((intervalIntegral.integral_mono_on hh (hc.norm.intervalIntegrable _ _)
        (hb.intervalIntegrable _ _) ?_).trans_eq ?_)
    · intro s hs
      have hs₀ := hs.1
      exact (ih z hs₀).trans (mul_le_mul_of_nonneg_left (hK x) (by positivity))
    · simp_rw [mul_pow]
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
        intervalIntegral.integral_mul_const, integral_pow, zero_pow (Nat.succ_ne_zero m),
        sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ K]
      simp only [div_eq_mul_inv, mul_inv]
      ring

/-- One exact polynomial step has a Euclidean error at most
`(h K)^(p+1)/(p+1)!` times the input norm. -/
theorem norm_sub_ladderTaylor_le (p : ℕ) (x : CutoffState l u)
    (hK₀ : 0 ≤ K) (hK : ∀ z : CutoffState l u,
      ‖cutoffEmbed (gen 1 (cutoffHamiltonian ω Ω φ) z)‖ ≤ K * ‖cutoffEmbed z‖) (hh : 0 ≤ h) :
    ‖cutoffEmbed (evol 1 (cutoffHamiltonian ω Ω φ) h x) - cutoffEmbed (ladderTaylor ω Ω φ p h x)‖ ≤
      (h * K) ^ (p + 1) / ((p + 1).factorial : ℝ) * ‖cutoffEmbed x‖ :=
  norm_remainder_le (p + 1) x hK₀ hK hh

/-- After `N` steps the Euclidean error is bounded by the sum of the local
Taylor error bounds and the per-step discrepancy bounds. The comparison starts
at the supplied initial state `y 0`. -/
theorem norm_sub_ladderTaylor_steps_le {y : ℕ → CutoffState l u}
    (hK₀ : 0 ≤ K) (hK : ∀ x : CutoffState l u,
      ‖cutoffEmbed (gen 1 (cutoffHamiltonian ω Ω φ) x)‖ ≤ K * ‖cutoffEmbed x‖)
    (hh : 0 ≤ h) (hM : ∀ n < N, ‖cutoffEmbed (y n)‖ ≤ M)
    (hstep : ∀ n < N, ‖cutoffEmbed (y (n + 1) - ladderTaylor ω Ω φ p h (y n))‖ ≤ δ) :
    ‖cutoffEmbed (evol 1 (cutoffHamiltonian ω Ω φ) ((N : ℝ) * h) (y 0)) - cutoffEmbed (y N)‖ ≤
      (N : ℝ) * ((h * K) ^ (p + 1) / ((p + 1).factorial : ℝ) * M + δ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    let H := cutoffHamiltonian (l := l) (u := u) ω Ω φ
    let z := evol 1 H ((n : ℝ) * h) (y 0)
    let w := ladderTaylor ω Ω φ p h (y n)
    have prior := ih (fun i hi => hM i (Nat.lt_succ_of_lt hi))
      (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hprop : ‖cutoffEmbed (evol 1 H h z) - cutoffEmbed (evol 1 H h (y n))‖ =
        ‖cutoffEmbed z - cutoffEmbed (y n)‖ := by
      rw [← map_sub, ← map_sub, norm_evol_cutoff, map_sub]
    have hlocal := (norm_sub_ladderTaylor_le p (y n) hK₀ hK hh).trans
      (mul_le_mul_of_nonneg_left (hM n (Nat.lt_succ_self _)) (by positivity))
    have hd : ‖cutoffEmbed w - cutoffEmbed (y (n + 1))‖ ≤ δ := by
      rw [norm_sub_rev, ← map_sub]
      exact hstep n (Nat.lt_succ_self _)
    rw [Nat.cast_succ, add_mul, one_mul, add_comm _ h, evol_add, clm_mul_apply,
      add_mul, one_mul]
    rw [← dist_eq_norm] at hprop hd hlocal ⊢
    exact (dist_triangle _ (cutoffEmbed (evol 1 H h (y n))) _).trans
      (add_le_add (hprop.trans_le prior)
        ((dist_triangle _ (cutoffEmbed w) _).trans (add_le_add hlocal hd)))

/-- Bound for `N` exact polynomial steps, given the norm bound on the input
to each step. -/
theorem norm_sub_ladderIterate_le (p : ℕ) (x : CutoffState l u)
    (hK₀ : 0 ≤ K) (hK : ∀ z : CutoffState l u,
      ‖cutoffEmbed (gen 1 (cutoffHamiltonian ω Ω φ) z)‖ ≤ K * ‖cutoffEmbed z‖)
    (hh : 0 ≤ h) (hM : ∀ n < N, ‖cutoffEmbed (ladderIterate ω Ω φ p h x n)‖ ≤ M) :
    ‖cutoffEmbed (evol 1 (cutoffHamiltonian ω Ω φ) ((N : ℝ) * h) x) -
      cutoffEmbed (ladderIterate ω Ω φ p h x N)‖ ≤
      (N : ℝ) * ((h * K) ^ (p + 1) / ((p + 1).factorial : ℝ) * M) := by
  have hs : ∀ n < N, ‖cutoffEmbed (ladderIterate ω Ω φ p h x (n + 1) -
      ladderTaylor ω Ω φ p h (ladderIterate ω Ω φ p h x n))‖ ≤ 0 := by
    intro n _
    simp [ladderIterate]
  simpa only [ladderIterate, add_zero] using norm_sub_ladderTaylor_steps_le hK₀ hK hh hM hs

end PhyslibQuantumMechanics.Bragg
