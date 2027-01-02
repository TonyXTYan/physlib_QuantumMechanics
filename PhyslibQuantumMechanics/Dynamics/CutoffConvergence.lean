/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.NestedCutoff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Choosing a momentum cutoff before the pulse

## Overview

To reach the first omitted rung from a start with `d` empty rungs at each end,
the drive must take at least `d + 1` steps. Comparing each finite ladder with
the next smaller one gives one integration per step. This bounds the error
without first computing the finite solution.

## Key results

* `norm_sub_cutoff_le_factorial` bounds the state error by
  `(|Ω| t / 2)^(d + 1) / (d + 1)!` times the initial norm.
* `tendsto_cutoff` gives norm convergence as both ends recede.
* `mirror_cutoff` gives an error of at most `5 × 10⁻⁷` for a normalised start on
  rungs zero and one, a square pulse of area at most `π` and 24 retained rungs.

## Hypotheses

The drive, phase and diagonal frequencies are constant in time. The initial state
is supported in a finite interval of at least two sites. The cutoff is the exact
matrix exponential with the same phase and energy reference as the full ladder.
The estimate concerns truncation alone and needs no detuning or gap assumption.
-/

namespace PhyslibQuantumMechanics.Bragg

open Filter PhyslibQuantumMechanics.Dynamics
open scoped Topology

variable {ω : ℤ → ℝ} {Ω φ t : ℝ} {l u : ℤ} {a : ℝ → CutoffState l u} {ψ : ℝ → Ladder}

private lemma pair_le (h : l < u) (x : Ladder) :
    Real.sqrt (‖x l‖ ^ 2 + ‖x u‖ ^ 2) ≤ ‖x‖ := by
  apply (Real.sqrt_le_left (norm_nonneg _)).2
  rw [← (hasSum_norm_sq x).tsum_eq]
  simpa only [Finset.sum_pair h.ne] using
    (summable_norm_sq x).sum_le_tsum {l, u} (fun _ _ => sq_nonneg _)

private lemma integrate_step (d : ℕ) (ht : 0 ≤ t) (ha : IsCutoffSolution ω Ω φ a)
    {B : ℝ} (h : ∀ s, 0 ≤ s → edgeNorm (a s) ≤ (|Ω| / 2 * s) ^ d / d.factorial * B) :
    |Ω| / 2 * (∫ s in (0 : ℝ)..t, edgeNorm (a s)) ≤
      (|Ω| / 2 * t) ^ (d + 1) / (d + 1).factorial * B := by
  have hc : Continuous fun s : ℝ => (|Ω| / 2 * s) ^ d / d.factorial * B := by fun_prop
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht
    (ha.continuous_edgeNorm.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    (fun s hs => h s hs.1)) (by positivity : 0 ≤ |Ω| / 2)).trans_eq ?_
  simp_rw [mul_pow]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero d),
    sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ (|Ω| / 2)]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- With `d` empty rungs on each side at the start, the two outer amplitudes
together are at most `(|Ω| t / 2)^d / d!` times the initial norm. -/
theorem edgeNorm_le_factorial (d : ℕ) (h : l + (d : ℤ) < u - (d : ℤ))
    (ha : IsCutoffSolution ω Ω φ a)
    (hi : ∀ n ∉ Set.Icc (l + (d : ℤ)) (u - (d : ℤ)), cutoffEmbed (a 0) n = 0)
    (ht : 0 ≤ t) :
    edgeNorm (a t) ≤ (|Ω| / 2 * t) ^ d / d.factorial * ‖cutoffEmbed (a 0)‖ := by
  induction d generalizing l u t with
  | zero =>
    simpa [edgeNorm, norm_cutoff_eq ha t] using pair_le (show l < u by omega) (cutoffEmbed (a t))
  | succ d ih =>
    let b₀ : CutoffState (l + 1) (u - 1) := fun i => cutoffEmbed (a 0) i.val
    let b := fun s => evol 1 (cutoffHamiltonian ω Ω φ) s b₀
    have hb : IsCutoffSolution ω Ω φ b := isCutoffSolution_evol ω Ω φ b₀
    have h0 : cutoffEmbed (a 0) = cutoffEmbed (b 0) := by
      ext n
      simp only [b, evol_zero, one_apply_eq_self]
      rw [cutoffEmbed_apply b₀]
      split
      · rfl
      · apply hi
        simp only [Set.mem_Icc] at *
        omega
    have hs : ∀ n ∉ Set.Icc (l + 1 + (d : ℤ)) (u - 1 - (d : ℤ)), cutoffEmbed (b 0) n = 0 := by
      intro n hn
      rw [← h0]
      exact hi n (by simp only [Set.mem_Icc] at *; omega)
    have he : edgeNorm (a t) ≤ ‖cutoffEmbed (a t) - cutoffEmbed (b t)‖ := by
      have hl : cutoffEmbed (b t) l = 0 := by simp [cutoffEmbed_apply]
      have hu : cutoffEmbed (b t) u = 0 := by simp [cutoffEmbed_apply]
      simpa only [edgeNorm, lp.coeFn_sub, Pi.sub_apply, hl, hu, sub_zero] using
        pair_le (show l < u by omega) (cutoffEmbed (a t) - cutoffEmbed (b t))
    refine he.trans ((norm_sub_nested_cutoff_le (by omega) (by omega) (by omega) hb ha h0 ht).trans
      (integrate_step d ht hb ?_))
    intro s hs0
    rw [h0]
    exact ih (by omega) hb hs hs0

/-- The first omitted momentum is at least `d + 1` steps away. This bound
applies before computing the edge amplitudes of the finite solution. -/
theorem norm_sub_cutoff_le_factorial (d : ℕ) (h : l + (d : ℤ) < u - (d : ℤ))
    (hψ : IsLadderSolution ω Ω φ ψ) (ha : IsCutoffSolution ω Ω φ a)
    (hi : ψ 0 = cutoffEmbed (a 0))
    (hs : ∀ n ∉ Set.Icc (l + (d : ℤ)) (u - (d : ℤ)), ψ 0 n = 0) (ht : 0 ≤ t) :
    ‖ψ t - cutoffEmbed (a t)‖ ≤ (|Ω| / 2 * t) ^ (d + 1) / (d + 1).factorial * ‖ψ 0‖ := by
  refine (norm_sub_cutoff_le (by omega) hψ ha hi ht).trans (integrate_step d ht ha ?_)
  rw [hi] at hs ⊢
  exact fun _ ht' => edgeNorm_le_factorial d h ha hs ht'

/-- For every finite start, enlarging the retained interval at both ends gives
convergence in the full ladder norm at every nonnegative time. -/
theorem tendsto_cutoff (h : l < u) (hψ : IsLadderSolution ω Ω φ ψ)
    (hs : ∀ n ∉ Set.Icc l u, ψ 0 n = 0)
    {b : (d : ℕ) → ℝ → CutoffState (l - d) (u + d)}
    (hb : ∀ d, IsCutoffSolution ω Ω φ (b d)) (hi : ∀ d, ψ 0 = cutoffEmbed (b d 0))
    (ht : 0 ≤ t) :
    Tendsto (fun d => cutoffEmbed (b d t)) atTop (𝓝 (ψ t)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hlim : Tendsto (fun d : ℕ =>
      (|Ω| / 2 * t) ^ (d + 1) / (d + 1).factorial * ‖ψ 0‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      ((FloorSemiring.tendsto_pow_div_factorial_atTop (|Ω| / 2 * t)).comp
        (tendsto_add_atTop_nat 1)).mul_const ‖ψ 0‖
  refine squeeze_zero (fun _ => norm_nonneg _) (fun d => ?_) hlim
  rw [norm_sub_rev]
  exact norm_sub_cutoff_le_factorial d (by omega) hψ (hb d) (hi d)
    (by simpa only [sub_add_cancel, add_sub_cancel_right] using hs) ht

/-- For a square mirror pulse of area at most `π`, the exact matrix exponential
on rungs `-11, …, 12` has state error at most five parts in ten million. -/
theorem mirror_cutoff (hψ : IsLadderSolution ω Ω φ ψ)
    (hs : ∀ n ∉ Set.Icc (0 : ℤ) 1, ψ 0 n = 0) (hn : ‖ψ 0‖ = 1)
    (ht : 0 ≤ t) (hπ : |Ω| * t ≤ Real.pi) :
    ‖ψ t - cutoffEmbed (evol 1 (cutoffHamiltonian (l := -11) (u := 12) ω Ω φ)
      t (fun i => ψ 0 i.val))‖ ≤ 1 / 2000000 := by
  have h0 : ψ 0 = cutoffEmbed (l := -11) (u := 12) (fun i => ψ 0 i.val) := by
    ext n
    simp only [cutoffEmbed_apply]
    split
    · rfl
    · apply hs
      simp only [Set.mem_Icc] at *
      omega
  refine (norm_sub_cutoff_le_factorial 11 (by norm_num) hψ
    (isCutoffSolution_evol ω Ω φ (l := -11) (u := 12) (fun i => ψ 0 i.val))
    (by simpa using h0) (by norm_num at hs ⊢; exact hs) ht).trans ?_
  rw [hn, mul_one]
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ |Ω| / 2 * t)
    (show |Ω| / 2 * t ≤ 3.15 / 2 by linarith [Real.pi_lt_d2]) 12
  refine (div_le_div_of_nonneg_right hpow (by positivity)).trans ?_
  norm_num [Nat.factorial]

end PhyslibQuantumMechanics.Bragg
