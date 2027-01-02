/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.LightLadder
import PhyslibQuantumMechanics.Dynamics.NestedCutoff

/-!
# The size of the finite ladder generator

## Overview

If the retained frequencies have magnitude at most `W`, the generator has Euclidean
operator norm at most `W + |Ω|`. Each of the two shifts costs at most `|Ω|/2`.
All norms here use the zero extension into the infinite ladder.

## Key results

* `norm_cutoff_gen_le` gives the frequency bound used in choosing a time step.
* `norm_sub_cutoff_evol_le` bounds the effect of an error in the pulse duration.

## Hypotheses

All frequencies, the drive and its phase are constant. The frequency bound is
needed only on the retained interval and uses the same energy reference as the pulse.
-/

namespace PhyslibQuantumMechanics.Bragg

open Complex PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Rabi

variable {l u : ℤ} {ω : ℤ → ℝ} {W : ℝ}

private lemma norm_cutoff_le_of_le {x : CutoffState l u} {y : Ladder} (hW : 0 ≤ W)
    (hx : ∀ i : Set.Icc l u, ‖x i‖ ≤ W * ‖y i.val‖) :
    ‖cutoffEmbed x‖ ≤ W * ‖y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← (hasSum_norm_sq (cutoffEmbed x)).tsum_eq, ← (hasSum_norm_sq y).tsum_eq,
    ← tsum_mul_left]
  refine (summable_norm_sq (cutoffEmbed x)).tsum_le_tsum (fun n => ?_)
    ((summable_norm_sq y).mul_left _)
  rw [cutoffEmbed_apply, ← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  split
  · exact hx ⟨n, by assumption⟩
  · rw [norm_zero]
    positivity

private lemma norm_cutoff_hop_le (Ω φ : ℝ) (k : ℤ) (x : CutoffState l u) :
    ‖cutoffEmbed (l := l) (u := u) (fun i =>
      ((Ω / 2 : ℝ) : ℂ) * ph φ * cutoffEmbed x (i.val - k))‖ ≤ |Ω| / 2 * ‖cutoffEmbed x‖ := by
  have h : ‖step k (cutoffEmbed x)‖ ≤ ‖cutoffEmbed x‖ := by
    simpa using (step k).le_of_opNorm_le (norm_step_le k) (cutoffEmbed x)
  refine (norm_cutoff_le_of_le (by positivity : 0 ≤ |Ω| / 2)
    (y := step k (cutoffEmbed x)) ?_).trans (mul_le_mul_of_nonneg_left h (by positivity))
  intro i
  simp only [step_apply, norm_mul, norm_ph, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_two, le_refl]

/-- The Euclidean norm of the finite generator is bounded by the largest absolute
diagonal frequency plus the absolute drive strength. -/
theorem norm_cutoff_gen_le (Ω φ : ℝ) (hW : 0 ≤ W) (hw : ∀ n ∈ Set.Icc l u, |ω n| ≤ W)
    (x : CutoffState l u) :
    ‖cutoffEmbed (gen 1 (cutoffHamiltonian ω Ω φ) x)‖ ≤ (W + |Ω|) * ‖cutoffEmbed x‖ := by
  let d : CutoffState l u := fun i => (ω i.val : ℂ) * x i
  let b (k : ℤ) (θ : ℝ) : CutoffState l u := fun i =>
    ((Ω / 2 : ℝ) : ℂ) * ph θ * cutoffEmbed x (i.val - k)
  have eq : cutoffHamiltonian ω Ω φ x = d + b 1 φ + b (-1) (-φ) := by
    funext i
    change _ + _ + _ * cutoffEmbed x (i.val + 1) = _ + _ + _ * cutoffEmbed x (i.val - -1)
    rw [sub_neg_eq_add]
  have hd : ‖cutoffEmbed d‖ ≤ W * ‖cutoffEmbed x‖ := by
    apply norm_cutoff_le_of_le hW
    intro i
    rw [cutoffEmbed_apply, dite_eq_left i.property]
    simp only [d, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hw _ i.property) (norm_nonneg _)
  simp only [gen, Complex.ofReal_one, div_one, smul_apply, map_smul, norm_smul, norm_neg,
    norm_I, one_mul, eq, map_add]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add hd (norm_cutoff_hop_le Ω φ 1 x))) (norm_cutoff_hop_le Ω (-φ) (-1) x)).trans_eq ?_)
  ring

/-- An error in the duration costs at most the time error times the generator
bound and the initial norm. This also controls using a rational pulse duration. -/
theorem norm_sub_cutoff_evol_le (Ω φ : ℝ) (hW : 0 ≤ W) (hw : ∀ n ∈ Set.Icc l u, |ω n| ≤ W)
    {a : ℝ → CutoffState l u} (ha : IsCutoffSolution ω Ω φ a) (s t : ℝ) :
    ‖cutoffEmbed (a s) - cutoffEmbed (a t)‖ ≤
        (W + |Ω|) * ‖cutoffEmbed (a 0)‖ * |s - t| := by
  have hd : ∀ r, HasDerivAt (fun v => cutoffEmbed (a v))
      (cutoffEmbed (gen 1 (cutoffHamiltonian ω Ω φ) (a r))) r := fun r =>
    (cutoffEmbed.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt r (ha r)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun v => cutoffEmbed (a v)) (s := Set.univ) (C := (W + |Ω|) * ‖cutoffEmbed (a 0)‖)
    (fun r _ => (hd r).hasDerivWithinAt)
    (fun r _ => (norm_cutoff_gen_le Ω φ hW hw (a r)).trans_eq
      (by rw [norm_cutoff_eq ha r]))
    convex_univ (Set.mem_univ t) (Set.mem_univ s)
  simpa only [Real.norm_eq_abs] using h

end PhyslibQuantumMechanics.Bragg
