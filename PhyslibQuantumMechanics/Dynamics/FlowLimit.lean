/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.UnitaryFlow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Motions whose generators come close to each other

## Overview

An energy that isn't bounded is best known from its inverse `R`. This file shows that the motion in
time depends continuously on `R`: if the inverses converge in norm, so do the motions. That is how
a cut-off can be taken away in time as well.

## Key results

* `IsFlow` : the motion in time that belongs to `R`.
* `exists_isFlow` : there is one for each self-adjoint `R` with dense range.
* `IsFlow.norm_inner_sub_le` : how far two motions come apart.
* `IsFlow.tendsto` : **if the inverses converge, so do the motions.**

## Hypotheses

The limit `R` has dense range, and the other inverses are symmetric. The convergence is for each
state and each time.

-/

namespace PhyslibQuantumMechanics.Dynamics.UnitaryFlow

open Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `U` is the motion in time whose generator has the inverse `R`. -/
structure IsFlow (R : H →L[ℂ] H) (U : ℝ → H →L[ℂ] H) : Prop where
  /-- nothing has moved at the time zero -/
  zero : ∀ x, U 0 x = x
  /-- motions add up -/
  add : ∀ s t x, U s (U t x) = U (s + t) x
  /-- they keep the norm -/
  norm_map : ∀ t x, ‖U t x‖ = ‖x‖
  /-- they are continuous in time -/
  continuous : ∀ x, Continuous fun t => U t x
  /-- and keep what the generator measures -/
  comm : ∀ t x, R (U t x) = U t (R x)
  /-- Schrödinger's equation, written with the inverse of the generator -/
  deriv : ∀ x t, HasDerivAt (fun t => R (U t x)) (-Complex.I • U t x) t

/-- There is a motion for each self-adjoint `R` whose values come close to every state. -/
theorem exists_isFlow [CompleteSpace H] {R : H →L[ℂ] H} (hR : IsSelfAdjoint R)
    (hd : DenseRange R) : ∃ U, IsFlow R U :=
  let ⟨U, h0, h1, h2, h3, h4, h5⟩ := exists_flow hR hd
  ⟨U, h0, h1, h2, h3, h4, h5⟩

/-- Two motions stay close on a smooth state if the inverses of their generators are close. -/
lemma IsFlow.norm_inner_sub_le {R S : H →L[ℂ] H} {U W : ℝ → H →L[ℂ] H} (hU : IsFlow R U)
    (hW : IsFlow S W) (hS : ∀ x y, ⟪S x, y⟫_ℂ = ⟪x, S y⟫_ℂ) (x : H) (t : ℝ) :
    ‖⟪S (W t x), R (U t x)⟫_ℂ - ⟪S x, R x⟫_ℂ‖ ≤ ‖R - S‖ * ‖x‖ ^ 2 * |t| := by
  have hd : ∀ s, HasDerivAt (fun s => ⟪S (W s x), R (U s x)⟫_ℂ)
      (Complex.I * ⟪W s x, (R - S) (U s x)⟫_ℂ) s := fun s => by
    refine ((hW.deriv x s).inner ℂ (hU.deriv x s)).congr_deriv ?_
    rw [inner_smul_right, inner_smul_left, hS, sub_apply, inner_sub_right]
    simp
    ring
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := ‖R - S‖ * ‖x‖ ^ 2)
    (fun s _ => (hd s).hasDerivWithinAt) (fun s _ => ?_) (Set.mem_univ 0) (Set.mem_univ t)
  · simpa [hU.zero, hW.zero] using h
  · rw [norm_mul, Complex.norm_I, one_mul]
    calc ‖⟪W s x, (R - S) (U s x)⟫_ℂ‖ ≤ ‖W s x‖ * ‖(R - S) (U s x)‖ := norm_inner_le_norm _ _
      _ ≤ ‖W s x‖ * (‖R - S‖ * ‖U s x‖) := by gcongr; exact (R - S).le_opNorm _
      _ = _ := by rw [hU.norm_map, hW.norm_map]; ring

/-- **If the inverses of the generators converge, so do the motions**, at every time and for every
state. -/
theorem IsFlow.tendsto {ι : Type*} {l : Filter ι} {R : H →L[ℂ] H} {S : ι → H →L[ℂ] H}
    {U : ℝ → H →L[ℂ] H} {W : ι → ℝ → H →L[ℂ] H} (hU : IsFlow R U)
    (hW : ∀ᶠ i in l, IsFlow (S i) (W i))
    (hS : ∀ᶠ i in l, ∀ x y, ⟪S i x, y⟫_ℂ = ⟪x, S i y⟫_ℂ) (hd : DenseRange R)
    (h : Tendsto S l (𝓝 R)) (x : H) (t : ℝ) : Tendsto (fun i => W i t x) l (𝓝 (U t x)) := by
  have hn : Tendsto (fun i => ‖R - S i‖) l (𝓝 0) := by
    simpa [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.1 h
  have happ : ∀ y, Tendsto (fun i => S i y) l (𝓝 (R y)) := fun y =>
    ((ContinuousLinearMap.apply ℂ H y).continuous.tendsto R).comp h
  have h1 : ∀ y, Tendsto (fun i => S i (W i t y)) l (𝓝 (R (U t y))) := fun y => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 : Tendsto (fun i => √(‖S i y - R y‖ ^ 2 + 2 * (‖R - S i‖ * ‖y‖ ^ 2 * |t|))) l
        (𝓝 0) := by
      have := (((tendsto_iff_norm_sub_tendsto_zero.1 (happ y)).pow 2).add
        (((hn.mul_const (‖y‖ ^ 2)).mul_const |t|).const_mul 2)).sqrt
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
    filter_upwards [hW, hS] with i hWi hSi
    refine Real.le_sqrt_of_sq_le ?_
    have h3 := hU.norm_inner_sub_le hWi hSi y t
    have h4 := @norm_sub_sq ℂ H _ _ _ (S i (W i t y)) (R (U t y))
    have h5 := @norm_sub_sq ℂ H _ _ _ (S i y) (R y)
    rw [hWi.comm, hU.comm, hWi.norm_map, hU.norm_map, ← hWi.comm, ← hU.comm] at h4
    have h6 := (Complex.abs_re_le_norm _).trans h3
    rw [Complex.sub_re] at h6
    rw [RCLike.re_to_complex] at h4 h5
    rw [h4, h5]
    linarith [(abs_le.1 h6).1]
  have h7 : ∀ y, Tendsto (fun i => W i t (R y)) l (𝓝 (U t (R y))) := fun y => by
    have h8 : Tendsto (fun i => W i t (R y - S i y)) l (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h9 : Tendsto (fun i => ‖R y - S i y‖) l (𝓝 0) := by
        simpa [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.1 (happ y)
      refine h9.congr' ?_
      filter_upwards [hW] with i hWi
      rw [hWi.norm_map]
    have h10 := h8.add (h1 y)
    rw [zero_add, hU.comm] at h10
    refine h10.congr' ?_
    filter_upwards [hW] with i hWi
    rw [hWi.comm, ← map_add, sub_add_cancel]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Metric.mem_closure_iff.1 (hd x) (ε / 3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 (h7 y) (ε / 3) (by positivity), hW] with i h8 hWi
  have a : dist (W i t x) (W i t (R y)) < ε / 3 := by
    rwa [dist_eq_norm, ← map_sub, hWi.norm_map, ← dist_eq_norm]
  have b : dist (U t (R y)) (U t x) < ε / 3 := by
    rwa [dist_eq_norm, ← map_sub, hU.norm_map, ← dist_eq_norm, dist_comm]
  calc dist (W i t x) (U t x) ≤ dist (W i t x) (W i t (R y)) + dist (W i t (R y)) (U t (R y)) +
        dist (U t (R y)) (U t x) := dist_triangle4 _ _ _ _
    _ < ε := by linarith

end PhyslibQuantumMechanics.Dynamics.UnitaryFlow
