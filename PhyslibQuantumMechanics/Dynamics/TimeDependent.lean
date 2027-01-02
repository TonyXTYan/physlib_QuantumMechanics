/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# A linear equation of motion whose generator changes in time

## Overview

`TimeEvolution` treats a Hamiltonian that stays the same. Here the generator `A t` may change, and `x' = A(t) x` has no solution in
closed form.

## Key results

* `exists_solution` : **`x' = A(t) x` has a solution for all times** and any start, if `A` is continuous and bounded.
* `exists_solution_of_continuous_apply` : it suffices that `A(t) x(t)` is continuous along every
  continuous path, as for the interaction picture of the infinite Bragg ladder.
* `sqrt_le_add_integral`, `sqrt_le_integral` : the square root of a quantity whose rate is at most `2g√F` changes by at most `∫ g`.

## Hypotheses

The generator is a bounded operator on a complete space, with one bound for all times.
-/

namespace PhyslibQuantumMechanics.Dynamics

open Set Filter MeasureTheory
open scoped BoundedContinuousFunction Topology

section Existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_integral_weight_pos {l M : ℝ} (hl : 0 < l) (hM : 0 ≤ M) {g : ℝ → E} (hg : ∀ s, ‖g s‖ ≤ M * Real.exp (l * |s|)) {t : ℝ}
    (ht : 0 ≤ t) : ‖∫ s in (0 : ℝ)..t, g s‖ ≤ M / l * Real.exp (l * |t|) := by
  have h1 : ‖∫ s in (0 : ℝ)..t, g s‖ ≤ ∫ s in (0 : ℝ)..t, M * Real.exp (l * s) := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ fun s hs => ?_)
      ((by fun_prop : Continuous fun s => M * Real.exp (l * s)).intervalIntegrable _ _)
    have := hg s
    rwa [abs_of_nonneg hs.1.le] at this
  have h2 : ∫ s in (0 : ℝ)..t, M * Real.exp (l * s) = M / l * (Real.exp (l * t) - 1) := by
    have d : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s => M / l * Real.exp (l * s)) (M * Real.exp (l * s)) s := fun s _ => by
      refine ((((hasDerivAt_id s).const_mul l).exp).const_mul (M / l)).congr_deriv ?_
      simp only [id]; field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d ((by fun_prop : Continuous fun s => M * Real.exp (l * s)).intervalIntegrable _ _)]
    simp; ring
  rw [h2] at h1
  rw [abs_of_nonneg ht]
  refine h1.trans ?_
  have : 0 ≤ M / l := by positivity
  nlinarith

private lemma norm_integral_weight {l M : ℝ} (hl : 0 < l) (hM : 0 ≤ M) {g : ℝ → E} (hg : ∀ s, ‖g s‖ ≤ M * Real.exp (l * |s|)) (t : ℝ) :
    ‖∫ s in (0 : ℝ)..t, g s‖ ≤ M / l * Real.exp (l * |t|) := by
  rcases le_total 0 t with ht | ht
  · exact norm_integral_weight_pos hl hM hg ht
  · have h := norm_integral_weight_pos hl hM (g := fun s => g (-s)) (fun s => by simpa using hg (-s)) (neg_nonneg.2 ht)
    rw [intervalIntegral.integral_comp_neg, neg_neg, neg_zero, intervalIntegral.integral_symm, norm_neg, abs_neg] at h
    exact h

/-- A uniformly bounded linear generator continuous along paths gives a global solution.
This includes generators whose dependence on time need not be continuous in operator norm. -/
theorem exists_solution_of_continuous_apply [CompleteSpace E] {A : ℝ → E →L[ℝ] E}
    (cA : ∀ x : ℝ → E, Continuous x → Continuous fun t => A t (x t))
    {C : ℝ} (hC : ∀ t, ‖A t‖ ≤ C) (x₀ : E) :
    ∃ α : ℝ → E, α 0 = x₀ ∧ ∀ t, HasDerivAt α (A t (α t)) t := by
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨l, hl⟩ : ∃ l, l = 2 * C + 1 := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [hl]; positivity
  have wpos : ∀ t : ℝ, 0 < Real.exp (l * |t|) := fun t => Real.exp_pos _
  -- the integral equation for `e^{-l|t|} x(t)`
  have cont : ∀ x : ℝ →ᵇ E, Continuous fun s => Real.exp (l * |s|) • A s (x s) :=
    fun x => Continuous.smul (by fun_prop) (cA x x.continuous)
  have bd : ∀ (x : ℝ →ᵇ E) s, ‖Real.exp (l * |s|) • A s (x s)‖ ≤ C * ‖x‖ * Real.exp (l * |s|) := fun x s => by
    rw [norm_smul, Real.norm_of_nonneg (wpos s).le, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (wpos s).le
    exact ((A s).le_opNorm _).trans (mul_le_mul (hC s) (x.norm_coe_le_norm s) (norm_nonneg _) C0)
  have cI : ∀ x : ℝ →ᵇ E, Continuous fun t => ∫ s in (0 : ℝ)..t, Real.exp (l * |s|) • A s (x s) := fun x =>
    intervalIntegral.continuous_primitive (fun a b => (cont x).intervalIntegrable a b) 0
  have ew : ∀ t, Real.exp (-(l * |t|)) * Real.exp (l * |t|) = 1 := fun t => by rw [← Real.exp_add]; simp
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (ℝ →ᵇ E) → (ℝ →ᵇ E), ∀ x t, Φ x t = Real.exp (-(l * |t|)) • (x₀ + ∫ s in (0 : ℝ)..t, Real.exp (l * |s|) • A s (x s)) := by
    refine ⟨fun x => BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t => Real.exp (-(l * |t|)) • (x₀ + ∫ s in (0 : ℝ)..t, Real.exp (l * |s|) • A s (x s))) ?_ (‖x₀‖ + C * ‖x‖ / l) fun t => ?_,
        fun x t => rfl⟩
    · have := cI x
      fun_prop
    · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h1 := norm_integral_weight l0 (by positivity) (bd x) t
      have h2 := norm_add_le x₀ (∫ s in (0 : ℝ)..t, Real.exp (l * |s|) • A s (x s))
      have h3 : Real.exp (-(l * |t|)) ≤ 1 := Real.exp_le_one_iff.2 (by have := abs_nonneg t; nlinarith)
      calc _ ≤ Real.exp (-(l * |t|)) * (‖x₀‖ + C * ‖x‖ / l * Real.exp (l * |t|)) := by gcongr; linarith
        _ = Real.exp (-(l * |t|)) * ‖x₀‖ + C * ‖x‖ / l * (Real.exp (-(l * |t|)) * Real.exp (l * |t|)) := by ring
        _ ≤ _ := by rw [ew, mul_one]; gcongr; exact mul_le_of_le_one_left (norm_nonneg _) h3
  have contr : ContractingWith (1 / 2) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro t
    have e : Φ x t - Φ y t = Real.exp (-(l * |t|)) • ∫ s in (0 : ℝ)..t, Real.exp (l * |s|) • A s ((x - y) s) := by
      rw [hΦ, hΦ, ← smul_sub, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub ((cont x).intervalIntegrable _ _) ((cont y).intervalIntegrable _ _)]
      congr 2; ext s
      rw [← smul_sub, ← map_sub, sub_apply]
    rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, dist_eq_norm]
    have h1 := norm_integral_weight l0 (by positivity) (bd (x - y)) t
    calc _ ≤ Real.exp (-(l * |t|)) * (C * ‖x - y‖ / l * Real.exp (l * |t|)) := by gcongr
      _ = C / l * ‖x - y‖ * (Real.exp (-(l * |t|)) * Real.exp (l * |t|)) := by ring
      _ ≤ _ := by
        rw [ew, mul_one]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [div_le_iff₀ l0, hl]; push_cast; linarith
  obtain ⟨x, hx⟩ : ∃ x, Φ x = x := ⟨_, contr.fixedPoint_isFixedPt⟩
  have key : ∀ t, Real.exp (l * |t|) • x t = x₀ + ∫ s in (0 : ℝ)..t, A s (Real.exp (l * |s|) • x s) := fun t => by
    have h := hΦ x t
    rw [hx] at h
    rw [h, smul_smul, mul_comm, ew, one_smul]
    simp only [map_smul]
  refine ⟨fun t => Real.exp (l * |t|) • x t, (key 0).trans (by simp), fun t => ?_⟩
  have c1 : Continuous fun s => A s (Real.exp (l * |s|) • x s) := by simpa only [map_smul] using cont x
  have d := (intervalIntegral.integral_hasDerivAt_right (c1.intervalIntegrable 0 t) c1.aestronglyMeasurable.stronglyMeasurableAtFilter
    c1.continuousAt).const_add x₀
  exact d.congr_of_eventuallyEq (Eventually.of_forall key)

/-- A linear equation with a bounded generator continuous in operator norm has a solution for all times. -/
theorem exists_solution [CompleteSpace E] {A : ℝ → E →L[ℝ] E} (cA : Continuous A) {C : ℝ}
    (hC : ∀ t, ‖A t‖ ≤ C) (x₀ : E) :
    ∃ α : ℝ → E, α 0 = x₀ ∧ ∀ t, HasDerivAt α (A t (α t)) t :=
  exists_solution_of_continuous_apply (A := A) (fun _ hx => cA.clm_apply hx) hC x₀

end Existence

/-- **A bound on the growth.** If `F ≥ 0` changes at a rate of at most `2g√F`, then `√F` changes by at most `∫ g`. -/
theorem sqrt_le_add_integral {F F' g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (F0 : ∀ s, 0 ≤ F s) (dF : ∀ s ∈ Icc a b, HasDerivAt F (F' s) s)
    (cg : Continuous g) (g0 : ∀ s, 0 ≤ g s) (hF' : ∀ s ∈ Icc a b, |F' s| ≤ 2 * g s * Real.sqrt (F s)) :
    Real.sqrt (F a) ≤ Real.sqrt (F b) + ∫ s in a..b, g s := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have pos : ∀ s, 0 < F s + ε ^ 2 := fun s => by have := F0 s; positivity
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, h = fun s => Real.sqrt (F s + ε ^ 2) - ∫ u in s..b, g u := ⟨_, rfl⟩
  have dh : ∀ s ∈ Icc a b, HasDerivAt h (F' s / (2 * Real.sqrt (F s + ε ^ 2)) + g s) s := fun s hs => by
    rw [hh]
    have d := intervalIntegral.integral_hasDerivAt_left (cg.intervalIntegrable s b) cg.aestronglyMeasurable.stronglyMeasurableAtFilter
      cg.continuousAt
    exact ((((dF s hs).add_const (ε ^ 2)).sqrt (pos s).ne').sub d).congr_deriv (by ring)
  have mono : MonotoneOn h (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun s hs => (dh s hs).continuousAt.continuousWithinAt)
      (fun s hs => (dh s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
    have hs' := interior_subset hs
    rw [(dh s hs').deriv]
    have r0 := Real.sqrt_pos.2 (pos s)
    have r1 : Real.sqrt (F s) ≤ Real.sqrt (F s + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    have h1 := (abs_le.1 (hF' s hs')).1
    have h2 := mul_le_mul_of_nonneg_left r1 (g0 s)
    rw [← sub_neg_eq_add, sub_nonneg, le_div_iff₀ (by positivity)]
    linarith
  have h1 := mono (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have h2 : h b ≤ Real.sqrt (F b) + ε := by
    rw [hh]
    simp only [intervalIntegral.integral_same, sub_zero]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have := Real.sq_sqrt (F0 b)
    linarith [mul_nonneg (Real.sqrt_nonneg (F b)) hε.le, add_sq (Real.sqrt (F b)) ε]
  have h3 : Real.sqrt (F a) ≤ Real.sqrt (F a + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have h4 := h1.trans h2
  rw [hh] at h4
  dsimp only at h4
  linarith

/-- The same for a quantity that vanishes at the time `b`. -/
theorem sqrt_le_integral {F F' g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (F0 : ∀ s, 0 ≤ F s) (dF : ∀ s ∈ Icc a b, HasDerivAt F (F' s) s)
    (cg : Continuous g) (g0 : ∀ s, 0 ≤ g s) (hF' : ∀ s ∈ Icc a b, |F' s| ≤ 2 * g s * Real.sqrt (F s)) (hb : F b = 0) :
    Real.sqrt (F a) ≤ ∫ s in a..b, g s := by
  simpa [hb] using sqrt_le_add_integral hab F0 dF cg g0 hF'

end PhyslibQuantumMechanics.Dynamics
