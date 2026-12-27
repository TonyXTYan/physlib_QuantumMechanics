/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.TimeDependent
import PhyslibQuantumMechanics.Dynamics.TimeEvolution

/-!
# The Dyson series for a time-dependent Hamiltonian

## Overview

Each term is an integral of the previous one, with the latest Hamiltonian acting on the
left. The Hamiltonians at different times need not commute. Iterating the integral
equation on the exact wave, whose norm is constant, gives a remainder bound without
an exponential factor.

## Key results

* `existsUnique_solution` gives a unique solution through every initial state.
* `inner_eq` and `norm_eq` show that the evolution preserves inner products and norms.
* `summable_norm` and `hasSum_solution` give absolute convergence to the solution for `t ≥ 0`.
* `norm_error_le` bounds the error after order `m` by `‖ψ(0)‖ A(t)^(m+1)/(m+1)!`,
  where `A(t) = ∫₀ᵗ ‖H(s)‖/ħ ds`.
* `norm_error_le_of_first` replaces `‖ψ(0)‖` by B at every order when
  `‖ψ(s) - ψ(0)‖ ≤ B A(s)` for all nonnegative s.

## Hypotheses

On a complex Hilbert space take each `H(t)` bounded and self-adjoint, with
`H` continuous in operator norm and `ħ > 0`. The operator norms may grow without
bound as time increases. The construction uses boundedness on compact intervals.
Once a bound on departure from the initial state is supplied, its propagation
to higher orders uses only norm continuity and the evolution equation.
-/

namespace PhyslibQuantumMechanics.Dynamics.Dyson

open Filter Set
open scoped InnerProductSpace Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ħ : ℝ} {H : ℝ → E →L[ℂ] E} {ψ : ℝ → E} {t : ℝ}

/-- Integral of the instantaneous operator norm in units of ħ. -/
def action (ħ : ℝ) (H : ℝ → E →L[ℂ] E) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, ‖H s‖ / ħ

/-- The term of order n. The integration limits impose the time ordering. -/
def term (ħ : ℝ) (H : ℝ → E →L[ℂ] E) (x : E) : ℕ → ℝ → E
  | 0, _ => x
  | n + 1, t => ∫ s in (0 : ℝ)..t, gen ħ (H s) (term ħ H x n s)

/-- Keep the initial state and the first m corrections. -/
def partialSum (ħ : ℝ) (H : ℝ → E →L[ℂ] E) (x : E) (m : ℕ) (t : ℝ) : E :=
  ∑ n ∈ Finset.range (m + 1), term ħ H x n t

/-- The term of order zero is the initial state. -/
@[simp] theorem term_zero (ħ : ℝ) (H : ℝ → E →L[ℂ] E) (x : E) (t : ℝ) :
    term ħ H x 0 t = x := rfl

/-- Each new integral puts the latest generator on the left. -/
theorem term_succ (ħ : ℝ) (H : ℝ → E →L[ℂ] E) (x : E) (n : ℕ) (t : ℝ) :
    term ħ H x (n + 1) t = ∫ s in (0 : ℝ)..t, gen ħ (H s) (term ħ H x n s) := rfl

private lemma norm_gen (hħ : 0 < ħ) (B : E →L[ℂ] E) : ‖gen ħ B‖ = ‖B‖ / ħ := by
  rw [gen, norm_smul, norm_neg, norm_div, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hħ]
  ring

private lemma continuous_gen (cH : Continuous H) (ħ : ℝ) : Continuous fun s => gen ħ (H s) := by
  unfold gen
  fun_prop

variable [CompleteSpace E]

private lemma inner_eq_on (hH : ∀ s, IsSelfAdjoint (H s)) {φ : ℝ → E} {U : Set ℝ}
    (ho : IsOpen U) (hc : IsPreconnected U)
    (hψ : ∀ s ∈ U, HasDerivAt ψ (gen ħ (H s) (ψ s)) s)
    (hφ : ∀ s ∈ U, HasDerivAt φ (gen ħ (H s) (φ s)) s) (ht : t ∈ U) (h0 : 0 ∈ U) :
    ⟪ψ t, φ t⟫_ℂ = ⟪ψ 0, φ 0⟫_ℂ := by
  have hd (s : ℝ) (hs : s ∈ U) : HasDerivAt (fun u => ⟪ψ u, φ u⟫_ℂ) 0 s := by
    refine ((hψ s hs).inner ℂ (hφ s hs)).congr_deriv ?_
    have he : ⟪H s (ψ s), φ s⟫_ℂ = ⟪ψ s, H s (φ s)⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        (hH s).star_eq]
    simp only [gen, smul_apply, inner_smul_left, inner_smul_right,
      he, map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal]
    ring
  exact ho.is_const_of_deriv_eq_zero (f := fun u => ⟪ψ u, φ u⟫_ℂ) hc
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun {s} hs => (hd s hs).deriv) ht h0

/-- Inner products of two solutions are preserved even when H changes in time. -/
theorem inner_eq (hH : ∀ s, IsSelfAdjoint (H s)) {φ : ℝ → E}
    (hψ : ∀ s, HasDerivAt ψ (gen ħ (H s) (ψ s)) s)
    (hφ : ∀ s, HasDerivAt φ (gen ħ (H s) (φ s)) s) (t : ℝ) :
    ⟪ψ t, φ t⟫_ℂ = ⟪ψ 0, φ 0⟫_ℂ :=
  inner_eq_on hH isOpen_univ isPreconnected_univ (fun s _ => hψ s) (fun s _ => hφ s)
    (mem_univ t) (mem_univ 0)

/-- Conservation of probability. -/
theorem norm_eq (hH : ∀ s, IsSelfAdjoint (H s))
    (hψ : ∀ s, HasDerivAt ψ (gen ħ (H s) (ψ s)) s) (t : ℝ) :
    ‖ψ t‖ = ‖ψ 0‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_eq hH hψ hψ, ← norm_eq_sqrt_re_inner]

private lemma unique_on (hH : ∀ s, IsSelfAdjoint (H s)) {φ : ℝ → E} {U : Set ℝ}
    (ho : IsOpen U) (hc : IsPreconnected U)
    (hψ : ∀ s ∈ U, HasDerivAt ψ (gen ħ (H s) (ψ s)) s)
    (hφ : ∀ s ∈ U, HasDerivAt φ (gen ħ (H s) (φ s)) s) (h0 : ψ 0 = φ 0)
    (ht : t ∈ U) (hz : 0 ∈ U) : ψ t = φ t := by
  have hd : ∀ s ∈ U, HasDerivAt (fun u => ψ u - φ u) (gen ħ (H s) (ψ s - φ s)) s :=
    fun s hs => ((hψ s hs).fun_sub (hφ s hs)).congr_deriv (map_sub _ _ _).symm
  simpa [h0, inner_self_eq_zero, sub_eq_zero] using inner_eq_on hH ho hc hd hd ht hz

/-- Two solutions with the same initial state agree at every real time. -/
theorem unique (hH : ∀ s, IsSelfAdjoint (H s)) {φ : ℝ → E}
    (hψ : ∀ s, HasDerivAt ψ (gen ħ (H s) (ψ s)) s)
    (hφ : ∀ s, HasDerivAt φ (gen ħ (H s) (φ s)) s) (h0 : ψ 0 = φ 0) : ψ = φ :=
  funext fun t => unique_on hH isOpen_univ isPreconnected_univ (fun s _ => hψ s)
    (fun s _ => hφ s) h0 (mem_univ t) (mem_univ 0)

/-- A uniformly bounded, norm-continuous self-adjoint Hamiltonian gives a unique global
solution through every initial state. -/
theorem existsUnique_solution_of_bounded (hħ : 0 < ħ) (cH : Continuous H)
    (hH : ∀ s, IsSelfAdjoint (H s)) {C : ℝ} (hC : ∀ s, ‖H s‖ ≤ C) (x : E) :
    ∃! ψ : ℝ → E, ψ 0 = x ∧ ∀ s, HasDerivAt ψ (gen ħ (H s) (ψ s)) s := by
  let G := fun s => (gen ħ (H s)).restrictScalars ℝ
  have cG : Continuous G :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ E E ℝ ℝ).continuous.comp (continuous_gen cH ħ)
  have hG : ∀ s, ‖G s‖ ≤ C / ħ := fun s => by
    unfold G
    rw [ContinuousLinearMap.norm_restrictScalars, norm_gen hħ]
    exact div_le_div_of_nonneg_right (hC s) hħ.le
  obtain ⟨ψ, h0, hd⟩ := exists_solution cG hG x
  exact ⟨ψ, ⟨h0, hd⟩, fun _ h => unique hH h.2 hd (h.1.trans h0.symm)⟩

-- Freeze the Hamiltonian at the endpoints to apply the uniformly bounded result.
private lemma local_solution (hħ : 0 < ħ) (cH : Continuous H) (hH : ∀ s, IsSelfAdjoint (H s))
    (x : E) (R : ℝ) (hR : 0 < R) :
    ∃ φ : ℝ → E, φ 0 = x ∧ ∀ s ∈ Ioo (-R) R, HasDerivAt φ (gen ħ (H s) (φ s)) s := by
  let clip := fun s => min (max s (-R)) R
  have cc : Continuous clip := by unfold clip; fun_prop
  have hclip (s) : clip s ∈ Icc (-R) R :=
    ⟨le_min (le_max_right ..) (by linarith), min_le_right ..⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn cH.continuousOn
  obtain ⟨φ, ⟨h0, hd⟩, _⟩ := existsUnique_solution_of_bounded hħ (cH.comp cc)
    (fun s => hH (clip s)) (fun s => hC _ (hclip s)) x
  refine ⟨φ, h0, fun s hs => ?_⟩
  have he : clip s = s := by simp only [clip, max_eq_left hs.1.le, min_eq_left hs.2.le]
  simpa only [Function.comp_apply, he] using hd s

/-- **Global existence and uniqueness.** For a norm-continuous family of bounded
self-adjoint operators, solutions on overlapping time intervals agree. This gives
a unique global solution even when the operator norms grow without bound. -/
theorem existsUnique_solution (hħ : 0 < ħ) (cH : Continuous H) (hH : ∀ s, IsSelfAdjoint (H s))
    (x : E) : ∃! ψ : ℝ → E, ψ 0 = x ∧ ∀ s, HasDerivAt ψ (gen ħ (H s) (ψ s)) s := by
  let U := fun u : ℝ => Ioo (-(|u| + 1)) (|u| + 1)
  have hu (u : ℝ) : u ∈ U u := abs_lt.mp (by linarith)
  have hz (u : ℝ) : 0 ∈ U u := abs_lt.mp (by rw [abs_zero]; positivity)
  have loc (u : ℝ) := local_solution hħ cH hH x (|u| + 1) (by positivity)
  choose F F0 dF using loc
  let ψ := fun t => F t t
  have hd (t : ℝ) : HasDerivAt ψ (gen ħ (H t) (ψ t)) t := by
    refine (dF t t (hu t)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (hu t)] with u hut
    have hc : Convex ℝ (U u ∩ U t) := (convex_Ioo ..).inter (convex_Ioo ..)
    exact unique_on (ψ := F u) (φ := F t) hH (isOpen_Ioo.inter isOpen_Ioo)
      hc.isPreconnected (fun s hs => dF u s hs.1) (fun s hs => dF t s hs.2)
      ((F0 u).trans (F0 t).symm) ⟨hu u, hut⟩ ⟨hz u, hz t⟩
  exact ⟨ψ, ⟨F0 0, hd⟩, fun _ h => unique hH h.2 hd (h.1.trans (F0 0).symm)⟩

/-- The unique wave with initial state x and Hamiltonian H. -/
def solution (hħ : 0 < ħ) (cH : Continuous H) (hH : ∀ s, IsSelfAdjoint (H s)) (x : E) :
    ℝ → E :=
  (existsUnique_solution hħ cH hH x).exists.choose

/-- The global solution starts at the prescribed state. -/
@[simp] theorem solution_zero (hħ : 0 < ħ) (cH : Continuous H) (hH : ∀ s, IsSelfAdjoint (H s))
    (x : E) : solution hħ cH hH x 0 = x :=
  (existsUnique_solution hħ cH hH x).exists.choose_spec.1

/-- The wave solves the time-dependent Schrödinger equation at every real time. -/
theorem hasDerivAt_solution (hħ : 0 < ħ) (cH : Continuous H) (hH : ∀ s, IsSelfAdjoint (H s))
    (x : E) (t : ℝ) :
    HasDerivAt (solution hħ cH hH x) (gen ħ (H t) (solution hħ cH hH x t)) t :=
  (existsUnique_solution hħ cH hH x).exists.choose_spec.2 t

omit [CompleteSpace E] in
/-- Each time-ordered integral depends continuously on its upper endpoint. -/
theorem continuous_term (cH : Continuous H) (ħ : ℝ) (x : E) (n : ℕ) :
    Continuous (term ħ H x n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact intervalIntegral.continuous_primitive
      (fun a b => ((continuous_gen cH ħ).clm_apply ih).intervalIntegrable a b) 0

/-- The derivative adds the latest Hamiltonian on the left. -/
theorem hasDerivAt_term (cH : Continuous H) (ħ : ℝ) (x : E) (n : ℕ) (t : ℝ) :
    HasDerivAt (term ħ H x (n + 1)) (gen ħ (H t) (term ħ H x n t)) t := by
  have hc := (continuous_gen cH ħ).clm_apply (continuous_term cH ħ x n)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

section Bounds
omit [CompleteSpace E]

private lemma action_deriv (cH : Continuous H) (ħ t : ℝ) :
    HasDerivAt (action ħ H) (‖H t‖ / ħ) t := by
  have hc := cH.norm.div_const ħ
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private lemma step_le (hħ : 0 < ħ) (cH : Continuous H) {f : ℝ → E} {B : ℝ} {n : ℕ}
    (hf : ∀ s, 0 ≤ s → ‖f s‖ ≤ B * action ħ H s ^ n / n.factorial) (ht : 0 ≤ t) :
    ‖∫ s in (0 : ℝ)..t, gen ħ (H s) (f s)‖ ≤ B * action ħ H t ^ (n + 1) / (n + 1).factorial := by
  let bound := fun s => (‖H s‖ / ħ) * (B * action ħ H s ^ n / n.factorial)
  have ca := continuous_iff_continuousAt.2 fun s => (action_deriv cH ħ s).continuousAt
  have cb : Continuous bound := (cH.norm.div_const ħ).mul
    ((continuous_const.mul (ca.pow n)).div_const _)
  have hd (s : ℝ) : HasDerivAt (fun u => B * action ħ H u ^ (n + 1) / (n + 1).factorial)
      (bound s) s := by
    refine ((((action_deriv cH ħ s).pow (n + 1)).const_mul B).div_const _).congr_deriv ?_
    simp only [bound, Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    have h : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have he : (∫ s in (0 : ℝ)..t, bound s) = B * action ħ H t ^ (n + 1) / (n + 1).factorial := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (cb.intervalIntegrable 0 t)]
    simp [action]
  refine le_trans ?_ he.le
  refine intervalIntegral.norm_integral_le_of_norm_le ht
    (Filter.Eventually.of_forall fun s hs => ?_) (cb.intervalIntegrable _ _)
  refine ((gen ħ (H s)).le_opNorm _).trans ?_
  rw [norm_gen hħ]
  exact mul_le_mul_of_nonneg_left (hf s hs.1.le) (by positivity)

/-- Each term carries its own factorial bound, with no symmetry condition. -/
theorem norm_term_le (hħ : 0 < ħ) (cH : Continuous H) (x : E) (n : ℕ) (ht : 0 ≤ t) :
    ‖term ħ H x n t‖ ≤ ‖x‖ * action ħ H t ^ n / n.factorial := by
  induction n generalizing t with
  | zero => simp
  | succ n ih => exact step_le hħ cH (fun _ hs => ih hs) ht

/-- Absolute convergence of the time-ordered series. -/
theorem summable_norm (hħ : 0 < ħ) (cH : Continuous H) (x : E) (ht : 0 ≤ t) :
    Summable fun n => ‖term ħ H x n t‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((Real.summable_pow_div_factorial (action ħ H t)).mul_left ‖x‖)
  simpa only [mul_div_assoc] using norm_term_le hħ cH x n ht

end Bounds

private lemma remainder_step (cH : Continuous H)
    (hψ : ∀ s, HasDerivAt ψ (gen ħ (H s) (ψ s)) s) (n : ℕ) (t : ℝ) :
    ψ t - partialSum ħ H (ψ 0) n t =
      ∫ s in (0 : ℝ)..t, gen ħ (H s) (ψ s -
        ∑ k ∈ Finset.range n, term ħ H (ψ 0) k s) := by
  have cψ : Continuous ψ := continuous_iff_continuousAt.mpr fun s => (hψ s).continuousAt
  have cg := continuous_gen cH ħ
  have hi := (cg.clm_apply cψ).intervalIntegrable (μ := MeasureTheory.volume) 0 t
  have ck (k : ℕ) := cg.clm_apply (continuous_term cH ħ (ψ 0) k)
  simp only [map_sub, map_sum]
  have hi' : IntervalIntegrable
      (fun s => ∑ k ∈ Finset.range n, gen ħ (H s) (term ħ H (ψ 0) k s))
      MeasureTheory.volume 0 t := by
    exact (continuous_finsetSum _ (fun k _ => ck k)).intervalIntegrable 0 t
  rw [intervalIntegral.integral_sub hi hi',
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hψ s) hi,
    intervalIntegral.integral_finsetSum (fun k _ => (ck k).intervalIntegrable 0 t),
    partialSum, Finset.sum_range_succ',
    term_zero]
  simp_rw [term_succ]
  abel

/-- **Propagating a bound on departure from the initial state.** If the
distance to the initial state is at most B times the action at every
nonnegative time, the same B enters the factorial remainder estimate
at every order. No self-adjointness is needed for this step. -/
theorem norm_error_le_of_first (hħ : 0 < ħ) (cH : Continuous H)
    (hψ : ∀ s, HasDerivAt ψ (gen ħ (H s) (ψ s)) s) {B : ℝ}
    (hfirst : ∀ s, 0 ≤ s → ‖ψ s - ψ 0‖ ≤ B * action ħ H s) (m : ℕ) (ht : 0 ≤ t) :
    ‖ψ t - partialSum ħ H (ψ 0) m t‖ ≤ B * action ħ H t ^ (m + 1) / (m + 1).factorial := by
  induction m generalizing t with
  | zero => simpa [partialSum] using hfirst t ht
  | succ m ih =>
    rw [remainder_step cH hψ]
    exact step_le hħ cH (fun _ hs => ih hs) ht

private lemma norm_error_range (hħ : 0 < ħ) (cH : Continuous H) (hH : ∀ s, IsSelfAdjoint (H s))
    (hψ : ∀ s, HasDerivAt ψ (gen ħ (H s) (ψ s)) s) (n : ℕ) (ht : 0 ≤ t) :
    ‖ψ t - ∑ k ∈ Finset.range n, term ħ H (ψ 0) k t‖ ≤ ‖ψ 0‖ * action ħ H t ^ n / n.factorial := by
  induction n generalizing t with
  | zero => simp [norm_eq hH hψ t]
  | succ n ih =>
    rw [← partialSum, remainder_step cH hψ]
    exact step_le hħ cH (fun _ hs => ih hs) ht

/-- **Dyson remainder at finite time.** After order m the error is bounded by the
same expression as the first omitted term. This holds for arbitrary coupling. -/
theorem norm_error_le (hħ : 0 < ħ) (cH : Continuous H) (hH : ∀ s, IsSelfAdjoint (H s))
    (hψ : ∀ s, HasDerivAt ψ (gen ħ (H s) (ψ s)) s) (m : ℕ) (ht : 0 ≤ t) :
    ‖ψ t - partialSum ħ H (ψ 0) m t‖ ≤
      ‖ψ 0‖ * action ħ H t ^ (m + 1) / (m + 1).factorial :=
  norm_error_range hħ cH hH hψ (m + 1) ht

/-- **The Dyson series sums to the Schrödinger solution.** -/
theorem hasSum (hħ : 0 < ħ) (cH : Continuous H) (hH : ∀ s, IsSelfAdjoint (H s))
    (hψ : ∀ s, HasDerivAt ψ (gen ħ (H s) (ψ s)) s) (ht : 0 ≤ t) :
    HasSum (fun n => term ħ H (ψ 0) n t) (ψ t) := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm (summable_norm hħ cH (ψ 0) ht)]
  have hlim := ((Real.summable_pow_div_factorial (action ħ H t)).mul_left ‖ψ 0‖).tendsto_atTop_zero
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim)
  rw [norm_sub_rev]
  simpa only [mul_div_assoc] using norm_error_range hħ cH hH hψ n ht

/-- **Dyson expansion for an arbitrary initial state.** The time-ordered series
converges to the unique global solution at every non-negative time. -/
theorem hasSum_solution (hħ : 0 < ħ) (cH : Continuous H) (hH : ∀ s, IsSelfAdjoint (H s))
    (x : E) (ht : 0 ≤ t) :
    HasSum (fun n => term ħ H x n t) (solution hħ cH hH x t) := by
  simpa only [solution_zero] using hasSum hħ cH hH (hasDerivAt_solution hħ cH hH x) ht

/-- The finite-order bound in terms of the initial state alone. -/
theorem norm_error_solution_le (hħ : 0 < ħ) (cH : Continuous H) (hH : ∀ s, IsSelfAdjoint (H s))
    (x : E) (m : ℕ) (ht : 0 ≤ t) :
    ‖solution hħ cH hH x t - partialSum ħ H x m t‖ ≤
      ‖x‖ * action ħ H t ^ (m + 1) / (m + 1).factorial := by
  simpa only [solution_zero] using norm_error_le hħ cH hH (hasDerivAt_solution hħ cH hH x) m ht

end
end PhyslibQuantumMechanics.Dynamics.Dyson
