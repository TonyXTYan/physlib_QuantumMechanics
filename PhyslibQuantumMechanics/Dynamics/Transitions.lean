/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.Dyson
import PhyslibQuantumMechanics.OneDimension.Spectrum

/-!
# Transition probabilities under a constant perturbation

## Overview

At time zero switch on a perturbation `V` of the Hamiltonian `H₀`. Removing the
free evolution leaves the interaction-picture Hamiltonian `U₀(-t) V U₀(t)`.
For an initial eigenstate `x` and an orthogonal final eigenstate `y`, the first
Dyson term gives the familiar squared sinc line shape. The remainder gives
an absolute error in the probability at any finite time.

## Key results

* `hasDerivAt_interaction` gives the interaction-picture equation for the exact state.
* `firstAmplitude_eq` evaluates the first-order amplitude, including its phase.
* `firstOrder_norm_sq` gives the probability to leading order in the perturbation.
* `transition_error_le` bounds the difference from the exact probability by
  `ε (2 √P₁ + ε)`, where `P₁` is the leading probability and `ε = (t ‖V‖ / ħ)² / 2`.

## Hypotheses

The operators `H₀` and `V` are bounded and self-adjoint on a complex
Hilbert space. Take `ħ > 0` and `t ≥ 0` for the error estimate. The eigenvalues
may coincide. The bound is useful when `t ‖V‖ / ħ` is small. No continuum or
long-time limit is assumed.
-/

namespace PhyslibQuantumMechanics.Dynamics.Transitions

open Complex (I)
open scoped InnerProductSpace Real
noncomputable section

/-- Leading transition probability for energy difference Δ and squared matrix element w. -/
def firstProbability (ħ t Δ w : ℝ) : ℝ :=
  w * (t / ħ) ^ 2 * Real.sinc (Δ * t / (2 * ħ)) ^ 2

/-- At equal energies the leading probability grows quadratically with time. -/
@[simp] theorem firstProbability_zero_gap (ħ t w : ℝ) :
    firstProbability ħ t 0 w = w * (t / ħ) ^ 2 := by
  simp [firstProbability]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ħ t : ℝ} {H₀ V : E →L[ℂ] E} {x y : E} {e e' : ℝ}

/-- The exact state in the interaction picture, with the free evolution removed. -/
def interaction (ħ : ℝ) (H₀ V : E →L[ℂ] E) (x : E) (t : ℝ) : E :=
  evol ħ H₀ (-t) (evol ħ (H₀ + V) t x)

omit [CompleteSpace E] in
/-- The initial state is the same in both pictures. -/
@[simp] theorem interaction_zero (ħ : ℝ) (H₀ V : E →L[ℂ] E) (x : E) :
    interaction ħ H₀ V x 0 = x := by simp [interaction]

/-- **Interaction-picture equation.** Only the conjugated perturbation drives the state. -/
theorem hasDerivAt_interaction (ħ : ℝ) (H₀ V : E →L[ℂ] E) (x : E) (t : ℝ) :
    HasDerivAt (interaction ħ H₀ V x)
      (gen ħ (heisenberg ħ H₀ V t) (interaction ħ H₀ V x t)) t := by
  have hU (H : E →L[ℂ] E) (s : ℝ) :
      HasDerivAt (evol ħ H) (gen ħ H * evol ħ H s) s :=
    hasDerivAt_comp_ofReal (hasDerivAt_exp_smul_const' (𝕂 := ℂ) (gen ħ H) (s : ℂ))
  have hback : HasDerivAt (fun s => evol ħ H₀ (-s)) (-(gen ħ H₀ * evol ħ H₀ (-t))) t := by
    simpa [Function.comp_def] using (hU H₀ (-t)).scomp t (hasDerivAt_neg t)
  have hd := hback.mul (hU (H₀ + V) t)
  have eq : -(gen ħ H₀ * evol ħ H₀ (-t)) * evol ħ (H₀ + V) t +
      evol ħ H₀ (-t) * (gen ħ (H₀ + V) * evol ħ (H₀ + V) t) =
      gen ħ (heisenberg ħ H₀ V t) * (evol ħ H₀ (-t) * evol ħ (H₀ + V) t) := by
    rw [(commute_gen_evol ħ H₀ (-t)).eq, ← mul_assoc (evol ħ H₀ (-t)) (gen ħ (H₀ + V)),
      show gen ħ (H₀ + V) = gen ħ H₀ + gen ħ V from smul_add _ _ _,
      mul_add, add_mul, neg_mul, neg_add_cancel_left]
    rw [gen, gen, heisenberg, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      ← mul_assoc, mul_assoc (_ * V), evol_mul_neg, mul_one]
  exact ((ContinuousLinearMap.apply ℂ E x).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
    (hd.congr_deriv eq)

/-- Conjugating a self-adjoint perturbation by the free evolution preserves self-adjointness. -/
theorem isSelfAdjoint_heisenberg (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (ħ t : ℝ) :
    IsSelfAdjoint (heisenberg ħ H₀ V t) := by
  have hs (s : ℝ) : star (evol ħ H₀ s) = evol ħ H₀ (-s) := adjoint_evol ħ hH s
  rw [isSelfAdjoint_iff, heisenberg, star_mul, star_mul, hs, hs, neg_neg, hV.star_eq,
    mul_assoc]

/-- The operator norm of the perturbation is the same in both pictures. -/
theorem norm_heisenberg (hH : IsSelfAdjoint H₀) (V : E →L[ℂ] E) (ħ t : ℝ) :
    ‖heisenberg ħ H₀ V t‖ = ‖V‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
    rw [heisenberg, clm_mul_apply, clm_mul_apply, norm_evol_apply ħ hH]
    simpa only [norm_evol_apply ħ hH] using V.le_opNorm (evol ħ H₀ t z)
  · refine V.opNorm_le_bound (norm_nonneg _) fun z => ?_
    have h := (heisenberg ħ H₀ V t).le_opNorm (evol ħ H₀ (-t) z)
    simpa only [heisenberg, clm_mul_apply, norm_evol_apply ħ hH, ← clm_mul_apply
      (evol ħ H₀ t) (evol ħ H₀ (-t)), evol_mul_neg, one_apply_eq_self] using h

/-- Conjugation by free evolution varies continuously in operator norm. -/
lemma continuous_heisenberg (ħ : ℝ) (H₀ V : E →L[ℂ] E) :
    Continuous (heisenberg ħ H₀ V) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_heisenberg ħ V t).continuousAt

/-- The projected first-order amplitude in the interaction picture, from x to y. -/
def firstAmplitude (ħ : ℝ) (H₀ V : E →L[ℂ] E) (x y : E) (t : ℝ) : ℂ :=
  ⟪y, Dyson.term ħ (heisenberg ħ H₀ V) x 1 t⟫_ℂ

/-- A constant-frequency oscillation integrates to a sinc envelope with midpoint phase. -/
lemma integral_phase (ω t : ℝ) :
    (∫ s in (0 : ℝ)..t, Complex.exp (I * ω * s)) =
      Complex.exp (((ω * t / 2 : ℝ) : ℂ) * I) * ((t * Real.sinc (ω * t / 2) : ℝ) : ℂ) := by
  have shift := intervalIntegral.integral_comp_sub_left (a := -(t / 2)) (b := t / 2)
    (fun s : ℝ => Complex.exp (I * ω * s)) (t / 2)
  rw [sub_self, show t / 2 - -(t / 2) = t by ring] at shift
  rw [← shift, ← Spectrum.integral_exp_symm, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma inner_gen (hH : IsSelfAdjoint H₀) (hx : H₀ x = (e : ℂ) • x)
    (hy : H₀ y = (e' : ℂ) • y) (V : E →L[ℂ] E) (ħ s : ℝ) :
    ⟪y, gen ħ (heisenberg ħ H₀ V s) x⟫_ℂ =
      -(I / ħ) * ⟪y, V x⟫_ℂ * Complex.exp (I * (((e' - e) / ħ : ℝ) : ℂ) * s) := by
  rw [gen, smul_apply, inner_smul_right, heisenberg, clm_mul_apply, clm_mul_apply,
    ← adjoint_evol ħ hH, ContinuousLinearMap.adjoint_inner_right,
    evol_apply_eigenvector ħ H₀ hx, evol_apply_eigenvector ħ H₀ hy,
    ContinuousLinearMap.map_smul, inner_smul_left, inner_smul_right]
  simp only [← Complex.exp_conj, map_mul, map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal]
  rw [← mul_assoc (Complex.exp _), ← Complex.exp_add]
  push_cast
  ring_nf

/-- **First-order amplitude.** The time integral factors into the phase at the midpoint
of the interval and a real sinc factor, even when the two energies coincide. -/
theorem firstAmplitude_eq (hH : IsSelfAdjoint H₀) (hx : H₀ x = (e : ℂ) • x)
    (hy : H₀ y = (e' : ℂ) • y) (V : E →L[ℂ] E) (ħ t : ℝ) :
    firstAmplitude ħ H₀ V x y t = -(I / ħ) * ⟪y, V x⟫_ℂ *
      (Complex.exp ((((e' - e) * t / (2 * ħ) : ℝ) : ℂ) * I) *
      ((t * Real.sinc ((e' - e) * t / (2 * ħ)) : ℝ) : ℂ)) := by
  have hc : Continuous fun s => gen ħ (heisenberg ħ H₀ V s) x := by
    unfold gen
    exact ((continuous_const (y := -(I / ħ))).smul (continuous_heisenberg ħ H₀ V)).clm_apply
      continuous_const
  have hi := (innerSL ℂ y).intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
  simp only [innerSL_apply_apply, inner_gen hH hx hy] at hi
  rw [intervalIntegral.integral_const_mul, integral_phase,
    show (e' - e) / ħ * t / 2 = (e' - e) * t / (2 * ħ) by ring] at hi
  exact hi.symm

/-- **The finite-time line shape.** The squared amplitude is the squared matrix
element times `(t / ħ)²` and a squared sinc. -/
theorem firstOrder_norm_sq (hH : IsSelfAdjoint H₀) (hx : H₀ x = (e : ℂ) • x)
    (hy : H₀ y = (e' : ℂ) • y) (V : E →L[ℂ] E) (ħ t : ℝ) :
    ‖firstAmplitude ħ H₀ V x y t‖ ^ 2 =
      firstProbability ħ t (e' - e) (‖⟪y, V x⟫_ℂ‖ ^ 2) := by
  rw [firstAmplitude_eq hH hx hy, firstProbability]
  simp only [norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_real,
    Complex.norm_exp_ofReal_mul_I, Real.norm_eq_abs, mul_pow, div_pow, sq_abs]
  ring

/-- Error in the state after retaining the first correction in the interaction picture. -/
theorem interaction_error_le (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
    (nx : ‖x‖ = 1) (ht : 0 ≤ t) :
    ‖interaction ħ H₀ V x t - (x + Dyson.term ħ (heisenberg ħ H₀ V) x 1 t)‖ ≤
      (t * ‖V‖ / ħ) ^ 2 / 2 := by
  have hd := Dyson.norm_error_le hħ (continuous_heisenberg ħ H₀ V)
    (isSelfAdjoint_heisenberg hH hV ħ) (hasDerivAt_interaction ħ H₀ V x) 1 ht
  have ha : Dyson.action ħ (heisenberg ħ H₀ V) t = t * ‖V‖ / ħ := by
    simp [Dyson.action, norm_heisenberg hH, mul_div_assoc]
  rw [interaction_zero, ha, nx, one_mul] at hd
  norm_num [Nat.factorial] at hd
  simpa only [Dyson.partialSum, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Dyson.term_zero] using hd

omit [CompleteSpace E] in
/-- Project a bound on the first-order state error onto an orthogonal
unit vector. The zeroth-order term then drops out. -/
theorem amplitude_error_of_state (ny : ‖y‖ = 1) (horth : ⟪y, x⟫_ℂ = 0) {δ : ℝ}
    (hd : ‖interaction ħ H₀ V x t - (x + Dyson.term ħ (heisenberg ħ H₀ V) x 1 t)‖ ≤ δ) :
    ‖⟪y, interaction ħ H₀ V x t⟫_ℂ - firstAmplitude ħ H₀ V x y t‖ ≤ δ := by
  let p := x + Dyson.term ħ (heisenberg ħ H₀ V) x 1 t
  have hp : ⟪y, p⟫_ℂ = firstAmplitude ħ H₀ V x y t := by
    unfold p
    rw [inner_add_right, horth, zero_add, firstAmplitude]
  rw [← hp, ← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans (by rw [ny, one_mul]; exact hd)

/-- **Amplitude error.** For orthogonal unit vectors the term of order zero vanishes.
The remainder estimate depends on the norm of the perturbation alone. -/
theorem amplitude_error_le (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
    (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (horth : ⟪y, x⟫_ℂ = 0) (ht : 0 ≤ t) :
    ‖⟪y, interaction ħ H₀ V x t⟫_ℂ - firstAmplitude ħ H₀ V x y t‖ ≤
      (t * ‖V‖ / ħ) ^ 2 / 2 :=
  amplitude_error_of_state ny horth (interaction_error_le hħ hH hV nx ht)

private lemma probability_error {a b : ℂ} {ε : ℝ} (h : ‖a - b‖ ≤ ε) :
    |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ ε * (2 * ‖b‖ + ε) := by
  have he := (norm_nonneg _).trans h
  have h' := (abs_norm_sub_norm_le a b).trans h
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b)), mul_comm]
  exact mul_le_mul h' (by linarith [(abs_le.mp h').2]) (by positivity) he

/-- **Probability error from a state bound.** For a unit final eigenstate
orthogonal to the initial eigenstate, any bound δ on the first-order
remainder controls the error in the squared sinc formula. -/
theorem transition_error_of_state (hH : IsSelfAdjoint H₀) (hx : H₀ x = (e : ℂ) • x)
    (hy : H₀ y = (e' : ℂ) • y) (ny : ‖y‖ = 1) (horth : ⟪y, x⟫_ℂ = 0) {δ : ℝ}
    (hd : ‖interaction ħ H₀ V x t - (x + Dyson.term ħ (heisenberg ħ H₀ V) x 1 t)‖ ≤ δ) :
    let P₁ := firstProbability ħ t (e' - e) (‖⟪y, V x⟫_ℂ‖ ^ 2)
    |‖⟪y, evol ħ (H₀ + V) t x⟫_ℂ‖ ^ 2 - P₁| ≤ δ * (2 * √P₁ + δ) := by
  have h := probability_error (amplitude_error_of_state ny horth hd)
  dsimp only
  rw [← firstOrder_norm_sq hH hx hy, Real.sqrt_sq (norm_nonneg _)]
  simpa only [interaction, norm_inner_eigenvector_evol ħ hH hy] using h

/-- **Finite-time transition probability with error.** For orthogonal normalised
eigenstates of the free Hamiltonian the squared sinc formula controls the exact
transition probability. The estimate also holds at a degenerate energy level. -/
theorem transition_error_le (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
    (hx : H₀ x = (e : ℂ) • x) (hy : H₀ y = (e' : ℂ) • y) (nx : ‖x‖ = 1) (ny : ‖y‖ = 1)
    (horth : ⟪y, x⟫_ℂ = 0) (ht : 0 ≤ t) :
    let P₁ := firstProbability ħ t (e' - e) (‖⟪y, V x⟫_ℂ‖ ^ 2)
    let ε := (t * ‖V‖ / ħ) ^ 2 / 2
    |‖⟪y, evol ħ (H₀ + V) t x⟫_ℂ‖ ^ 2 - P₁| ≤ ε * (2 * √P₁ + ε) :=
  transition_error_of_state hH hx hy ny horth (interaction_error_le hħ hH hV nx ht)

end
end PhyslibQuantumMechanics.Dynamics.Transitions
