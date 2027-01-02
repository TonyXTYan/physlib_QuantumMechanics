/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.GoldenRule
import PhyslibQuantumMechanics.Dynamics.SpectralWeight
import PhyslibQuantumMechanics.Dynamics.Stability

/-!
# A weak-coupling limit for exact transition probabilities

## Overview

Start in a unit eigenvector x of H₀ and evolve with H₀ + gV. The probability
of leaving the initial state is one minus the survival probability. Its leading
term is determined by the spectral density of Vx under the free Hamiltonian.
The density bound controls the first correction by a constant times g√t.
Using this correction in the trial wave bounds the remaining error by a
constant times g²t√t.

## Key results

* `first_norm_sq` obtains the integrated line shape from a free autocorrelation.
* `first_norm_le` bounds the first correction by a constant times √t at unit coupling.
* `scaled_error_le` compares the exact and leading transition amplitudes in norm.
* `goldenRule_exact` gives the golden-rule coefficient for exact evolution in
  a joint long-time and weak-coupling limit.

## Hypotheses

H₀ and V are bounded and self-adjoint on a complex Hilbert space, ħ is positive
and the expectation of V in x vanishes. The free autocorrelation of Vx has an
integrable, bounded spectral density W continuous and nonnegative at the
initial energy.
For the limit, the coupling is positive and fixed throughout each run of
duration t. Across runs we require g(t) t → 0 as t → ∞. This sufficient
regime concerns small transition probabilities and makes no assumption of
exponential decay.
-/

namespace PhyslibQuantumMechanics.Dynamics.Transitions

open Filter MeasureTheory
open Complex (I)
open scoped InnerProductSpace Real Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ħ t g e C : ℝ} {H₀ V : E →L[ℂ] E} {x : E} {W : ℝ → ℝ}

/-- The free spectral density of a vector y, expressed by its autocorrelation.
The sign in the Fourier integral corresponds to free evolution at time −s. -/
def HasDensity (ħ : ℝ) (H₀ : E →L[ℂ] E) (y : E) (W : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, ⟪y, evol ħ H₀ (-s) y⟫_ℂ =
    ∫ E : ℝ, (W E : ℂ) * Complex.exp (I * (↑(E / ħ) : ℂ) * (s : ℂ))

private lemma correlation (hH : IsSelfAdjoint H₀) (hx : H₀ x = (e : ℂ) • x)
    (hw : HasDensity ħ H₀ (V x) W) (s u : ℝ) :
    ⟪heisenberg ħ H₀ V s x, heisenberg ħ H₀ V u x⟫_ℂ =
      ∫ E : ℝ, (W E : ℂ) *
        Complex.exp (I * (((E - e) / ħ : ℝ) : ℂ) * ((u : ℂ) - s)) := by
  simp only [heisenberg, clm_mul_apply, evol_apply_eigenvector ħ H₀ hx,
    ContinuousLinearMap.map_smul, inner_smul_left, inner_smul_right]
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_evol ħ hH, neg_neg,
    ← clm_mul_apply, ← evol_add, show s + -u = -(u - s) by ring, hw,
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun E => ?_)
  simp only [← Complex.exp_conj, map_mul, map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal]
  rw [mul_left_comm _ (W E : ℂ), mul_left_comm _ (W E : ℂ), ← mul_assoc (Complex.exp _),
    ← Complex.exp_add, ← Complex.exp_add]
  push_cast
  ring_nf

/-- The first Dyson correction has a squared norm given by the continuum
integral. This uses a spectral density for Vx, without continuum eigenvectors. -/
theorem first_norm_sq (hħ : 0 < ħ) (ht : 0 ≤ t) (hH : IsSelfAdjoint H₀)
    (hx : H₀ x = (e : ℂ) • x) (hw : HasDensity ħ H₀ (V x) W) (hi : Integrable W) :
    ‖Dyson.term ħ (heisenberg ħ H₀ V) x 1 t‖ ^ 2 =
      ∫ E, firstProbability ħ t (E - e) (W E) :=
  integral_source_norm_sq hħ ht ((continuous_heisenberg ħ H₀ V).clm_apply continuous_const)
    hi (correlation hH hx hw)

/-- The norm of the first correction grows at most as √t for a bounded
spectral density. Compare the energy integral with the flat density C. -/
theorem first_norm_le (hħ : 0 < ħ) (ht : 0 ≤ t) (hH : IsSelfAdjoint H₀)
    (hx : H₀ x = (e : ℂ) • x) (hw : HasDensity ħ H₀ (V x) W) (hi : Integrable W)
    (hm : Measurable W) (hb : ∀ E, |W E| ≤ C) :
    ‖Dyson.term ħ (heisenberg ħ H₀ V) x 1 t‖ ≤ √(2 * Real.pi / ħ * C) * √t := by
  rcases ht.eq_or_lt with h | ht
  · subst t
    simp [Dyson.term_succ]
  have hC := (abs_nonneg _).trans (hb e)
  have hflat := rate_flat hħ ht e C
  rw [firstRate, div_eq_iff ht.ne'] at hflat
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [first_norm_sq hħ ht.le hH hx hw hi, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt ht.le, ← hflat]
  refine integral_mono (integrable_firstProbability hħ ht e hm hb)
    (integrable_firstProbability hħ ht e measurable_const
      (fun _ => show |C| ≤ C by rw [abs_of_nonneg hC])) (fun E => ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hb E)) (sq_nonneg _)) (sq_nonneg _)

omit [CompleteSpace E] in
private lemma term_smul (ħ g t : ℝ) (H₀ V : E →L[ℂ] E) (x : E) :
    Dyson.term ħ (heisenberg ħ H₀ (g • V)) x 1 t =
      g • Dyson.term ħ (heisenberg ħ H₀ V) x 1 t := by
  rw [Dyson.term_succ, Dyson.term_succ, ← intervalIntegral.integral_smul]
  simp only [Dyson.term_zero, heisenberg, gen, smul_apply, clm_mul_apply,
    ContinuousLinearMap.map_smul_of_tower, smul_comm (-(I / (ħ : ℂ))) g]

/-- Exact probability to leave the initial state x, for a unit vector x. -/
def departure (ħ : ℝ) (H₀ V : E →L[ℂ] E) (x : E) (g t : ℝ) : ℝ :=
  1 - ‖⟪x, evol ħ (H₀ + g • V) t x⟫_ℂ‖ ^ 2

private def outside (x y : E) : E := y - ⟪x, y⟫_ℂ • x

omit [CompleteSpace E] in
private lemma outside_sq (nx : ‖x‖ = 1) (y : E) :
    ‖outside x y‖ ^ 2 = ‖y‖ ^ 2 - ‖⟪x, y⟫_ℂ‖ ^ 2 := by
  rw [outside, norm_sub_sq (𝕜 := ℂ), inner_smul_right, ← inner_conj_symm y x,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_smul, nx, mul_one]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  ring

omit [CompleteSpace E] in
private lemma outside_le (nx : ‖x‖ = 1) (y z : E) :
    ‖outside x y - outside x z‖ ≤ ‖y - z‖ := by
  rw [show outside x y - outside x z = outside x (y - z) by
    unfold outside; rw [inner_sub_right, sub_smul]; abel]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [outside_sq nx]; simp)

private lemma outside_interaction (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
    (hx : H₀ x = (e : ℂ) • x) (nx : ‖x‖ = 1) (ħ g t : ℝ) :
    ‖outside x (interaction ħ H₀ (g • V) x t)‖ ^ 2 = departure ħ H₀ V x g t := by
  rw [outside_sq nx, interaction, norm_evol_apply ħ hH,
    norm_evol_apply ħ (hH.add ((IsSelfAdjoint.all g).smul hV)), nx, one_pow,
    norm_inner_eigenvector_evol ħ hH hx, departure]

private lemma outside_leading (hH : IsSelfAdjoint H₀)
    (hx : H₀ x = (e : ℂ) • x) (nx : ‖x‖ = 1) (hz : ⟪x, V x⟫_ℂ = 0) (ħ g t : ℝ) :
    outside x (x + Dyson.term ħ (heisenberg ħ H₀ (g • V)) x 1 t) =
      g • Dyson.term ħ (heisenberg ħ H₀ V) x 1 t := by
  have h : firstAmplitude ħ H₀ V x x t = 0 := by
    rw [firstAmplitude_eq hH hx hx, hz, mul_zero, zero_mul]
  rw [term_smul, outside, inner_add_right, inner_self_eq_norm_sq_to_K, nx]
  rw [show g • Dyson.term ħ (heisenberg ħ H₀ V) x 1 t =
    (g : ℂ) • Dyson.term ħ (heisenberg ħ H₀ V) x 1 t by rfl, inner_smul_right]
  unfold firstAmplitude at h
  simp [h]

/-- A finite-time estimate on the square roots of the scaled probabilities.
The factor g t controls the error in the joint limit. -/
theorem scaled_error_le (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
    (hx : H₀ x = (e : ℂ) • x) (nx : ‖x‖ = 1) (hz : ⟪x, V x⟫_ℂ = 0)
    (hw : HasDensity ħ H₀ (V x) W) (hi : Integrable W)
    (hm : Measurable W) (hb : ∀ E, |W E| ≤ C) (ht : 0 < t) (hg : 0 < g) :
    |√(departure ħ H₀ V x g t / (g ^ 2 * t)) - √(firstRate ħ e W t)| ≤
      (‖V‖ / ħ * √(2 * Real.pi / ħ * C)) * (g * t) := by
  let y := interaction ħ H₀ (g • V) x t
  let z := x + Dyson.term ħ (heisenberg ħ H₀ (g • V)) x 1 t
  let v := Dyson.term ħ (heisenberg ħ H₀ V) x 1 t
  let A := √(2 * Real.pi / ħ * C)
  have he : ‖y - z‖ ≤ t * (g * ‖V‖ * (g * (A * √t)) / ħ) := by
    have h := Stability.first_remainder_le hħ ht.le (continuous_heisenberg ħ H₀ (g • V))
      (isSelfAdjoint_heisenberg hH ((IsSelfAdjoint.all g).smul hV) ħ)
      (hasDerivAt_interaction ħ H₀ (g • V) x)
      (B := g * ‖V‖) (D := g * (A * √t))
      (fun s _ => by rw [norm_heisenberg hH, norm_smul, Real.norm_of_nonneg hg.le])
      (fun s hs => by
        rw [interaction_zero, term_smul, norm_smul, Real.norm_of_nonneg hg.le]
        exact mul_le_mul_of_nonneg_left ((first_norm_le hħ hs.1 hH hx hw hi hm hb).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.2) (Real.sqrt_nonneg _))) hg.le)
    simpa only [interaction_zero] using h
  have hdiff := (abs_norm_sub_norm_le (outside x y) (outside x z)).trans
    ((outside_le nx y z).trans he)
  have hv : firstRate ħ e W t = ‖v‖ ^ 2 / t := by
    rw [firstRate, first_norm_sq hħ ht.le hH hx hw hi]
  have hz' : outside x z = g • v := outside_leading hH hx nx hz ħ g t
  rw [hz', norm_smul, Real.norm_of_nonneg hg.le] at hdiff
  have hy : departure ħ H₀ V x g t = ‖outside x y‖ ^ 2 :=
    (outside_interaction hH hV hx nx ħ g t).symm
  rw [hy, hv, Real.sqrt_div (sq_nonneg _), Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hg.le]
  have hs : 0 < √t := Real.sqrt_pos.mpr ht
  calc
    _ = |‖outside x y‖ - g * ‖v‖| / (g * √t) := by
        have eq : ‖outside x y‖ / (g * √t) - ‖v‖ / √t =
            (‖outside x y‖ - g * ‖v‖) / (g * √t) := by field_simp
        rw [eq, abs_div, abs_of_pos (mul_pos hg hs)]
    _ ≤ (t * (g * ‖V‖ * (g * (A * √t)) / ħ)) / (g * √t) :=
      div_le_div_of_nonneg_right hdiff (by positivity)
    _ = _ := by unfold A; field_simp

/-- **Fermi's golden rule for the exact departure probability.** For a positive
coupling g(t) with g(t) t → 0, divide the probability after time t by
g(t)² t. The limit is 2π times the spectral density at the initial energy
divided by ħ. In each evolution the coupling is constant. -/
theorem goldenRule_exact (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
    (hx : H₀ x = (e : ℂ) • x) (nx : ‖x‖ = 1) (hz : ⟪x, V x⟫_ℂ = 0)
    (hw : HasDensity ħ H₀ (V x) W) (hi : Integrable W)
    (hm : Measurable W) (hb : ∀ E, |W E| ≤ C) (hc : ContinuousAt W e)
    (hp : 0 ≤ W e) {coupling : ℝ → ℝ}
    (hg : ∀ᶠ t in atTop, 0 < coupling t)
    (hs : Tendsto (fun t => coupling t * t) atTop (𝓝 0)) :
    Tendsto (fun t => departure ħ H₀ V x (coupling t) t / (coupling t ^ 2 * t)) atTop
      (𝓝 (2 * Real.pi / ħ * W e)) := by
  let P := fun t => departure ħ H₀ V x (coupling t) t / (coupling t ^ 2 * t)
  have hd : Tendsto (fun t => √(P t) - √(firstRate ħ e W t)) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (show Tendsto (fun t => ‖V‖ / ħ * √(2 * Real.pi / ħ * C) * (coupling t * t)) atTop (𝓝 0)
        by simpa using hs.const_mul (‖V‖ / ħ * √(2 * Real.pi / ħ * C)))
    filter_upwards [eventually_gt_atTop 0, hg] with t ht hg'
    rw [Real.dist_eq, sub_zero]
    exact scaled_error_le hħ hH hV hx nx hz hw hi hm hb ht hg'
  have h := (hd.add (tendsto_firstRate hħ hm hb hc).sqrt).pow 2
  simp only [sub_add_cancel, zero_add, Real.sq_sqrt (show 0 ≤ 2 * Real.pi / ħ * W e by positivity)] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  apply Real.sq_sqrt
  unfold P
  rw [← outside_interaction hH hV hx nx]
  positivity

end
end PhyslibQuantumMechanics.Dynamics.Transitions
