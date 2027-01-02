/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.BellPulses

/-!
# Optimising a fringe over a common phase shift

## Overview

A phase-independent background `B` contributes `2B` to signed CHSH.
The oscillating part contributes at most `2√2 ‖K‖`, where `K` is its
complex coefficient. Keep Alice's two settings fixed and shift both
of Bob's by the same amount. With each pair of settings separated
by `π/2`, this reaches the upper bound for arbitrary settings.

## Key results

* `fringe_recover` and `integrable_fringe_coefficients` recover both
  coefficients and their integrability from three settings.
* `integral_fringe` adds complex coefficients before taking a modulus.
* `bellS_fringe_le` applies to any settings and either sign of `B`.
* `bellS_fringe_fixed` evaluates the fixed quadrature settings.
* `bellS_fringe_optimal` gives an explicit optimising phase shift.
* `fringe_max` and `fringe_violation_iff` give the attained maximum
  and the criterion for exceeding two with that sign convention.

## Hypotheses

The phase dependence must have the form `B + Re(K exp(-i(a+b)))`
with fixed `B` and `K`. These claims include `K = 0`. For mixtures the
phases are common to every component and the coefficients integrable.
The functions can also represent unnormalised scores. A Bell test
requires normalisation to the intended trial ensemble.
-/

namespace PhyslibQuantumMechanics.Bell

open Bragg MeasureTheory

noncomputable section

/-- A constant background and one harmonic of the sum of the local phases. -/
def fringe (B : ℝ) (K : ℂ) (a b : ℝ) : ℝ :=
  B + (K * ph (-(a + b))).re

/-- Zero visibility leaves only the background. -/
@[simp] lemma fringe_zero (B a b : ℝ) : fringe B 0 a b = B := by simp [fringe]

/-- Divide both coefficients by the same incident weight. -/
lemma fringe_div (B : ℝ) (K : ℂ) (T a b : ℝ) :
    fringe B K a b / T = fringe (B / T) (K / (T : ℂ)) a b := by
  rw [fringe, fringe, div_mul_eq_mul_div, Complex.div_ofReal_re, add_div]

/-- Affine changes of the score, for example from a phase-independent
contribution of missed detections, preserve the form of the fringe. -/
lemma fringe_affine (B : ℝ) (K : ℂ) (c d a b : ℝ) :
    c * fringe B K a b + d = fringe (c * B + d) ((c : ℂ) * K) a b := by
  rw [fringe, fringe, mul_assoc (c : ℂ), Complex.re_ofReal_mul]
  ring

/-- Three phase pairs determine the background and both quadratures.
The last sign comes from `exp(-iπ/2) = -i`. -/
theorem fringe_recover (B : ℝ) (K : ℂ) :
    (fringe B K 0 0 + fringe B K 0 Real.pi) / 2 = B ∧
    (fringe B K 0 0 - fringe B K 0 Real.pi) / 2 = K.re ∧
    fringe B K 0 (Real.pi / 2) - B = K.im := by
  have hp : ph (-Real.pi) = -1 := by
    rw [← conj_ph, ph, Complex.exp_pi_mul_I, map_neg, map_one]
  have hq : ph (-(Real.pi / 2)) = -Complex.I := by
    rw [← conj_ph, ph, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I, Complex.conj_I]
  simp only [fringe, zero_add, neg_zero, ph_zero, hp, hq, mul_one, mul_neg, Complex.neg_re,
    Complex.mul_I_re]
  constructor
  · ring
  constructor <;> ring

/-- Integrable samples at three phases suffice to integrate the background
and the complex coefficient independently. -/
theorem integrable_fringe_coefficients {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {B : X → ℝ} {K : X → ℂ}
    (h₀ : Integrable (fun x => fringe (B x) (K x) 0 0) μ)
    (hπ : Integrable (fun x => fringe (B x) (K x) 0 Real.pi) μ)
    (hq : Integrable (fun x => fringe (B x) (K x) 0 (Real.pi / 2)) μ) :
    Integrable B μ ∧ Integrable K μ := by
  have hB : Integrable B μ := ((h₀.add hπ).div_const 2).congr
    (Filter.Eventually.of_forall fun x => (fringe_recover (B x) (K x)).1)
  have hr : Integrable (fun x => (K x).re) μ := ((h₀.sub hπ).div_const 2).congr
    (Filter.Eventually.of_forall fun x => (fringe_recover (B x) (K x)).2.1)
  have hi : Integrable (fun x => (K x).im) μ := (hq.sub hB).congr
    (Filter.Eventually.of_forall fun x => (fringe_recover (B x) (K x)).2.2)
  exact ⟨hB, (hr.ofReal.add (hi.ofReal.mul_const Complex.I)).congr
    (Filter.Eventually.of_forall fun x => Complex.re_add_im (K x))⟩

/-- Add raw scores across a distribution of inputs before optimising
a common pair of phases. The complex coefficients can cancel. -/
theorem integral_fringe {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {B : X → ℝ} {K : X → ℂ} (hB : Integrable B μ) (hK : Integrable K μ) (a b : ℝ) :
    (∫ x, fringe (B x) (K x) a b ∂μ) = fringe (∫ x, B x ∂μ) (∫ x, K x ∂μ) a b := by
  have hi := hK.mul_const (ph (-(a + b)))
  have hi' := hi.re
  have he := integral_re hi
  simp only [RCLike.re_to_complex, integral_mul_const] at hi' he
  unfold fringe
  rw [integral_add hB hi', he]

/-- Rewrite a complex harmonic in the cosine convention of `bellS_affine`.
The argument of `-K` is defined even when the amplitude vanishes. -/
theorem fringe_cos (B : ℝ) (K : ℂ) (a b : ℝ) :
    fringe B K a b = ‖K‖ * -Real.cos (a + b - (-K).arg) + B := by
  have hK : K = -((‖K‖ : ℂ) * ph (-K).arg) := by
    simpa only [ph, norm_neg, neg_neg] using
      (congrArg Neg.neg (Complex.norm_mul_exp_arg_mul_I (-K))).symm
  unfold fringe
  conv_lhs => rw [hK]
  rw [neg_mul, mul_assoc, ← ph_add, Complex.neg_re, Complex.re_ofReal_mul, ph_re,
    show (-K).arg + -(a + b) = -(a + b - (-K).arg) by ring, Real.cos_neg]
  ring

/-- At the fixed settings used for a real equal-amplitude pair with ideal
splitters, the imaginary part cancels out of the signed CHSH score. -/
theorem bellS_fringe_fixed (B : ℝ) (K : ℂ) :
    bellS (fringe B K) 0 (Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) =
      2 * B - 2 * Real.sqrt 2 * K.re := by
  have h (a b : ℝ) :
      fringe B K a b = B + (K.re * Real.cos (a + b) + K.im * Real.sin (a + b)) := by
    rw [fringe, Complex.mul_re, ph_re, ph, Complex.exp_ofReal_mul_I_im,
      Real.cos_neg, Real.sin_neg]
    ring
  simp only [bellS, h, zero_add]
  rw [show Real.pi / 2 + 3 * Real.pi / 4 = 5 * Real.pi / 4 by ring,
    show Real.pi / 2 + 5 * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 by ring,
    show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
    show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring,
    Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

/-- A bound on the signed CHSH value with unrestricted settings.
The background can have either sign. -/
theorem bellS_fringe_le (B : ℝ) (K : ℂ) (a₀ a₁ b₀ b₁ : ℝ) :
    bellS (fringe B K) a₀ a₁ b₀ b₁ ≤ 2 * B + 2 * Real.sqrt 2 * ‖K‖ := by
  rw [funext fun a => funext (fringe_cos B K a), bellS_affine]
  have h := (le_abs_self _).trans (abs_bellS_cos_le (-K).arg a₀ a₁ b₀ b₁)
  linarith only [mul_le_mul_of_nonneg_left h (norm_nonneg K)]

/-- A shift of both of Bob's phases that gives the maximum for Alice's
fixed settings `a`, `a + π/2` and Bob's starting settings `b`, `b + π/2`. -/
def fringeShift (K : ℂ) (a b : ℝ) : ℝ := (-K).arg + 3 * Real.pi / 4 - a - b

/-- Both pairs of settings are in quadrature. Bob's common shift alone
attains the upper bound. -/
theorem bellS_fringe_optimal (B : ℝ) (K : ℂ) (a b : ℝ) :
    let h := fringeShift K a b
    bellS (fringe B K) a (a + Real.pi / 2) (b + h) (b + h + Real.pi / 2) =
      2 * B + 2 * Real.sqrt 2 * ‖K‖ := by
  dsimp only
  rw [funext fun x => funext (fringe_cos B K x), bellS_affine]
  have hm : bellS (fun x y => -Real.cos (x + y - (-K).arg))
      a (a + Real.pi / 2) (b + fringeShift K a b) (b + fringeShift K a b + Real.pi / 2) =
      2 * Real.sqrt 2 := by
    rw [← bellS_cos_max (-K).arg]
    unfold bellS fringeShift
    ring_nf
  rw [hm]
  ring

/-- Exact maximum over a common shift, including a constant fringe. -/
theorem fringe_max (B : ℝ) (K : ℂ) (a b : ℝ) :
    IsGreatest (Set.range fun h => bellS (fringe B K) a (a + Real.pi / 2)
      (b + h) (b + h + Real.pi / 2)) (2 * B + 2 * Real.sqrt 2 * ‖K‖) := by
  refine ⟨⟨fringeShift K a b, bellS_fringe_optimal B K a b⟩, ?_⟩
  rintro _ ⟨h, rfl⟩
  exact bellS_fringe_le B K _ _ _ _

/-- A common shift can give a signed CHSH value above two precisely when
`B + √2 ‖K‖ > 1`. -/
theorem fringe_violation_iff (B : ℝ) (K : ℂ) (a b : ℝ) :
    (∃ h, 2 < bellS (fringe B K) a (a + Real.pi / 2) (b + h) (b + h + Real.pi / 2)) ↔
      1 < B + Real.sqrt 2 * ‖K‖ := by
  constructor
  · rintro ⟨h, hh⟩
    linarith only [hh.trans_le (bellS_fringe_le B K _ _ _ _)]
  · intro h
    refine ⟨fringeShift K a b, ?_⟩
    have he := bellS_fringe_optimal B K a b
    dsimp only at he
    linarith only [he, h]

end
end PhyslibQuantumMechanics.Bell
