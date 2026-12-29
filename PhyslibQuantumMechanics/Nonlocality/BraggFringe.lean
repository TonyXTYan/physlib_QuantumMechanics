/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.BraggPhase
import PhyslibQuantumMechanics.Nonlocality.BraggPair
import PhyslibQuantumMechanics.Nonlocality.Fringe

/-!
# The exact two-atom fringe from two infinite Bragg ladders

## Overview

Fix one reference pulse on each arm at intended phase zero. The two
paths to a joint negative score have reference amplitudes `U` and `V`.
Incrementing the drives' phases by `a` and `b` multiplies the first by
`exp(i(a+b))` and leaves the second unchanged. Thus the signed correlation
has a constant background plus one harmonic, with coefficient
`8 conj(U) V` before division by the input weight.

## Key results

* `singleScore_scan` and `jointScore_scan` give the raw scores at any
  pair of settings, even for zero input weight.
* `scanLaw_scores` gives normalisation, constant singles and the exact
  correlation of the four probabilities for positive input weight.
* `scan_max` and `scan_violation_iff` optimise the signed CHSH value over
  a common phase shift of Bob's two settings in quadrature.

## Hypotheses

Prepare `u|00⟩ + w|11⟩` on two distinguishable atoms. Apply independent
local square pulses of duration `25π` as in `CertifiedPulse`. Hold the
frequencies, strength and phase calibration offset fixed on each arm.
Rung one scores `-1` and all others score `+1`, including leakage.
The scores precede detector losses. No coincidence selection is made.
-/

namespace PhyslibQuantumMechanics.Bragg.BraggPair

open PhyslibQuantumMechanics.Bell
open scoped ComplexConjugate

noncomputable section

variable (p q : CertifiedPulse 0) (u w : ℂ)

/-- Phase-independent part of the raw joint score. -/
def scoreBackground : ℝ :=
  singleScore p u w + singleScore q u w - (‖u‖ ^ 2 + ‖w‖ ^ 2) +
    4 * (‖u * p.negative 0 * q.negative 0‖ ^ 2 + ‖w * p.negative 1 * q.negative 1‖ ^ 2)

/-- Complex coefficient of `exp(-i(a+b))` in the raw joint score. -/
def scoreCoefficient : ℂ :=
  8 * conj (u * p.negative 0 * q.negative 0) * (w * p.negative 1 * q.negative 1)

/-- Changing the drive phase preserves the single score on either arm. -/
theorem singleScore_scan (a : ℝ) :
    singleScore (p.scan a) u w = singleScore p u w := by
  simp only [singleScore, CertifiedPulse.negative_scan, norm_mul, norm_ph, one_mul]

private lemma joint_cross (U V : ℂ) (t : ℝ) :
    4 * ‖ph t * U + V‖ ^ 2 =
      4 * (‖U‖ ^ 2 + ‖V‖ ^ 2) + (8 * conj U * V * ph (-t)).re := by
  have h : (8 * conj U * V * ph (-t)).re = 8 * (V * (ph (-t) * conj U)).re := by
    rw [show 8 * conj U * V * ph (-t) = (8 : ℂ) * (V * (ph (-t) * conj U)) by ring]
    simp [Complex.mul_re]
  rw [h, norm_add_sq (𝕜 := ℂ), RCLike.inner_apply, RCLike.re_to_complex, map_mul,
    conj_ph, norm_mul, norm_ph]
  ring

/-- The unnormalised correlation is exactly one harmonic plus a background.
This form can be integrated before dividing by the full incident weight. -/
theorem jointScore_scan (a b : ℝ) :
    jointScore (p.scan a) (q.scan b) u w =
      fringe (scoreBackground p q u w) (scoreCoefficient p q u w) a b := by
  have h : u * (p.scan a).negative 0 * (q.scan b).negative 0 =
      ph (a + b) * (u * p.negative 0 * q.negative 0) := by
    simp only [CertifiedPulse.negative_scan, Fin.val_zero, Nat.cast_zero, sub_zero,
      one_mul, ph_add]
    ring
  rw [jointScore, singleScore_scan, singleScore_scan, h]
  simp only [CertifiedPulse.negative_scan, Fin.val_one, Nat.cast_one, sub_self, zero_mul,
    ph_zero, one_mul, joint_cross, fringe, scoreBackground, scoreCoefficient]
  ring

/-- Four probabilities obtained by dividing all port weights by the same
input weight `T`. This describes a probability law for `T > 0`. -/
def scanLaw (a b : ℝ) (i j : Fin 2) : ℝ :=
  outcome (p.scan a) (q.scan b) u w i j / (‖u‖ ^ 2 + ‖w‖ ^ 2)

/-- The measured correlation of the normalised port counts. -/
def scanCorr (a b : ℝ) : ℝ := corr (scanLaw p q u w a b)

/-- The probability law for a nonzero input has phase-independent singles.
Its correlation is obtained by dividing both raw coefficients by `T`. -/
theorem scanLaw_scores (hT : 0 < ‖u‖ ^ 2 + ‖w‖ ^ 2) (a b : ℝ) :
    let T := ‖u‖ ^ 2 + ‖w‖ ^ 2
    let r := scanLaw p q u w a b
    (∀ i j, 0 ≤ r i j) ∧ (∑ i, ∑ j, r i j) = 1 ∧
    r 0 0 + r 0 1 - r 1 0 - r 1 1 = singleScore p u w / T ∧
    r 0 0 - r 0 1 + r 1 0 - r 1 1 = singleScore q u w / T ∧
    corr r = fringe (scoreBackground p q u w / T) (scoreCoefficient p q u w / (T : ℂ)) a b := by
  dsimp only
  obtain ⟨ht, hp, hq, hj⟩ := outcome_scores (p.scan a) (q.scan b) u w
  rw [singleScore_scan] at hp hq
  rw [jointScore_scan] at hj
  refine ⟨fun i j => div_nonneg (outcome_nonneg _ _ _ _ i j) hT.le, ?_, ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_two, scanLaw, ← add_div, ← add_assoc]
    rw [ht, div_self hT.ne']
  · simp only [scanLaw, ← add_div, ← sub_div, hp]
  · simp only [scanLaw, ← add_div, ← sub_div, hq]
  · rw [← fringe_div, ← hj, corr]
    simp only [scanLaw]
    ring

/-- Functional form of the correlation, ready for any choice of settings. -/
theorem scanCorr_eq (hT : 0 < ‖u‖ ^ 2 + ‖w‖ ^ 2) :
    scanCorr p q u w = fringe (scoreBackground p q u w / (‖u‖ ^ 2 + ‖w‖ ^ 2))
      (scoreCoefficient p q u w / ((‖u‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : ℂ)) :=
  funext fun a => funext fun b => (scanLaw_scores p q u w hT a b).2.2.2.2

/-- With one incident branch absent, scanning either phase leaves the
normalised correlation constant. -/
theorem scanCorr_one_branch (hT : 0 < ‖u‖ ^ 2 + ‖w‖ ^ 2) (h : u = 0 ∨ w = 0) (a b : ℝ) :
    scanCorr p q u w a b = scoreBackground p q u w / (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
  rw [scanCorr_eq p q u w hT]
  rcases h with rfl | rfl <;> simp [scoreCoefficient]

/-- Optimising a common shift of Bob's settings gives the signed maximum.
Both stations use two phases separated by `π/2`. -/
theorem scan_max (hT : 0 < ‖u‖ ^ 2 + ‖w‖ ^ 2) (a b : ℝ) :
    let T := ‖u‖ ^ 2 + ‖w‖ ^ 2
    let B := scoreBackground p q u w / T
    let K := scoreCoefficient p q u w / (T : ℂ)
    IsGreatest (Set.range fun h => bellS (scanCorr p q u w) a (a + Real.pi / 2)
      (b + h) (b + h + Real.pi / 2)) (2 * B + 2 * Real.sqrt 2 * ‖K‖) := by
  rw [scanCorr_eq p q u w hT]
  exact fringe_max _ _ a b

/-- A signed violation for these settings is possible exactly when the
normalised background plus `√2` times the harmonic magnitude exceeds one. -/
theorem scan_violation_iff (hT : 0 < ‖u‖ ^ 2 + ‖w‖ ^ 2) (a b : ℝ) :
    let T := ‖u‖ ^ 2 + ‖w‖ ^ 2
    let B := scoreBackground p q u w / T
    let K := scoreCoefficient p q u w / (T : ℂ)
    (∃ h, 2 < bellS (scanCorr p q u w) a (a + Real.pi / 2)
      (b + h) (b + h + Real.pi / 2)) ↔ 1 < B + Real.sqrt 2 * ‖K‖ := by
  rw [scanCorr_eq p q u w hT]
  exact fringe_violation_iff _ _ a b

end
end PhyslibQuantumMechanics.Bragg.BraggPair
