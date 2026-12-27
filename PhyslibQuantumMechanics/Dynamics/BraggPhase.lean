/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.BraggObservation

/-!
# Changing the drive phase on the infinite Bragg ladder

## Overview

Increasing the phase by `h` conjugates the dynamics by the diagonal unitary
whose entry on rung `n` is `exp(i n h)`. For input rung `j`, a transition
to `n` thus gains the factor `exp(i (n-j) h)`. In particular the amplitude
from zero to one picks up `exp(i h)` and the amplitude from one to one
stays fixed.

## Key results

* `IsLadderSolution.phase_shift` transports any strong ladder solution.
* `IsLadderSolution.phase_conjugate` compares solutions after rotating the
  initial state back and the final state forwards.
* `CertifiedPulse.path_phase` gives the factor at every rung and time.
* `CertifiedPulse.negative_scan` specialises it to the negative port.

## Hypotheses

The square drive and all ladder frequencies stay fixed during a scan.
The conjugation uses strong solutions with arbitrary real frequencies.
The port formula uses a calibrated pulse of duration `25π`, with the same
phase calibration offset for all settings. It includes every rung.
-/

namespace PhyslibQuantumMechanics.Bragg

noncomputable section

/-- The diagonal unitary with entry `exp(i n h)` on rung `n`. -/
def rungPhase (h : ℝ) : Ladder ≃ₗᵢ[ℂ] Ladder where
  toLinearMap := (freePhase (fun n => n) h).toLinearMap
  invFun := freePhase (fun n => n) (-h)
  left_inv x := by
    ext n
    change ph (n * -h) * (ph (n * h) * x n) = x n
    rw [mul_neg, ← mul_assoc, ph_neg_mul, one_mul]
  right_inv x := by
    ext n
    change ph (n * h) * (ph (n * -h) * x n) = x n
    rw [mul_neg, ← mul_assoc, ph_mul_neg, one_mul]
  norm_map' := norm_freePhase (fun n => n) h

/-- Each integer labels its own phase, including negative rungs. -/
@[simp] lemma rungPhase_apply (h : ℝ) (x : Ladder) (n : ℤ) :
    rungPhase h x n = ph (n * h) * x n := rfl

variable {ω : ℤ → ℝ} {Ω φ : ℝ} {x y : ℝ → Ladder}

/-- Increasing the drive phase rotates the full state and its derivative by
the same diagonal unitary. No bound on the diagonal frequencies is needed. -/
theorem IsLadderSolution.phase_shift (hx : IsLadderSolution ω Ω φ x) (h : ℝ) :
    IsLadderSolution ω Ω (φ + h) (fun t => rungPhase h (x t)) := by
  obtain ⟨v, hv⟩ := hx
  refine ⟨fun t => rungPhase h (v t), fun t => ⟨?_, fun n => ?_⟩⟩
  · exact ((freePhase (fun n => n) h).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hv t).1
  · have up : ph (φ + h) * ph ((↑(n - 1 : ℤ) : ℝ) * h) = ph φ * ph (n * h) := by
      rw [← ph_add, ← ph_add]
      push_cast
      congr 1
      ring
    have down : ph (-(φ + h)) * ph ((↑(n + 1 : ℤ) : ℝ) * h) = ph (-φ) * ph (n * h) := by
      rw [← ph_add, ← ph_add]
      push_cast
      congr 1
      ring
    simp only [rungPhase_apply]
    linear_combination ph (n * h) * (hv t).2 n -
      (((Ω / 2 : ℝ) : ℂ) * x t (n - 1)) * up -
      (((Ω / 2 : ℝ) : ℂ) * x t (n + 1)) * down

/-- For an initial state `y 0`, first apply the inverse unitary, evolve
at phase `φ`, then rotate back. This is evolution at phase `φ + h`. -/
theorem IsLadderSolution.phase_conjugate {h : ℝ} (hx : IsLadderSolution ω Ω φ x)
    (hy : IsLadderSolution ω Ω (φ + h) y) (hi : x 0 = (rungPhase h).symm (y 0)) (t : ℝ) :
    y t = rungPhase h (x t) :=
  congrFun (hy.unique (hx.phase_shift h) (by rw [hi, LinearIsometryEquiv.apply_symm_apply])) t

namespace CertifiedPulse

variable {α β : ℝ} (p : CertifiedPulse α) (q : CertifiedPulse β)

/-- Exact phase covariance of the transition from input `j` to any output
`n`. The actual phases may differ by any `h` at fixed drive and frequencies. -/
theorem path_phase {h : ℝ} (hω : q.freq = p.freq) (hΩ : q.drive = p.drive)
    (hφ : q.phase = p.phase + h) (j : Fin 2) (t : ℝ) (n : ℤ) :
    q.path j t n = ph (((n : ℝ) - j.val) * h) * p.path j t n := by
  have hq := (q.path_spec j).1
  rw [hω, hΩ, hφ] at hq
  have hp := (p.path_spec j).1.smul (ph (-(j.val * h)))
  have hi : ph (-(j.val * h)) • p.path j 0 = (rungPhase h).symm (q.path j 0) := by
    rw [path_zero, path_zero, ket_eq]
    ext k
    change ph (-(j.val * h)) * (lp.single 2 (j.val : ℤ) (1 : ℂ) : Ladder) k =
      ph (k * -h) * (lp.single 2 (j.val : ℤ) (1 : ℂ) : Ladder) k
    rw [lp.single_apply, Pi.single_apply]
    split
    · subst k
      simp [mul_neg]
    · simp
  rw [hp.phase_conjugate hq hi, rungPhase_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← ph_add,
    sub_eq_add_neg, add_mul, neg_mul]

/-- Scan the intended phase from zero to `a`. Both the drive and the
difference between actual and intended phase stay fixed. -/
def scan (p : CertifiedPulse 0) (a : ℝ) : CertifiedPulse a :=
  { p with
    phase := p.phase + a
    calibration := by simpa using p.calibration }

/-- At the only negative port, input zero gains the drive phase
increment and input one gains no phase. -/
theorem negative_scan (p : CertifiedPulse 0) (a : ℝ) (j : Fin 2) :
    (p.scan a).negative j = ph ((1 - (j.val : ℝ)) * a) * p.negative j := by
  simpa only [negative, Int.cast_one] using
    p.path_phase (p.scan a) (h := a) rfl rfl rfl j (25 * Real.pi) 1

end CertifiedPulse
end
end PhyslibQuantumMechanics.Bragg
