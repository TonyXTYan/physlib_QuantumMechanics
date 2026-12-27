/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.AtomicPhysics.Calibration
import PhyslibQuantumMechanics.Dynamics.Rabi

/-!
# Rabi flopping as the zero-linewidth limit

## Overview

The two Hamiltonians use different energy zeros. With Γ = 0 their
excited populations coincide for every time from a ground-state start.
Allowing decay changes this prediction by at most Γt at time t ≥ 0.

## Key results

* `lossless_population` evaluates the matrix exponential through the
  real Bloch equations.
* `rabi_error` compares the radiating atom with any solution of the
  lossless Schrödinger equation in `Rabi`.

## Hypotheses

The drive is real and constant. The Rabi frequency and detuning do
not both vanish. The only source of error in the comparison is the
single Markovian decay channel, with rate Γ ≥ 0.
-/

namespace PhyslibQuantumMechanics.AtomicPhysics

open Real
open scoped ComplexOrder
noncomputable section

private theorem undamped {W Δ Ω : ℝ} (hw : 0 < W) (hw2 : W ^ 2 = Ω ^ 2 + Δ ^ 2) :
    Bloch 0 Δ Ω (fun t => (2 * Δ * Ω / W ^ 2) * sin (W * t / 2) ^ 2)
      (fun t => (2 * Ω / W) * sin (W * t / 2) * cos (W * t / 2))
      (fun t => (Ω ^ 2 / W ^ 2) * sin (W * t / 2) ^ 2) := by
  have d (t : ℝ) := ((hasDerivAt_id' t).const_mul W).div_const 2
  constructor
  · intro t
    convert ((d t).sin.pow 2).const_mul (2 * Δ * Ω / W ^ 2) using 1
    norm_num
    field_simp
  · intro t
    convert (((d t).sin.const_mul (2 * Ω / W)).mul (d t).cos) using 1
    simp only [zero_mul, zero_div, sub_zero, mul_one]
    have trig := Real.sin_sq_add_cos_sq (W * t / 2)
    field_simp
    rw [hw2]
    linear_combination -Ω * (Ω ^ 2 + Δ ^ 2) * trig
  · intro t
    convert ((d t).sin.pow 2).const_mul (Ω ^ 2 / W ^ 2) using 1
    norm_num
    field_simp

/-- With no radiative decay the master equation gives the usual Rabi probability. -/
theorem lossless_population {Ω Δ : ℝ} (hw : Ω ^ 2 + Δ ^ 2 ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    population (propagate 0 Δ Ω t ground) =
      Ω ^ 2 / (Ω ^ 2 + Δ ^ 2) * sin (Rabi.rabiFreq Ω Δ * t / 2) ^ 2 := by
  have hw2 : Rabi.rabiFreq Ω Δ ^ 2 = Ω ^ 2 + Δ ^ 2 := Real.sq_sqrt (by positivity)
  have hp : 0 < Rabi.rabiFreq Ω Δ :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hw.symm)
  have h := bloch_evolve le_rfl Δ Ω ground_posSemidef.isHermitian (density_trace 0 0 0)
  have b := h.contraction (undamped hp hw2) le_rfl ht
  have h0 : xCoord ground = 0 ∧ yCoord ground = 0 ∧ population ground = 0 := by
    simp [xCoord, yCoord, population, ground_eq]
  have hz : ∀ a b c : ℝ, sizeSq a b c ≤ 0 → c = 0 := by
    intro a b c h
    unfold sizeSq at h
    exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a, sq_nonneg b])
  rw [propagate_zero, h0.1, h0.2.1, h0.2.2] at b
  apply sub_eq_zero.mp
  simpa [hw2] using hz _ _ _ (b.trans (by simp [sizeSq]))

/-- Turning on the radiative channel changes the pure-state Rabi prediction
by at most Γt. Both protocols start in the ground state. -/
theorem rabi_error {Γ Δ Ω ħ t : ℝ} (hΓ : 0 ≤ Γ) (ht : 0 ≤ t) (hħ : ħ ≠ 0)
    (hw : Ω ^ 2 + Δ ^ 2 ≠ 0) {ψ : ℝ → Rabi.State}
    (hψ : ∀ s, HasDerivAt ψ (Dynamics.gen ħ (Rabi.ham ħ Ω Δ) (ψ s)) s)
    (h0 : ψ 0 = ![1, 0]) :
    |population (propagate Γ Δ Ω t ground) - Complex.normSq (ψ t 1)| ≤ Γ * t := by
  rw [Rabi.rabi hħ hw hψ h0, ← lossless_population hw ht]
  have tr : ground.trace = 1 := density_trace 0 0 0
  have h := population_error_le hΓ le_rfl ht ground_posSemidef tr tr Δ Ω Δ Ω
  simpa [calibrationRate, abs_of_nonneg hΓ, mul_assoc] using h

end
end PhyslibQuantumMechanics.AtomicPhysics
