/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.AtomicPhysics.ShelvingRates
import PhyslibQuantumMechanics.AtomicPhysics.ShelvingSurvival
import PhyslibQuantumMechanics.AtomicPhysics.Transient

/-!
# Integrated brightness during shelving

## Overview

Let d be the dark population, p the excited population and R the rate
of the closed two-level transition with the same linewidth and drive.
The two-level transient correction F, applied without rescaling the
driven block, obeys F′ = Γp − R(1 − d). Combining this with the balance
law d′ = βΓp − κd eliminates the dark population. The integrated bright
rate follows from the initial and final values of κF + Rd.

## Key results

* `delay_bound` controls the transient correction by the weight in the
  two driven levels.
* `delay_deriv` gives the differential identity on the full dynamics.
* `bright_integral` evaluates the integral by the two endpoint states.
* `bright_without_return` bounds total bright emission even for a
  drive which stays on indefinitely.

## Hypotheses

The initial state has trace one. The bounds use positivity and
forward time. A bright photon is counted for each direct return
from the excited to the ground state. In this ideal model the detector
does not respond to shelving or repumping.
-/

namespace PhyslibQuantumMechanics.AtomicPhysics.Shelving

open Matrix Complex Lindblad
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

/-- Evolution of an input state A for time t. -/
def flow (Γ Δ Ω β κ : ℝ) (A : Mat) (t : ℝ) :=
  evolve (drive Δ Ω) (jumps Γ β κ) t A

/-- The initial value of the flow. -/
@[simp] theorem flow_zero (Γ Δ Ω β κ : ℝ) (A : Mat) : flow Γ Δ Ω β κ A 0 = A := by
  simp [flow]

/-- The original optical Bloch correction evaluated on the driven
subspace, with no division by its weight. -/
def delay (Γ Δ Ω : ℝ) (A : Mat) :=
  offset Γ Δ Ω (2 * (A 0 1).re) (2 * (A 0 1).im) (A 1 1).re

variable {Γ Δ Ω β κ T : ℝ} {A : Mat}

private theorem mass (h1 : A.trace = 1) : (A 0 0).re + (A 1 1).re = 1 - dark A := by
  rw [trace_fin_three] at h1
  rw [eq_sub_iff_add_eq, dark, ← add_re, ← add_re, h1, one_re]

/-- The absolute correction is at most the total remaining population
on the two-level transition. In particular it vanishes for a dark atom. -/
theorem delay_bound (hΓ : 0 < Γ) (Δ Ω : ℝ) (hA : A.PosSemidef) (h1 : A.trace = 1) :
    |delay Γ Δ Ω A| ≤ 1 - dark A := by
  have hd := (hA.submatrix (Fin.castSucc : Fin 2 → Fin 3)).det_nonneg
  rw [det_fin_two] at hd
  change 0 ≤ A 0 0 * A 1 1 - A 0 1 * A 1 0 at hd
  rw [← hA.isHermitian.apply 1 0, Complex.star_def, mul_conj] at hd
  have h : (0 : ℝ) ≤ (A 0 0 * A 1 1 - ↑(normSq (A 0 1))).re := hd.1
  have h0 : (0 : ℝ) ≤ (A 0 0).re := (hA.diag_nonneg (i := 0)).1
  have h2 : (0 : ℝ) ≤ (A 1 1).re := (hA.diag_nonneg (i := 1)).1
  have him : (0 : ℝ) = (A 0 0).im := (hA.diag_nonneg (i := 0)).2
  rw [sub_re, mul_re, ofReal_re, ← him, zero_mul, sub_zero, normSq_apply] at h
  rw [← mass h1, ← sq_le_sq₀ (abs_nonneg _) (add_nonneg h0 h2), sq_abs, delay]
  have hF := offset_bound hΓ Δ Ω (2 * (A 0 1).re) (2 * (A 0 1).im) (A 1 1).re
  unfold sizeSq at hF
  nlinarith only [h, hF, sq_nonneg (A 0 0).re, mul_nonneg h0 h2]

private theorem delay_generator (hΓ : 0 < Γ) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hκ : 0 ≤ κ) (Δ Ω : ℝ) (hh : A.IsHermitian) (h1 : A.trace = 1) :
    delay Γ Δ Ω (generator (drive Δ Ω) (jumps Γ β κ) A) =
      Γ * (A 1 1).re - scattering Γ Δ Ω * (1 - dark A) := by
  have hi : (A 0 0).im = 0 := by
    rw [← conj_eq_iff_re.mp (hh.apply 0 0), ofReal_im]
  have hj : (A 1 1).im = 0 := by
    rw [← conj_eq_iff_re.mp (hh.apply 1 1), ofReal_im]
  have hw := width_pos hΓ Δ Ω
  rw [delay, generator_eq hΓ.le hβ hκ, ← mass h1, offset, scattering, excitation]
  simp [drive, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
    single_apply, mul_re, mul_im, hi, hj, ← hh.apply 1 0]
  field_simp
  unfold width
  ring

/-- The derivative subtracts the two-level rate times the weight
still in the driven levels. This formula also holds with the return off. -/
theorem delay_deriv (hΓ : 0 < Γ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 ≤ κ)
    (Δ Ω : ℝ) (hh : A.IsHermitian) (h1 : A.trace = 1) (t : ℝ) :
    HasDerivAt (fun s => delay Γ Δ Ω (flow Γ Δ Ω β κ A s))
      (Γ * (flow Γ Δ Ω β κ A t 1 1).re -
        scattering Γ Δ Ω * (1 - dark (flow Γ Δ Ω β κ A t))) t := by
  have h := delay_generator hΓ hβ hκ Δ Ω
    (isHermitian_evolve (drive_hermitian Δ Ω) (jumps Γ β κ) t hh)
    ((trace_evolve_of_matrix _ _ _ _).trans h1)
  have d := fun i j => hasDerivAt_evolve_entry (drive Δ Ω) (jumps Γ β κ) A t i j
  have dx := (reCLM.hasFDerivAt.comp_hasDerivAt t (d 0 1)).const_mul 2
  have dy := (imCLM.hasFDerivAt.comp_hasDerivAt t (d 0 1)).const_mul 2
  have dp := reCLM.hasFDerivAt.comp_hasDerivAt t (d 1 1)
  unfold flow
  rw [← h]
  exact ((((dx.const_mul (2 * Δ * Ω)).sub (dy.const_mul (Γ * Ω))).sub
    (dp.const_mul (Γ ^ 2 + 4 * Δ ^ 2))).div_const (width Γ Δ Ω))

/-- Exact dark-state balance along the evolution, including κ = 0. -/
theorem dark_flow_deriv (hΓ : 0 ≤ Γ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 ≤ κ)
    (Δ Ω : ℝ) (A : Mat) (t : ℝ) :
    HasDerivAt (fun s => dark (flow Γ Δ Ω β κ A s))
      (β * Γ * (flow Γ Δ Ω β κ A t 1 1).re - κ * dark (flow Γ Δ Ω β κ A t)) t := by
  simpa using dark_deriv (η := 0) (b := 0) (Δ := Δ) (Ω := Ω)
    (ρ := flow Γ Δ Ω β κ A) (t := t) hΓ hβ hκ
    (by unfold flow; simpa using hasDerivAt_evolve (drive Δ Ω) (jumps Γ β κ) A t)

private theorem continuous_bright (hΓ : 0 ≤ Γ) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (κ Δ Ω : ℝ) (A : Mat) :
    Continuous (fun s => brightRate Γ β (flow Γ Δ Ω β κ A s)) := by
  simp only [brightRate_eq hΓ hβ]
  apply continuous_const.mul
  exact Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_evolve_entry (drive Δ Ω) (jumps Γ β κ) A t 1 1).continuousAt)

/-- A finite-time identity valid for any detuning or initial density matrix.
It is written without division, so it stays valid for zero drive or zero return. -/
theorem bright_integral (hΓ : 0 < Γ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 ≤ κ)
    (Δ Ω : ℝ) (hh : A.IsHermitian) (h1 : A.trace = 1) (T : ℝ) :
    let R := scattering Γ Δ Ω
    let B := flow Γ Δ Ω β κ A T
    (κ + β * R) * (∫ s in (0 : ℝ)..T, brightRate Γ β (flow Γ Δ Ω β κ A s)) =
      (1 - β) * (κ * R * T + κ * (delay Γ Δ Ω B - delay Γ Δ Ω A) +
        R * (dark B - dark A)) := by
  intro R B
  let F := fun s => (1 - β) * (κ * R * s + κ * delay Γ Δ Ω (flow Γ Δ Ω β κ A s) +
    R * dark (flow Γ Δ Ω β κ A s))
  have d (t : ℝ) :
      HasDerivAt F ((κ + β * R) * brightRate Γ β (flow Γ Δ Ω β κ A t)) t := by
    have hf := delay_deriv hΓ hβ hκ Δ Ω hh h1 t
    have hd := dark_flow_deriv hΓ.le hβ hκ Δ Ω A t
    rw [brightRate_eq hΓ.le hβ]
    convert ((((hasDerivAt_id' t).const_mul (κ * R)).add (hf.const_mul κ)).add
      (hd.const_mul R)).const_mul (1 - β) using 1
    unfold R
    ring
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => d t) ((continuous_const.mul
      (continuous_bright hΓ.le hβ κ Δ Ω A)).intervalIntegrable _ _)]
  unfold F B
  rw [flow_zero]
  ring

/-- With no return, the bright emission between two times is proportional
to the change in the dark population. -/
theorem bright_without_return_eq (hΓ : 0 ≤ Γ) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (Δ Ω : ℝ) (A : Mat) (T : ℝ) :
    (∫ s in (0 : ℝ)..T, brightRate Γ β (flow Γ Δ Ω β 0 A s)) =
      (1 - β) / β * (dark (flow Γ Δ Ω β 0 A T) - dark A) := by
  have hb : β ∈ Set.Icc (0 : ℝ) 1 := ⟨hβ.1.le, hβ.2⟩
  have d (t : ℝ) : HasDerivAt (fun s => (1 - β) / β * dark (flow Γ Δ Ω β 0 A s))
      (brightRate Γ β (flow Γ Δ Ω β 0 A t)) t := by
    rw [brightRate_eq hΓ hb]
    convert (dark_flow_deriv hΓ hb le_rfl Δ Ω A t).const_mul ((1 - β) / β) using 1
    have hpos := hβ.1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    ((continuous_bright hΓ hb 0 Δ Ω A).intervalIntegrable _ _), flow_zero, ← mul_sub]

/-- Without repumping, the integrated bright rate is bounded over every
forward window. No lower bound on the drive strength is needed. -/
theorem bright_without_return (hΓ : 0 ≤ Γ) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (Δ Ω : ℝ) (hA : A.PosSemidef) (h1 : A.trace = 1) (hT : 0 ≤ T) :
    (∫ s in (0 : ℝ)..T, brightRate Γ β (flow Γ Δ Ω β 0 A s)) ≤
      (1 - β) / β * (1 - dark A) := by
  obtain ⟨hp, ht⟩ := propagate_density Γ Δ Ω β 0 hT hA h1
  have he : dark (flow Γ Δ Ω β 0 A T) ≤ 1 :=
    (dark_le_trace hp).trans (by rw [ht, one_re])
  rw [bright_without_return_eq hΓ hβ]
  exact mul_le_mul_of_nonneg_left (sub_le_sub he le_rfl)
    (div_nonneg (sub_nonneg.mpr hβ.2) hβ.1.le)

end
end PhyslibQuantumMechanics.AtomicPhysics.Shelving
