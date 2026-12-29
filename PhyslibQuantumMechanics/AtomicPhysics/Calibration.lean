/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.AtomicPhysics.DrivenAtom
import PhyslibQuantumMechanics.Dynamics.LindbladPerturbation

/-!
# Calibration errors in a driven two-level atom

## Overview

Two sets of parameters may differ in linewidth, detuning and real drive.
Removing the scalar part of each Hamiltonian makes the coherent error a
Euclidean distance in the detuning and drive plane. For the radiative
jump the two square roots of rates combine into an absolute difference
of the rates. Both estimates continue to hold at zero linewidth.

## Key results

* `propagate_error_le` bounds the trace norm of a state difference by
  its initial value plus `t` times `calibrationRate`.
* `population_error_le` bounds the change in the excited population by
  half the same quantity for equal initial traces.
* `jumpRate_error_le` also accounts for the change in the factor Γ
  multiplying the excited population.

## Hypotheses

Compare two fixed parameter settings in the rotating-wave, two-level
Markov model of `DrivenAtom`. The linewidths and elapsed time are
nonnegative. There is one radiative jump and no extra dephasing. The
rate bound is for instantaneous emission, before any detector losses.
-/

namespace PhyslibQuantumMechanics.AtomicPhysics

open Matrix Lindblad
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

/-- Coherent and radiative contributions to the trace-norm error per unit time. -/
def calibrationRate (Γ Δ Ω Γ' Δ' Ω' : ℝ) : ℝ :=
  Real.sqrt ((Δ - Δ') ^ 2 + (Ω - Ω') ^ 2) + 2 * |Γ - Γ'|

private def centred (Δ Ω : ℝ) : Mat :=
  drive Δ Ω + ((Δ / 2 : ℝ) : ℂ) • 1

private theorem centred_hermitian (Δ Ω : ℝ) : (centred Δ Ω).IsHermitian := by
  rw [IsHermitian, centred, conjTranspose_add, (drive_hermitian Δ Ω).eq,
    conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, conjTranspose_one]

private theorem centred_norm (Δ Ω Δ' Ω' : ℝ) :
    ‖centred Δ Ω - centred Δ' Ω'‖ = Real.sqrt ((Δ - Δ') ^ 2 + (Ω - Ω') ^ 2) / 2 := by
  let A := centred Δ Ω - centred Δ' Ω'
  let r := (Δ - Δ') ^ 2 + (Ω - Ω') ^ 2
  have hr : 0 ≤ r := by unfold r; positivity
  have h : Aᴴ * A = ((r / 4 : ℝ) : ℂ) • (1 : Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, centred, drive, Matrix.mul_apply, Fin.sum_univ_two, r, map_ofNat] <;> ring
  change ‖A‖ = Real.sqrt r / 2
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), div_pow, Real.sq_sqrt hr, sq,
    ← CStarRing.norm_star_mul_self, Matrix.star_eq_conjTranspose, h, norm_smul, norm_one,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  norm_num

private def lower : Mat := !![0, 1; 0, 0]

private theorem lower_norm : ‖lower‖ = 1 := by
  have hg : groundᴴ * ground = ground := by
    rw [ground_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hg0 : ground ≠ 0 := by
    intro h
    have hh := congrArg Matrix.trace h
    simp [ground, density_trace] at hh
  have hg1 : ‖ground‖ = 1 := by
    apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hg0)
    rw [← CStarRing.norm_star_mul_self, Matrix.star_eq_conjTranspose, hg, mul_one]
  have he : lower * lowerᴴ = ground := by
    rw [ground_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lower, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← CStarRing.norm_self_mul_star,
    Matrix.star_eq_conjTranspose, he, hg1, one_pow]

private theorem decay_eq (Γ : ℝ) :
    decay Γ = (fun _ : Unit => (Real.sqrt Γ : ℂ) • lower) := by
  funext k
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower, decay]

variable {Γ Δ Ω Γ' Δ' Ω' t : ℝ} {ρ σ : Mat}

private theorem rate_eq (hΓ : 0 ≤ Γ) (hΓ' : 0 ≤ Γ') :
    rateBound (centred Δ Ω) (centred Δ' Ω') (decay Γ) (decay Γ') =
      calibrationRate Γ Δ Ω Γ' Δ' Ω' := by
  rw [decay_eq, decay_eq, rateBound_of_rates _ _ (fun _ : Unit => lower)
    (fun _ => hΓ) (fun _ => hΓ'), centred_norm, Fintype.sum_unique, lower_norm, calibrationRate]
  ring

/-- The time-dependent trace-norm bound for the full density matrix. -/
theorem propagate_error_le (hΓ : 0 ≤ Γ) (hΓ' : 0 ≤ Γ') (ht : 0 ≤ t)
    (hρ : ρ.PosSemidef) (h1 : ρ.trace = 1) (σ : Mat) (Δ Ω Δ' Ω' : ℝ) :
    (propagate Γ Δ Ω t ρ - propagate Γ' Δ' Ω' t σ).traceNorm ≤
      calibrationRate Γ Δ Ω Γ' Δ' Ω' * t + (ρ - σ).traceNorm := by
  have h := evolve_sub_evolve_le (centred_hermitian Δ Ω) (centred_hermitian Δ' Ω')
    (decay Γ) (decay Γ') ht hρ h1 σ
  rw [rate_eq hΓ hΓ', centred, centred, evolve_add_scalar, evolve_add_scalar] at h
  exact h

/-- Read the excited population with the observable diag(−1,1). The
constant term cancels between matrices of equal trace. -/
theorem population_sub_le (he : ρ.trace = σ.trace) :
    |population ρ - population σ| ≤ (ρ - σ).traceNorm / 2 := by
  let Z : Mat := !![-1, 0; 0, 1]
  have hz : Zᴴ * Z = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Z, Matrix.mul_apply, Fin.sum_univ_two]
  have hzn : ‖Z‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← CStarRing.norm_star_mul_self,
      Matrix.star_eq_conjTranspose, hz, norm_one, one_pow]
  have htr : (ρ - σ) 0 0 + (ρ - σ) 1 1 = 0 := by rw [← trace_fin_two, trace_sub, he, sub_self]
  have h : (Z * (ρ - σ)).trace = 2 * (ρ - σ) 1 1 := by
    rw [trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Z, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul, one_mul, zero_mul,
      zero_add, add_zero]
    rw [eq_neg_of_add_eq_zero_left htr, neg_neg, two_mul]
  have b := (Complex.abs_re_le_norm _).trans (norm_trace_mul_le Z (ρ - σ))
  rw [hzn, one_mul, h, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    Matrix.sub_apply, Complex.sub_re] at b
  rw [population, population, le_div_iff₀ (by norm_num), mul_comm]
  exact b

/-- The upper-level population changes by at most half the state bound. -/
theorem population_error_le (hΓ : 0 ≤ Γ) (hΓ' : 0 ≤ Γ') (ht : 0 ≤ t)
    (hρ : ρ.PosSemidef) (h1 : ρ.trace = 1) (h2 : σ.trace = 1) (Δ Ω Δ' Ω' : ℝ) :
    |population (propagate Γ Δ Ω t ρ) - population (propagate Γ' Δ' Ω' t σ)| ≤
      (calibrationRate Γ Δ Ω Γ' Δ' Ω' * t + (ρ - σ).traceNorm) / 2 := by
  refine (population_sub_le ?_).trans (div_le_div_of_nonneg_right
    (propagate_error_le hΓ hΓ' ht hρ h1 σ Δ Ω Δ' Ω') (by norm_num))
  rw [propagate, propagate, trace_evolve_of_matrix, trace_evolve_of_matrix, h1, h2]

private theorem rate_diff {p q a b u : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : |p - q| ≤ u) :
    |a * p - b * q| ≤ |a - b| + min a b * u := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, show a * p - b * q = (a - b) * q + a * (p - q) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hq.1, abs_of_nonneg ha]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hq.2)
      (mul_le_mul_of_nonneg_left hu ha)
  · rw [min_eq_right hba, show a * p - b * q = (a - b) * p + b * (p - q) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hp.1, abs_of_nonneg hb]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hp.2)
      (mul_le_mul_of_nonneg_left hu hb)

/-- An error bound on the instantaneous physical decay rate, allowing
both the initial state and the linewidth to change. -/
theorem jumpRate_error_le (hΓ : 0 ≤ Γ) (hΓ' : 0 ≤ Γ') (ht : 0 ≤ t)
    (hρ : ρ.PosSemidef) (h1 : ρ.trace = 1) (hσ : σ.PosSemidef) (h2 : σ.trace = 1)
    (Δ Ω Δ' Ω' : ℝ) :
    |jumpRate Γ (propagate Γ Δ Ω t ρ) - jumpRate Γ' (propagate Γ' Δ' Ω' t σ)| ≤
      |Γ - Γ'| + min Γ Γ' * ((calibrationRate Γ Δ Ω Γ' Δ' Ω' * t + (ρ - σ).traceNorm) / 2) := by
  rw [jumpRate_eq hΓ, jumpRate_eq hΓ']
  exact rate_diff (population_bounds _ _ _ ht hρ h1) (population_bounds _ _ _ ht hσ h2)
    hΓ hΓ' (population_error_le hΓ hΓ' ht hρ h1 h2 Δ Ω Δ' Ω')

end

end PhyslibQuantumMechanics.AtomicPhysics
