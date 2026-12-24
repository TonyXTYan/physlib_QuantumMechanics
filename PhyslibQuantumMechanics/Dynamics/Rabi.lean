/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.TimeEvolution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# Rabi oscillations of a two-level system

## Overview

A two-level atom driven near resonance is described, in the frame rotating with the drive and in
the rotating-wave approximation, by

  `H = (ħ/2) (Δ σ_z + Ω σ_x) = (ħ/2) [[Δ, Ω], [Ω, -Δ]]`,

with Rabi frequency `Ω` and detuning `Δ`.

## Key result

* `rabi` : **Rabi's formula.** Every solution of `i ħ ψ' = H ψ` starting in the ground state
  `ψ(0) = |g⟩ = (1, 0)` has excited-state probability

    `|ψ_e(t)|² = Ω² / (Ω² + Δ²) · sin²(W t / 2)`,  `W = √(Ω² + Δ²)`.

* `rabi_resonant` : on resonance (`Δ = 0`) the population flops completely, `sin²(Ω t / 2)`.

## Hypotheses

The Hamiltonian above is taken as given (rotating frame, rotating-wave approximation). The theorem
is about every solution of the Schrödinger equation, via the uniqueness theorem in
`PhyslibQuantumMechanics.Dynamics`; no form of the solution is assumed.
-/

namespace PhyslibQuantumMechanics.Rabi

open Complex PhyslibQuantumMechanics.Dynamics

/-- The two-level state space `ℂ²`. -/
abbrev State := Fin 2 → ℂ

/-- The rotating-frame Hamiltonian `(ħ/2) [[Δ, Ω], [Ω, -Δ]]` as a matrix. -/
noncomputable def hamMatrix (ħ Ω Δ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(ħ / 2 * Δ : ℝ), (ħ / 2 * Ω : ℝ); (ħ / 2 * Ω : ℝ), (-(ħ / 2 * Δ) : ℝ)]

/-- The Hamiltonian as an operator on `ℂ²`. -/
noncomputable def ham (ħ Ω Δ : ℝ) : State →L[ℂ] State :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (hamMatrix ħ Ω Δ))

/-- The generalised Rabi frequency `W = √(Ω² + Δ²)`. -/
noncomputable def rabiFreq (Ω Δ : ℝ) : ℝ := Real.sqrt (Ω ^ 2 + Δ ^ 2)

/-- The explicit solution from the ground state. -/
noncomputable def sol (Ω Δ : ℝ) (t : ℝ) : State :=
  ![(Real.cos (rabiFreq Ω Δ * t / 2) : ℂ) - I * ((Δ / rabiFreq Ω Δ : ℝ) : ℂ) *
      (Real.sin (rabiFreq Ω Δ * t / 2) : ℂ),
    -(I * ((Ω / rabiFreq Ω Δ : ℝ) : ℂ) * (Real.sin (rabiFreq Ω Δ * t / 2) : ℂ))]

lemma sol_zero (Ω Δ : ℝ) : sol Ω Δ 0 = ![1, 0] := by
  ext i; fin_cases i <;> simp [sol]

lemma ham_apply (ħ Ω Δ : ℝ) (v : State) :
    ham ħ Ω Δ v = ![(ħ / 2 * Δ : ℝ) * v 0 + (ħ / 2 * Ω : ℝ) * v 1,
      (ħ / 2 * Ω : ℝ) * v 0 + (-(ħ / 2 * Δ) : ℝ) * v 1] := by
  ext i; fin_cases i <;>
    simp [ham, hamMatrix, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma hasDerivAt_sol {ħ Ω Δ : ℝ} (hħ : ħ ≠ 0) (hW : Ω ^ 2 + Δ ^ 2 ≠ 0) (t : ℝ) :
    HasDerivAt (sol Ω Δ) (gen ħ (ham ħ Ω Δ) (sol Ω Δ t)) t := by
  set W := rabiFreq Ω Δ with hWdef
  have hWpos : 0 < W := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hW))
  have hW2 : W * W = Ω ^ 2 + Δ ^ 2 := Real.mul_self_sqrt (by positivity)
  have dcos : HasDerivAt (fun s => (Real.cos (W * s / 2) : ℂ))
      ((-(Real.sin (W * t / 2) * (W / 2)) : ℝ)) t := by
    have := (((hasDerivAt_id t).const_mul W).div_const 2).cos
    simpa [mul_comm] using this.ofReal_comp
  have dsin : HasDerivAt (fun s => (Real.sin (W * s / 2) : ℂ))
      ((Real.cos (W * t / 2) * (W / 2) : ℝ)) t := by
    have := (((hasDerivAt_id t).const_mul W).div_const 2).sin
    simpa [mul_comm] using this.ofReal_comp
  rw [hasDerivAt_pi]
  intro i
  have hW' : (W : ℂ) ≠ 0 := by exact_mod_cast hWpos.ne'
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hW2' : (W : ℂ) * W = (Ω : ℂ) ^ 2 + (Δ : ℂ) ^ 2 := by exact_mod_cast hW2
  fin_cases i
  · refine (dcos.sub (dsin.const_mul (I * ((Δ / W : ℝ) : ℂ)))).congr_deriv ?_
    show _ = gen ħ (ham ħ Ω Δ) (sol Ω Δ t) 0
    simp only [gen, FunLike.coe_smul, Pi.smul_apply, ham_apply, sol,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, ← hWdef]
    push_cast
    field_simp
    linear_combination (-Complex.sin ((W : ℂ) * t / 2)) * hW2' +
      (-(Complex.sin ((W : ℂ) * t / 2)) * ((Δ : ℂ) ^ 2 + (Ω : ℂ) ^ 2)) * I_sq
  · refine ((dsin.const_mul (I * ((Ω / W : ℝ) : ℂ))).neg).congr_deriv ?_
    show _ = gen ħ (ham ħ Ω Δ) (sol Ω Δ t) 1
    simp only [gen, FunLike.coe_smul, Pi.smul_apply, ham_apply, sol,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, ← hWdef]
    push_cast
    field_simp
    ring

/-- **Rabi's formula.** Any solution of `i ħ ψ' = H ψ` with `ψ(0) = |g⟩` has excited-state
probability `Ω²/(Ω² + Δ²) · sin²(W t/2)`. -/
theorem rabi {ħ Ω Δ : ℝ} (hħ : ħ ≠ 0) (hW : Ω ^ 2 + Δ ^ 2 ≠ 0) {ψ : ℝ → State}
    (hψ : ∀ t, HasDerivAt ψ (gen ħ (ham ħ Ω Δ) (ψ t)) t) (h0 : ψ 0 = ![1, 0]) (t : ℝ) :
    Complex.normSq (ψ t 1) =
      Ω ^ 2 / (Ω ^ 2 + Δ ^ 2) * Real.sin (rabiFreq Ω Δ * t / 2) ^ 2 := by
  have e₁ := eq_evol_of_hasDerivAt ħ (ham ħ Ω Δ) hψ t
  have e₂ := eq_evol_of_hasDerivAt ħ (ham ħ Ω Δ) (hasDerivAt_sol hħ hW) t
  rw [sol_zero] at e₂
  rw [e₁, h0, ← e₂]
  have hW2 : rabiFreq Ω Δ ^ 2 = Ω ^ 2 + Δ ^ 2 := Real.sq_sqrt (by positivity)
  simp only [sol, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_I,
    Complex.normSq_ofReal, Complex.normSq_ofReal, ← hW2]
  ring

/-- **Resonant Rabi flopping.** With `Δ = 0` and `Ω ≠ 0`, `|ψ_e(t)|² = sin²(|Ω| t / 2)`. -/
theorem rabi_resonant {ħ Ω : ℝ} (hħ : ħ ≠ 0) (hΩ : Ω ≠ 0) {ψ : ℝ → State}
    (hψ : ∀ t, HasDerivAt ψ (gen ħ (ham ħ Ω 0) (ψ t)) t) (h0 : ψ 0 = ![1, 0]) (t : ℝ) :
    Complex.normSq (ψ t 1) = Real.sin (|Ω| * t / 2) ^ 2 := by
  have hW : Ω ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by positivity
  rw [rabi hħ hW hψ h0 t, rabiFreq]
  simp [Real.sqrt_sq_eq_abs, hΩ]

end PhyslibQuantumMechanics.Rabi
