/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.Rabi
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A two-level Bragg pulse is a beam splitter with a controllable phase

## Overview

An optical lattice (two counter-propagating laser beams with relative phase `φ`) couples two
momentum states of an atom, `|0⟩ = |p⟩` and `|1⟩ = |p + ħK⟩`. Kept to these two states, the
Hamiltonian is

  `H = (ħ/2) [[Δ, Ω e^{-iφ}], [Ω e^{iφ}, -Δ]]`,

with two-photon Rabi frequency `Ω` and detuning `Δ`. This file solves it for every initial state.
How good the two-state restriction is, is the subject of
`PhyslibQuantumMechanics.Dynamics.BraggLadder`, and `PhyslibQuantumMechanics.Dynamics.TwoBeams`
derives `Ω`, `Δ` and `φ` from the two beams and an excited state.

## Key results

* `eq_pulse_of_hasDerivAt` : every solution of `i ħ ψ' = H ψ` is `ψ(t) = pulse(t) ψ(0)`, with the
  explicit matrix `pulse`.
* `pulse_mem_unitaryGroup` : the pulse is a unitary `2 × 2` matrix, i.e. a lossless beam splitter
  between the two momentum states.
* `normSq_pulse_reflect`, `normSq_pulse_transmit` : reflectivity `Ω²/W² sin²(Wt/2)`,
  `W = √(Ω² + Δ²)`, and transmissivity one minus that.
* `pulse_half`, `pulse_pi` : on resonance, `Ω t = π/2` gives the 50:50 splitter
  `(1/√2) [[1, -i e^{-iφ}], [-i e^{iφ}, 1]]` and `Ω t = π` the mirror.
* `pulse_phase` : the laser phase enters only as `diag(1, e^{iφ}) · pulse₀ · diag(1, e^{-iφ})`.

## Hypotheses

Two momentum states only, constant `Ω`, `Δ`, `φ` during the pulse (square pulse).
-/

namespace PhyslibQuantumMechanics.Bragg

open Complex Matrix PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Rabi

/-- The laser phase factor `e^{iφ}`. -/
noncomputable def ph (φ : ℝ) : ℂ := Complex.exp (φ * I)

lemma conj_ph (φ : ℝ) : (starRingEnd ℂ) (ph φ) = ph (-φ) := by
  simp [ph, ← Complex.exp_conj]

lemma ph_add (φ θ : ℝ) : ph (φ + θ) = ph φ * ph θ := by
  simp [ph, add_mul, Complex.exp_add]

@[simp] lemma ph_zero : ph 0 = 1 := by simp [ph]

lemma ph_mul_neg (φ : ℝ) : ph φ * ph (-φ) = 1 := by rw [← ph_add]; simp

lemma ph_neg_mul (φ : ℝ) : ph (-φ) * ph φ = 1 := by rw [← ph_add]; simp

lemma normSq_ph (φ : ℝ) : Complex.normSq (ph φ) = 1 := by
  rw [Complex.normSq_eq_norm_sq, ph, Complex.norm_exp_ofReal_mul_I, one_pow]

lemma norm_ph (φ : ℝ) : ‖ph φ‖ = 1 := by rw [ph, Complex.norm_exp_ofReal_mul_I]

lemma ph_re (φ : ℝ) : (ph φ).re = Real.cos φ := by rw [ph, Complex.exp_ofReal_mul_I_re]

/-- The two-level Bragg Hamiltonian `(ħ/2) [[Δ, Ω e^{-iφ}], [Ω e^{iφ}, -Δ]]` as a matrix. -/
noncomputable def hamMatrix (ħ Ω Δ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((ħ / 2 * Δ : ℝ) : ℂ), ((ħ / 2 * Ω : ℝ) : ℂ) * ph (-φ);
    ((ħ / 2 * Ω : ℝ) : ℂ) * ph φ, ((-(ħ / 2 * Δ) : ℝ) : ℂ)]

/-- The Hamiltonian as an operator on `ℂ²`. -/
noncomputable def ham (ħ Ω Δ φ : ℝ) : State →L[ℂ] State :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (hamMatrix ħ Ω Δ φ))

/-- At zero laser phase this is the Rabi Hamiltonian of `PhyslibQuantumMechanics.Rabi`. -/
lemma ham_zero_phase (ħ Ω Δ : ℝ) : ham ħ Ω Δ 0 = Rabi.ham ħ Ω Δ := by
  simp [ham, Rabi.ham, hamMatrix, Rabi.hamMatrix]

/-- The Hamiltonian matrix is Hermitian. -/
lemma hamMatrix_isHermitian (ħ Ω Δ φ : ℝ) : (hamMatrix ħ Ω Δ φ).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hamMatrix, conj_ph, Matrix.conjTranspose_apply]

lemma ham_apply (ħ Ω Δ φ : ℝ) (v : State) :
    ham ħ Ω Δ φ v = ![((ħ / 2 * Δ : ℝ) : ℂ) * v 0 + ((ħ / 2 * Ω : ℝ) : ℂ) * ph (-φ) * v 1,
      ((ħ / 2 * Ω : ℝ) : ℂ) * ph φ * v 0 + ((-(ħ / 2 * Δ) : ℝ) : ℂ) * v 1] := by
  ext i; fin_cases i <;>
    simp [ham, hamMatrix, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `cos (W t / 2)`, `W = √(Ω² + Δ²)`, as a complex number. -/
noncomputable def pc (Ω Δ t : ℝ) : ℂ := (Real.cos (rabiFreq Ω Δ * t / 2) : ℂ)
/-- `sin (W t / 2)`, `W = √(Ω² + Δ²)`, as a complex number. -/
noncomputable def ps (Ω Δ t : ℝ) : ℂ := (Real.sin (rabiFreq Ω Δ * t / 2) : ℂ)

/-- **The pulse matrix**: with `W = √(Ω² + Δ²)`, `C = cos(Wt/2)`, `S = sin(Wt/2)`,
`[[C - i(Δ/W)S, -i(Ω/W)e^{-iφ}S], [-i(Ω/W)e^{iφ}S, C + i(Δ/W)S]]`. -/
noncomputable def pulse (Ω Δ φ t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![pc Ω Δ t - I * ((Δ / rabiFreq Ω Δ : ℝ) : ℂ) * ps Ω Δ t,
      -(I * ((Ω / rabiFreq Ω Δ : ℝ) : ℂ) * ph (-φ) * ps Ω Δ t);
    -(I * ((Ω / rabiFreq Ω Δ : ℝ) : ℂ) * ph φ * ps Ω Δ t),
      pc Ω Δ t + I * ((Δ / rabiFreq Ω Δ : ℝ) : ℂ) * ps Ω Δ t]

lemma pulse_mulVec (Ω Δ φ t : ℝ) (a : State) :
    pulse Ω Δ φ t *ᵥ a =
      ![(pc Ω Δ t - I * ((Δ / rabiFreq Ω Δ : ℝ) : ℂ) * ps Ω Δ t) * a 0 +
          -(I * ((Ω / rabiFreq Ω Δ : ℝ) : ℂ) * ph (-φ) * ps Ω Δ t) * a 1,
        -(I * ((Ω / rabiFreq Ω Δ : ℝ) : ℂ) * ph φ * ps Ω Δ t) * a 0 +
          (pc Ω Δ t + I * ((Δ / rabiFreq Ω Δ : ℝ) : ℂ) * ps Ω Δ t) * a 1] := by
  ext i; fin_cases i <;> simp [pulse, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma rabiFreq_pos {Ω Δ : ℝ} (hW : Ω ^ 2 + Δ ^ 2 ≠ 0) : 0 < rabiFreq Ω Δ :=
  Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hW))

lemma rabiFreq_sq (Ω Δ : ℝ) : rabiFreq Ω Δ ^ 2 = Ω ^ 2 + Δ ^ 2 := Real.sq_sqrt (by positivity)

@[simp] lemma pulse_zero (Ω Δ φ : ℝ) : pulse Ω Δ φ 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pulse, pc, ps]

lemma hasDerivAt_pc (Ω Δ t : ℝ) :
    HasDerivAt (pc Ω Δ) (-(ps Ω Δ t * (rabiFreq Ω Δ / 2))) t := by
  have := (((hasDerivAt_id t).const_mul (rabiFreq Ω Δ)).div_const 2).cos.ofReal_comp
  refine HasDerivAt.congr_deriv (f := pc Ω Δ) this ?_
  simp only [ps, id_eq, mul_one]
  push_cast; ring

lemma hasDerivAt_ps (Ω Δ t : ℝ) :
    HasDerivAt (ps Ω Δ) (pc Ω Δ t * (rabiFreq Ω Δ / 2)) t := by
  have := (((hasDerivAt_id t).const_mul (rabiFreq Ω Δ)).div_const 2).sin.ofReal_comp
  refine HasDerivAt.congr_deriv (f := ps Ω Δ) this ?_
  simp only [pc, id_eq, mul_one]
  push_cast; ring

lemma ratio_sq {Ω Δ : ℝ} (hW : Ω ^ 2 + Δ ^ 2 ≠ 0) :
    ((Ω / rabiFreq Ω Δ : ℝ) : ℂ) ^ 2 + ((Δ / rabiFreq Ω Δ : ℝ) : ℂ) ^ 2 = 1 := by
  have h := rabiFreq_sq Ω Δ
  have h0 := (rabiFreq_pos hW).ne'
  have : (Ω / rabiFreq Ω Δ) ^ 2 + (Δ / rabiFreq Ω Δ) ^ 2 = 1 := by
    field_simp; linarith
  exact_mod_cast this

/-- The pulse matrix solves the Schrödinger equation. -/
lemma hasDerivAt_pulse {ħ Ω Δ : ℝ} (φ : ℝ) (hħ : ħ ≠ 0) (hW : Ω ^ 2 + Δ ^ 2 ≠ 0) (a : State)
    (t : ℝ) : HasDerivAt (fun s => pulse Ω Δ φ s *ᵥ a)
      (gen ħ (ham ħ Ω Δ φ) (pulse Ω Δ φ t *ᵥ a)) t := by
  have hW' := (rabiFreq_pos hW).ne'
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have h2 := ratio_sq hW
  have hp := ph_mul_neg φ
  have dc := hasDerivAt_pc Ω Δ t
  have ds := hasDerivAt_ps Ω Δ t
  have eΔ : ((ħ / 2 * Δ : ℝ) : ℂ) = ħ * (rabiFreq Ω Δ * ((Δ / rabiFreq Ω Δ : ℝ) : ℂ) / 2) := by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hW']; push_cast; ring
  have eΔ' : ((-(ħ / 2 * Δ) : ℝ) : ℂ) =
      -(ħ * (rabiFreq Ω Δ * ((Δ / rabiFreq Ω Δ : ℝ) : ℂ) / 2)) := by
    rw [Complex.ofReal_neg, eΔ]
  have eΩ : ((ħ / 2 * Ω : ℝ) : ℂ) = ħ * (rabiFreq Ω Δ * ((Ω / rabiFreq Ω Δ : ℝ) : ℂ) / 2) := by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hW']; push_cast; ring
  have eħ : -(I / ħ) * (ħ : ℂ) = -I := by field_simp
  simp only [pulse_mulVec]
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · refine (((dc.sub (ds.const_mul (I * ((Δ / rabiFreq Ω Δ : ℝ) : ℂ)))).mul_const (a 0)).add
      (((ds.const_mul (I * ((Ω / rabiFreq Ω Δ : ℝ) : ℂ) * ph (-φ))).neg).mul_const
        (a 1))).congr_deriv ?_
    show _ = gen ħ (ham ħ Ω Δ φ) _ 0
    simp only [gen, FunLike.coe_smul, Pi.smul_apply, ham_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, eΔ, eΩ]
    generalize ((Ω / rabiFreq Ω Δ : ℝ) : ℂ) = u at h2 ⊢
    generalize ((Δ / rabiFreq Ω Δ : ℝ) : ℂ) = v at h2 ⊢
    generalize (rabiFreq Ω Δ : ℂ) = W
    generalize pc Ω Δ t = C
    generalize ps Ω Δ t = S
    generalize ph φ = p at hp ⊢
    generalize ph (-φ) = p' at hp ⊢
    linear_combination (-(W / 2 * (v * ((C - I * v * S) * a 0 + -(I * u * p' * S) * a 1) +
        u * p' * (-(I * u * p * S) * a 0 + (C + I * v * S) * a 1)))) * eħ +
      (a 0 * (W / 2) * S) * (-(I ^ 2) * h2 - I ^ 2 * u ^ 2 * hp - I_sq)
  · refine ((((ds.const_mul (I * ((Ω / rabiFreq Ω Δ : ℝ) : ℂ) * ph φ)).neg).mul_const (a 0)).add
      ((dc.add (ds.const_mul (I * ((Δ / rabiFreq Ω Δ : ℝ) : ℂ)))).mul_const
        (a 1))).congr_deriv ?_
    show _ = gen ħ (ham ħ Ω Δ φ) _ 1
    simp only [gen, FunLike.coe_smul, Pi.smul_apply, ham_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, eΔ', eΩ]
    generalize ((Ω / rabiFreq Ω Δ : ℝ) : ℂ) = u at h2 ⊢
    generalize ((Δ / rabiFreq Ω Δ : ℝ) : ℂ) = v at h2 ⊢
    generalize (rabiFreq Ω Δ : ℂ) = W
    generalize pc Ω Δ t = C
    generalize ps Ω Δ t = S
    generalize ph φ = p at hp ⊢
    generalize ph (-φ) = p' at hp ⊢
    linear_combination (-(W / 2 * (u * p * ((C - I * v * S) * a 0 + -(I * u * p' * S) * a 1) -
        v * (-(I * u * p * S) * a 0 + (C + I * v * S) * a 1)))) * eħ +
      (a 1 * (W / 2) * S) * (-(I ^ 2) * h2 - I ^ 2 * u ^ 2 * hp - I_sq)

/-- **Every solution is the pulse matrix acting on the initial state.** If `i ħ ψ' = H ψ` then
`ψ(t) = pulse(t) ψ(0)`. -/
theorem eq_pulse_of_hasDerivAt {ħ Ω Δ : ℝ} (φ : ℝ) (hħ : ħ ≠ 0) (hW : Ω ^ 2 + Δ ^ 2 ≠ 0)
    {ψ : ℝ → State} (hψ : ∀ t, HasDerivAt ψ (gen ħ (ham ħ Ω Δ φ) (ψ t)) t) (t : ℝ) :
    ψ t = pulse Ω Δ φ t *ᵥ ψ 0 := by
  have e₁ := eq_evol_of_hasDerivAt ħ (ham ħ Ω Δ φ) hψ t
  have e₂ := eq_evol_of_hasDerivAt ħ (ham ħ Ω Δ φ) (hasDerivAt_pulse φ hħ hW (ψ 0)) t
  simp only [pulse_zero, one_mulVec] at e₂
  rw [e₁, ← e₂]

/-- The time-evolution operator is the pulse matrix. -/
theorem evol_apply_eq_pulse {ħ Ω Δ : ℝ} (φ : ℝ) (hħ : ħ ≠ 0) (hW : Ω ^ 2 + Δ ^ 2 ≠ 0)
    (a : State) (t : ℝ) : evol ħ (ham ħ Ω Δ φ) t a = pulse Ω Δ φ t *ᵥ a := by
  have := eq_pulse_of_hasDerivAt φ hħ hW (hasDerivAt_evol_apply ħ (ham ħ Ω Δ φ) a) t
  simpa using this

lemma pc_sq_add_ps_sq (Ω Δ t : ℝ) : pc Ω Δ t ^ 2 + ps Ω Δ t ^ 2 = 1 := by
  simp only [pc, ps]
  exact_mod_cast Real.cos_sq_add_sin_sq _

/-- **A Bragg pulse is a lossless beam splitter**: the pulse matrix is unitary. -/
theorem pulse_mem_unitaryGroup {Ω Δ : ℝ} (φ t : ℝ) (hW : Ω ^ 2 + Δ ^ 2 ≠ 0) :
    pulse Ω Δ φ t ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have h1 := pc_sq_add_ps_sq Ω Δ t
  have h2 := ratio_sq hW
  have hp := ph_mul_neg φ
  have cc : (starRingEnd ℂ) (pc Ω Δ t) = pc Ω Δ t := by simp only [pc, Complex.conj_ofReal]
  have cs : (starRingEnd ℂ) (ps Ω Δ t) = ps Ω Δ t := by simp only [ps, Complex.conj_ofReal]
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [pulse, Matrix.star_apply, RCLike.star_def, map_add, map_sub, map_neg, map_mul,
      Complex.conj_I, Complex.conj_ofReal, conj_ph, neg_neg, cc, cs, Fin.zero_eta, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Fin.isValue,
      Matrix.cons_val_fin_one, Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, Matrix.one_apply_ne] <;>
    generalize ((Ω / rabiFreq Ω Δ : ℝ) : ℂ) = u at h2 ⊢ <;>
    generalize ((Δ / rabiFreq Ω Δ : ℝ) : ℂ) = v at h2 ⊢ <;>
    generalize pc Ω Δ t = c at h1 ⊢ <;>
    generalize ps Ω Δ t = s at h1 ⊢ <;>
    generalize ph φ = p at hp ⊢ <;>
    generalize ph (-φ) = p' at hp ⊢
  · linear_combination h1 + s ^ 2 * h2 + s ^ 2 * u ^ 2 * hp -
      (s ^ 2 * v ^ 2 + s ^ 2 * u ^ 2 * p * p') * I_sq
  · linear_combination (0 : ℂ) * h1
  · linear_combination (0 : ℂ) * h1
  · linear_combination h1 + s ^ 2 * h2 + s ^ 2 * u ^ 2 * hp -
      (s ^ 2 * v ^ 2 + s ^ 2 * u ^ 2 * p * p') * I_sq

/-- Reflectivity (fraction diffracted into the other momentum state): `Ω²/W² · sin²(Wt/2)`. -/
theorem normSq_pulse_reflect (Ω Δ φ t : ℝ) :
    Complex.normSq (pulse Ω Δ φ t 1 0) =
      Ω ^ 2 / (Ω ^ 2 + Δ ^ 2) * Real.sin (rabiFreq Ω Δ * t / 2) ^ 2 := by
  simp only [pulse, ps, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val', Matrix.cons_val_fin_one, Complex.normSq_neg, Complex.normSq_mul,
    Complex.normSq_I, Complex.normSq_ofReal, normSq_ph, ← rabiFreq_sq]
  ring

/-- Transmissivity (fraction left in the initial momentum state) `= 1 - reflectivity`. -/
theorem normSq_pulse_transmit {Ω Δ : ℝ} (φ t : ℝ) (hW : Ω ^ 2 + Δ ^ 2 ≠ 0) :
    Complex.normSq (pulse Ω Δ φ t 0 0) =
      1 - Ω ^ 2 / (Ω ^ 2 + Δ ^ 2) * Real.sin (rabiFreq Ω Δ * t / 2) ^ 2 := by
  have hW2 := rabiFreq_sq Ω Δ
  have h0 := (rabiFreq_pos hW).ne'
  have h1 := Real.cos_sq_add_sin_sq (rabiFreq Ω Δ * t / 2)
  have e : pulse Ω Δ φ t 0 0 = ((Real.cos (rabiFreq Ω Δ * t / 2) : ℝ) : ℂ) +
      ((-(Δ / rabiFreq Ω Δ * Real.sin (rabiFreq Ω Δ * t / 2)) : ℝ) : ℂ) * I := by
    simp only [pulse, pc, ps, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val',
      Matrix.cons_val_fin_one]
    push_cast; ring
  rw [e, Complex.normSq_add_mul_I, ← hW2]
  have : Δ ^ 2 = rabiFreq Ω Δ ^ 2 - Ω ^ 2 := by linarith
  field_simp
  rw [this]
  linear_combination (rabiFreq Ω Δ ^ 2) * h1

/-- **The laser phase is a phase between the two arms**:
`pulse_φ = diag(1, e^{iφ}) · pulse₀ · diag(1, e^{-iφ})`. -/
theorem pulse_phase (Ω Δ φ t : ℝ) :
    pulse Ω Δ φ t =
      Matrix.diagonal ![1, ph φ] * pulse Ω Δ 0 t * Matrix.diagonal ![1, ph (-φ)] := by
  have hp := ph_mul_neg φ
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [pulse]
  · ring
  · ring
  · linear_combination (-(pc Ω Δ t) - I * (Δ / rabiFreq Ω Δ) * ps Ω Δ t) * hp

/-- The 50:50 Bragg beam splitter with laser phase `φ`:
`(1/√2) [[1, -i e^{-iφ}], [-i e^{iφ}, 1]]`. -/
noncomputable def splitter (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((Real.sqrt 2 / 2 : ℝ) : ℂ), -(I * ph (-φ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ));
    -(I * ph φ * ((Real.sqrt 2 / 2 : ℝ) : ℂ)), ((Real.sqrt 2 / 2 : ℝ) : ℂ)]

lemma rabiFreq_zero_right {Ω : ℝ} (hΩ : 0 < Ω) : rabiFreq Ω 0 = Ω := by
  simp [rabiFreq, Real.sqrt_sq hΩ.le]

/-- **π/2 pulse.** On resonance with `Ω t = π/2` the pulse is the 50:50 splitter. -/
theorem pulse_half {Ω t : ℝ} (φ : ℝ) (hΩ : 0 < Ω) (ht : Ω * t = Real.pi / 2) :
    pulse Ω 0 φ t = splitter φ := by
  have h : Ω * t / 2 = Real.pi / 4 := by rw [ht]; ring
  have hΩ' : (Ω : ℂ) ≠ 0 := by exact_mod_cast hΩ.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pulse, splitter, pc, ps, rabiFreq_zero_right hΩ, -Complex.ofReal_cos,
      -Complex.ofReal_sin, h, Real.cos_pi_div_four, Real.sin_pi_div_four, hΩ']

/-- **π pulse.** On resonance with `Ω t = π` the two momentum states are swapped, with phases
`-i e^{±iφ}`: a mirror. -/
theorem pulse_pi {Ω t : ℝ} (φ : ℝ) (hΩ : 0 < Ω) (ht : Ω * t = Real.pi) :
    pulse Ω 0 φ t = !![0, -(I * ph (-φ)); -(I * ph φ), 0] := by
  have hΩ' : (Ω : ℂ) ≠ 0 := by exact_mod_cast hΩ.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pulse, pc, ps, rabiFreq_zero_right hΩ, -Complex.ofReal_cos,
      -Complex.ofReal_sin, ht, hΩ']

/-- The 50:50 Bragg splitter is unitary. -/
theorem splitter_mem_unitaryGroup (φ : ℝ) : splitter φ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [← pulse_half (Ω := 1) (t := Real.pi / 2) φ one_pos (one_mul _)]
  exact pulse_mem_unitaryGroup φ _ (by norm_num)

end PhyslibQuantumMechanics.Bragg
