/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.ExcitedState

/-!
# The two-photon coupling of a Bragg pulse from two laser beams and an excited state

## Overview

`BraggPulse` starts from a coupling `Ω` between two momentum states of an atom. Here this coupling comes from the light itself. The atom has a ground state and an excited state with the energy
`ħω_e`, and two laser beams with the frequencies `ω₁`, `ω₂`, the wave numbers `k₁`, `k₂`, the phases `φ₁`, `φ₂` and the one-photon Rabi frequencies `Ω₁`, `Ω₂`. An atom takes a photon with its
momentum from one beam and gives it to the other, so the ground states with the momenta `p` and `p' = p + ħ(k₁ - k₂)` are coupled through three excited states:

* `p + ħk₁ = p' + ħk₂`, which both reach,
* `p + ħk₂` and `p' + ħk₁`, which only one of them reaches.

For light far from the resonance, `D = ω - ω_e`, the ground state obeys the equation of `BraggPulse` with

  `Ω = Ω₁Ω₂/(2D)`, the phase `φ₁ - φ₂` and the detuning `ω₁ - ω₂ - (E' - E)/ħ`,

and with the light shift `(Ω₁² + Ω₂²)/(4D)`, which is the same for both momentum states and changes only their common phase.

## Key results

* `LambdaAtom` : the equations of motion of the five amplitudes in the light.
* `LambdaAtom.excitedAtom` : they are those of `ExcitedState`.
* `LambdaAtom.norm_sub_pulse_le` : **the ground state after the time `t` is `pulse (Ω₁Ω₂/2D)` applied to the start**, up to the phases of free flight and the light shift, with an error of
  order `1/|D|` for bounded `t, ν, Γ` and `w = O(√|D|)`. Fixing the product `Ω₁Ω₂/(2D)` alone is insufficient. With spontaneous emission at the rate `Γ` the error is larger by `(w/D)² Γt/2`, where `w = (|Ω₁| + |Ω₂|)/2`.

## Hypotheses

Those of `ExcitedState`, plane waves of constant strength during the pulse, and only the two resonant momenta of the ground state. `LightLadder` has all of them.
-/

namespace PhyslibQuantumMechanics.Bragg

open Complex Set Matrix PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Rabi
open scoped ComplexConjugate InnerProductSpace

/-- The amplitudes of the two ground states. -/
abbrev GroundPair := EuclideanSpace ℂ (Fin 2)
/-- The amplitudes of the three excited states. -/
abbrev ExcitedTriple := EuclideanSpace ℂ (Fin 3)

/-- The slope in time of a laser phase. -/
lemma hasDerivAt_ph (φ α t : ℝ) : HasDerivAt (fun s : ℝ => ph (φ + α * s)) (I * α * ph (φ + α * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => ((φ + α * s : ℝ) : ℂ) * I) ((α : ℂ) * I) t := by
    have := (((hasDerivAt_id t).const_mul α).const_add φ).ofReal_comp.mul_const I
    simpa using this
  have := h1.cexp
  simp only [ph]
  refine this.congr_deriv (by ring)

/-- From the ground state `i` to the excited state `k`. -/
noncomputable def lift (k : Fin 3) (i : Fin 2) : GroundPair →L[ℂ] ExcitedTriple := (EuclideanSpace.proj i : GroundPair →L[ℂ] ℂ).smulRight (EuclideanSpace.single k (1 : ℂ))

/-- **The coupling by two beams.** The first beam takes the state `0` to `0` and the state `1` to `2`, the second takes `1` to `0` and `0` to `1`. The rates `α₀`, `α₁`, `β`, `γ` say how fast the phases of these
four steps turn. -/
noncomputable def beams (Ω₁ Ω₂ φ₁ φ₂ α₀ α₁ β γ t : ℝ) : GroundPair →L[ℂ] ExcitedTriple :=
  (((Ω₁ / 2 : ℝ) : ℂ) * ph (φ₁ + α₀ * t)) • lift 0 0 + (((Ω₁ / 2 : ℝ) : ℂ) * ph (φ₁ + γ * t)) • lift 2 1 +
    ((((Ω₂ / 2 : ℝ) : ℂ) * ph (φ₂ + α₁ * t)) • lift 0 1 + (((Ω₂ / 2 : ℝ) : ℂ) * ph (φ₂ + β * t)) • lift 1 0)

lemma lift_apply (k : Fin 3) (i : Fin 2) (g : GroundPair) : lift k i g = g i • EuclideanSpace.single k (1 : ℂ) := rfl

/-- A beam couples no more than its strength. -/
lemma norm_beam_le {a b : ℂ} {c : ℝ} (hc : 0 ≤ c) (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) {k l : Fin 3} {i j : Fin 2} (hk : k ≠ l) (hi : i ≠ j) : ‖a • lift k i + b • lift l j‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun g => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  have n : ‖g‖ ^ 2 = ‖g i‖ ^ 2 + ‖g j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp_all [add_comm]
  have e : ‖(a • lift k i + b • lift l j) g‖ ^ 2 = ‖a * g i‖ ^ 2 + ‖b * g j‖ ^ 2 := by
    rw [add_apply, smul_apply, smul_apply, lift_apply, lift_apply, smul_smul, smul_smul]
    rw [@norm_add_sq ℂ, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left, norm_smul, norm_smul]
    simp [hk]
  rw [e, mul_pow, n, norm_mul, norm_mul, mul_pow, mul_pow, mul_add]
  gcongr

section Coupling

variable (Ω₁ Ω₂ φ₁ φ₂ α₀ α₁ β γ : ℝ)

/-- The slope in time of the coupling. -/
noncomputable def beamsSlope (t : ℝ) : GroundPair →L[ℂ] ExcitedTriple :=
  (((Ω₁ / 2 : ℝ) : ℂ) * (I * α₀ * ph (φ₁ + α₀ * t))) • lift 0 0 + (((Ω₁ / 2 : ℝ) : ℂ) * (I * γ * ph (φ₁ + γ * t))) • lift 2 1 +
    ((((Ω₂ / 2 : ℝ) : ℂ) * (I * α₁ * ph (φ₂ + α₁ * t))) • lift 0 1 + (((Ω₂ / 2 : ℝ) : ℂ) * (I * β * ph (φ₂ + β * t))) • lift 1 0)

lemma hasDerivAt_beams (t : ℝ) : HasDerivAt (beams Ω₁ Ω₂ φ₁ φ₂ α₀ α₁ β γ) (beamsSlope Ω₁ Ω₂ φ₁ φ₂ α₀ α₁ β γ t) t := by
  have one : ∀ (Ω φ α : ℝ) (L : GroundPair →L[ℂ] ExcitedTriple), HasDerivAt (fun s : ℝ => (((Ω / 2 : ℝ) : ℂ) * ph (φ + α * s)) • L) ((((Ω / 2 : ℝ) : ℂ) * (I * α * ph (φ + α * t))) • L) t :=
    fun Ω φ α L => ((hasDerivAt_ph φ α t).const_mul ((Ω / 2 : ℝ) : ℂ)).smul_const L
  exact ((one Ω₁ φ₁ α₀ (lift 0 0)).add (one Ω₁ φ₁ γ (lift 2 1))).add ((one Ω₂ φ₂ α₁ (lift 0 1)).add (one Ω₂ φ₂ β (lift 1 0)))

lemma norm_beams_le (t : ℝ) : ‖beams Ω₁ Ω₂ φ₁ φ₂ α₀ α₁ β γ t‖ ≤ (|Ω₁| + |Ω₂|) / 2 := by
  have n : ∀ Ω φ : ℝ, ‖((Ω / 2 : ℝ) : ℂ) * ph φ‖ ≤ |Ω| / 2 := fun Ω φ => by
    rw [norm_mul, norm_ph, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (norm_add_le _ _).trans ((add_le_add (norm_beam_le (by positivity) (n _ _) (n _ _) (by decide) (by decide)) (norm_beam_le (by positivity) (n _ _) (n _ _) (by decide) (by decide))).trans
    (le_of_eq (by ring)))

variable {α₀ α₁ β γ} in
lemma norm_beamsSlope_le {ν : ℝ} (h0 : |α₀| ≤ ν) (h1 : |α₁| ≤ ν) (h2 : |β| ≤ ν) (h3 : |γ| ≤ ν) (t : ℝ) : ‖beamsSlope Ω₁ Ω₂ φ₁ φ₂ α₀ α₁ β γ t‖ ≤ ν * ((|Ω₁| + |Ω₂|) / 2) := by
  have ν0 : 0 ≤ ν := (abs_nonneg _).trans h0
  have n : ∀ Ω φ α : ℝ, |α| ≤ ν → ‖((Ω / 2 : ℝ) : ℂ) * (I * α * ph φ)‖ ≤ ν * (|Ω| / 2) := fun Ω φ α hα => by
    rw [norm_mul, norm_mul, norm_mul, norm_ph, mul_one, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_comm]
    gcongr
  refine (norm_add_le _ _).trans ((add_le_add (norm_beam_le (by positivity) (n _ _ _ h0) (n _ _ _ h3) (by decide) (by decide))
    (norm_beam_le (by positivity) (n _ _ _ h1) (n _ _ _ h2) (by decide) (by decide))).trans (le_of_eq (by ring)))

/-- The adjoint of the coupling: the excited atoms give their photon back. -/
lemma adjoint_beams_apply (t : ℝ) (e : ExcitedTriple) : ContinuousLinearMap.adjoint (beams Ω₁ Ω₂ φ₁ φ₂ α₀ α₁ β γ t) e =
    !₂[((Ω₁ / 2 : ℝ) : ℂ) * ph (-(φ₁ + α₀ * t)) * e 0 + ((Ω₂ / 2 : ℝ) : ℂ) * ph (-(φ₂ + β * t)) * e 1,
      ((Ω₂ / 2 : ℝ) : ℂ) * ph (-(φ₂ + α₁ * t)) * e 0 + ((Ω₁ / 2 : ℝ) : ℂ) * ph (-(φ₁ + γ * t)) * e 2] := by
  refine ext_inner_right ℂ fun g => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, beams]
  simp only [add_apply, smul_apply, lift_apply, smul_smul, inner_add_right, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
  have c2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
  simp [conj_ph, -neg_add_rev, c2]
  ring

lemma beams_apply (t : ℝ) (g : GroundPair) : beams Ω₁ Ω₂ φ₁ φ₂ α₀ α₁ β γ t g =
    !₂[((Ω₁ / 2 : ℝ) : ℂ) * ph (φ₁ + α₀ * t) * g 0 + ((Ω₂ / 2 : ℝ) : ℂ) * ph (φ₂ + α₁ * t) * g 1, ((Ω₂ / 2 : ℝ) : ℂ) * ph (φ₂ + β * t) * g 0,
      ((Ω₁ / 2 : ℝ) : ℂ) * ph (φ₁ + γ * t) * g 1] := by
  ext k
  rw [beams]
  simp only [add_apply, smul_apply, lift_apply, smul_smul]
  fin_cases k <;> simp

/-- **What the two beams leave for the ground state**: a shift that is the same for both momentum states, and a coupling between them. -/
lemma adjoint_beams_beams (t : ℝ) (g : GroundPair) : ContinuousLinearMap.adjoint (beams Ω₁ Ω₂ φ₁ φ₂ α₀ α₁ β γ t) (beams Ω₁ Ω₂ φ₁ φ₂ α₀ α₁ β γ t g) =
    !₂[(((Ω₁ ^ 2 + Ω₂ ^ 2) / 4 : ℝ) : ℂ) * g 0 + ((Ω₁ * Ω₂ / 4 : ℝ) : ℂ) * ph (-(φ₁ - φ₂ + (α₀ - α₁) * t)) * g 1,
      ((Ω₁ * Ω₂ / 4 : ℝ) : ℂ) * ph (φ₁ - φ₂ + (α₀ - α₁) * t) * g 0 + (((Ω₁ ^ 2 + Ω₂ ^ 2) / 4 : ℝ) : ℂ) * g 1] := by
  rw [beams_apply, adjoint_beams_apply]
  have e1 : ph (-(φ₁ - φ₂ + (α₀ - α₁) * t)) = ph (-(φ₁ + α₀ * t)) * ph (φ₂ + α₁ * t) := by rw [← ph_add]; congr 1; ring
  have e2 : ph (φ₁ - φ₂ + (α₀ - α₁) * t) = ph (-(φ₂ + α₁ * t)) * ph (φ₁ + α₀ * t) := by rw [← ph_add]; congr 1; ring
  have a := ph_neg_mul (φ₁ + α₀ * t)
  have b := ph_neg_mul (φ₂ + β * t)
  have c := ph_neg_mul (φ₂ + α₁ * t)
  have d := ph_neg_mul (φ₁ + γ * t)
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e1]
    push_cast
    linear_combination ((Ω₁ : ℂ) ^ 2 / 4 * g 0) * a + ((Ω₂ : ℂ) ^ 2 / 4 * g 0) * b
  · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e2]
    push_cast
    linear_combination ((Ω₂ : ℂ) ^ 2 / 4 * g 1) * c + ((Ω₁ : ℂ) ^ 2 / 4 * g 1) * d

end Coupling

/-! ## The atom in the light -/

/-- **The equations of motion of the atom in the light of two beams**, in the rotating-wave approximation and during the time `T`. `c 0` and `c 1` are the amplitudes of the ground state with the momenta `p` and
`p + ħ(k₁ - k₂)`, and `E` their energies over `ħ`. `x 0`, `x 1` and `x 2` are those of the excited state with the momenta `p + ħk₁`, `p + ħk₂` and `p + ħ(2k₁ - k₂)`, and `F` their energies over `ħ`,
the kinetic energy and the energy of the excited state together. `Γ` is the rate at which an excited atom emits; such an atom is counted as lost. -/
structure LambdaAtom (Γ Ω₁ Ω₂ φ₁ φ₂ ω₁ ω₂ : ℝ) (E : Fin 2 → ℝ) (F : Fin 3 → ℝ) (T : ℝ) (c : Fin 2 → ℝ → ℂ) (x : Fin 3 → ℝ → ℂ) : Prop where
  c₀ : ∀ t ∈ Icc 0 T, HasDerivAt (c 0) (-(I * (E 0 * c 0 t + ((Ω₁ / 2 : ℝ) : ℂ) * ph (-(φ₁ - ω₁ * t)) * x 0 t + ((Ω₂ / 2 : ℝ) : ℂ) * ph (-(φ₂ - ω₂ * t)) * x 1 t))) t
  c₁ : ∀ t ∈ Icc 0 T, HasDerivAt (c 1) (-(I * (E 1 * c 1 t + ((Ω₂ / 2 : ℝ) : ℂ) * ph (-(φ₂ - ω₂ * t)) * x 0 t + ((Ω₁ / 2 : ℝ) : ℂ) * ph (-(φ₁ - ω₁ * t)) * x 2 t))) t
  x₀ : ∀ t ∈ Icc 0 T, HasDerivAt (x 0) (-(I * ((F 0 - Γ / 2 * I) * x 0 t + ((Ω₁ / 2 : ℝ) : ℂ) * ph (φ₁ - ω₁ * t) * c 0 t + ((Ω₂ / 2 : ℝ) : ℂ) * ph (φ₂ - ω₂ * t) * c 1 t))) t
  x₁ : ∀ t ∈ Icc 0 T, HasDerivAt (x 1) (-(I * ((F 1 - Γ / 2 * I) * x 1 t + ((Ω₂ / 2 : ℝ) : ℂ) * ph (φ₂ - ω₂ * t) * c 0 t))) t
  x₂ : ∀ t ∈ Icc 0 T, HasDerivAt (x 2) (-(I * ((F 2 - Γ / 2 * I) * x 2 t + ((Ω₁ / 2 : ℝ) : ℂ) * ph (φ₁ - ω₁ * t) * c 1 t))) t
  start : ∀ k, x k 0 = 0
  decay : 0 ≤ Γ

/-- The slope of an amplitude with a phase that turns. -/
lemma hasDerivAt_turning {c : ℝ → ℂ} {c' : ℂ} {t : ℝ} (α : ℝ) (h : HasDerivAt c c' t) : HasDerivAt (fun s => ph (α * s) * c s) (I * α * (ph (α * t) * c t) + ph (α * t) * c') t := by
  have k := hasDerivAt_ph 0 α t
  simp only [zero_add] at k
  exact (k.mul h).congr_deriv (by ring)

/-- A vector of amplitudes. -/
lemma hasDerivAt_vector {n : ℕ} {f : Fin n → ℝ → ℂ} {f' : Fin n → ℂ} {t : ℝ} (h : ∀ i, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun s => WithLp.toLp 2 fun i => f i s) (WithLp.toLp 2 f' : EuclideanSpace ℂ (Fin n)) t :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℂ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.2 h) :)

namespace LambdaAtom

variable {Γ Ω₁ Ω₂ φ₁ φ₂ ω₁ ω₂ : ℝ} {E : Fin 2 → ℝ} {F : Fin 3 → ℝ} {T : ℝ} {c : Fin 2 → ℝ → ℂ} {x : Fin 3 → ℝ → ℂ}

/-- **In the frame that turns with the energies they are the equations of `ExcitedState`,** with `z = D + iΓ/2`. `D` is the detuning of the light, and `ν` bounds how much the detunings of the four steps differ from it. -/
theorem excitedAtom (h : LambdaAtom Γ Ω₁ Ω₂ φ₁ φ₂ ω₁ ω₂ E F T c x) {D ν : ℝ} (hD : D ≠ 0) (h0 : |D + F 0 - E 0 - ω₁| ≤ ν) (h1 : |D + F 0 - E 1 - ω₂| ≤ ν) (h2 : |D + F 1 - E 0 - ω₂| ≤ ν)
    (h3 : |D + F 2 - E 1 - ω₁| ≤ ν) :
    ExcitedAtom (beams Ω₁ Ω₂ φ₁ φ₂ (D + F 0 - E 0 - ω₁) (D + F 0 - E 1 - ω₂) (D + F 1 - E 0 - ω₂) (D + F 2 - E 1 - ω₁))
      (beamsSlope Ω₁ Ω₂ φ₁ φ₂ (D + F 0 - E 0 - ω₁) (D + F 0 - E 1 - ω₂) (D + F 1 - E 0 - ω₂) (D + F 2 - E 1 - ω₁)) (D + Γ / 2 * I) ((|Ω₁| + |Ω₂|) / 2) ν T
      (fun t => WithLp.toLp 2 fun i => ph (E i * t) * c i t) (fun t => WithLp.toLp 2 fun k => ph ((D + F k) * t) * x k t) where
  detuned := fun h => hD (by simpa using congrArg Complex.re h)
  decay := by have := h.decay; simp; linarith
  w_nonneg := by positivity
  ν_nonneg := (abs_nonneg _).trans h0
  ground t ht := by
    have p : ∀ a b c d : ℝ, a + b = c + d → ph a * ph b = ph c * ph d := fun a b c d h => by rw [← ph_add, ← ph_add, h]
    have k0 := hasDerivAt_turning (E 0) (h.c₀ t ht)
    have k1 := hasDerivAt_turning (E 1) (h.c₁ t ht)
    refine (hasDerivAt_vector (f := fun i s => ph (E i * s) * c i s) (f' := ![_, _]) (t := t) (fun i => by fin_cases i; exacts [k0, k1])).congr_deriv ?_
    rw [adjoint_beams_apply]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      have q1 := p (E 0 * t) (-(φ₁ - ω₁ * t)) (-(φ₁ + (D + F 0 - E 0 - ω₁) * t)) ((D + F 0) * t) (by ring)
      have q2 := p (E 0 * t) (-(φ₂ - ω₂ * t)) (-(φ₂ + (D + F 1 - E 0 - ω₂) * t)) ((D + F 1) * t) (by ring)
      linear_combination (-(I * ((Ω₁ / 2 : ℝ) : ℂ) * x 0 t)) * q1 + (-(I * ((Ω₂ / 2 : ℝ) : ℂ) * x 1 t)) * q2
    · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      have q1 := p (E 1 * t) (-(φ₂ - ω₂ * t)) (-(φ₂ + (D + F 0 - E 1 - ω₂) * t)) ((D + F 0) * t) (by ring)
      have q2 := p (E 1 * t) (-(φ₁ - ω₁ * t)) (-(φ₁ + (D + F 2 - E 1 - ω₁) * t)) ((D + F 2) * t) (by ring)
      linear_combination (-(I * ((Ω₂ / 2 : ℝ) : ℂ) * x 0 t)) * q1 + (-(I * ((Ω₁ / 2 : ℝ) : ℂ) * x 2 t)) * q2
  excited t ht := by
    have p : ∀ a b c d : ℝ, a + b = c + d → ph a * ph b = ph c * ph d := fun a b c d h => by rw [← ph_add, ← ph_add, h]
    have k0 := hasDerivAt_turning (D + F 0) (h.x₀ t ht)
    have k1 := hasDerivAt_turning (D + F 1) (h.x₁ t ht)
    have k2 := hasDerivAt_turning (D + F 2) (h.x₂ t ht)
    refine (hasDerivAt_vector (f := fun k s => ph ((D + F k) * s) * x k s) (f' := ![_, _, _]) (t := t) (fun i => by fin_cases i; exacts [k0, k1, k2])).congr_deriv ?_
    rw [beams_apply]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have q1 := p ((D + F 0) * t) (φ₁ - ω₁ * t) (φ₁ + (D + F 0 - E 0 - ω₁) * t) (E 0 * t) (by ring)
      have q2 := p ((D + F 0) * t) (φ₂ - ω₂ * t) (φ₂ + (D + F 0 - E 1 - ω₂) * t) (E 1 * t) (by ring)
      push_cast at *
      linear_combination (-(I * (Ω₁ / 2 : ℂ) * c 0 t)) * q1 + (-(I * (Ω₂ / 2 : ℂ) * c 1 t)) * q2
    · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have q1 := p ((D + F 1) * t) (φ₂ - ω₂ * t) (φ₂ + (D + F 1 - E 0 - ω₂) * t) (E 0 * t) (by ring)
      push_cast at *
      linear_combination (-(I * (Ω₂ / 2 : ℂ) * c 0 t)) * q1
    · simp only [Fin.reduceFinMk, Matrix.cons_val, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have q1 := p ((D + F 2) * t) (φ₁ - ω₁ * t) (φ₁ + (D + F 2 - E 1 - ω₁) * t) (E 1 * t) (by ring)
      push_cast at *
      linear_combination (-(I * (Ω₁ / 2 : ℂ) * c 1 t)) * q1
  slope t _ := hasDerivAt_beams _ _ _ _ _ _ _ _ t
  le t _ := norm_beams_le _ _ _ _ _ _ _ _ t
  slope_le t _ := norm_beamsSlope_le _ _ _ _ h0 h1 h2 h3 t
  start := by
    ext k; simp [h.start k]

/-- **The pulse of `BraggPulse` from the light.** After the time `t` the ground state is the pulse with the two-photon coupling `Ω₁Ω₂/(2D)`, the phase `φ₁ - φ₂` and the detuning `ω₁ - ω₂ - (E 1 - E 0)`, applied to the start.
Each amplitude also has the phase of its energy and of the light shift `(Ω₁² + Ω₂²)/(4D)`. For bounded `ν, Γ, t` and both beam strengths at most a constant times `√|D|`, the relative bound is
`O(1/|D|)`. The part with `Γ` is from spontaneous emission. -/
theorem norm_sub_pulse_le (h : LambdaAtom Γ Ω₁ Ω₂ φ₁ φ₂ ω₁ ω₂ E F T c x) (hΩ₁ : Ω₁ ≠ 0) (hΩ₂ : Ω₂ ≠ 0) {D ν w s δ : ℝ} (hD : D ≠ 0) (h0 : |D + F 0 - E 0 - ω₁| ≤ ν) (h1 : |D + F 0 - E 1 - ω₂| ≤ ν)
    (h2 : |D + F 1 - E 0 - ω₂| ≤ ν) (h3 : |D + F 2 - E 1 - ω₁| ≤ ν) {t : ℝ} (ht : t ∈ Icc 0 T) (hw : w = (|Ω₁| + |Ω₂|) / 2) (hs : s = (ν + w ^ 2 / |D|) * t) (hδ : δ = ω₁ - ω₂ - (E 1 - E 0))
    {q : State} (hq : q = pulse (Ω₁ * Ω₂ / (2 * D)) δ (φ₁ - φ₂) t *ᵥ ![c 0 0, c 1 0]) :
    ‖(!₂[c 0 t - ph (-((E 0 + (Ω₁ ^ 2 + Ω₂ ^ 2) / (4 * D) - δ / 2) * t)) * q 0, c 1 t - ph (-((E 1 + (Ω₁ ^ 2 + Ω₂ ^ 2) / (4 * D) + δ / 2) * t)) * q 1] : GroundPair)‖ ≤
      (w / |D|) ^ 2 * ((1 + s) * (2 + s) + Γ * t / 2) * ‖(!₂[c 0 0, c 1 0] : GroundPair)‖ := by
  have Dc : (D : ℂ) ≠ 0 := by exact_mod_cast hD
  have R0 : (Ω₁ * Ω₂ / (2 * D)) ^ 2 + δ ^ 2 ≠ 0 := by
    have : 0 < (Ω₁ * Ω₂ / (2 * D)) ^ 2 := by positivity
    positivity
  have at' := h.excitedAtom hD h0 h1 h2 h3
  obtain ⟨u, hu⟩ : ∃ u : ℝ → State, u = fun r => pulse (Ω₁ * Ω₂ / (2 * D)) δ (φ₁ - φ₂) r *ᵥ ![c 0 0, c 1 0] := ⟨_, rfl⟩
  have du : ∀ r, HasDerivAt u (gen 1 (ham 1 (Ω₁ * Ω₂ / (2 * D)) δ (φ₁ - φ₂)) (u r)) r := fun r => by rw [hu]; exact hasDerivAt_pulse _ one_ne_zero R0 _ r
  obtain ⟨S, hS⟩ : ∃ S, S = (Ω₁ ^ 2 + Ω₂ ^ 2) / (4 * D) := ⟨_, rfl⟩
  have Sc : (S : ℂ) = (Ω₁ ^ 2 + Ω₂ ^ 2) / (4 * D) := by rw [hS]; push_cast; rfl
  obtain ⟨G, hG⟩ : ∃ G : ℝ → GroundPair, G = fun r => WithLp.toLp 2 fun i => ph (![-S + δ / 2, -S - δ / 2] i * r) * u r i := ⟨_, rfl⟩
  have dG : ∀ r ∈ Icc 0 T, HasDerivAt G
      (-(I • (D : ℂ)⁻¹ • ContinuousLinearMap.adjoint (beams Ω₁ Ω₂ φ₁ φ₂ (D + F 0 - E 0 - ω₁) (D + F 0 - E 1 - ω₂) (D + F 1 - E 0 - ω₂) (D + F 2 - E 1 - ω₁) r)
        (beams Ω₁ Ω₂ φ₁ φ₂ (D + F 0 - E 0 - ω₁) (D + F 0 - E 1 - ω₂) (D + F 1 - E 0 - ω₂) (D + F 2 - E 1 - ω₁) r (G r)))) r := fun r _ => by
    rw [hG]
    have p : ∀ a b c d : ℝ, a + b = c + d → ph a * ph b = ph c * ph d := fun a b c d h => by rw [← ph_add, ← ph_add, h]
    have v := hasDerivAt_pi.1 (du r)
    have k0 := hasDerivAt_turning (-S + δ / 2) (v 0)
    have k1 := hasDerivAt_turning (-S - δ / 2) (v 1)
    refine (hasDerivAt_vector (f := fun i r => ph (![-S + δ / 2, -S - δ / 2] i * r) * u r i) (f' := ![_, _]) (t := r) (fun i => by fin_cases i; exacts [k0, k1])).congr_deriv ?_
    rw [adjoint_beams_beams]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, gen, neg_smul, neg_apply, smul_apply, ham_apply, Pi.neg_apply, Pi.smul_apply]
      have q1 := p ((-S + δ / 2) * r) (-(φ₁ - φ₂)) (-(φ₁ - φ₂ + (D + F 0 - E 0 - ω₁ - (D + F 0 - E 1 - ω₂)) * r)) ((-S - δ / 2) * r) (by rw [hδ]; ring)
      push_cast
      linear_combination (-(I * (Ω₁ * Ω₂ / (4 * D) : ℂ) * u r 1)) * q1 + (-(I * ph ((-S + δ / 2) * r) * u r 0)) * Sc
    · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, gen, neg_smul, neg_apply, smul_apply, ham_apply, Pi.neg_apply, Pi.smul_apply]
      have q1 := p ((-S - δ / 2) * r) (φ₁ - φ₂) (φ₁ - φ₂ + (D + F 0 - E 0 - ω₁ - (D + F 0 - E 1 - ω₂)) * r) ((-S + δ / 2) * r) (by rw [hδ]; ring)
      push_cast
      linear_combination (-(I * (Ω₁ * Ω₂ / (4 * D) : ℂ) * u r 0)) * q1 + (-(I * ph ((-S - δ / 2) * r) * u r 1)) * Sc
  have u0 : u 0 = ![c 0 0, c 1 0] := by rw [hu]; simp
  have G0 : G 0 = WithLp.toLp 2 fun i => ph (E i * 0) * c i 0 := by rw [hG]; ext i; fin_cases i <;> simp [u0]
  have D0 : 0 < |D| := abs_pos.2 hD
  have Dz : |D| ≤ ‖(D + Γ / 2 * I : ℂ)‖ := by simpa using Complex.abs_re_le_norm (D + Γ / 2 * I)
  have z0 : (D + Γ / 2 * I : ℂ) ≠ 0 := at'.detuned
  have w0 : 0 ≤ w := by rw [hw]; positivity
  have Γ0 := h.decay
  have ν0 := at'.ν_nonneg
  set W := beams Ω₁ Ω₂ φ₁ φ₂ (D + F 0 - E 0 - ω₁) (D + F 0 - E 1 - ω₂) (D + F 1 - E 0 - ω₂) (D + F 2 - E 1 - ω₁) with hW
  rw [← hw] at at'
  have GG : ∀ r ∈ Icc 0 T, ‖ContinuousLinearMap.adjoint (W r) (W r (G r))‖ ≤ w ^ 2 * ‖G 0‖ := fun r hr => by
    have g1 : ‖G r‖ ≤ ‖G 0‖ := by
      have k := norm_le_of_source (y := G) (s := fun _ => 0) (A := fun r => -((D : ℂ)⁻¹ • (ContinuousLinearMap.adjoint (W r) ∘L W r))) (ε := 0) le_rfl
        (fun r hr => (dG r hr).congr_deriv (by simp)) (fun r _ => ?_) (fun _ _ => by simp) hr
      · simpa using k
      · have q : inner ℂ (G r) ((-((D : ℂ)⁻¹ • (ContinuousLinearMap.adjoint (W r) ∘L W r))) (G r)) = ((-(D⁻¹ * ‖W r (G r)‖ ^ 2) : ℝ) : ℂ) := by
          simp only [neg_apply, smul_apply, ContinuousLinearMap.comp_apply]
          rw [inner_neg_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
          push_cast; rfl
        rw [q, Complex.ofReal_im]
    have a1 : ‖ContinuousLinearMap.adjoint (W r)‖ ≤ w := by rw [LinearIsometryEquiv.norm_map]; exact at'.le r hr
    calc _ ≤ w * (w * ‖G 0‖) := ((ContinuousLinearMap.adjoint (W r)).le_opNorm _).trans (mul_le_mul a1 (((W r).le_opNorm _).trans (mul_le_mul (at'.le r hr) g1 (norm_nonneg _) w0)) (norm_nonneg _) w0)
      _ = _ := by ring
  have k := at'.norm_ground_sub_le_of_source (G := G) (r := fun r => (I * ((D : ℂ)⁻¹ - (D + Γ / 2 * I : ℂ)⁻¹)) • ContinuousLinearMap.adjoint (W r) (W r (G r)))
    (ρ := Γ / 2 / |D| ^ 2 * (w ^ 2 * ‖G 0‖)) (fun r hr => (dG r hr).congr_deriv (by module)) (fun r hr => ?_) G0 ht
  swap
  · have e1 : (D : ℂ)⁻¹ - (D + Γ / 2 * I : ℂ)⁻¹ = (D : ℂ)⁻¹ * (D + Γ / 2 * I : ℂ)⁻¹ * ((Γ / 2 : ℝ) * I) := by
      have g : ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → a⁻¹ - b⁻¹ = a⁻¹ * b⁻¹ * (b - a) := fun a b ha hb => by field_simp
      rw [g _ _ Dc z0]; congr 1; push_cast; ring
    have e2 : ‖I * ((D : ℂ)⁻¹ - (D + Γ / 2 * I : ℂ)⁻¹)‖ ≤ Γ / 2 / |D| ^ 2 := by
      rw [e1, norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_I, one_mul, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ Γ / 2)]
      calc _ ≤ |D|⁻¹ * |D|⁻¹ * (Γ / 2) := by gcongr
        _ = _ := by field_simp
    rw [norm_smul]
    exact mul_le_mul e2 (GG r hr) (norm_nonneg _) (by positivity)
  have k2 : ‖(WithLp.toLp 2 fun i => ph (E i * t) * c i t : GroundPair) - G t‖ ≤ (w / |D|) ^ 2 * ((1 + s) * (2 + s) + Γ * t / 2) * ‖G 0‖ := by
    have t0 := ht.1
    have nG : ‖(WithLp.toLp 2 fun i => ph (E i * 0) * c i 0 : GroundPair)‖ = ‖G 0‖ := by rw [G0]
    refine k.trans ?_
    simp only [nG]
    calc _ ≤ (w / |D|) ^ 2 * ((1 + (ν + w ^ 2 / |D|) * t) * (2 + (ν + w ^ 2 / |D|) * t)) * ‖G 0‖ + Γ / 2 / |D| ^ 2 * (w ^ 2 * ‖G 0‖) * t := by gcongr
      _ = _ := by rw [← hs]; field_simp
  have ut : u t = q := by rw [hu, hq]
  rw [hG] at k2
  refine le_trans (le_of_eq ?_) (k2.trans (le_of_eq ?_))
  · rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have n : ∀ (a b : ℝ) (y z : ℂ), ‖y - ph (-((a + S - b) * t)) * z‖ = ‖ph (a * t) * y - ph ((-S + b) * t) * z‖ := fun a b y z => by
      have : ph (a * t) * y - ph ((-S + b) * t) * z = ph (a * t) * (y - ph (-((a + S - b) * t)) * z) := by
        rw [mul_sub, ← mul_assoc, ← ph_add]; congr 3; ring
      rw [this, norm_mul, norm_ph, one_mul]
    have n0 := n (E 0) (δ / 2) (c 0 t) (q 0)
    have n1 := n (E 1) (-(δ / 2)) (c 1 t) (q 1)
    rw [sub_neg_eq_add, ← sub_eq_add_neg] at n1
    rw [← hS]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply, ut]
    rw [n0, n1]
  · congr 2
    ext i; fin_cases i <;> simp [u0]

end LambdaAtom

end PhyslibQuantumMechanics.Bragg
