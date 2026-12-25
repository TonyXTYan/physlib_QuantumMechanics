/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license.
-/
import PhyslibQuantumMechanics.Dynamics.BraggPulse
import PhyslibQuantumMechanics.Dynamics.TimeDependent

/-!
# A Bragg pulse of any shape

## Overview

`BraggPulse` solves a square pulse. Here the two-photon Rabi frequency `Ω(t) ≥ 0` changes during the pulse, `0 ≤ t ≤ T`, and the
detuning `Δ` and the laser phase `φ` stay the same. On the two momentum states

  `H(t) = (ħ/2) [[Δ, Ω(t) e^{-iφ}], [Ω(t) e^{iφ}, -Δ]]`.

There is no closed solution for a general shape, so the pulse matrix is the solution of the Schrödinger equation from the unit matrix.

## Key results

* `PulseShape` : the shape of a pulse, with its `duration`, `strength` and `area`.
* `PulseShape.hasDerivAt_matrix`, `PulseShape.eq_matrix_of_hasDerivAt` : **the Schrödinger equation has exactly one solution for each start**,
  `ψ(t) = matrix(t) ψ(0)`.
* `PulseShape.matrix_mem_unitaryGroup` : the pulse is a lossless beam splitter.
* `PulseShape.square_matrix` : for a square pulse the matrix is `pulse`.
* `PulseShape.stay_zero`, `PulseShape.move_zero` : on resonance only the area counts.
* `PulseShape.stay_neg`, `PulseShape.move_neg` : the opposite detuning.
* `PulseShape.move_symm` : a pulse that is the same forwards and backwards in time adds no phase to the atoms it moves.

## Hypotheses

Two momentum states only. `Ω` is real, non-negative and continuous while the pulse is on, and it may jump at the start and at the end.
-/

namespace PhyslibQuantumMechanics.Bragg

open Complex Matrix Set PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Rabi
open scoped ComplexConjugate

/-- **The shape of a pulse**: it is on from `0` to `duration`, with the Rabi frequency `strength t`. Only the values in this time count, so any
shape that is continuous while the pulse is on fits. -/
structure PulseShape where
  duration : ℝ
  strength : ℝ → ℝ
  duration_nonneg : 0 ≤ duration
  cont : Continuous strength
  nonneg : ∀ t, 0 ≤ strength t

namespace PulseShape

variable (S : PulseShape)

/-- The area of the pulse, `∫ Ω dt`. -/
noncomputable def area : ℝ := ∫ t in (0 : ℝ)..S.duration, S.strength t

/-! ## A. The two amplitudes -/

/-- The equations of motion of the two amplitudes for the laser phase `0`. -/
structure Solves (Δ : ℝ) (p r : ℝ → ℂ) : Prop where
  left : ∀ t ∈ Icc 0 S.duration, HasDerivAt p (-(I / 2) * (Δ * p t + S.strength t * r t)) t
  right : ∀ t ∈ Icc 0 S.duration, HasDerivAt r (-(I / 2) * (S.strength t * p t - Δ * r t)) t

variable {S} {Δ : ℝ}

lemma hasDerivAt_normSq {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => normSq (f s)) (2 * (conj (f t) * f').re) t := by
  have h1 : HasDerivAt (fun s => (f s).re) f'.re t := (reCLM.hasFDerivAt.comp_hasDerivAt t h)
  have h2 : HasDerivAt (fun s => (f s).im) f'.im t := (imCLM.hasFDerivAt.comp_hasDerivAt t h)
  simp only [normSq_apply]
  refine ((h1.mul h1).add (h2.mul h2)).congr_deriv ?_
  simp only [mul_re, conj_re, conj_im]; ring

lemma hasDerivAt_conj {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) : HasDerivAt (fun s => conj (f s)) (conj f') t :=
  conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ h

/-- No atoms are lost during the pulse. -/
lemma Solves.normSq_add {p r : ℝ → ℂ} (h : S.Solves Δ p r) {t : ℝ} (ht : t ∈ Icc 0 S.duration) :
    normSq (p t) + normSq (r t) = normSq (p 0) + normSq (r 0) := by
  have d : ∀ s ∈ Icc 0 S.duration, HasDerivAt (fun s => normSq (p s) + normSq (r s)) 0 s := fun s hs => by
    refine ((hasDerivAt_normSq (h.left s hs)).add (hasDerivAt_normSq (h.right s hs))).congr_deriv ?_
    simp only [mul_re, mul_im, conj_re, conj_im, add_re, add_im, sub_re, sub_im, neg_re, neg_im, I_re, I_im, ofReal_re, ofReal_im,
      div_ofNat_re, div_ofNat_im]
    ring
  exact constant_of_has_deriv_right_zero (fun s hs => (d s hs).continuousAt.continuousWithinAt)
    (fun s hs => (d s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht

lemma Solves.sub {p r p' r' : ℝ → ℂ} (h : S.Solves Δ p r) (h' : S.Solves Δ p' r') :
    S.Solves Δ (fun t => p t - p' t) fun t => r t - r' t :=
  ⟨fun t ht => ((h.left t ht).sub (h'.left t ht)).congr_deriv (by ring), fun t ht => ((h.right t ht).sub (h'.right t ht)).congr_deriv (by ring)⟩

/-- **The start fixes the solution.** -/
theorem Solves.unique {p r p' r' : ℝ → ℂ} (h : S.Solves Δ p r) (h' : S.Solves Δ p' r') (hp : p 0 = p' 0) (hr : r 0 = r' 0) {t : ℝ}
    (ht : t ∈ Icc 0 S.duration) : p t = p' t ∧ r t = r' t := by
  have e := (h.sub h').normSq_add ht
  simp only [hp, hr, sub_self, map_zero, add_zero] at e
  have h1 := normSq_nonneg (p t - p' t)
  have h2 := normSq_nonneg (r t - r' t)
  exact ⟨sub_eq_zero.1 (normSq_eq_zero.1 (by linarith)), sub_eq_zero.1 (normSq_eq_zero.1 (by linarith))⟩

variable (S) (Δ)

/-- **There is a solution.** -/
theorem exists_solves : ∃ p r : ℝ → ℂ, p 0 = 1 ∧ r 0 = 0 ∧ S.Solves Δ p r := by
  obtain ⟨A, hA⟩ : ∃ A : ℂ × ℂ →L[ℝ] ℂ × ℂ, ∀ x, A x = (-(I / 2) * x.1, (I / 2) * x.2) :=
    ⟨(((-(I / 2)) • ContinuousLinearMap.fst ℂ ℂ ℂ).prod ((I / 2) • ContinuousLinearMap.snd ℂ ℂ ℂ)).restrictScalars ℝ, fun x => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℂ × ℂ →L[ℝ] ℂ × ℂ, ∀ x, B x = (-(I / 2) * x.2, -(I / 2) * x.1) :=
    ⟨(((-(I / 2)) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod ((-(I / 2)) • ContinuousLinearMap.fst ℂ ℂ ℂ)).restrictScalars ℝ, fun x => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t => S.strength (max 0 (min S.duration t)) := ⟨_, rfl⟩
  have cg : Continuous g := by rw [hg]; exact S.cont.comp (by fun_prop)
  have mem : ∀ t, max 0 (min S.duration t) ∈ Icc 0 S.duration := fun t =>
    ⟨le_max_left _ _, max_le S.duration_nonneg (min_le_left _ _)⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (S.cont.continuousOn (s := Icc 0 S.duration))
  obtain ⟨α, h0, hα⟩ := exists_solution (A := fun t => Δ • A + g t • B) (by fun_prop) (C := ‖Δ • A‖ + C * ‖B‖) (fun t => by
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul, hg]
    exact mul_le_mul_of_nonneg_right (hC _ (mem t)) (norm_nonneg _)) ((1, 0) : ℂ × ℂ)
  have eg : ∀ t ∈ Icc 0 S.duration, g t = S.strength t := fun t ht => by rw [hg]; simp [ht.1, ht.2]
  refine ⟨fun t => (α t).1, fun t => (α t).2, congrArg Prod.fst h0, congrArg Prod.snd h0, ⟨fun t ht => ?_, fun t ht => ?_⟩⟩
  · refine ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (hα t)).congr_deriv ?_
    simp [hA, hB, eg t ht]; ring
  · refine ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (hα t)).congr_deriv ?_
    simp [hA, hB, eg t ht]; ring

/-- The amplitude of the atoms that stay in their momentum, up to the time `t`. -/
noncomputable def stay (t : ℝ) : ℂ := (S.exists_solves Δ).choose t
/-- The amplitude of the atoms that change their momentum, up to the time `t`, for the laser phase `0`. -/
noncomputable def move (t : ℝ) : ℂ := (S.exists_solves Δ).choose_spec.choose t

@[simp] lemma stay_start : S.stay Δ 0 = 1 := (S.exists_solves Δ).choose_spec.choose_spec.1
@[simp] lemma move_start : S.move Δ 0 = 0 := (S.exists_solves Δ).choose_spec.choose_spec.2.1
lemma solves : S.Solves Δ (S.stay Δ) (S.move Δ) := (S.exists_solves Δ).choose_spec.choose_spec.2.2

lemma normSq_stay_add {t : ℝ} (ht : t ∈ Icc 0 S.duration) : normSq (S.stay Δ t) + normSq (S.move Δ t) = 1 := by
  rw [(S.solves Δ).normSq_add ht]; simp

/-- The opposite detuning. -/
theorem stay_neg {t : ℝ} (ht : t ∈ Icc 0 S.duration) : S.stay (-Δ) t = conj (S.stay Δ t) ∧ S.move (-Δ) t = -conj (S.move Δ t) := by
  refine (S.solves (-Δ)).unique (p' := fun t => conj (S.stay Δ t)) (r' := fun t => -conj (S.move Δ t)) ⟨fun t ht => ?_, fun t ht => ?_⟩
    (by simp) (by simp) ht
  · refine (hasDerivAt_conj ((S.solves Δ).left t ht)).congr_deriv ?_
    simp [conj_ofNat]; ring
  · refine (hasDerivAt_conj ((S.solves Δ).right t ht)).neg.congr_deriv ?_
    simp [conj_ofNat]; ring

/-! ## B. The pulse matrix -/

/-- **The pulse up to the time `t`** as a matrix on the two momentum states, for the laser phase `φ`. -/
noncomputable def matrix (φ t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![S.stay Δ t, -(ph (-φ) * conj (S.move Δ t)); ph φ * S.move Δ t, conj (S.stay Δ t)]

@[simp] lemma matrix_start (φ : ℝ) : S.matrix Δ φ 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matrix]

lemma matrix_mulVec (φ t : ℝ) (a : State) : S.matrix Δ φ t *ᵥ a =
    ![S.stay Δ t * a 0 - ph (-φ) * conj (S.move Δ t) * a 1, ph φ * S.move Δ t * a 0 + conj (S.stay Δ t) * a 1] := by
  ext i; fin_cases i <;> simp [matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- **A pulse of any shape is a lossless beam splitter.** -/
theorem matrix_mem_unitaryGroup (φ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 S.duration) : S.matrix Δ φ t ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have h : (S.stay Δ t * conj (S.stay Δ t) + S.move Δ t * conj (S.move Δ t) : ℂ) = 1 := by
    rw [mul_conj, mul_conj, ← ofReal_add, S.normSq_stay_add Δ ht, ofReal_one]
  have hp := ph_mul_neg φ
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [matrix, Matrix.star_apply, conj_ph]
  · linear_combination h + S.move Δ t * conj (S.move Δ t) * hp
  · ring
  · ring
  · linear_combination h + S.move Δ t * conj (S.move Δ t) * hp

/-- A solution in the momentum states gives one for the laser phase `0`. -/
lemma solves_of_hasDerivAt {ħ φ : ℝ} (hħ : ħ ≠ 0) {ψ : ℝ → State}
    (hψ : ∀ t ∈ Icc 0 S.duration, HasDerivAt ψ (gen ħ (ham ħ (S.strength t) Δ φ) (ψ t)) t) :
    S.Solves Δ (fun t => ψ t 0) fun t => ph (-φ) * ψ t 1 := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hp := ph_neg_mul φ
  constructor
  · intro t ht
    refine ((hasDerivAt_pi.1 (hψ t ht)) 0).congr_deriv ?_
    simp only [gen, FunLike.coe_smul, Pi.smul_apply, ham_apply, Matrix.cons_val_zero, smul_eq_mul]
    push_cast; field_simp
  · intro t ht
    refine (((hasDerivAt_pi.1 (hψ t ht)) 1).const_mul (ph (-φ))).congr_deriv ?_
    simp only [gen, FunLike.coe_smul, Pi.smul_apply, ham_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul]
    push_cast; field_simp
    linear_combination (-(S.strength t * ψ t 0)) * hp

/-- **The pulse matrix solves the Schrödinger equation** for any initial state. -/
theorem hasDerivAt_matrix {ħ φ : ℝ} (hħ : ħ ≠ 0) (a : State) {t : ℝ} (ht : t ∈ Icc 0 S.duration) :
    HasDerivAt (fun s => S.matrix Δ φ s *ᵥ a) (gen ħ (ham ħ (S.strength t) Δ φ) (S.matrix Δ φ t *ᵥ a)) t := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hp := ph_mul_neg φ
  have d1 := (S.solves Δ).left t ht
  have d2 := (S.solves Δ).right t ht
  simp only [matrix_mulVec]
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · refine ((d1.mul_const (a 0)).sub (((hasDerivAt_conj d2).const_mul (ph (-φ))).mul_const (a 1))).congr_deriv ?_
    show _ = gen ħ (ham ħ (S.strength t) Δ φ) _ 0
    simp only [gen, FunLike.coe_smul, Pi.smul_apply, ham_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    simp [conj_ofNat]; field_simp
    linear_combination (S.strength t * S.move Δ t * a 0) * hp
  · refine (((d2.const_mul (ph φ)).mul_const (a 0)).add ((hasDerivAt_conj d1).mul_const (a 1))).congr_deriv ?_
    show _ = gen ħ (ham ħ (S.strength t) Δ φ) _ 1
    simp only [gen, FunLike.coe_smul, Pi.smul_apply, ham_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    simp [conj_ofNat]; field_simp
    linear_combination (-(S.strength t * conj (S.move Δ t) * a 1)) * hp

/-- **Every solution is the pulse matrix acting on the initial state.** -/
theorem eq_matrix_of_hasDerivAt {ħ φ : ℝ} (hħ : ħ ≠ 0) {ψ : ℝ → State}
    (hψ : ∀ t ∈ Icc 0 S.duration, HasDerivAt ψ (gen ħ (ham ħ (S.strength t) Δ φ) (ψ t)) t) {t : ℝ} (ht : t ∈ Icc 0 S.duration) :
    ψ t = S.matrix Δ φ t *ᵥ ψ 0 := by
  have h1 := S.solves_of_hasDerivAt Δ hħ hψ
  have h2 := S.solves_of_hasDerivAt Δ hħ (ψ := fun s => S.matrix Δ φ s *ᵥ ψ 0) fun t ht => S.hasDerivAt_matrix Δ hħ (ψ 0) ht
  obtain ⟨e1, e2⟩ := h1.unique h2 (by simp) (by simp) ht
  have e3 := mul_left_cancel₀ (by rw [← norm_ne_zero_iff, norm_ph]; norm_num) e2
  ext i; fin_cases i
  · exact e1
  · exact e3

/-! ## C. Square pulses and resonance -/

/-- The square pulse. -/
def square {Ω T : ℝ} (hΩ : 0 ≤ Ω) (hT : 0 ≤ T) : PulseShape := ⟨T, fun _ => Ω, hT, continuous_const, fun _ => hΩ⟩

/-- **For a square pulse this is the matrix of `BraggPulse`.** -/
theorem square_matrix {Ω T : ℝ} (hΩ : 0 < Ω) (hT : 0 ≤ T) (φ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (square hΩ.le hT).matrix Δ φ t = pulse Ω Δ φ t := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  have h := (square hΩ.le hT).eq_matrix_of_hasDerivAt Δ (φ := φ) one_ne_zero (ψ := fun s => pulse Ω Δ φ s *ᵥ Pi.single i 1)
    (fun s _ => hasDerivAt_pulse φ one_ne_zero (by positivity) _ s) (t := t) ht
  rw [h, pulse_zero, one_mulVec]

/-- The area of the pulse up to the time `t`. -/
noncomputable def before (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, S.strength s
/-- The area that is left after the time `t`. -/
noncomputable def after (t : ℝ) : ℝ := ∫ s in t..S.duration, S.strength s

lemma hasDerivAt_before (t : ℝ) : HasDerivAt S.before (S.strength t) t :=
  intervalIntegral.integral_hasDerivAt_right (S.cont.intervalIntegrable _ _) S.cont.aestronglyMeasurable.stronglyMeasurableAtFilter
    S.cont.continuousAt

lemma before_add_after (t : ℝ) : S.before t + S.after t = S.area :=
  intervalIntegral.integral_add_adjacent_intervals (S.cont.intervalIntegrable _ _) (S.cont.intervalIntegrable _ _)

lemma hasDerivAt_after (t : ℝ) : HasDerivAt S.after (-S.strength t) t := by
  have e : S.after = fun s => S.area - S.before s := funext fun s => by linarith [S.before_add_after s]
  rw [e]; exact (S.hasDerivAt_before t).const_sub _

lemma continuous_before : Continuous S.before := continuous_iff_continuousAt.2 fun t => (S.hasDerivAt_before t).continuousAt
lemma continuous_after : Continuous S.after := continuous_iff_continuousAt.2 fun t => (S.hasDerivAt_after t).continuousAt

lemma before_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ S.before t := intervalIntegral.integral_nonneg ht fun s _ => S.nonneg s
lemma after_nonneg {t : ℝ} (ht : t ≤ S.duration) : 0 ≤ S.after t := intervalIntegral.integral_nonneg ht fun s _ => S.nonneg s
@[simp] lemma before_start : S.before 0 = 0 := intervalIntegral.integral_same
@[simp] lemma after_end : S.after S.duration = 0 := intervalIntegral.integral_same
@[simp] lemma after_start : S.after 0 = S.area := rfl
@[simp] lemma before_end : S.before S.duration = S.area := rfl

/-- **On resonance only the area counts.** -/
theorem stay_zero {t : ℝ} (ht : t ∈ Icc 0 S.duration) :
    S.stay 0 t = Real.cos (S.before t / 2) ∧ S.move 0 t = -(I * Real.sin (S.before t / 2)) := by
  have h : ∀ t, HasDerivAt (fun s => S.before s / 2) (S.strength t / 2) t := fun t => (S.hasDerivAt_before t).div_const 2
  refine (S.solves 0).unique (p' := fun t => ((Real.cos (S.before t / 2) : ℝ) : ℂ)) (r' := fun t => -(I * (Real.sin (S.before t / 2) : ℝ)))
    ⟨fun t _ => ?_, fun t _ => ?_⟩ (by simp) (by simp) ht
  · refine ((h t).cos.ofReal_comp).congr_deriv ?_
    push_cast
    linear_combination (-(S.strength t * Complex.sin (S.before t / 2) / 2)) * I_sq
  · refine (((h t).sin.ofReal_comp.const_mul I).neg).congr_deriv ?_
    push_cast; ring

/-! ## D. Backwards in time -/

/-- The pulse is the same forwards and backwards in time. -/
def IsSymmetric : Prop := ∀ t ∈ Icc 0 S.duration, S.strength (S.duration - t) = S.strength t

/-- The amplitude `P` of what the pulse does after the time `t`. -/
noncomputable def later (t : ℝ) : ℂ := S.stay Δ S.duration * conj (S.stay Δ t) + conj (S.move Δ S.duration) * S.move Δ t
/-- The amplitude `R` of what the pulse does after the time `t`. -/
noncomputable def laterMove (t : ℝ) : ℂ := S.move Δ S.duration * conj (S.stay Δ t) - conj (S.stay Δ S.duration) * S.move Δ t

@[simp] lemma later_start : S.later Δ 0 = S.stay Δ S.duration := by simp [later]
@[simp] lemma laterMove_start : S.laterMove Δ 0 = S.move Δ S.duration := by simp [laterMove]

lemma end_mem : S.duration ∈ Icc 0 S.duration := ⟨S.duration_nonneg, le_rfl⟩

@[simp] lemma later_end : S.later Δ S.duration = 1 := by
  have h := S.normSq_stay_add Δ S.end_mem
  rw [later, mul_conj, mul_comm (conj _), mul_conj, ← ofReal_add, h, ofReal_one]
@[simp] lemma laterMove_end : S.laterMove Δ S.duration = 0 := by rw [laterMove]; ring

lemma hasDerivAt_later {t : ℝ} (ht : t ∈ Icc 0 S.duration) :
    HasDerivAt (S.later Δ) (I / 2 * (Δ * S.later Δ t - S.strength t * conj (S.laterMove Δ t))) t ∧
      HasDerivAt (S.laterMove Δ) (I / 2 * (Δ * S.laterMove Δ t + S.strength t * conj (S.later Δ t))) t := by
  have d1 := (S.solves Δ).left t ht
  have d2 := (S.solves Δ).right t ht
  constructor
  · refine (((hasDerivAt_conj d1).const_mul (S.stay Δ S.duration)).add (d2.const_mul (conj (S.move Δ S.duration)))).congr_deriv ?_
    simp [later, laterMove, conj_ofNat]; ring
  · refine (((hasDerivAt_conj d1).const_mul (S.move Δ S.duration)).sub (d2.const_mul (conj (S.stay Δ S.duration)))).congr_deriv ?_
    simp [later, laterMove, conj_ofNat]; ring

/-- **A pulse that is the same forwards and backwards in time adds no phase to the atoms it moves.** -/
theorem move_symm (h : S.IsSymmetric) : (S.move Δ S.duration).re = 0 := by
  have m : ∀ t ∈ Icc 0 S.duration, S.duration - t ∈ Icc 0 S.duration := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have key : S.Solves Δ (fun t => S.later Δ (S.duration - t)) fun t => -conj (S.laterMove Δ (S.duration - t)) := by
    constructor
    · intro t ht
      refine ((S.hasDerivAt_later Δ (m t ht)).1.comp_const_sub S.duration t).congr_deriv ?_
      rw [h t ht]; ring
    · intro t ht
      refine (hasDerivAt_conj ((S.hasDerivAt_later Δ (m t ht)).2.comp_const_sub S.duration t)).neg.congr_deriv ?_
      rw [h t ht]; simp [conj_ofNat]; ring
  have e := (key.unique (S.solves Δ) (by simp) (by simp) S.end_mem).2
  simp only [sub_self, laterMove_start] at e
  have := congrArg Complex.re e
  simp at this
  linarith

end PulseShape

end PhyslibQuantumMechanics.Bragg
