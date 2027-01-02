/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.BraggSplitter
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# A two-outcome measurement on the whole Bragg ladder

## Overview

Score rung one `-1` after a pulse and every other rung `+1`. To describe this
measurement on the incoming state, evolve the unit vector on rung one backwards
for the duration of the pulse. The signed observable is the reflection that
negates this mode and fixes its orthogonal complement. It preserves norm on
the full infinite ladder.

## Key results

* `CertifiedPulse.lattice` realises the bounds at wave number `-1 + κ` for
  `|κ| ≤ 1/40000`, in units with `ħ = 1`, mass `1/2` and lattice wave number `2`.
* `IsLadderSolution.inner_eq` proves conservation of the complex inner product.
* `CertifiedPulse.port_inner` identifies the negative-port amplitude.
* `CertifiedPulse.observe_evolves` transports the observation through the pulse.
* `CertifiedPulse.observe_close` bounds the error on either input rung by
  `0.0199`. The outward and return comparisons each cost at most `0.00995`.

## Hypotheses

Use the constant effective drive of `BraggSplitter` for time `25π`. The two
central frequencies are `±Δ/2` with `|Δ| ≤ 0.0001`. The immediate neighbours
have magnitudes at least `7.99`. The strength and phase obey
`|Ω - 1/50| + |φ - θ|/50 ≤ 0.0001` for intended phase `θ`. The signed
measurement includes leakage. Detector inefficiency is a separate process.
-/

namespace PhyslibQuantumMechanics.Bragg

open Complex PhyslibQuantumMechanics.Rabi
open scoped ComplexConjugate InnerProductSpace

noncomputable section

/-- Square pulse at intended phase `θ`, with the calibration and neighbour bounds
of `splitter_one_percent`. The pulse lasts `25π`. -/
structure CertifiedPulse (θ : ℝ) where
  freq : ℤ → ℝ
  drive : ℝ
  phase : ℝ
  detuning : ℝ
  calibration : |drive - 1 / 50| + 1 / 50 * |phase - θ| ≤ 0.0001
  detuning_le : |detuning| ≤ 0.0001
  atZero : freq 0 = detuning / 2
  atOne : freq 1 = -(detuning / 2)
  below : 7.99 ≤ |freq (-1)|
  above : 7.99 ≤ |freq 2|

namespace CertifiedPulse

variable {θ : ℝ}

/-- The lattice of `lattice_splitter`, including Doppler detuning. -/
def lattice {Ω φ κ : ℝ} (hκ : |κ| ≤ 1 / 40000)
    (hcal : |Ω - 1 / 50| + 1 / 50 * |φ - θ| ≤ 0.0001) : CertifiedPulse θ := by
  have hΔ : |dopplerDetuning 1 (1/2) 2 κ| ≤ 0.0001 := by
    rw [show dopplerDetuning 1 (1/2) 2 κ = -(4 * κ) by unfold dopplerDetuning; ring,
      abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hgap : 7.99 ≤ 1 * 2 ^ 2 / (1/2) - 3 / 2 * |dopplerDetuning 1 (1/2) 2 κ| := by
    linarith
  exact ⟨braggFreq 1 (1/2) 2 κ, Ω, φ, _, hcal, hΔ, braggFreq_zero .., braggFreq_one ..,
    hgap.trans (le_abs_braggFreq_neg_one ..), hgap.trans (le_abs_braggFreq_two ..)⟩

variable (p : CertifiedPulse θ)

/-- Exact evolution starting from input `j` of the splitter. -/
def path (j : Fin 2) : ℝ → Ladder :=
  (exists_ladderSolution p.freq p.drive p.phase (Pi.single j 1)).choose

/-- The chosen path solves the infinite ladder equations and starts on rung `j`. -/
theorem path_spec (j : Fin 2) :
    IsLadderSolution p.freq p.drive p.phase (p.path j) ∧ p.path j 0 = embed (Pi.single j 1) :=
  (exists_ladderSolution p.freq p.drive p.phase (Pi.single j 1)).choose_spec

/-- Transition amplitude from input `j` to the only negative outcome, rung one. -/
def negative (j : Fin 2) : ℂ := p.path j (25 * Real.pi) 1

end CertifiedPulse

section Dynamics

variable {ω : ℤ → ℝ} {Ω φ : ℝ} {x y : ℝ → Ladder}

/-- A constant complex multiple of a solution is a solution. -/
lemma IsLadderSolution.smul (h : IsLadderSolution ω Ω φ x) (c : ℂ) :
    IsLadderSolution ω Ω φ (fun s => c • x s) := by
  obtain ⟨v, hv⟩ := h
  refine ⟨fun s => c • v s, fun s => ⟨(hv s).1.const_smul c, fun n => ?_⟩⟩
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  linear_combination c * (hv s).2 n

/-- Differences of solutions obey the same homogeneous equation. -/
lemma IsLadderSolution.sub (hx : IsLadderSolution ω Ω φ x) (hy : IsLadderSolution ω Ω φ y) :
    IsLadderSolution ω Ω φ (fun s => x s - y s) := by
  obtain ⟨v, hv⟩ := hx
  obtain ⟨w, hw⟩ := hy
  refine ⟨fun s => v s - w s, fun s => ⟨(hv s).1.sub (hw s).1, fun n => ?_⟩⟩
  simp only [lp.coeFn_sub, Pi.sub_apply]
  linear_combination (hv s).2 n - (hw s).2 n

/-- Time translation preserves the equation for a constant pulse. -/
lemma IsLadderSolution.shift (h : IsLadderSolution ω Ω φ x) (t : ℝ) :
    IsLadderSolution ω Ω φ (fun s => x (s - t)) := by
  obtain ⟨v, hv⟩ := h
  refine ⟨fun s => v (s - t), fun s => ⟨?_, (hv _).2⟩⟩
  simpa using! (hv (s - t)).1.scomp s ((hasDerivAt_id' s).sub_const t)

/-- Inner products of two strong solutions to the same pulse are constant. -/
theorem IsLadderSolution.inner_eq (hx : IsLadderSolution ω Ω φ x)
    (hy : IsLadderSolution ω Ω φ y) (t : ℝ) :
    ⟪x t, y t⟫_ℂ = ⟪x 0, y 0⟫_ℂ := by
  have h (c : ℂ) : (c * ⟪x t, y t⟫_ℂ).re = (c * ⟪x 0, y 0⟫_ℂ).re := by
    have hh := congrArg (fun z : ℝ => z ^ 2) (hx.norm_sub_eq (hy.smul c) t)
    simp only [norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul, hx.norm_eq t, hy.norm_eq t] at hh
    change ‖x 0‖ ^ 2 - 2 * (c * ⟪x t, y t⟫_ℂ).re + (‖c‖ * ‖y 0‖) ^ 2 =
      ‖x 0‖ ^ 2 - 2 * (c * ⟪x 0, y 0⟫_ℂ).re + (‖c‖ * ‖y 0‖) ^ 2 at hh
    linarith
  exact Complex.ext (by simpa using h 1) (by simpa using h I)

end Dynamics

namespace CertifiedPulse

variable {θ : ℝ} (p : CertifiedPulse θ)

/-- Unit amplitude on input rung `j`. -/
def ket (j : Fin 2) : Ladder := embed (Pi.single j 1)

/-- In ladder coordinates the input has one nonzero entry, equal to one. -/
@[simp] lemma ket_eq (j : Fin 2) : ket j = lp.single 2 (j.val : ℤ) 1 := by
  fin_cases j <;> simp [ket, embed]

/-- Both input vectors have unit norm. -/
@[simp] lemma norm_ket (j : Fin 2) : ‖ket j‖ = 1 := by
  rw [ket_eq, lp.norm_single (by norm_num), norm_one]

/-- Taking the inner product with input `j` reads out its amplitude. -/
lemma inner_ket (x : Ladder) (j : Fin 2) : ⟪ket j, x⟫_ℂ = x (j.val : ℤ) := by
  rw [ket_eq, lp.inner_single_left]
  simp [RCLike.inner_apply]

/-- Initial condition for a pulse starting on rung `j`. -/
lemma path_zero (j : Fin 2) : p.path j 0 = ket j := (p.path_spec j).2

/-- The initial mode which gives unit amplitude on rung one at the end of the pulse. -/
def port : Ladder := p.path 1 (0 - 25 * Real.pi)

/-- The backwards propagation preserves the norm of the port. -/
lemma norm_port : ‖p.port‖ = 1 := by
  rw [port, (p.path_spec 1).1.norm_eq, path_zero, norm_ket]

/-- Backwards propagation of the negative port reads out the actual transition
amplitude on any strong solution. -/
theorem port_inner {x : ℝ → Ladder} (h : IsLadderSolution p.freq p.drive p.phase x) :
    ⟪p.port, x 0⟫_ℂ = x (25 * Real.pi) 1 := by
  have e := (((p.path_spec 1).1.shift (25 * Real.pi)).inner_eq h (25 * Real.pi)).symm
  simpa only [port, sub_self, path_zero, inner_ket, Fin.val_one, Int.natCast_one] using e

/-- The pulled back signed observable is a linear isometry on the entire ladder.
Rung one scores `-1` and every other rung, including leakage, scores `+1`. -/
def observe : Ladder ≃ₗᵢ[ℂ] Ladder := (ℂ ∙ p.port)ᗮ.reflection

/-- Reflection subtracts twice the projection onto the backwards propagated mode. -/
lemma observe_apply (x : Ladder) : p.observe x = x - (2 * ⟪p.port, x⟫_ℂ) • p.port := by
  rw [observe, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    norm_port, RCLike.ofReal_one, one_pow, div_one, neg_sub, mul_smul, two_smul, two_smul]

/-- On each input the reflection coefficient uses only the negative-port amplitude. -/
lemma observe_ket (j : Fin 2) : p.observe (ket j) = ket j - (2 * p.negative j) • p.port := by
  rw [observe_apply, ← p.path_zero j, p.port_inner (p.path_spec j).1]
  rfl

/-- The two columns of the ideal signed observable. -/
def ideal (θ : ℝ) (j : Fin 2) : Ladder :=
  if j = 0 then (I * ph θ) • ket 1 else (-I * ph (-θ)) • ket 0

/-- Each ideal signed column has norm one. -/
lemma norm_ideal (θ : ℝ) (j : Fin 2) : ‖ideal θ j‖ = 1 := by
  unfold ideal
  split <;> rw [norm_smul, norm_mul, norm_ph, norm_ket] <;> simp

/-- End-of-pulse sign on the output ladder, before detector inefficiency. -/
def outputSign : Ladder ≃ₗᵢ[ℂ] Ladder := (ℂ ∙ ket 1)ᗮ.reflection

/-- The output sign changes only the amplitude at rung one. -/
lemma outputSign_apply (x : Ladder) : outputSign x = x - (2 * x 1) • ket 1 := by
  rw [outputSign, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    norm_ket, RCLike.ofReal_one, one_pow, div_one, neg_sub, inner_ket, mul_smul, two_smul,
    two_smul]
  rfl

/-- Pulling the signed outcome back to the input preserves the entire output.
Equivalently, evolving the reflected state gives the signed final wave. -/
theorem observe_evolves {x : ℝ → Ladder} (h : IsLadderSolution p.freq p.drive p.phase x) :
    ∃ y : ℝ → Ladder, IsLadderSolution p.freq p.drive p.phase y ∧
      y 0 = p.observe (x 0) ∧ y (25 * Real.pi) = outputSign (x (25 * Real.pi)) := by
  refine ⟨_, h.sub (((p.path_spec 1).1.shift (25 * Real.pi)).smul (2 * x (25 * Real.pi) 1)),
    ?_, ?_⟩
  · rw [observe_apply, p.port_inner h]
    rfl
  · rw [sub_self, path_zero, outputSign_apply]

open Matrix

private def target (θ : ℝ) (j : Fin 2) : Ladder :=
  embed (splitter θ *ᵥ Pi.single j 1)

private lemma path_error (j : Fin 2) :
    ‖p.path j (25 * Real.pi) - target θ j‖ ≤ 0.00995 :=
  (splitter_one_percent p.detuning_le p.calibration p.atZero p.atOne p.below p.above
    (p.path_spec j).1 (p.path_spec j).2 (norm_ket j)).1

private lemma target_zero (θ : ℝ) :
    outputSign (target θ 0) = (I * ph θ) • target θ 1 := by
  rw [outputSign_apply]
  ext n
  simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp [target, ket, embed_apply, splitter]
  split_ifs <;> ring_nf <;> simp [I_sq] <;>
    linear_combination (-((Real.sqrt 2 : ℝ) : ℂ) / 2) * ph_mul_neg θ

private lemma target_one (θ : ℝ) :
    outputSign (target θ 1) = (-I * ph (-θ)) • target θ 0 := by
  rw [outputSign_apply]
  ext n
  simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp [target, ket, embed_apply, splitter]
  split_ifs <;> ring_nf <;> simp [I_sq] <;>
    linear_combination (((Real.sqrt 2 : ℝ) : ℂ) / 2) * ph_mul_neg θ

private lemma close_of_target (j k : Fin 2) (c : ℂ) (hc : ‖c‖ = 1)
    (ht : outputSign (target θ j) = c • target θ k) :
    ‖p.observe (ket j) - c • ket k‖ ≤ 0.0199 := by
  obtain ⟨y, hy, hi, hf⟩ := p.observe_evolves (p.path_spec j).1
  rw [path_zero] at hi
  rw [← hi, ← p.path_zero k, ← hy.norm_sub_eq ((p.path_spec k).1.smul c) (25 * Real.pi), hf]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (outputSign (target θ j)) _).trans ?_
  rw [← map_sub, LinearIsometryEquiv.norm_map, ht, ← smul_sub, norm_smul, hc, one_mul,
    norm_sub_rev (target θ k)]
  linarith only [p.path_error j, p.path_error k]

/-- The change of each signed column is at most twice the state error.
Both the forward and the return through the pulse contribute. -/
theorem observe_close (j : Fin 2) :
    ‖p.observe (ket j) - ideal θ j‖ ≤ 0.0199 := by
  fin_cases j
  · exact p.close_of_target 0 1 _ (by simp [norm_ph]) (target_zero θ)
  · exact p.close_of_target 1 0 _ (by simp [norm_ph]) (target_one θ)

end CertifiedPulse
end
end PhyslibQuantumMechanics.Bragg
