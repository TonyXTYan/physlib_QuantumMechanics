/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relaxation of a driven two-level atom

## Overview

Use the ground state first. Write the upper right coherence as
`(x + iy)/2` and the excited population as `p`. The drive has real Rabi
frequency Ω, detuning Δ (drive minus atomic frequency) and population
decay rate Γ. All three are angular frequencies. The companion
`DrivenAtom` derives these equations from the matrix generator.

## Key results

* `equilibrium` solves the optical Bloch equations with constant entries.
* `Bloch.contraction` bounds the squared distance between two Bloch vectors
  by its initial value times exp(−Γt), for every detuning and drive.
* `Bloch.relaxes` gives the limit of each coordinate. In particular the
  scattering rate tends to ΓΩ²/(Γ² + 2Ω² + 4Δ²).

## Hypotheses

The coefficients are constant, Γ > 0 for relaxation, and the coherence
decays at half the population rate. There is no extra dephasing. The
contraction holds even for solutions outside the physical Bloch ball.
-/

namespace PhyslibQuantumMechanics.AtomicPhysics
open Filter Topology Real
noncomputable section

/-- Optical Bloch equations in the rotating frame. -/
structure Bloch (Γ Δ Ω : ℝ) (x y p : ℝ → ℝ) : Prop where
  dx : ∀ t, HasDerivAt x (Δ * y t - Γ * x t / 2) t
  dy : ∀ t, HasDerivAt y (-Δ * x t + Ω * (1 - 2 * p t) - Γ * y t / 2) t
  dp : ∀ t, HasDerivAt p (Ω * y t / 2 - Γ * p t) t

/-- Power-broadened denominator of the stationary line shape. -/
def width (Γ Δ Ω : ℝ) := Γ ^ 2 + 2 * Ω ^ 2 + 4 * Δ ^ 2

/-- A positive linewidth keeps the denominator positive even on resonance. -/
theorem width_pos {Γ : ℝ} (hΓ : 0 < Γ) (Δ Ω : ℝ) : 0 < width Γ Δ Ω := by
  unfold width
  positivity

/-- Twice the real part of the stationary coherence. -/
def inPhase (Γ Δ Ω : ℝ) := 4 * Δ * Ω / width Γ Δ Ω

/-- Twice the imaginary part of the stationary coherence. -/
def quadrature (Γ Δ Ω : ℝ) := 2 * Γ * Ω / width Γ Δ Ω

/-- Stationary excited-state population. -/
def excitation (Γ Δ Ω : ℝ) := Ω ^ 2 / width Γ Δ Ω

/-- Stationary photons per unit time, assuming one photon per decay. -/
def scattering (Γ Δ Ω : ℝ) := Γ * excitation Γ Δ Ω

variable {Γ Δ Ω : ℝ} {x y p x' y' p' : ℝ → ℝ}

/-- The stationary coordinates set all three derivatives to zero. -/
theorem equilibrium_eq (hΓ : 0 < Γ) (Δ Ω : ℝ) :
    Δ * quadrature Γ Δ Ω - Γ * inPhase Γ Δ Ω / 2 = 0 ∧
    -Δ * inPhase Γ Δ Ω + Ω * (1 - 2 * excitation Γ Δ Ω) - Γ * quadrature Γ Δ Ω / 2 = 0 ∧
    Ω * quadrature Γ Δ Ω / 2 - Γ * excitation Γ Δ Ω = 0 := by
  have hd := width_pos hΓ Δ Ω
  unfold quadrature inPhase excitation
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> unfold width <;> ring

/-- The stationary solution at any detuning, including a switched-off drive. -/
theorem equilibrium (hΓ : 0 < Γ) (Δ Ω : ℝ) :
    Bloch Γ Δ Ω (fun _ => inPhase Γ Δ Ω) (fun _ => quadrature Γ Δ Ω)
      (fun _ => excitation Γ Δ Ω) := by
  obtain ⟨hx, hy, hp⟩ := equilibrium_eq hΓ Δ Ω
  constructor
  · intro t; rw [hx]; exact hasDerivAt_const _ _
  · intro t; rw [hy]; exact hasDerivAt_const _ _
  · intro t; rw [hp]; exact hasDerivAt_const _ _

/-- Any nonzero drive excites the atom at stationarity. -/
theorem excitation_pos (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) :
    0 < excitation Γ Δ Ω :=
  div_pos (sq_pos_of_ne_zero hΩ) (width_pos hΓ Δ Ω)

/-- The stationary emission rate is strictly below Γ/2 at finite drive. -/
theorem scattering_lt (hΓ : 0 < Γ) (Δ Ω : ℝ) : scattering Γ Δ Ω < Γ / 2 := by
  unfold scattering excitation
  rw [← mul_div_assoc, div_lt_div_iff₀ (width_pos hΓ Δ Ω) (by norm_num)]
  unfold width
  nlinarith [mul_pos hΓ (sq_pos_of_pos hΓ), mul_nonneg hΓ.le (sq_nonneg Δ)]

/-- Squared length in Bloch coordinates. The longitudinal coordinate is 2p−1. -/
def sizeSq (x y p : ℝ) : ℝ := x ^ 2 + y ^ 2 + 4 * p ^ 2

/-- Squared Bloch distance is nonnegative. -/
theorem sizeSq_nonneg (x y p : ℝ) : 0 ≤ sizeSq x y p := by
  unfold sizeSq
  positivity

/-- The drive and detuning cancel in the derivative of the squared distance.
After taking out the transverse decay, the remaining term is longitudinal. -/
theorem Bloch.weighted_deriv (h : Bloch Γ Δ Ω x y p) (h' : Bloch Γ Δ Ω x' y' p')
    (t : ℝ) :
    HasDerivAt (fun s => exp (Γ * s) * sizeSq (x s - x' s) (y s - y' s) (p s - p' s))
      (-4 * Γ * exp (Γ * t) * (p t - p' t) ^ 2) t := by
  have a := ((h.dx t).sub (h'.dx t)).pow 2
  have b := ((h.dy t).sub (h'.dy t)).pow 2
  have c := ((h.dp t).sub (h'.dp t)).pow 2
  have d := ((hasDerivAt_id' t).const_mul Γ).exp.mul
    ((a.add b).add (c.const_mul 4))
  unfold sizeSq
  convert d using 1
  norm_num
  ring

/-- Uniform contraction, including far off resonance. -/
theorem Bloch.contraction (h : Bloch Γ Δ Ω x y p) (h' : Bloch Γ Δ Ω x' y' p')
    (hΓ : 0 ≤ Γ) {t : ℝ} (ht : 0 ≤ t) :
    sizeSq (x t - x' t) (y t - y' t) (p t - p' t) ≤
      exp (-(Γ * t)) * sizeSq (x 0 - x' 0) (y 0 - y' 0) (p 0 - p' 0) := by
  have hanti := antitone_of_deriv_nonpos
    (fun s => (h.weighted_deriv h' s).differentiableAt)
    (fun s => by
      rw [(h.weighted_deriv h' s).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (by norm_num) hΓ) (exp_pos _).le) (sq_nonneg _))
  rw [exp_neg, le_inv_mul_iff₀ (exp_pos _)]
  simpa using hanti ht

private theorem component_limit {f : ℝ → ℝ} {a C : ℝ} (hΓ : 0 < Γ)
    (h : ∀ t, 0 ≤ t → (f t - a) ^ 2 ≤ exp (-(Γ * t)) * C) :
    Tendsto f atTop (𝓝 a) := by
  have he : Tendsto (fun t => exp (-(Γ * t))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr (tendsto_id.const_mul_atTop hΓ))
  have hb : Tendsto (fun t => √(exp (-(Γ * t)) * C)) atTop (𝓝 0) := by
    simpa using (he.mul_const C).sqrt
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa [Real.dist_eq, Real.sqrt_sq_eq_abs] using sqrt_le_sqrt (h t ht)

/-- Every solution has the same long-time limit. -/
theorem Bloch.relaxes (h : Bloch Γ Δ Ω x y p) (hΓ : 0 < Γ) :
    Tendsto x atTop (𝓝 (inPhase Γ Δ Ω)) ∧
    Tendsto y atTop (𝓝 (quadrature Γ Δ Ω)) ∧
    Tendsto p atTop (𝓝 (excitation Γ Δ Ω)) := by
  have bound := fun t (ht : 0 ≤ t) => h.contraction (equilibrium hΓ Δ Ω) hΓ.le ht
  refine ⟨component_limit (C := sizeSq (x 0 - inPhase Γ Δ Ω) (y 0 - quadrature Γ Δ Ω)
    (p 0 - excitation Γ Δ Ω)) hΓ ?_, component_limit (C := sizeSq (x 0 - inPhase Γ Δ Ω)
    (y 0 - quadrature Γ Δ Ω) (p 0 - excitation Γ Δ Ω)) hΓ ?_,
    component_limit (C := sizeSq (x 0 - inPhase Γ Δ Ω) (y 0 - quadrature Γ Δ Ω)
    (p 0 - excitation Γ Δ Ω)) hΓ ?_⟩ <;>
    intro t ht <;> apply le_trans _ (bound t ht) <;> unfold sizeSq <;>
    nlinarith [sq_nonneg (x t - inPhase Γ Δ Ω), sq_nonneg (y t - quadrature Γ Δ Ω),
      sq_nonneg (p t - excitation Γ Δ Ω)]

/-- The mean photon rate converges without averaging in time. -/
theorem Bloch.scattering_limit (h : Bloch Γ Δ Ω x y p) (hΓ : 0 < Γ) :
    Tendsto (fun t => Γ * p t) atTop (𝓝 (scattering Γ Δ Ω)) :=
  (h.relaxes hΓ).2.2.const_mul Γ

end
end PhyslibQuantumMechanics.AtomicPhysics
