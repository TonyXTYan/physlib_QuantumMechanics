/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.AtomicPhysics.OpticalBloch
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The transient in the integrated decay rate

## Overview

After preparing a ground-state atom, the number of decays predicted by
the optical Bloch model over a time T differs from T times the steady
rate. One linear combination of the three coordinates has derivative
equal to the instantaneous excess rate. It gives an endpoint formula
for this transient, without diagonalising the Bloch generator.

## Key results

* `Bloch.integrated_excess` gives the exact integral for a general start.
* `Bloch.ground_excess_bound` gives a uniform bound of exp(−ΓT/2)/2
  on the remainder from the ground state.
* `Bloch.ground_excess_limit` gives the signed offset at long times.
  It is negative on resonance for a nonzero drive and positive for
  4Δ² > 3Γ² under the same condition.

## Hypotheses

The same two-level equations as in `OpticalBloch`, with Γ > 0. This
integrates the rate Γp. Its interpretation as an expected count assumes
one detection per decay. The model does not include a detector.
-/

namespace PhyslibQuantumMechanics.AtomicPhysics
open Real Filter Topology
noncomputable section

/-- A primitive of the departure from the stationary jump rate. -/
def offset (Γ Δ Ω x y p : ℝ) : ℝ :=
  (2 * Δ * Ω * x - Γ * Ω * y - (Γ ^ 2 + 4 * Δ ^ 2) * p) / width Γ Δ Ω

/-- Signed asymptotic offset for a ground-state start. -/
def excess (Γ Δ Ω : ℝ) := Ω ^ 2 * (4 * Δ ^ 2 - 3 * Γ ^ 2) / width Γ Δ Ω ^ 2

variable {Γ Δ Ω : ℝ} {x y p : ℝ → ℝ}

/-- Integrate the population error using the coherences as well. -/
theorem Bloch.offset_deriv (h : Bloch Γ Δ Ω x y p) (hΓ : 0 < Γ) (t : ℝ) :
    HasDerivAt (fun s => offset Γ Δ Ω (x s) (y s) (p s))
      (Γ * p t - scattering Γ Δ Ω) t := by
  have hd := width_pos hΓ Δ Ω
  have d := ((((h.dx t).const_mul (2 * Δ * Ω)).sub ((h.dy t).const_mul (Γ * Ω))).sub
    ((h.dp t).const_mul (Γ ^ 2 + 4 * Δ ^ 2))).div_const (width Γ Δ Ω)
  unfold offset
  convert d using 1
  unfold scattering excitation
  field_simp
  unfold width
  ring

/-- Only the two endpoint matrices are needed to compute the integrated excess. -/
theorem Bloch.integrated_excess (h : Bloch Γ Δ Ω x y p) (hΓ : 0 < Γ) (a b : ℝ) :
    (∫ s in a..b, Γ * p s - scattering Γ Δ Ω) =
    offset Γ Δ Ω (x b) (y b) (p b) - offset Γ Δ Ω (x a) (y a) (p a) := by
  have hc : Continuous p := continuous_iff_continuousAt.mpr fun s => (h.dp s).continuousAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h.offset_deriv hΓ t)
    ((continuous_const.mul hc |>.sub continuous_const).intervalIntegrable _ _)

/-- At stationarity the primitive equals the ground-start asymptotic offset. -/
theorem offset_equilibrium (Γ Δ Ω : ℝ) :
    offset Γ Δ Ω (inPhase Γ Δ Ω) (quadrature Γ Δ Ω) (excitation Γ Δ Ω) =
      excess Γ Δ Ω := by
  unfold offset inPhase quadrature excitation excess
  ring

private theorem dot_three (a b c x y z : ℝ) :
    (a * x + b * y + c * z) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) := by
  linarith only [sq_nonneg (a * y - b * x), sq_nonneg (a * z - c * x),
    sq_nonneg (b * z - c * y)]

/-- The norm of the linear functional on Bloch vectors is at most 1/2. -/
theorem offset_bound (hΓ : 0 < Γ) (Δ Ω x y p : ℝ) :
    4 * offset Γ Δ Ω x y p ^ 2 ≤ sizeSq x y p := by
  have hd := width_pos hΓ Δ Ω
  have h := dot_three (4 * Δ * Ω) (-2 * Γ * Ω) (-(Γ ^ 2 + 4 * Δ ^ 2)) x y (2 * p)
  have hk : (4 * Δ * Ω) ^ 2 + (-2 * Γ * Ω) ^ 2 + (-(Γ ^ 2 + 4 * Δ ^ 2)) ^ 2 ≤
      width Γ Δ Ω ^ 2 := by
    unfold width
    linarith only [sq_nonneg (2 * Ω ^ 2)]
  have hh := h.trans (mul_le_mul_of_nonneg_right hk (by positivity))
  rw [offset, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  unfold sizeSq
  linarith only [hh]

/-- The stationary Bloch vector is at distance at most one from the ground state. -/
theorem equilibrium_ground_bound (hΓ : 0 < Γ) (Δ Ω : ℝ) :
    sizeSq (-inPhase Γ Δ Ω) (-quadrature Γ Δ Ω) (-excitation Γ Δ Ω) ≤ 1 := by
  have hd := width_pos hΓ Δ Ω
  unfold sizeSq inPhase quadrature excitation
  field_simp
  unfold width
  linarith only [sq_nonneg (Γ ^ 2 + 4 * Δ ^ 2)]

/-- The error in the integrated transient is uniform in Rabi frequency and detuning. -/
theorem Bloch.ground_excess_bound (h : Bloch Γ Δ Ω x y p) (hΓ : 0 < Γ)
    (hx : x 0 = 0) (hy : y 0 = 0) (hp : p 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    |(∫ s in (0 : ℝ)..t, Γ * p s - scattering Γ Δ Ω) - excess Γ Δ Ω| ≤
      exp (-(Γ * t) / 2) / 2 := by
  have hc := h.contraction (equilibrium hΓ Δ Ω) hΓ.le ht
  simp only [hx, hy, hp, zero_sub] at hc
  have hf := (offset_bound hΓ Δ Ω _ _ _).trans
    (hc.trans (mul_le_of_le_one_right (exp_pos _).le (equilibrium_ground_bound hΓ Δ Ω)))
  rw [h.integrated_excess hΓ, hx, hy, hp, ← offset_equilibrium]
  have lin : offset Γ Δ Ω (x t) (y t) (p t) - offset Γ Δ Ω 0 0 0 -
      offset Γ Δ Ω (inPhase Γ Δ Ω) (quadrature Γ Δ Ω) (excitation Γ Δ Ω) =
      offset Γ Δ Ω (x t - inPhase Γ Δ Ω) (y t - quadrature Γ Δ Ω)
        (p t - excitation Γ Δ Ω) := by
    unfold offset
    ring
  rw [lin]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, div_pow, sq (exp _), ← exp_add, add_halves]
  linarith only [hf]

/-- The integrated excess has a finite limit for an atom prepared in the ground state. -/
theorem Bloch.ground_excess_limit (h : Bloch Γ Δ Ω x y p) (hΓ : 0 < Γ)
    (hx : x 0 = 0) (hy : y 0 = 0) (hp : p 0 = 0) :
    Tendsto (fun t => ∫ s in (0 : ℝ)..t, Γ * p s - scattering Γ Δ Ω) atTop
      (𝓝 (excess Γ Δ Ω)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hb : Tendsto (fun t => exp (-(Γ * t) / 2) / 2) atTop (𝓝 0) := by
    have hd := tendsto_exp_atBot.comp
      (tendsto_neg_atBot_iff.mpr (tendsto_id.const_mul_atTop (half_pos hΓ)))
    simpa [Function.comp_def, div_mul_eq_mul_div, neg_div] using hd.div_const 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (Real.dist_eq _ _).trans_le (h.ground_excess_bound hΓ hx hy hp ht)

end
end PhyslibQuantumMechanics.AtomicPhysics
