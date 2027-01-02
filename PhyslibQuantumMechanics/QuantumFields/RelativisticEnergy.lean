/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A slow relativistic particle follows Schrödinger's equation

## Overview

A free relativistic field has the mode energies `√((pc)² + (mc²)²)`. A non-relativistic field has
`mc² + p²/(2m)`. This file bounds the difference for every momentum. It follows that the free
evolution of every square-integrable state tends to the Schrödinger evolution as `c → ∞`, once the
phase of the rest energy is taken out.

## Key results

* `kinetic_le`, `le_kinetic` : `p²/(2m) - p⁴/(8m³c²) ≤ √((pc)² + (mc²)²) - mc² ≤ p²/(2m)`.
* `no_new_particles` : particles with masses `μ i` can't be made out of an energy below `∑ μ i c²`.
* `phase_sub_le` : after a time `t` the two phases differ by at most `|t| p⁴/(8m³c²ħ)`.
* `tendsto_evolution` : **the relativistic evolution tends to the Schrödinger evolution** in the
  norm of `L²`, for every state.

## Hypotheses

The mass and the speed of light are positive, and the state is square integrable. Momentum space is
any measure space `K` with a measurable function `p`, the length of the momentum, so the result
holds in every dimension. The particle is free. Nothing is said about how fast the limit is reached
for a state without a bound on its momenta.
-/

namespace PhyslibQuantumMechanics.QuantumFields.Relativistic

open Filter Topology MeasureTheory

variable {m c : ℝ}

/-- The energy is never below the rest energy. -/
lemma rest_le_energy (m c p : ℝ) : m * c ^ 2 ≤ √((p * c) ^ 2 + (m * c ^ 2) ^ 2) :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (p * c)])

/-- The relativistic kinetic energy is at most the Newtonian one. -/
theorem kinetic_le (hm : 0 < m) (p : ℝ) :
    √((p * c) ^ 2 + (m * c ^ 2) ^ 2) - m * c ^ 2 ≤ p ^ 2 / (2 * m) := by
  have h : √((p * c) ^ 2 + (m * c ^ 2) ^ 2) ≤ m * c ^ 2 + p ^ 2 / (2 * m) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e : (m * c ^ 2 + p ^ 2 / (2 * m)) ^ 2 =
        (p * c) ^ 2 + (m * c ^ 2) ^ 2 + (p ^ 2 / (2 * m)) ^ 2 := by field_simp; ring
    rw [e]
    linarith [sq_nonneg (p ^ 2 / (2 * m))]
  linarith

/-- It is lower by at most `p⁴/(8m³c²)`, a fraction `p²/(2mc)²` of the whole. -/
theorem le_kinetic (hm : 0 < m) (hc : 0 < c) (p : ℝ) :
    p ^ 2 / (2 * m) - p ^ 4 / (8 * m ^ 3 * c ^ 2) ≤
      √((p * c) ^ 2 + (m * c ^ 2) ^ 2) - m * c ^ 2 := by
  have h0 := rest_le_energy m c p
  have h1 := kinetic_le (c := c) hm p
  have h2 : √((p * c) ^ 2 + (m * c ^ 2) ^ 2) ^ 2 = (p * c) ^ 2 + (m * c ^ 2) ^ 2 :=
    Real.sq_sqrt (by positivity)
  set K := √((p * c) ^ 2 + (m * c ^ 2) ^ 2) - m * c ^ 2 with hK
  have hK0 : 0 ≤ K := by linarith
  have hE : √((p * c) ^ 2 + (m * c ^ 2) ^ 2) = K + m * c ^ 2 := by linarith
  have h3 : K * (K + 2 * (m * c ^ 2)) = (p * c) ^ 2 := by rw [hE] at h2; nlinarith
  have h4 : K ^ 2 ≤ (p ^ 2 / (2 * m)) ^ 2 := pow_le_pow_left₀ hK0 h1 2
  have hd : 0 < 2 * (m * c ^ 2) := by positivity
  have h5 : K = ((p * c) ^ 2 - K ^ 2) / (2 * (m * c ^ 2)) := by
    rw [eq_div_iff hd.ne']; linarith
  have h6 : p ^ 2 / (2 * m) - p ^ 4 / (8 * m ^ 3 * c ^ 2) =
      ((p * c) ^ 2 - (p ^ 2 / (2 * m)) ^ 2) / (2 * (m * c ^ 2)) := by field_simp; ring
  rw [h6, h5]
  gcongr

/-- **Pair creation has a threshold.** If the total energy is below the rest energy of a set of
particles, no choice of their momenta conserves energy. -/
theorem no_new_particles {ι : Type*} (s : Finset ι) {μ : ι → ℝ} {W : ℝ}
    (hW : W < ∑ i ∈ s, μ i * c ^ 2) (p : ι → ℝ) :
    ∑ i ∈ s, √((p i * c) ^ 2 + (μ i * c ^ 2) ^ 2) ≠ W := by
  have : ∑ i ∈ s, μ i * c ^ 2 ≤ ∑ i ∈ s, √((p i * c) ^ 2 + (μ i * c ^ 2) ^ 2) :=
    Finset.sum_le_sum fun i _ => rest_le_energy (μ i) c (p i)
  exact (hW.trans_le this).ne'

/-! ### The limit of slow particles -/

/-- As the speed of light grows, the kinetic energy tends to the Newtonian one. -/
theorem tendsto_kinetic (hm : 0 < m) (p : ℝ) :
    Tendsto (fun c : ℝ => √((p * c) ^ 2 + (m * c ^ 2) ^ 2) - m * c ^ 2) atTop
      (𝓝 (p ^ 2 / (2 * m))) := by
  have h1 : Tendsto (fun c : ℝ => p ^ 2 / (2 * m) - p ^ 4 / (8 * m ^ 3 * c ^ 2)) atTop
      (𝓝 (p ^ 2 / (2 * m) - 0)) := by
    refine tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ?_)
    exact (tendsto_pow_atTop two_ne_zero).const_mul_atTop (by positivity)
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with c hc using le_kinetic hm hc p
  · exact Eventually.of_forall fun c => kinetic_le hm p

/-- The phase that an energy `E` gives in the time `t`. -/
noncomputable def phase (ħ t E : ℝ) : ℂ := Complex.exp (Complex.I * ((-(E * t / ħ) : ℝ) : ℂ))

lemma norm_phase (ħ t E : ℝ) : ‖phase ħ t E‖ = 1 := by
  rw [phase, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

lemma continuous_phase (ħ t : ℝ) : Continuous (phase ħ t) := by unfold phase; fun_prop

/-- Two phases differ by no more than their angles. -/
lemma phase_sub_phase_le (ħ t E E' : ℝ) :
    ‖phase ħ t E - phase ħ t E'‖ ≤ |t / ħ| * |E - E'| := by
  have h : phase ħ t E - phase ħ t E' =
      phase ħ t E' * (Complex.exp (Complex.I * ((-((E - E') * t / ħ) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, phase, phase, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, norm_phase, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_neg, ← abs_mul]
  congr 1
  ring

/-- **How long the non-relativistic theory lasts**: the error in the phase is at most
`|t| p⁴/(8m³c²ħ)`. -/
theorem phase_sub_le (hm : 0 < m) (hc : 0 < c) (ħ t p : ℝ) :
    ‖phase ħ t (√((p * c) ^ 2 + (m * c ^ 2) ^ 2) - m * c ^ 2) - phase ħ t (p ^ 2 / (2 * m))‖ ≤
      |t / ħ| * (p ^ 4 / (8 * m ^ 3 * c ^ 2)) := by
  refine (phase_sub_phase_le _ _ _ _).trans ?_
  gcongr
  have h1 := kinetic_le (c := c) hm p
  have h2 := le_kinetic hm hc p
  rw [abs_le]
  constructor
  · linarith
  · have : 0 ≤ p ^ 4 / (8 * m ^ 3 * c ^ 2) := by positivity
    linarith

/-- **Slow particles follow Schrödinger's equation.** For every square-integrable state `φ` and
every time, the mean square difference between the relativistic and the Schrödinger evolution goes
to zero as the speed of light grows. -/
theorem tendsto_evolution {K : Type*} [MeasurableSpace K] {ν : Measure K} (hm : 0 < m) (ħ t : ℝ)
    {p : K → ℝ} (hp : Measurable p) {φ : K → ℂ} (hφ : MemLp φ 2 ν) :
    Tendsto (fun c : ℝ => ∫ k, ‖phase ħ t (√((p k * c) ^ 2 + (m * c ^ 2) ^ 2) - m * c ^ 2) * φ k -
      phase ħ t (p k ^ 2 / (2 * m)) * φ k‖ ^ 2 ∂ν) atTop (𝓝 0) := by
  have hint : Integrable (fun k => 4 * ‖φ k‖ ^ 2) ν :=
    (hφ.integrable_norm_pow two_ne_zero).const_mul 4
  have h0 : (0 : ℝ) = ∫ _, (0 : ℝ) ∂ν := by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun k => 4 * ‖φ k‖ ^ 2) ?_ ?_ hint ?_
  · refine Eventually.of_forall fun c => ?_
    have h1 : Measurable fun k =>
        phase ħ t (√((p k * c) ^ 2 + (m * c ^ 2) ^ 2) - m * c ^ 2) :=
      (continuous_phase ħ t).measurable.comp (by fun_prop)
    have h2 : Measurable fun k => phase ħ t (p k ^ 2 / (2 * m)) :=
      (continuous_phase ħ t).measurable.comp (by fun_prop)
    have h3 := hφ.aestronglyMeasurable
    exact ((h1.aestronglyMeasurable.mul h3).sub (h2.aestronglyMeasurable.mul h3)).norm.pow 2
  · refine Eventually.of_forall fun c => Eventually.of_forall fun k => ?_
    rw [← sub_mul, norm_mul, mul_pow, Real.norm_of_nonneg (by positivity)]
    gcongr
    calc _ ≤ (1 + 1 : ℝ) ^ 2 := by
          gcongr
          exact (norm_sub_le _ _).trans (by rw [norm_phase, norm_phase])
      _ = 4 := by norm_num
  · refine Eventually.of_forall fun k => ?_
    have h1 := ((continuous_phase ħ t).tendsto _).comp (tendsto_kinetic hm (p k))
    have h2 := ((h1.mul_const (φ k)).sub_const (phase ħ t (p k ^ 2 / (2 * m)) * φ k)).norm.pow 2
    simpa using h2

end PhyslibQuantumMechanics.QuantumFields.Relativistic
