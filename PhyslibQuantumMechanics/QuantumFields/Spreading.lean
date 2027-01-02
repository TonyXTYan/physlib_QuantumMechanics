/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.QuantumFields.SmearedFields
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Non-relativistic fields aren't local

## Overview

A Newtonian particle has no largest speed. A free one that starts at a point has the same chance to
be found anywhere a moment later. This file proves that the amplitude has the same size at every
distance, and that fields of such particles at different times don't anticommute, however far apart
they are. Relativistic fields do, outside each other's light cones: see `RelativisticCausality` and
`RelativisticSpinorCausality`.

## Key results

* `evolve_eq` : the wave after some time is the starting wave times the kernel, summed over places.
* `norm_kernel` : **the size of the kernel is `(π/|θ|)^{d/2}` at every distance.** With
  `θ = 2π²ħt/m` this is `(m / 2πħ|t|)^{d/2}`.
* `not_local` : two weights as far apart and as small as one likes have an overlap.
* `fermion_not_local` : **then the field and its adjoint don't anticommute.**

## Hypotheses

The particle is free and space has any finite dimension. The times differ, so `θ ≠ 0`. The weights
are Schwartz functions, and the modes are any Hilbert basis of the square-integrable functions.
-/

namespace PhyslibQuantumMechanics.QuantumFields.Spreading

open MeasureTheory Filter Complex
open scoped InnerProductSpace ComplexConjugate SchwartzMap FourierTransform Topology

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The wave at the place `x`, if each wave vector `ξ` gets the factor `exp(-b|ξ|²)`. For a free
particle of mass `m` and the time `t` this is `b = iθ` with `θ = 2π²ħt/m`. -/
def evolve (b : ℂ) (g : 𝓢(V, ℂ)) (x : V) : ℂ :=
  ∫ ξ, cexp (-b * ‖ξ‖ ^ 2 + 2 * Real.pi * I * ⟪x, ξ⟫_ℝ) * 𝓕 g ξ

/-- The amplitude to get from one place to another, as a function of the way between them. -/
def kernel (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (b : ℂ) (r : V) : ℂ :=
  (Real.pi / b) ^ (Module.finrank ℝ V / 2 : ℂ) * cexp (-Real.pi ^ 2 * ‖r‖ ^ 2 / b)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma continuous_kernel (b : ℂ) : Continuous (kernel V b) := by unfold kernel; fun_prop

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma continuous_wave (b : ℂ) (x : V) :
    Continuous fun ξ : V => cexp (-b * ‖ξ‖ ^ 2 + 2 * Real.pi * I * ⟪x, ξ⟫_ℝ) := by fun_prop

/-- The Fourier transform moves from one factor to the other. -/
lemma integral_mul_fourier {w : V → ℂ} (hw : Integrable w) (g : 𝓢(V, ℂ)) :
    ∫ ξ, w ξ * 𝓕 g ξ = ∫ y, 𝓕 w y * g y := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
    (μ := (volume : Measure V)) (ν := (volume : Measure V)) Real.continuous_fourierChar
    continuous_inner hw g.integrable
  simp only [smul_eq_mul, flip_innerₗ] at h
  exact h.symm

/-- With some damping the kernel is a Gaussian. -/
lemma evolve_eq_of_re_pos {b : ℂ} (hb : 0 < b.re) (g : 𝓢(V, ℂ)) (x : V) :
    evolve b g x = ∫ y, kernel V b (x - y) * g y := by
  have h1 : Integrable fun ξ : V => cexp (-b * ‖ξ‖ ^ 2 + 2 * Real.pi * I * ⟪x, ξ⟫_ℝ) :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb (2 * Real.pi * I) x
  rw [evolve, integral_mul_fourier h1]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact congrArg (· * g y) (fourier_gaussian_innerProductSpace' hb x y)

lemma ne_zero_of_real {θ : ℝ} (hθ : θ ≠ 0) : I * (θ : ℂ) ≠ 0 :=
  mul_ne_zero I_ne_zero (by exact_mod_cast hθ)

lemma tendsto_damping (θ : ℝ) :
    Tendsto (fun ε : ℝ => (ε : ℂ) + I * θ) (𝓝[>] 0) (𝓝 (I * θ)) := by
  have : Tendsto (fun ε : ℝ => (ε : ℂ) + I * θ) (𝓝 0) (𝓝 ((0 : ℝ) + I * θ)) :=
    (Complex.continuous_ofReal.tendsto 0).add_const _
  rw [Complex.ofReal_zero, zero_add] at this
  exact this.mono_left nhdsWithin_le_nhds

lemma re_damping (θ ε : ℝ) : ((ε : ℂ) + I * θ).re = ε := by simp

lemma tendsto_factor {θ : ℝ} (hθ : θ ≠ 0) (d : ℂ) :
    Tendsto (fun ε : ℝ => ((Real.pi : ℂ) / ((ε : ℂ) + I * θ)) ^ d) (𝓝[>] 0)
      (𝓝 (((Real.pi : ℂ) / (I * θ)) ^ d)) := by
  refine ((tendsto_const_nhds.div (tendsto_damping θ) (ne_zero_of_real hθ)).cpow
    tendsto_const_nhds (Or.inr ?_))
  have : (Real.pi : ℂ) / (I * θ) = ((-(Real.pi / θ) : ℝ) : ℂ) * I := by
    push_cast
    have : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ
    field_simp
    simp
  rw [this]
  simp [Real.pi_ne_zero, hθ]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma tendsto_kernel {θ : ℝ} (hθ : θ ≠ 0) (r : V) :
    Tendsto (fun ε : ℝ => kernel V ((ε : ℂ) + I * θ) r) (𝓝[>] 0) (𝓝 (kernel V (I * θ) r)) := by
  have h0 : Tendsto (fun ε : ℝ => (-Real.pi ^ 2 * ‖r‖ ^ 2 : ℂ) * ((ε : ℂ) + I * θ)⁻¹) (𝓝[>] 0)
      (𝓝 ((-Real.pi ^ 2 * ‖r‖ ^ 2 : ℂ) * (I * θ)⁻¹)) :=
    ((tendsto_damping θ).inv₀ (ne_zero_of_real hθ)).const_mul _
  have h := h0.cexp
  simp only [← div_eq_mul_inv] at h
  have h' := (tendsto_factor hθ (Module.finrank ℝ V / 2 : ℂ)).mul h
  simpa only [kernel] using h'

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma norm_kernel_le {b : ℂ} (hb : 0 < b.re) (r : V) :
    ‖kernel V b r‖ ≤ ‖((Real.pi : ℂ) / b) ^ (Module.finrank ℝ V / 2 : ℂ)‖ := by
  rw [kernel, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have : (-Real.pi ^ 2 * ‖r‖ ^ 2 : ℂ) = ((-(Real.pi ^ 2 * ‖r‖ ^ 2) : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (Complex.normSq_nonneg _)
  have : 0 ≤ Real.pi ^ 2 * ‖r‖ ^ 2 * b.re := by positivity
  linarith

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma norm_wave_le {b : ℂ} (hb : 0 < b.re) (x ξ : V) :
    ‖cexp (-b * ‖ξ‖ ^ 2 + 2 * Real.pi * I * ⟪x, ξ⟫_ℝ)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have : (-b * ‖ξ‖ ^ 2 + 2 * Real.pi * I * ⟪x, ξ⟫_ℝ).re = -b.re * ‖ξ‖ ^ 2 := by
    simp [← Complex.ofReal_pow]
  rw [this]
  nlinarith [sq_nonneg ‖ξ‖]

/-- **The kernel of a free particle.** -/
theorem evolve_eq {θ : ℝ} (hθ : θ ≠ 0) (g : 𝓢(V, ℂ)) (x : V) :
    evolve (I * θ) g x = ∫ y, kernel V (I * θ) (x - y) * g y := by
  have l1 : Tendsto (fun ε : ℝ => evolve ((ε : ℂ) + I * θ) g x) (𝓝[>] 0)
      (𝓝 (evolve (I * θ) g x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖𝓕 g ξ‖)
      (Eventually.of_forall fun ε =>
        ((continuous_wave _ x).mul (𝓕 g).continuous).aestronglyMeasurable)
      ?_ (𝓕 g).integrable.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine Eventually.of_forall fun ξ => ?_
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_wave_le (by rw [re_damping]; exact hε) x ξ)
    · refine Eventually.of_forall fun ξ => Tendsto.mul_const _ ?_
      exact (Complex.continuous_exp.tendsto _).comp
        (((tendsto_damping θ).neg.mul_const _).add_const _)
  have l2 : Tendsto (fun ε : ℝ => ∫ y, kernel V ((ε : ℂ) + I * θ) (x - y) * g y) (𝓝[>] 0)
      (𝓝 (∫ y, kernel V (I * θ) (x - y) * g y)) := by
    have hbd := (tendsto_factor hθ (Module.finrank ℝ V / 2 : ℂ)).norm.eventually
      (gt_mem_nhds (lt_add_one _))
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => (‖((Real.pi : ℂ) / (I * θ)) ^ (Module.finrank ℝ V / 2 : ℂ)‖ + 1) * ‖g y‖)
      (Eventually.of_forall fun ε => (((continuous_kernel _).comp
        (continuous_const.sub continuous_id)).mul g.continuous).aestronglyMeasurable) ?_
      (g.integrable.norm.const_mul _)
      (Eventually.of_forall fun y => (tendsto_kernel hθ (x - y)).mul_const _)
    filter_upwards [self_mem_nhdsWithin, hbd] with ε hε h1
    refine Eventually.of_forall fun y => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((norm_kernel_le (by rw [re_damping]; exact hε) _).trans h1.le)
      (norm_nonneg _)
  refine tendsto_nhds_unique l1 (l2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (evolve_eq_of_re_pos (by rw [re_damping]; exact hε) g x).symm

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- **The amplitude has the same size at every distance**, `(π/|θ|)^{d/2}`. -/
theorem norm_kernel {θ : ℝ} (hθ : θ ≠ 0) (r : V) :
    ‖kernel V (I * θ) r‖ = (Real.pi / |θ|) ^ (Module.finrank ℝ V / 2 : ℝ) := by
  have h1 : (-Real.pi ^ 2 * ‖r‖ ^ 2 / (I * θ) : ℂ) = ((Real.pi ^ 2 * ‖r‖ ^ 2 / θ : ℝ) : ℂ) * I := by
    have : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ
    push_cast
    field_simp
    simp
  have h2 : (Module.finrank ℝ V / 2 : ℂ) = ((Module.finrank ℝ V / 2 : ℝ) : ℂ) := by push_cast; rfl
  have hne : (Real.pi : ℂ) / (I * θ) ≠ 0 :=
    div_ne_zero (by exact_mod_cast Real.pi_ne_zero) (mul_ne_zero I_ne_zero (by exact_mod_cast hθ))
  rw [kernel, norm_mul, h1, Complex.norm_exp_ofReal_mul_I, mul_one, h2,
    Complex.norm_cpow_real]
  simp [abs_of_pos Real.pi_pos]

/-- A smooth weight that is positive near `x₀` and zero further away than `r`. -/
lemma exists_weight (x₀ : V) {r : ℝ} (hr : 0 < r) : ∃ f : 𝓢(V, ℂ), ∃ h : V → ℝ,
    (∀ x, f x = h x) ∧ (∀ x, 0 ≤ h x) ∧ (∀ x, h x ≠ 0 → ‖x - x₀‖ < r) ∧ Integrable h ∧
      0 < ∫ x, h x := by
  let B : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hs : HasCompactSupport fun x => ((B x : ℝ) : ℂ) :=
    B.hasCompactSupport.comp_left Complex.ofReal_zero
  refine ⟨hs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp B.contDiff), B, fun x => rfl,
    fun x => B.nonneg, fun x hx => ?_, B.integrable, B.integral_pos⟩
  have : x ∈ Function.support B := hx
  rw [B.support_eq, Metric.mem_ball, dist_eq_norm] at this
  exact this

/-- **Non-relativistic fields aren't local.** However far apart two places are, and however small
the surroundings in which two measurements are made, some pair of weights has an overlap. -/
theorem not_local {θ : ℝ} (hθ : θ ≠ 0) (x₀ y₀ : V) {η : ℝ} (hη : 0 < η) :
    ∃ f g : 𝓢(V, ℂ), (∀ x, f x ≠ 0 → ‖x - x₀‖ < η) ∧ (∀ y, g y ≠ 0 → ‖y - y₀‖ < η) ∧
      ∫ x, conj (f x) * evolve (I * θ) g x ≠ 0 := by
  set k := kernel V (I * θ) with hk
  have hk0 : 0 < ‖k (x₀ - y₀)‖ := by
    rw [hk, norm_kernel hθ]
    have := Real.pi_pos
    have := abs_pos.2 hθ
    positivity
  obtain ⟨δ, hδ, hc⟩ := Metric.continuous_iff.1 (continuous_kernel (V := V) (I * θ)) (x₀ - y₀)
    (‖k (x₀ - y₀)‖ / 2) (half_pos hk0)
  set r := min η (δ / 2)
  have hr : 0 < r := lt_min hη (half_pos hδ)
  obtain ⟨f, F, hf, hF0, hFs, hFi, hFp⟩ := exists_weight x₀ hr
  obtain ⟨g, G, hg, hG0, hGs, hGi, hGp⟩ := exists_weight y₀ hr
  have hclose : ∀ x y, F x ≠ 0 → G y ≠ 0 → ‖k (x - y) - k (x₀ - y₀)‖ ≤ ‖k (x₀ - y₀)‖ / 2 := by
    intro x y hx hy
    rw [← dist_eq_norm]
    refine (hc _ ?_).le
    rw [dist_eq_norm]
    have e : x - y - (x₀ - y₀) = (x - x₀) - (y - y₀) := by abel
    rw [e]
    have h1 := (hFs x hx).trans_le (min_le_right _ _)
    have h2 := (hGs y hy).trans_le (min_le_right _ _)
    linarith [norm_sub_le (x - x₀) (y - y₀)]
  have hkg : ∀ x, Integrable fun y => k (x - y) * g y := fun x => by
    refine (g.integrable.norm.const_mul ((Real.pi / |θ|) ^ (Module.finrank ℝ V / 2 : ℝ))).mono'
      (((continuous_kernel _).comp (continuous_const.sub continuous_id)).mul
        g.continuous).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [norm_mul, hk, norm_kernel hθ]
  have hGc : Integrable fun y => ((G y : ℝ) : ℂ) := hGi.ofReal
  have step : ∀ x, F x ≠ 0 → ‖evolve (I * θ) g x - k (x₀ - y₀) * (∫ y, G y : ℝ)‖ ≤
      ‖k (x₀ - y₀)‖ / 2 * ∫ y, G y := fun x hx => by
    rw [evolve_eq hθ, ← integral_complex_ofReal, ← integral_const_mul, ← integral_sub (hkg x)
      (hGc.const_mul _), ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hGi.const_mul _) (Eventually.of_forall fun y => ?_)
    rw [hg, ← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hG0 y)]
    by_cases hy : G y = 0
    · simp [hy]
    · exact mul_le_mul_of_nonneg_right (hclose x y hx hy) (hG0 y)
  have hf' : ∀ x, f x ≠ 0 → F x ≠ 0 := fun x hx => by rw [hf] at hx; exact_mod_cast hx
  have hg' : ∀ y, g y ≠ 0 → G y ≠ 0 := fun y hy => by rw [hg] at hy; exact_mod_cast hy
  refine ⟨f, g, fun x hx => (hFs x (hf' x hx)).trans_le (min_le_left _ _),
    fun y hy => (hGs y (hg' y hy)).trans_le (min_le_left _ _), fun h0 => ?_⟩
  set c : ℂ := k (x₀ - y₀) * (∫ y, G y : ℝ) with hcdef
  have hev : Continuous (evolve (I * θ) g) := by
    refine continuous_of_dominated (bound := fun ξ => ‖𝓕 g ξ‖) (fun x =>
      ((continuous_wave _ x).mul (𝓕 g).continuous).aestronglyMeasurable) (fun x => ?_)
      (𝓕 g).integrable.norm (Eventually.of_forall fun ξ => by fun_prop)
    refine Eventually.of_forall fun ξ => ?_
    rw [norm_mul, Complex.norm_exp]
    simp [← Complex.ofReal_pow]
  have hb : ∀ x, ‖(F x : ℂ) * (evolve (I * θ) g x - c)‖ ≤
      F x * (‖k (x₀ - y₀)‖ / 2 * ∫ y, G y) := fun x => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hF0 x)]
    by_cases hx : F x = 0
    · simp [hx]
    · exact mul_le_mul_of_nonneg_left (step x hx) (hF0 x)
  have hint : Integrable fun x => (F x : ℂ) * (evolve (I * θ) g x - c) :=
    (hFi.mul_const _).mono' (hFi.ofReal.aestronglyMeasurable.mul
      (hev.sub continuous_const).aestronglyMeasurable) (Eventually.of_forall hb)
  have h1 : ∫ x, conj (f x) * evolve (I * θ) g x =
      (∫ x, (F x : ℂ) * (evolve (I * θ) g x - c)) + (∫ x, F x : ℝ) * c := by
    rw [← integral_complex_ofReal, ← integral_mul_const]
    refine Eq.trans ?_ (integral_add hint (hFi.ofReal.mul_const c))
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hf, Complex.conj_ofReal]
    ring
  have h2 := norm_integral_le_of_norm_le (hFi.mul_const _) (Eventually.of_forall hb)
  rw [integral_mul_const] at h2
  rw [h1, add_eq_zero_iff_eq_neg] at h0
  rw [h0, norm_neg, norm_mul, hcdef, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hFp.le, Real.norm_of_nonneg hGp.le] at h2
  have : 0 < (∫ x, F x) * (‖k (x₀ - y₀)‖ * ∫ y, G y) := by positivity
  nlinarith

/-! ### The field -/

lemma memLp_phase (θ : ℝ) (f : 𝓢(V, ℂ)) :
    MemLp (fun ξ => cexp ((θ * ‖ξ‖ ^ 2 : ℝ) * I) * 𝓕 f ξ) 2 (volume : Measure V) := by
  refine MemLp.of_le_mul (c := 1) ((𝓕 f).memLp 2 volume)
    (Continuous.mul (by fun_prop) (𝓕 f).continuous).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I]

/-- The one-particle state, as a function of the wave vector, that a measurement with the weight `f`
makes at the time to which `θ` belongs. -/
def state (θ : ℝ) (f : 𝓢(V, ℂ)) : Lp ℂ 2 (volume : Measure V) := (memLp_phase θ f).toLp

/-- The overlap of two such states is the overlap of `f` with the wave that starts from `g`. -/
theorem inner_state (θ : ℝ) (f g : 𝓢(V, ℂ)) :
    ⟪state θ f, state 0 g⟫_ℂ = ∫ x, conj (f x) * evolve (I * θ) g x := by
  have h1 : ⟪state θ f, state 0 g⟫_ℂ =
      ∫ ξ, conj (𝓕 f ξ) * (cexp (-(I * θ) * ‖ξ‖ ^ 2) * 𝓕 g ξ) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_phase θ f).coeFn_toLp, (memLp_phase 0 g).coeFn_toLp] with ξ h1 h2
    rw [state, state, h1, h2, RCLike.inner_apply, map_mul, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, zero_mul, Complex.ofReal_zero,
      Complex.exp_zero, one_mul]
    rw [show ((θ * ‖ξ‖ ^ 2 : ℝ) : ℂ) * -I = -(I * θ) * ‖ξ‖ ^ 2 by push_cast; ring]
    ring
  have h2 : ∀ ξ, conj (𝓕 f ξ) = ∫ x, conj (f x) * cexp (2 * Real.pi * I * ⟪x, ξ⟫_ℝ) := fun ξ => by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  have h3 : Integrable (fun q : V × V => conj (f q.1) *
      (cexp (-(I * θ) * ‖q.2‖ ^ 2 + 2 * Real.pi * I * ⟪q.1, q.2⟫_ℝ) * 𝓕 g q.2))
      ((volume : Measure V).prod volume) := by
    refine (f.integrable.norm.mul_prod (𝓕 g).integrable.norm).mono'
      (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun q => ?_)
    · have := f.continuous
      have := (𝓕 g).continuous
      fun_prop
    · rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_exp]
      have : (-(I * θ) * ‖q.2‖ ^ 2 + 2 * Real.pi * I * ⟪q.1, q.2⟫_ℝ).re = 0 := by
        simp [← Complex.ofReal_pow]
      rw [this, Real.exp_zero, one_mul]
  rw [h1]
  simp only [evolve, ← integral_const_mul]
  rw [integral_integral_swap h3]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [h2, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [Complex.exp_add]
  ring

open ManyParticles in
/-- **The fermion field isn't local.** For some two measurements, made as far apart as one likes and
in surroundings as small as one likes, the field and its adjoint don't anticommute at different
times. -/
theorem fermion_not_local {B E : Type*} [DecidableEq B] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [Nontrivial E] (M : FermionModes B E)
    (h : ∀ x, {n | M.ann n x ≠ 0}.Finite) (b : HilbertBasis B ℂ (Lp ℂ 2 (volume : Measure V)))
    {θ : ℝ} (hθ : θ ≠ 0) (x₀ y₀ : V) {η : ℝ} (hη : 0 < η) :
    ∃ f g : 𝓢(V, ℂ), (∀ x, f x ≠ 0 → ‖x - x₀‖ < η) ∧ (∀ y, g y ≠ 0 → ‖y - y₀‖ < η) ∧
      FermionField.ann M h b (state θ f) * FermionField.cre M h b (state 0 g) +
        FermionField.cre M h b (state 0 g) * FermionField.ann M h b (state θ f) ≠ 0 := by
  obtain ⟨f, g, hf, hg, hfg⟩ := not_local hθ x₀ y₀ hη
  refine ⟨f, g, hf, hg, ?_⟩
  rw [FermionField.anticommutator, inner_state]
  intro h0
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have h1 := congrArg (fun T : UniformSpace.Completion E →L[ℂ] _ => T v) h0
  have h2 : (∫ x, conj (f x) * evolve (I * θ) g x) • (v : UniformSpace.Completion E) = 0 := h1
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact hfg h3
  · have h4 := UniformSpace.Completion.norm_coe v
    rw [h3, norm_zero] at h4
    exact hv (norm_eq_zero.1 h4.symm)

end

end PhyslibQuantumMechanics.QuantumFields.Spreading
