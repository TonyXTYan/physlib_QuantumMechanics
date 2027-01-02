/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.QuantumFields.RelativisticField
import PhyslibAlpha.ClassicalFieldTheory.KleinGordon.FinitePropagation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Measurements outside each other's light cones don't disturb each other

## Overview

A measurement has a size, so a field is measured with a weight `f`, a real function of the place, at
a time `t`. This file takes the free relativistic field of spin 0 without a cut-off on the momenta.
It shows that two such measurements commute if light can't get from one to the other.

The reason is classical. The commutator of the two measurements is the overlap of `f` with the wave
that starts from `g`. That wave solves the Klein-Gordon equation, and Physlib proves that it is no
faster than light.

## Key results

* `oneParticle` : the one-particle state that the measurement with weight `f` at the time `t` makes.
* `inner_sub_inner` : `⟪f,t | g,s⟫ - ⟪g,s | f,t⟫ = i ∫ f̄ S_{s-t} g`, where `S` is the evolution of
  the classical Klein-Gordon equation from an initial velocity.
* `inner_comm_of_spacelike` : the left side vanishes if the weights are further apart than light
  travels in the time `|s - t|`.
* `spacelike_commute` : **then the two measurements commute.**

## Hypotheses

Units have `ħ = c = 1`. The mass squared `μ` is positive, and space has any finite dimension. The
weights are real Schwartz functions, and there is a gap `δ > 0` between them on top of the distance
that light travels. A pair of measurements reaches only finitely many modes: an orthonormal basis of
any finite-dimensional space of one-particle states that contains the states of both. The field uses
these modes, so no sum over infinitely many of them is needed. The field is free.
-/

namespace PhyslibQuantumMechanics.QuantumFields.Relativistic

open PhyslibQuantumMechanics.ManyParticles MeasureTheory KleinGordon
open scoped InnerProductSpace ComplexConjugate SchwartzMap FourierTransform

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : ℝ}

/-- The amplitude at the momentum `ξ` of the state made by the weight `f` at the time `t`. -/
def amplitudeAt (μ t : ℝ) (f : 𝓢(V, ℂ)) (ξ : V) : ℂ :=
  Complex.exp ((dispersion μ ξ * t : ℝ) * Complex.I) * 𝓕 f ξ * ((√(2 * dispersion μ ξ))⁻¹ : ℝ)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma sqrt_le_dispersion (μ : ℝ) (ξ : V) : √μ ≤ dispersion μ ξ :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_left (by positivity))

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma dispersion_pos (hμ : 0 < μ) (ξ : V) : 0 < dispersion μ ξ :=
  (Real.sqrt_pos.2 hμ).trans_le (sqrt_le_dispersion μ ξ)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma dispersion_neg (μ : ℝ) (ξ : V) : dispersion μ (-ξ) = dispersion μ ξ := by
  simp [dispersion]

lemma memLp_amplitudeAt (hμ : 0 < μ) (t : ℝ) (f : 𝓢(V, ℂ)) :
    MemLp (amplitudeAt μ t f) 2 (volume : Measure V) := by
  have hd : Continuous fun ξ : V => dispersion μ ξ := by unfold dispersion; fun_prop
  have hc : Continuous (amplitudeAt μ t f) := by
    unfold amplitudeAt
    refine ((by fun_prop : Continuous fun ξ : V =>
      Complex.exp ((dispersion μ ξ * t : ℝ) * Complex.I)).mul (𝓕 f).continuous).mul ?_
    refine Complex.continuous_ofReal.comp (Continuous.inv₀ (by fun_prop) fun ξ => ?_)
    have := dispersion_pos hμ ξ
    positivity
  refine MemLp.of_le_mul (c := (√(2 * √μ))⁻¹) ((𝓕 f).memLp 2 volume) hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => ?_)
  have h1 := Real.sqrt_pos.2 hμ
  rw [amplitudeAt, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_comm]
  gcongr
  exact sqrt_le_dispersion μ ξ

/-- The one-particle state made by a measurement with the weight `f` at the time `t`. -/
def oneParticle (hμ : 0 < μ) (t : ℝ) (f : 𝓢(V, ℂ)) : Lp ℂ 2 (volume : Measure V) :=
  (memLp_amplitudeAt hμ t f).toLp

lemma inner_oneParticle (hμ : 0 < μ) (t s : ℝ) (f g : 𝓢(V, ℂ)) :
    ⟪oneParticle hμ t f, oneParticle hμ s g⟫_ℂ =
      ∫ ξ, amplitudeAt μ s g ξ * conj (amplitudeAt μ t f ξ) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_amplitudeAt hμ t f).coeFn_toLp, (memLp_amplitudeAt hμ s g).coeFn_toLp]
    with ξ h1 h2
  rw [oneParticle, oneParticle, h1, h2, RCLike.inner_apply]

lemma integrable_amplitudeAt (hμ : 0 < μ) (t s : ℝ) (f g : 𝓢(V, ℂ)) :
    Integrable (fun ξ => amplitudeAt μ s g ξ * conj (amplitudeAt μ t f ξ)) volume :=
  (memLp_amplitudeAt hμ s g).integrable_mul (memLp_amplitudeAt hμ t f).star

/-- The Fourier transform of a real function at `-ξ` is the conjugate of that at `ξ`. -/
lemma fourier_neg_of_real {f : 𝓢(V, ℂ)} (hf : ∀ x, conj (f x) = f x) (ξ : V) :
    𝓕 f (-ξ) = conj (𝓕 f ξ) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Circle.smul_def, smul_eq_mul, map_mul, hf, inner_neg_right, neg_neg]
  rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg]

lemma fourier_sineEvolution (hμ : 0 < μ) (r : ℝ) (g : 𝓢(V, ℂ)) (ξ : V) :
    𝓕 (sineEvolution ℂ r μ g) ξ = multiplier r μ ξ * 𝓕 g ξ := by
  rw [sineEvolution, SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_multiplier r hμ.le), smul_eq_mul]

/-- **The commutator is a classical wave.** The two orders of the measurements differ by the overlap
of `f` with the solution of the Klein-Gordon equation that starts from `g`. -/
theorem inner_sub_inner (hμ : 0 < μ) (t s : ℝ) {f g : 𝓢(V, ℂ)} (hf : ∀ x, conj (f x) = f x)
    (hg : ∀ x, conj (g x) = g x) :
    ⟪oneParticle hμ t f, oneParticle hμ s g⟫_ℂ - ⟪oneParticle hμ s g, oneParticle hμ t f⟫_ℂ =
      Complex.I * ∫ x, ⟪f x, sineEvolution ℂ (s - t) μ g x⟫_ℂ := by
  rw [inner_oneParticle, inner_oneParticle, ← SchwartzMap.integral_inner_fourier_fourier,
    ← integral_neg_eq_self (fun ξ => amplitudeAt μ t f ξ * conj (amplitudeAt μ s g ξ)),
    ← integral_sub (integrable_amplitudeAt hμ t s f g)
      (integrable_amplitudeAt hμ s t g f).comp_neg, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  have hd := dispersion_pos hμ ξ
  have hd' : (dispersion μ ξ : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h2 : (((√(2 * dispersion μ ξ))⁻¹ : ℝ) : ℂ) * (((√(2 * dispersion μ ξ))⁻¹ : ℝ) : ℂ) =
      (2 * (dispersion μ ξ : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    push_cast
    ring
  simp only [amplitudeAt, dispersion_neg, fourier_neg_of_real hf, fourier_neg_of_real hg, map_mul,
    Complex.conj_conj, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, RCLike.inner_apply,
    fourier_sineEvolution hμ, multiplier, Real.sincPropagator_eq_sin_div hd.ne']
  have e1 : Complex.exp ((dispersion μ ξ * s : ℝ) * Complex.I) *
      Complex.exp ((dispersion μ ξ * t : ℝ) * -Complex.I) =
      Complex.exp ((dispersion μ ξ * (s - t) : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : Complex.exp ((dispersion μ ξ * t : ℝ) * Complex.I) *
      Complex.exp ((dispersion μ ξ * s : ℝ) * -Complex.I) =
      Complex.exp (-((dispersion μ ξ * (s - t) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e3 : Complex.exp ((dispersion μ ξ * (s - t) : ℝ) * Complex.I) -
      Complex.exp (-((dispersion μ ξ * (s - t) : ℝ) : ℂ) * Complex.I) =
      2 * Complex.I * (Real.sin (dispersion μ ξ * (s - t)) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin]
    linear_combination (-(Complex.exp (-((dispersion μ ξ * (s - t) : ℝ) : ℂ) * Complex.I) -
      Complex.exp ((dispersion μ ξ * (s - t) : ℝ) * Complex.I))) * Complex.I_mul_I
  calc _ = (Complex.exp ((dispersion μ ξ * s : ℝ) * Complex.I) *
        Complex.exp ((dispersion μ ξ * t : ℝ) * -Complex.I) -
        Complex.exp ((dispersion μ ξ * t : ℝ) * Complex.I) *
        Complex.exp ((dispersion μ ξ * s : ℝ) * -Complex.I)) *
        ((((√(2 * dispersion μ ξ))⁻¹ : ℝ) : ℂ) * (((√(2 * dispersion μ ξ))⁻¹ : ℝ) : ℂ)) *
        (𝓕 g ξ * conj (𝓕 f ξ)) := by ring
    _ = _ := by
      rw [e1, e2, e3, h2]
      push_cast
      field_simp

/-- If light can't get from one weight to the other, the order of the two states in the inner
product doesn't matter. -/
theorem inner_comm_of_spacelike (hμ : 0 < μ) {t s δ : ℝ} (hδ : 0 < δ) {f g : 𝓢(V, ℂ)}
    (hf : ∀ x, conj (f x) = f x) (hg : ∀ x, conj (g x) = g x)
    (h : ∀ x y, f x ≠ 0 → g y ≠ 0 → |s - t| + δ ≤ ‖x - y‖) :
    ⟪oneParticle hμ t f, oneParticle hμ s g⟫_ℂ = ⟪oneParticle hμ s g, oneParticle hμ t f⟫_ℂ := by
  have key : ∀ {t s : ℝ} {f g : 𝓢(V, ℂ)}, (∀ x, conj (f x) = f x) → (∀ x, conj (g x) = g x) →
      (∀ x y, f x ≠ 0 → g y ≠ 0 → |s - t| + δ ≤ ‖x - y‖) → t ≤ s →
      ⟪oneParticle hμ t f, oneParticle hμ s g⟫_ℂ = ⟪oneParticle hμ s g, oneParticle hμ t f⟫_ℂ := by
    intro t s f g hf hg h hts
    rw [← sub_eq_zero, inner_sub_inner hμ t s hf hg, integral_eq_zero_of_ae, mul_zero]
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : f x = 0
    · simp [hx]
    · have h1 : sineEvolution ℂ (s - t) μ g x = 0 :=
        sineEvolution_apply_eq_zero hμ.le g x (sub_nonneg.2 hts) hδ fun y hy => by
          have := h x y hx hy
          rwa [abs_of_nonneg (sub_nonneg.2 hts), norm_sub_rev] at this
      simp [h1]
  rcases le_total t s with hts | hts
  · exact key hf hg h hts
  · refine (key hg hf (fun x y hx hy => ?_) hts).symm
    rw [abs_sub_comm, norm_sub_rev]
    exact h y x hy hx

variable {B E : Type*} [DecidableEq B] [Fintype B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The measurement with the weight `f` at the time `t`, on the modes `b`. -/
def measurement (M : BosonModes B E) (hμ : 0 < μ) {W : Submodule ℂ (Lp ℂ 2 (volume : Measure V))}
    (b : OrthonormalBasis B ℂ W) (a : 𝓢(V, ℂ) × ℝ) : Module.End ℂ E :=
  realField M (fun i a => ⟪oneParticle hμ a.2 a.1, (b i : Lp ℂ 2 (volume : Measure V))⟫_ℂ) a

/-- **Measurements that light can't connect commute.** `W` is any space of one-particle states with
finitely many dimensions that contains the states of both measurements. -/
theorem spacelike_commute (M : BosonModes B E) (hμ : 0 < μ)
    {W : Submodule ℂ (Lp ℂ 2 (volume : Measure V))} (b : OrthonormalBasis B ℂ W) {t s δ : ℝ}
    (hδ : 0 < δ) {f g : 𝓢(V, ℂ)} (hf : ∀ x, conj (f x) = f x) (hg : ∀ x, conj (g x) = g x)
    (h : ∀ x y, f x ≠ 0 → g y ≠ 0 → |s - t| + δ ≤ ‖x - y‖) (hfW : oneParticle hμ t f ∈ W)
    (hgW : oneParticle hμ s g ∈ W) :
    Commute (measurement M hμ b (f, t)) (measurement M hμ b (g, s)) := by
  have hsum : ∀ {u v : Lp ℂ 2 (volume : Measure V)} (hu : u ∈ W) (hv : v ∈ W),
      ∑ i, ⟪u, (b i : Lp ℂ 2 (volume : Measure V))⟫_ℂ *
        conj ⟪v, (b i : Lp ℂ 2 (volume : Measure V))⟫_ℂ = ⟪u, v⟫_ℂ := by
    intro u v hu hv
    have := b.sum_inner_mul_inner (⟨u, hu⟩ : W) ⟨v, hv⟩
    simpa [Submodule.coe_inner, inner_conj_symm] using this
  have h1 := commutator_realField M
    (fun i a => ⟪oneParticle hμ a.2 a.1, (b i : Lp ℂ 2 (volume : Measure V))⟫_ℂ) (f, t) (g, s)
  rw [twoPoint, twoPoint, hsum hfW hgW, hsum hgW hfW, inner_comm_of_spacelike hμ hδ hf hg h,
    sub_self, zero_smul, sub_eq_zero] at h1
  exact h1

/-- Modes as `spacelike_commute` needs them exist for every two measurements. -/
theorem exists_modes (hμ : 0 < μ) (t s : ℝ) (f g : 𝓢(V, ℂ)) :
    ∃ (n : ℕ) (W : Submodule ℂ (Lp ℂ 2 (volume : Measure V))) (_ : OrthonormalBasis (Fin n) ℂ W),
      oneParticle hμ t f ∈ W ∧ oneParticle hμ s g ∈ W := by
  let W := Submodule.span ℂ {oneParticle hμ t f, oneParticle hμ s g}
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (by simp)
  exact ⟨_, W, stdOrthonormalBasis ℂ W, Submodule.subset_span (by simp),
    Submodule.subset_span (by simp)⟩

end

end PhyslibQuantumMechanics.QuantumFields.Relativistic
