/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.QuantumFields.Spreading
import Mathlib.Analysis.Fourier.LpSpace

/-!
# Free waves in space, and how fast they spread

## Overview

A free particle multiplies each wave vector `ξ` by a phase `exp(-iθ|ξ|²)`, where `θ` grows with
time. This file builds that motion on all square-integrable waves and bounds how much of a smooth
wave can be found within another one later.

## Key results

* `times` : multiplying a wave by a bounded function.
* `drift` : the free motion. `drift_add`, `continuous_drift` : it adds up and is continuous.
* `inner_drift` : its overlaps are those of `Spreading`.
* `norm_inner_drift_le` : **the overlap of two smooth waves falls off like `|θ|^(-d/2)`.**

## Hypotheses

Any finite dimension `d`. For a particle of mass `m` at the time `t`, `θ = 2π²ħt/m`.

-/

namespace PhyslibQuantumMechanics.Dynamics.FreeWaves

open Filter MeasureTheory Set Complex FourierTransform SchwartzMap
open PhyslibQuantumMechanics.QuantumFields
open scoped InnerProductSpace Topology ComplexConjugate

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable (V) in
/-- The wave functions. -/
abbrev Wave := Lp ℂ 2 (volume : Measure V)

/-! ### Multiplying a wave by a bounded function -/

lemma memLp_mul {f : V → ℂ} {M : ℝ} (mf : AEStronglyMeasurable f) (hf : ∀ x, ‖f x‖ ≤ M)
    (ψ : Wave V) : MemLp (fun x => f x * ψ x) 2 (volume : Measure V) :=
  (Lp.memLp ψ).of_le_mul (c := M) (mf.mul (Lp.aestronglyMeasurable ψ))
    (Eventually.of_forall fun x => by rw [norm_mul]; gcongr; exact hf x)

/-- The wave times the bounded function `f`. -/
def times (f : V → ℂ) (M : ℝ) (mf : AEStronglyMeasurable f) (hf : ∀ x, ‖f x‖ ≤ M) :
    Wave V →L[ℂ] Wave V :=
  LinearMap.mkContinuous
    { toFun := fun ψ => (memLp_mul mf hf ψ).toLp
      map_add' := fun ψ φ => by
        refine Lp.ext ?_
        filter_upwards [(memLp_mul mf hf (ψ + φ)).coeFn_toLp, (memLp_mul mf hf ψ).coeFn_toLp,
          (memLp_mul mf hf φ).coeFn_toLp, Lp.coeFn_add ψ φ,
          Lp.coeFn_add (memLp_mul mf hf ψ).toLp (memLp_mul mf hf φ).toLp] with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
      map_smul' := fun c ψ => by
        refine Lp.ext ?_
        filter_upwards [(memLp_mul mf hf (c • ψ)).coeFn_toLp, (memLp_mul mf hf ψ).coeFn_toLp,
          Lp.coeFn_smul c ψ, Lp.coeFn_smul c (memLp_mul mf hf ψ).toLp] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        ring }
    M fun ψ => by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(memLp_mul mf hf ψ).coeFn_toLp] with x h1
      change ‖((memLp_mul mf hf ψ).toLp : Wave V) x‖ ≤ _
      rw [h1, norm_mul]
      gcongr
      exact hf x

variable {f : V → ℂ} {M : ℝ} (mf : AEStronglyMeasurable f) (hf : ∀ x, ‖f x‖ ≤ M)

lemma times_ae (ψ : Wave V) : times f M mf hf ψ =ᵐ[volume] fun x => f x * ψ x :=
  (memLp_mul mf hf ψ).coeFn_toLp

lemma norm_times_le (hM : 0 ≤ M) : ‖times f M mf hf‖ ≤ M := LinearMap.mkContinuous_norm_le _ hM _

lemma norm_times_apply_le (ψ : Wave V) : ‖times f M mf hf ψ‖ ≤ M * ‖ψ‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [times_ae mf hf ψ] with x h1
  rw [h1, norm_mul]
  gcongr
  exact hf x

lemma inner_times_left (ψ φ : Wave V) :
    ⟪times f M mf hf ψ, φ⟫_ℂ = ∫ x, conj (f x) * (conj (ψ x) * φ x) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [times_ae mf hf ψ] with x h1
  rw [h1, RCLike.inner_apply, map_mul]
  ring

lemma inner_times_right (ψ φ : Wave V) :
    ⟪ψ, times f M mf hf φ⟫_ℂ = ∫ x, f x * (conj (ψ x) * φ x) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [times_ae mf hf φ] with x h1
  rw [h1, RCLike.inner_apply]
  ring

/-- A real factor can move to the other side of an overlap. -/
lemma inner_times (hr : ∀ x, conj (f x) = f x) (ψ φ : Wave V) :
    ⟪times f M mf hf ψ, φ⟫_ℂ = ⟪ψ, times f M mf hf φ⟫_ℂ := by
  rw [inner_times_left, inner_times_right]
  simp only [hr]

lemma times_schwartz (hg : f.HasTemperateGrowth) (g : 𝓢(V, ℂ)) :
    times f M mf hf (g.toLp 2) = (smulLeftCLM ℂ f g).toLp 2 := by
  refine Lp.ext ?_
  filter_upwards [times_ae mf hf (g.toLp 2), g.coeFn_toLp 2 volume,
    (smulLeftCLM ℂ f g).coeFn_toLp 2 volume] with x h1 h2 h3
  rw [h1, h2, h3, smulLeftCLM_apply_apply hg, smul_eq_mul]

/-! ### The free motion -/

/-- The phase factor of a wave vector. -/
def phase (θ : ℝ) (ξ : V) : ℂ := cexp ((-(θ * ‖ξ‖ ^ 2) : ℝ) * I)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma continuous_phase (θ : ℝ) : Continuous (phase θ : V → ℂ) := by unfold phase; fun_prop

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma norm_phase (θ : ℝ) (ξ : V) : ‖phase θ ξ‖ = 1 := norm_exp_ofReal_mul_I _

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma phase_add (θ η : ℝ) (ξ : V) : phase (θ + η) ξ = phase θ ξ * phase η ξ := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma phase_zero (ξ : V) : phase 0 ξ = 1 := by simp [phase]

/-- The phase factors as a map on waves. -/
def phases (θ : ℝ) : Wave V →L[ℂ] Wave V :=
  times (phase θ) 1 (continuous_phase θ).aestronglyMeasurable fun ξ => (norm_phase θ ξ).le

lemma phases_ae (θ : ℝ) (ψ : Wave V) : phases θ ψ =ᵐ[volume] fun ξ => phase θ ξ * ψ ξ :=
  times_ae _ _ ψ

lemma phases_add (θ η : ℝ) (ψ : Wave V) : phases (θ + η) ψ = phases θ (phases η ψ) := by
  refine Lp.ext ?_
  filter_upwards [phases_ae (θ + η) ψ, phases_ae θ (phases η ψ), phases_ae η ψ] with x h1 h2 h3
  rw [h1, h2, h3, phase_add, mul_assoc]

lemma phases_zero (ψ : Wave V) : phases 0 ψ = ψ := by
  refine Lp.ext ?_
  filter_upwards [phases_ae 0 ψ] with x h1
  rw [h1, phase_zero, one_mul]

lemma norm_phases (θ : ℝ) (ψ : Wave V) : ‖phases θ ψ‖ = ‖ψ‖ := by
  refine le_antisymm ((norm_times_apply_le _ _ ψ).trans_eq (one_mul _)) ?_
  have h := norm_times_apply_le (continuous_phase (-θ)).aestronglyMeasurable
    (fun ξ => (norm_phase (-θ) ξ).le) (phases θ ψ)
  change ‖phases (-θ) (phases θ ψ)‖ ≤ _ at h
  rwa [← phases_add, neg_add_cancel, phases_zero, one_mul] at h

/-- The overlap of a wave with itself after the phases. -/
lemma continuous_inner_phases (ψ : Wave V) : Continuous fun θ => ⟪ψ, phases θ ψ⟫_ℂ := by
  have hi : Integrable (fun x => conj (ψ x) * ψ x) (volume : Measure V) := by
    have := L2.integrable_inner (𝕜 := ℂ) ψ ψ
    simpa only [RCLike.inner_apply, mul_comm] using this
  have h1 : (fun θ => ⟪ψ, phases θ ψ⟫_ℂ) =
      fun θ : ℝ => ∫ x, phase θ x * (conj (ψ x) * ψ x) := funext fun θ =>
    inner_times_right _ _ ψ ψ
  rw [h1]
  refine continuous_of_dominated (bound := fun x => ‖conj (ψ x) * ψ x‖)
    (fun θ => (continuous_phase θ).aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (fun θ => Eventually.of_forall fun x => ?_) hi.norm (Eventually.of_forall fun x => ?_)
  · rw [norm_mul, norm_phase, one_mul]
  · have h2 : Continuous fun θ : ℝ => phase θ x := by unfold phase; fun_prop
    exact h2.mul continuous_const

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma norm_sub_eq_sqrt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {x y : H}
    (h : ‖y‖ = ‖x‖) : ‖y - x‖ = √(2 * ‖x‖ ^ 2 - 2 * (⟪x, y⟫_ℂ).re) := by
  have h3 := @norm_sub_sq ℂ H _ _ _ x y
  rw [RCLike.re_to_complex] at h3
  rw [norm_sub_rev, ← Real.sqrt_sq (norm_nonneg (x - y)), h3, h]
  congr 1
  ring

lemma continuous_phases (ψ : Wave V) : Continuous fun θ => phases θ ψ := by
  refine continuous_iff_continuousAt.2 fun θ => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h2 : ∀ η, ‖phases η ψ - phases θ ψ‖ =
      √(2 * ‖ψ‖ ^ 2 - 2 * (⟪ψ, phases (η - θ) ψ⟫_ℂ).re) := fun η => by
    have e : phases η ψ - phases θ ψ = phases θ (phases (η - θ) ψ - ψ) := by
      rw [map_sub, ← phases_add, add_sub_cancel]
    rw [e, norm_phases, norm_sub_eq_sqrt (norm_phases _ ψ)]
  have h3 : Continuous fun η => √(2 * ‖ψ‖ ^ 2 - 2 * (⟪ψ, phases (η - θ) ψ⟫_ℂ).re) :=
    (continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp
      ((continuous_inner_phases ψ).comp (continuous_id.sub continuous_const))))).sqrt
  have h4 := h3.tendsto θ
  have h5 : (⟪ψ, phases (θ - θ) ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := by
    rw [sub_self, phases_zero]; exact inner_self_eq_norm_sq (𝕜 := ℂ) ψ
  rw [h5, sub_self, Real.sqrt_zero] at h4
  exact h4.congr fun η => (h2 η).symm

/-- The phases as a symmetry of the space of waves. -/
def phaseEquiv (θ : ℝ) : Wave V ≃ₗᵢ[ℂ] Wave V where
  toLinearEquiv := LinearEquiv.ofLinearMap (phases θ).toLinearMap (phases (-θ)).toLinearMap
    (LinearMap.ext fun ψ => by
      change phases θ (phases (-θ) ψ) = ψ
      rw [← phases_add, add_neg_cancel, phases_zero])
    (LinearMap.ext fun ψ => by
      change phases (-θ) (phases θ ψ) = ψ
      rw [← phases_add, neg_add_cancel, phases_zero])
  norm_map' := norm_phases θ

/-- The free motion of a wave: each wave vector `ξ` gets the factor `exp(-iθ|ξ|²)`. -/
def drift (θ : ℝ) : Wave V ≃ₗᵢ[ℂ] Wave V :=
  (Lp.fourierTransformₗᵢ V ℂ).trans ((phaseEquiv θ).trans (Lp.fourierTransformₗᵢ V ℂ).symm)

lemma fourier_drift (θ : ℝ) (ψ : Wave V) : 𝓕 (drift θ ψ) = phases θ (𝓕 ψ) :=
  (Lp.fourierTransformₗᵢ V ℂ).apply_symm_apply _

lemma drift_add (θ η : ℝ) (ψ : Wave V) : drift (θ + η) ψ = drift θ (drift η ψ) := by
  refine (Lp.fourierTransformₗᵢ V ℂ).injective ?_
  change 𝓕 (drift (θ + η) ψ) = 𝓕 (drift θ (drift η ψ))
  rw [fourier_drift, fourier_drift, fourier_drift, phases_add]

lemma continuous_drift (ψ : Wave V) : Continuous fun θ => drift θ ψ :=
  (Lp.fourierTransformₗᵢ V ℂ).symm.continuous.comp (continuous_phases (𝓕 ψ))

/-- The overlap of two smooth waves, one of them after the free motion. -/
theorem inner_drift (θ : ℝ) (f g : 𝓢(V, ℂ)) :
    ⟪f.toLp 2, drift θ (g.toLp 2)⟫_ℂ = ∫ x, conj (f x) * Spreading.evolve (I * θ) g x := by
  rw [← Spreading.inner_state, ← Lp.inner_fourier_eq, fourier_drift, toLp_fourier_eq,
    toLp_fourier_eq, phases, inner_times_right, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(Spreading.memLp_phase θ f).coeFn_toLp, (Spreading.memLp_phase 0 g).coeFn_toLp,
    (𝓕 f).coeFn_toLp 2 volume, (𝓕 g).coeFn_toLp 2 volume] with x h1 h2 h3 h4
  rw [Spreading.state, Spreading.state, h1, h2, h3, h4, RCLike.inner_apply, map_mul,
    ← Complex.exp_conj, phase]
  simp only [map_mul, conj_ofReal, conj_I, zero_mul, ofReal_zero, Complex.exp_zero, one_mul,
    ofReal_neg]
  ring_nf

/-- **Free waves spread.** After the time of `θ` the overlap is at most `(π/|θ|)^(d/2)`. -/
theorem norm_inner_drift_le {θ : ℝ} (hθ : θ ≠ 0) (f g : 𝓢(V, ℂ)) :
    ‖⟪f.toLp 2, drift θ (g.toLp 2)⟫_ℂ‖ ≤
      (Real.pi / |θ|) ^ (Module.finrank ℝ V / 2 : ℝ) * ((∫ x, ‖f x‖) * ∫ x, ‖g x‖) := by
  set c := (Real.pi / |θ|) ^ (Module.finrank ℝ V / 2 : ℝ)
  have h1 : ∀ x, ‖Spreading.evolve (I * θ) g x‖ ≤ c * ∫ y, ‖g y‖ := fun x => by
    rw [Spreading.evolve_eq hθ, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (g.integrable.norm.const_mul c)
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Spreading.norm_kernel hθ]
  rw [inner_drift]
  have h2 : ∫ x, ‖f x‖ * (c * ∫ y, ‖g y‖) = c * ((∫ x, ‖f x‖) * ∫ x, ‖g x‖) := by
    rw [integral_mul_const]; ring
  rw [← h2]
  refine norm_integral_le_of_norm_le (f.integrable.norm.mul_const _)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, RCLike.norm_conj]
  gcongr
  exact h1 x

end

end PhyslibQuantumMechanics.Dynamics.FreeWaves
