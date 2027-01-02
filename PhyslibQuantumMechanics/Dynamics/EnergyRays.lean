/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# A wave as a function of its direction and its energy

## Overview

A wave vector `ξ` has a direction `σ` and an energy `E = |ξ|²`. This file writes a wave as one
function of the energy for each direction, and takes the Fourier transform in the energy. The new
variable is a time: it says when a wave with this direction passes the centre. A wave that lives
near
the centre passes it at about the time zero, so the transform falls off fast in the time.

## Key results

* `lintegral_rays` : integrals over space as integrals over directions and energies.
* `Window`, `ray` : a smooth limit for the energy, and the wave in one direction.
* `lintegral_ray`, `lintegral_ray_le` : the size of a wave from its rays.
* `exists_ray_tail` : **the share of the time `|s| ≥ a` falls off like `1/a²`**, and it is bounded
  by
  the wave vectors' first two derivatives.

## Hypotheses

Any finite dimension except zero. The energies are limited to an interval `[p, q]` with `p > 0`.
-/

namespace PhyslibQuantumMechanics.Dynamics.EnergyRays

open Filter MeasureTheory Set Metric FourierTransform SchwartzMap LineDeriv
open scoped Topology ENNReal ContDiff

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Directions and energies -/

variable (V) in
/-- The directions in space. -/
abbrev Direction := sphere (0 : V) 1

variable (V) in
/-- The size of a set of directions. -/
abbrev directions : Measure (Direction V) := (volume : Measure V).toSphere

variable (V) in
/-- How many wave vectors have the energy `E`. -/
def weight (E : ℝ) : ℝ := E ^ ((Module.finrank ℝ V - 2 : ℝ) / 2) / 2

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma weight_pos {E : ℝ} (hE : 0 < E) : 0 < weight V E := by unfold weight; positivity

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma weight_eq {E : ℝ} (hE : 0 < E) (hd : 0 < Module.finrank ℝ V) :
    |1 / (2 * √E)| * √E ^ (Module.finrank ℝ V - 1) = weight V E := by
  have h1 : 0 < √E := Real.sqrt_pos.2 hE
  rw [abs_of_pos (by positivity), weight, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hE.le,
    Nat.cast_sub hd, one_div, mul_inv, mul_assoc, ← Real.rpow_neg hE.le, ← Real.rpow_add hE]
  rw [inv_mul_eq_div]
  congr 2
  push_cast
  ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma continuousOn_weight : ContinuousOn (weight V) (Ioi 0) := fun E hE =>
  ((Real.continuousAt_rpow_const E _ (Or.inl (ne_of_gt hE))).div_const 2).continuousWithinAt

lemma measurable_ray_point : Measurable fun z : Direction V × ℝ => √z.2 • (z.1 : V) :=
  (Real.continuous_sqrt.measurable.comp measurable_snd).smul
    (measurable_subtype_coe.comp measurable_fst)

/-- **An integral over all wave vectors is one over directions and energies.** -/
theorem lintegral_rays [Nontrivial V] {g : V → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ σ, (∫⁻ E in Ioi (0 : ℝ), ENNReal.ofReal (weight V E) * g (√E • (σ : V))) ∂directions V =
      ∫⁻ x, g x := by
  have hd : 0 < Module.finrank ℝ V := Module.finrank_pos
  have h1 : ∫⁻ x, g x = ∫⁻ x : ({0}ᶜ : Set V), g x ∂(volume : Measure V).comap (↑) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl,
      restrict_compl_singleton]
  have hmeas : Measurable fun z : Direction V × Ioi (0 : ℝ) => g ((z.2 : ℝ) • (z.1 : V)) := by
    refine hg.comp ?_
    exact (measurable_subtype_coe.comp measurable_snd).smul
      (measurable_subtype_coe.comp measurable_fst)
  have h2 := (Measure.measurePreserving_homeomorphUnitSphereProd
    (volume : Measure V)).lintegral_comp hmeas
  rw [h1]
  have h3 : ∀ x : ({0}ᶜ : Set V), g (((homeomorphUnitSphereProd V x).2 : ℝ) •
      ((homeomorphUnitSphereProd V x).1 : V)) = g x := fun x => by
    have := congrArg Subtype.val ((homeomorphUnitSphereProd V).symm_apply_apply x)
    congr 1
  simp only [h3] at h2
  rw [h2, lintegral_prod _ hmeas.aemeasurable]
  refine lintegral_congr fun σ => ?_
  have hmσ : Measurable fun r : ℝ => g (r • (σ : V)) := hg.comp (measurable_id.smul_const _)
  rw [Measure.volumeIoiPow]
  refine Eq.trans ?_ (lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
    (hmσ.comp measurable_subtype_coe)).symm
  have h4 := lintegral_subtype_comap (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0 : ℝ)))
    (fun r : ℝ => ENNReal.ofReal (r ^ (Module.finrank ℝ V - 1)) * g (r • (σ : V)))
  refine Eq.trans ?_ h4.symm
  have h5 : Real.sqrt '' Ioi 0 = Ioi 0 := by
    ext r
    constructor
    · rintro ⟨E, hE, rfl⟩; exact Real.sqrt_pos.2 hE
    · intro hr
      exact ⟨r ^ 2, pow_pos (show 0 < r from hr) 2, Real.sqrt_sq (le_of_lt hr)⟩
  have h6 := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ioi (a := (0 : ℝ)))
    (f := Real.sqrt) (f' := fun E => 1 / (2 * √E))
    (fun E hE => (Real.hasDerivAt_sqrt (ne_of_gt hE)).hasDerivWithinAt)
    (fun a ha b hb h => (Real.sqrt_inj (le_of_lt ha) (le_of_lt hb)).1 h)
    (fun r : ℝ => ENNReal.ofReal (r ^ (Module.finrank ℝ V - 1)) * g (r • (σ : V)))
  rw [h5] at h6
  rw [h6]
  refine setLIntegral_congr_fun measurableSet_Ioi fun E hE => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), weight_eq hE hd]

/-! ### Limits for the energy -/

/-- A smooth function that is zero outside the energies `[p, q]`. -/
structure Window where
  /-- the function -/
  c : ℝ → ℝ
  /-- the lowest energy -/
  p : ℝ
  /-- the highest energy -/
  q : ℝ
  /-- it is smooth -/
  smooth : ContDiff ℝ ∞ c
  /-- the lowest energy is positive -/
  p_pos : 0 < p
  /-- outside there is nothing -/
  zero : ∀ E, E ∉ Icc p q → c E = 0

namespace Window

variable (W : Window)

lemma eventually_zero {E : ℝ} (hE : E ∉ Icc W.p W.q) : W.c =ᶠ[𝓝 E] 0 := by
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hE] with x hx using W.zero x hx

/-- A function that is smooth for positive energies is smooth within the window. -/
lemma contDiff_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → F}
    (hg : ∀ E, 0 < E → ContDiffAt ℝ ∞ g E) : ContDiff ℝ ∞ fun E => W.c E • g E := by
  refine contDiff_iff_contDiffAt.2 fun E => ?_
  by_cases hE : E ∈ Icc W.p W.q
  · exact W.smooth.contDiffAt.smul (hg E (W.p_pos.trans_le hE.1))
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [W.eventually_zero hE] with x hx
    rw [hx, Pi.zero_apply, zero_smul]

/-- The change of a window with the energy. -/
def slope : Window where
  c := deriv W.c
  p := W.p
  q := W.q
  smooth := (contDiff_infty_iff_deriv.1 W.smooth).2
  p_pos := W.p_pos
  zero E hE := by rw [(W.eventually_zero hE).deriv_eq]; simp

lemma contDiffAt_root {E : ℝ} (hE : 0 < E) : ContDiffAt ℝ ∞ (fun E => (2 * √E)⁻¹) E :=
  (contDiffAt_const.mul (Real.contDiffAt_sqrt hE.ne')).inv (by positivity)

/-- A window over the speed. -/
def half : Window where
  c E := W.c E * (2 * √E)⁻¹
  p := W.p
  q := W.q
  smooth := W.contDiff_smul fun _ hE => contDiffAt_root hE
  p_pos := W.p_pos
  zero E hE := by rw [W.zero E hE, zero_mul]

lemma hasCompactSupport {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ → F) :
    HasCompactSupport fun E => W.c E • g E :=
  HasCompactSupport.intro (isCompact_Icc (a := W.p) (b := W.q)) fun E hE => by
    rw [W.zero E hE, zero_smul]

variable (V) in
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A window is bounded by the number of wave vectors. -/
lemma exists_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ E, 0 < E → W.c E ^ 2 ≤ K * weight V E := by
  have hsub : Icc W.p W.q ⊆ Ioi 0 := fun E hE => W.p_pos.trans_le hE.1
  have hc : ContinuousOn (fun E => W.c E ^ 2 / weight V E) (Icc W.p W.q) :=
    (W.smooth.continuous.pow 2).continuousOn.div (continuousOn_weight.mono hsub)
      fun E hE => (weight_pos (hsub hE)).ne'
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨|K|, abs_nonneg _, fun E hE => ?_⟩
  by_cases h : E ∈ Icc W.p W.q
  · have h1 := hK E h
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (weight_pos hE).le),
      div_le_iff₀ (weight_pos hE)] at h1
    exact h1.trans (by gcongr; exacts [(weight_pos hE).le, le_abs_self K])
  · rw [W.zero E h]
    have := weight_pos (V := V) hE
    rw [zero_pow two_ne_zero]
    positivity

end Window

/-! ### The wave in one direction -/

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma contDiffAt_point (h : 𝓢(V, ℂ)) (σ : V) {E : ℝ} (hE : 0 < E) :
    ContDiffAt ℝ ∞ (fun E => h (√E • σ)) E :=
  (h.smooth ⊤).contDiffAt.comp E ((Real.contDiffAt_sqrt hE.ne').smul contDiffAt_const)

/-- The wave `h` in the direction `σ`, as a function of the energy. -/
def ray (W : Window) (h : 𝓢(V, ℂ)) (σ : V) : 𝓢(ℝ, ℂ) :=
  (W.hasCompactSupport fun E => h (√E • σ)).toSchwartzMap
    (W.contDiff_smul fun _ hE => contDiffAt_point h σ hE)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma ray_apply (W : Window) (h : 𝓢(V, ℂ)) (σ : V) (E : ℝ) :
    ray W h σ E = W.c E • h (√E • σ) := rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma ray_add (W : Window) (h h' : 𝓢(V, ℂ)) (σ : V) :
    ray W (h + h') σ = ray W h σ + ray W h' σ := by
  ext E; simp [ray_apply]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma ray_smul (W : Window) (c : ℂ) (h : 𝓢(V, ℂ)) (σ : V) :
    ray W (c • h) σ = c • ray W h σ := by
  ext E
  simp only [ray_apply, smul_apply]
  rw [smul_comm]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- How a ray changes with the energy. -/
lemma deriv_ray (W : Window) (h : 𝓢(V, ℂ)) (σ : V) :
    derivCLM ℝ ℂ (ray W h σ) = ray W.slope h σ + ray W.half (∂_{σ} h) σ := by
  ext E
  rw [derivCLM_apply, add_apply, ray_apply, ray_apply]
  change deriv (fun E => W.c E • h (√E • σ)) E = _
  by_cases hE : E ∈ Icc W.p W.q
  · have hE0 : 0 < E := W.p_pos.trans_le hE.1
    have h1 : HasDerivAt W.c (deriv W.c E) E :=
      (W.smooth.differentiable (by simp) E).hasDerivAt
    have h2 : HasDerivAt (fun E => √E • σ) ((1 / (2 * √E)) • σ) E :=
      (Real.hasDerivAt_sqrt hE0.ne').smul_const σ
    have h3 := (h.hasFDerivAt (√E • σ)).comp_hasDerivAt E h2
    have h4 := h1.smul h3
    refine h4.deriv.trans ?_
    rw [map_smul, lineDerivOp_apply_eq_fderiv, add_comm, smul_smul, one_div]
    rfl
  · have h1 : (fun E => W.c E • h (√E • σ)) =ᶠ[𝓝 E] fun _ => 0 := by
      filter_upwards [W.eventually_zero hE] with x hx
      rw [hx, Pi.zero_apply, zero_smul]
    rw [h1.deriv_eq, deriv_const, W.slope.zero E hE, W.half.zero E hE, zero_smul, zero_smul,
      add_zero]

/-- The size of a wave from its rays. -/
theorem lintegral_ray_le [Nontrivial V] (W : Window) {K : ℝ}
    (hK : ∀ E, 0 < E → W.c E ^ 2 ≤ K * weight V E) {g : V → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ σ, (∫⁻ E, ENNReal.ofReal (W.c E ^ 2) * g (√E • (σ : V))) ∂directions V ≤
      ENNReal.ofReal K * ∫⁻ x, g x := by
  have hm : Measurable fun z : Direction V × ℝ =>
      ENNReal.ofReal (weight V z.2) * g (√z.2 • (z.1 : V)) := by
    refine Measurable.mul ?_ (hg.comp measurable_ray_point)
    have : Measurable (weight V) := by unfold weight; fun_prop
    exact (this.comp measurable_snd).ennreal_ofReal
  rw [← lintegral_rays hg, ← lintegral_const_mul _ (hm.lintegral_prod_right'
    (ν := volume.restrict (Ioi (0 : ℝ))))]
  refine lintegral_mono fun σ => ?_
  refine le_trans ?_ (lintegral_const_mul (ENNReal.ofReal K)
    (hm.comp (measurable_prodMk_left (x := σ)))).le
  change _ ≤ ∫⁻ E in Ioi (0 : ℝ), ENNReal.ofReal K *
    (ENNReal.ofReal (weight V E) * g (√E • (σ : V)))
  rw [← lintegral_indicator measurableSet_Ioi]
  refine lintegral_mono fun E => ?_
  by_cases hE : 0 < E
  · rw [indicator_of_mem (show E ∈ Ioi (0 : ℝ) from hE), ← mul_assoc]
    gcongr
    rcases le_total 0 K with h0 | h0
    · rw [← ENNReal.ofReal_mul h0]
      exact ENNReal.ofReal_le_ofReal (hK E hE)
    · have : W.c E ^ 2 ≤ 0 := (hK E hE).trans
        (mul_nonpos_of_nonpos_of_nonneg h0 (weight_pos hE).le)
      rw [ENNReal.ofReal_of_nonpos this]
      exact zero_le
  · rw [W.zero E fun h => hE (W.p_pos.trans_le h.1)]
    simp

/-- The same with equality when the window is that of the wave vectors, times `χ`. -/
theorem lintegral_ray [Nontrivial V] (W : Window) {χ : ℝ → ℝ}
    (hχ : ∀ E, 0 < E → W.c E ^ 2 = χ E ^ 2 * weight V E) (mχ : Measurable χ) {g : V → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ σ, (∫⁻ E, ENNReal.ofReal (W.c E ^ 2) * g (√E • (σ : V))) ∂directions V =
      ∫⁻ x, ENNReal.ofReal (χ (‖x‖ ^ 2) ^ 2) * g x := by
  have hm : Measurable fun x : V => ENNReal.ofReal (χ (‖x‖ ^ 2) ^ 2) * g x :=
    ((mχ.comp (measurable_norm.pow_const 2)).pow_const 2).ennreal_ofReal.mul hg
  rw [← lintegral_rays hm]
  refine lintegral_congr fun σ => ?_
  rw [← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun E => ?_
  have hσ : ‖(σ : V)‖ = 1 := by simp
  by_cases hE : 0 < E
  · rw [indicator_of_mem (show E ∈ Ioi (0 : ℝ) from hE), hχ E hE, norm_smul, hσ, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg E), Real.sq_sqrt hE.le, ← mul_assoc,
      ← ENNReal.ofReal_mul (weight_pos hE).le, mul_comm (weight V E)]
  · rw [indicator_of_notMem (show E ∉ Ioi (0 : ℝ) from hE),
      W.zero E fun h => hE (W.p_pos.trans_le h.1)]
    simp

/-! ### The Fourier transform in the energy -/

lemma eLpNorm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (f := f) (μ := μ) two_ne_zero
  simpa using this hf

/-- The transform keeps the size. -/
lemma lintegral_fourier (F : 𝓢(ℝ, ℂ)) : ∫⁻ s, ‖𝓕 F s‖ₑ ^ 2 = ∫⁻ E, ‖F E‖ₑ ^ 2 := by
  rw [← eLpNorm_sq (𝓕 F).continuous.aestronglyMeasurable,
    ← eLpNorm_sq F.continuous.aestronglyMeasurable]
  have h1 := norm_fourier_toL2_eq F
  rw [norm_toLp, norm_toLp] at h1
  rw [(ENNReal.toReal_eq_toReal_iff' ((𝓕 F).eLpNorm_lt_top 2 volume).ne
    (F.eLpNorm_lt_top 2 volume).ne).1 h1]

/-- A smooth function has little at long times. -/
lemma lintegral_fourier_tail (F : 𝓢(ℝ, ℂ)) {a : ℝ} (ha : 0 < a) :
    ∫⁻ s in {s | a ≤ |s|}, ‖𝓕 F s‖ₑ ^ 2 ≤
      ENNReal.ofReal ((a ^ 4)⁻¹) * ∫⁻ E, ‖derivCLM ℝ ℂ (derivCLM ℝ ℂ F) E‖ₑ ^ 2 := by
  have h1 : ∀ (G : 𝓢(ℝ, ℂ)) s, ‖𝓕 (derivCLM ℝ ℂ G) s‖ = 2 * Real.pi * |s| * ‖𝓕 G s‖ := fun G s => by
    have h2 := congrFun (Real.fourier_deriv G.integrable G.differentiable
      (derivCLM ℝ ℂ G).integrable) s
    have h3 : 𝓕 (derivCLM ℝ ℂ G) s = 𝓕 (deriv G) s := rfl
    rw [h3, h2, norm_smul, fourier_coe]
    simp [abs_of_pos Real.pi_pos]
  rw [← lintegral_fourier, ← lintegral_const_mul _ (by
    exact ((𝓕 (derivCLM ℝ ℂ (derivCLM ℝ ℂ F))).continuous.measurable.eNorm.pow_const 2))]
  refine (setLIntegral_mono' (by measurability) fun s hs => ?_).trans
    (setLIntegral_le_lintegral _ _)
  have hs' : a ≤ |s| := hs
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [h1, h1]
  have h4 : a ≤ 2 * Real.pi * |s| := by
    have := Real.two_le_pi
    nlinarith [abs_nonneg s]
  have h5 : a ^ 4 ≤ (2 * Real.pi * |s|) ^ 4 := pow_le_pow_left₀ ha.le h4 4
  have h6 : (2 * Real.pi * |s| * (2 * Real.pi * |s| * ‖𝓕 F s‖)) ^ 2 =
      (2 * Real.pi * |s|) ^ 4 * ‖𝓕 F s‖ ^ 2 := by ring
  rw [h6, ← mul_assoc]
  refine le_mul_of_one_le_left (sq_nonneg _) ?_
  rw [inv_mul_eq_div, one_le_div (by positivity)]
  exact h5

end

end PhyslibQuantumMechanics.Dynamics.EnergyRays
