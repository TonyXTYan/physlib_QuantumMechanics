/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.EnergyRays
import PhyslibQuantumMechanics.Dynamics.FreeWaves
import PhyslibQuantumMechanics.Dynamics.TwoWaves
import PhyslibQuantumMechanics.Dynamics.ShortRangeForce
import PhyslibQuantumMechanics.ReferenceFrames.MassShell

/-!
# Waves that move out and waves that move in

## Overview

`EnergyRays` writes a wave as a function of its direction and of the time at which it passes the
centre. This file uses that time to split a wave in two. The part that has passed the centre moves
out, and the other part still moves in. The free motion shifts the time, so a part that moves out
leaves the centre at a known rate.

## Key results

* `passing` : a wave as a function of its direction and its time.
* `passing_phases` : **the free motion shifts the time.**
* `outgoing`, `incoming`, `outgoing_add_incoming` : the two parts of a wave.
* `norm_near_outgoing_le` : **the share of an outgoing wave near the centre falls off like `1/θ²`.**
* `tendsto_incoming` : after a long time nothing moves in.

## Hypotheses

Any finite dimension except zero. The energies are limited to an interval without the energy zero.
-/

namespace PhyslibQuantumMechanics.Dynamics.OutgoingWaves

open Filter MeasureTheory Set Metric FourierTransform SchwartzMap LineDeriv EnergyRays FreeWaves
open PhyslibQuantumMechanics.ReferenceFrames.Relativistic
open PairMotion (mult mult_ae norm_mult_apply_le inner_mult)
open scoped Topology ENNReal ContDiff InnerProductSpace ComplexConjugate

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### The size of smooth waves -/

/-- The square of the size of a function. -/
def size {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ

lemma size_toLp (f : 𝓢(V, ℂ)) : size volume f = ENNReal.ofReal (‖(f.toLp 2 : Wave V)‖ ^ 2) := by
  rw [size, ← eLpNorm_sq f.continuous.aestronglyMeasurable, norm_toLp,
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (f.eLpNorm_lt_top 2 volume).ne]

lemma size_coe {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : Lp ℂ 2 μ) :
    size μ f = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [size, ← eLpNorm_sq (Lp.aestronglyMeasurable f), Lp.norm_def,
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]

lemma enorm_sq_eq (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

lemma size_fourier (f : 𝓢(V, ℂ)) : size volume (𝓕 f : 𝓢(V, ℂ)) = size volume f := by
  have := norm_fourier_toL2_eq f
  rw [size_toLp, size_toLp, this]

/-- A family of smooth waves, each no larger than `u` in size. -/
lemma lintegral_sum_sq_le {ι : Type*} (s : Finset ι) (g : ι → 𝓢(V, ℂ)) {B : ℝ≥0∞}
    (hg : ∀ i ∈ s, size volume (g i) ≤ B) :
    ∫⁻ x, ENNReal.ofReal ((∑ i ∈ s, ‖g i x‖) ^ 2) ≤ (s.card : ℝ≥0∞) ^ 2 * B := by
  have h1 : ∀ x, ENNReal.ofReal ((∑ i ∈ s, ‖g i x‖) ^ 2) ≤
      (s.card : ℝ≥0∞) * ∑ i ∈ s, ‖g i x‖ₑ ^ 2 := fun x => by
    have h2 : (∑ i ∈ s, ‖g i x‖) ^ 2 ≤ s.card * ∑ i ∈ s, ‖g i x‖ ^ 2 := by
      simpa using s.sum_mul_sq_le_sq_mul_sq (fun _ => 1) fun i => ‖g i x‖
    refine (ENNReal.ofReal_le_ofReal h2).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    simp only [enorm_sq_eq]
  have hm : ∀ i, Measurable fun x => ‖g i x‖ₑ ^ 2 := fun i =>
    (g i).continuous.measurable.eNorm.pow_const 2
  calc ∫⁻ x, ENNReal.ofReal ((∑ i ∈ s, ‖g i x‖) ^ 2)
      ≤ ∫⁻ x, (s.card : ℝ≥0∞) * ∑ i ∈ s, ‖g i x‖ₑ ^ 2 := lintegral_mono h1
    _ = (s.card : ℝ≥0∞) * ∑ i ∈ s, size volume (g i) := by
        rw [lintegral_const_mul _ (Finset.measurable_sum s fun i _ => hm i),
          lintegral_finsetSum s fun i _ => hm i]
        rfl
    _ ≤ (s.card : ℝ≥0∞) * ∑ i ∈ s, B := by gcongr with i hi; exact hg i hi
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-! ### A wave near the centre has little at long times -/

variable (V) in
/-- A basis of directions. -/
abbrev axis : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V := stdOrthonormalBasis ℝ V

omit [MeasurableSpace V] [BorelSpace V] in
lemma expand (σ : V) : σ = ∑ j, ⟪axis V j, σ⟫_ℝ • axis V j := ((axis V).sum_repr' σ).symm

omit [MeasurableSpace V] [BorelSpace V] in
lemma norm_lineDeriv_le {σ : V} (hσ : ‖σ‖ = 1) (h : 𝓢(V, ℂ)) (x : V) :
    ‖(∂_{σ} h : 𝓢(V, ℂ)) x‖ ≤ ∑ j, ‖(∂_{axis V j} h : 𝓢(V, ℂ)) x‖ := by
  have h1 : (∂_{σ} h : 𝓢(V, ℂ)) x = ∑ j, ⟪axis V j, σ⟫_ℝ • (∂_{axis V j} h : 𝓢(V, ℂ)) x := by
    simp only [lineDerivOp_apply_eq_fderiv]
    conv_lhs => rw [expand σ]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  rw [h1]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [hσ, (axis V).norm_eq_one, one_mul]

omit [MeasurableSpace V] [BorelSpace V] in
lemma norm_lineDeriv₂_le {σ : V} (hσ : ‖σ‖ = 1) (h : 𝓢(V, ℂ)) (x : V) :
    ‖(∂_{σ} (∂_{σ} h : 𝓢(V, ℂ)) : 𝓢(V, ℂ)) x‖ ≤ ∑ i : _ × _,
      ‖(∂_{axis V i.1} (∂_{axis V i.2} h : 𝓢(V, ℂ)) : 𝓢(V, ℂ)) x‖ := by
  refine (norm_lineDeriv_le hσ _ x).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : (∂_{σ} h : 𝓢(V, ℂ)) = ∑ j, ⟪axis V j, σ⟫_ℝ • (∂_{axis V j} h : 𝓢(V, ℂ)) := by
    conv_lhs => rw [expand σ]
    rw [lineDerivOp_left_sum]
    exact Finset.sum_congr rfl fun j _ => lineDerivOp_left_smul _ _ _
  rw [h1, lineDerivOp_sum, sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [lineDerivOp_smul, smul_apply, norm_smul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [hσ, (axis V).norm_eq_one, one_mul]

/-- The share of a wave near the centre, `1/(1 + r²)`. -/
def near (x : V) : ℝ := (1 + ‖x‖ ^ 2) ^ (-1 : ℝ)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma near_eq (x : V) : near x = (1 + ‖x‖ ^ 2)⁻¹ := Real.rpow_neg_one _

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma near_pos (x : V) : 0 < near x := by rw [near_eq]; positivity

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma near_le_one (x : V) : near x ≤ 1 := by
  rw [near_eq]; exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖x‖])

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma near_growth : (fun x : V => (near x : ℂ)).HasTemperateGrowth := by
  have h1 : (fun x : V => (near x : ℝ)).HasTemperateGrowth :=
    Function.hasTemperateGrowth_one_add_norm_sq_rpow V (-1)
  exact (Complex.ofRealCLM.hasTemperateGrowth).comp h1

/-- The wave `u` near the centre. -/
def nearby (u : 𝓢(V, ℂ)) : 𝓢(V, ℂ) := smulLeftCLM ℂ (fun x => (near x : ℂ)) u

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma norm_nearby (u : 𝓢(V, ℂ)) (x : V) : ‖nearby u x‖ = near x * ‖u x‖ := by
  rw [nearby, smulLeftCLM_apply_apply near_growth, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (near_pos x).le]

/-- The wave near the centre, for every wave. -/
def nearMap : Wave V →L[ℂ] Wave V :=
  times (fun x => (near x : ℂ)) 1 near_growth.1.continuous.aestronglyMeasurable fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (near_pos x).le]; exact near_le_one x

lemma nearMap_smooth (u : 𝓢(V, ℂ)) : nearMap (u.toLp 2) = (nearby u).toLp 2 :=
  times_schwartz _ _ near_growth u

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma coord_growth (m : V) : (inner ℝ · m : V → ℝ).HasTemperateGrowth :=
  ((innerSL ℝ).flip m).hasTemperateGrowth

/-- Multiplying by a coordinate, in the units of the Fourier transform. -/
def coord (j : Fin (Module.finrank ℝ V)) (v : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  -(2 * Real.pi * Complex.I) • smulLeftCLM ℂ (inner ℝ · (axis V j)) v

lemma lineDeriv_fourier (j : Fin (Module.finrank ℝ V)) (v : 𝓢(V, ℂ)) :
    (∂_{axis V j} (𝓕 v) : 𝓢(V, ℂ)) = 𝓕 (coord j v) := lineDerivOp_fourier_eq v _

omit [MeasurableSpace V] [BorelSpace V] in
lemma norm_coord_le (j : Fin (Module.finrank ℝ V)) (v : 𝓢(V, ℂ)) (x : V) :
    ‖coord j v x‖ ≤ 2 * Real.pi * (‖x‖ * ‖v x‖) := by
  rw [coord, smul_apply, smulLeftCLM_apply_apply (coord_growth _), norm_smul, norm_smul]
  have h1 : ‖-(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
    simp [abs_of_pos Real.pi_pos]
  rw [h1]
  gcongr
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [(axis V).norm_eq_one, mul_one]

lemma size_le_of_norm_le {f u : 𝓢(V, ℂ)} {B : ℝ} (h : ∀ x, ‖f x‖ ≤ B * ‖u x‖) :
    size volume f ≤ ENNReal.ofReal (B ^ 2) * size volume u := by
  rw [size, size, ← lintegral_const_mul _ (u.continuous.measurable.eNorm.pow_const 2)]
  refine lintegral_mono fun x => ?_
  simp only [enorm_sq_eq]
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (h x) 2)

/-- A number large enough for two derivatives. -/
def twice : ℝ := (2 * Real.pi) ^ 2

lemma one_le_twice : 1 ≤ twice := by
  have := Real.two_le_pi
  unfold twice
  nlinarith

lemma pi_le_twice : 2 * Real.pi ≤ twice := by
  have := Real.two_le_pi
  unfold twice
  nlinarith

/-- The derivatives of the transform of a wave near the centre are no larger than the wave. -/
lemma size_derivs (u : 𝓢(V, ℂ)) :
    size volume (𝓕 (nearby u) : 𝓢(V, ℂ)) ≤ ENNReal.ofReal (twice ^ 2) * size volume u ∧
    (∀ j, size volume (∂_{axis V j} (𝓕 (nearby u)) : 𝓢(V, ℂ)) ≤
      ENNReal.ofReal (twice ^ 2) * size volume u) ∧
    ∀ i j, size volume (∂_{axis V i} (∂_{axis V j} (𝓕 (nearby u)) : 𝓢(V, ℂ)) : 𝓢(V, ℂ)) ≤
      ENNReal.ofReal (twice ^ 2) * size volume u := by
  have hpi := Real.two_le_pi
  have h0 : 0 ≤ twice := zero_le_one.trans one_le_twice
  refine ⟨?_, fun j => ?_, fun i j => ?_⟩
  · rw [size_fourier]
    refine size_le_of_norm_le fun x => ?_
    rw [norm_nearby]
    exact mul_le_mul_of_nonneg_right ((near_le_one x).trans one_le_twice) (norm_nonneg _)
  · rw [lineDeriv_fourier, size_fourier]
    refine size_le_of_norm_le fun x => (norm_coord_le j _ x).trans ?_
    rw [norm_nearby, ← mul_assoc ‖x‖]
    have h1 : ‖x‖ * near x ≤ 1 := by
      rw [near_eq, ← div_eq_mul_inv, div_le_one (by positivity)]
      nlinarith [sq_nonneg (‖x‖ - 1)]
    calc 2 * Real.pi * (‖x‖ * near x * ‖u x‖) ≤ twice * (1 * ‖u x‖) := by
          gcongr
          · have := near_pos x; positivity
          · exact pi_le_twice
      _ = _ := by rw [one_mul]
  · rw [lineDeriv_fourier, lineDeriv_fourier, size_fourier]
    refine size_le_of_norm_le fun x => (norm_coord_le i _ x).trans ?_
    have h1 := norm_coord_le j (nearby u) x
    rw [norm_nearby] at h1
    have h2 : ‖x‖ ^ 2 * near x ≤ 1 := by
      rw [near_eq, ← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    calc 2 * Real.pi * (‖x‖ * ‖coord j (nearby u) x‖)
        ≤ 2 * Real.pi * (‖x‖ * (2 * Real.pi * (‖x‖ * (near x * ‖u x‖)))) := by gcongr
      _ = twice * ((‖x‖ ^ 2 * near x) * ‖u x‖) := by unfold twice; ring
      _ ≤ twice * (1 * ‖u x‖) := by gcongr
      _ = _ := by rw [one_mul]

lemma norm_sq_add_four_le (a b c d : ℂ) :
    ‖a + b + (c + d)‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + (‖c‖ ^ 2 + ‖d‖ ^ 2)) := by
  have h1 : ‖a + b + (c + d)‖ ≤ ‖a‖ + ‖b‖ + (‖c‖ + ‖d‖) :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
    sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]

/-- A ray whose wave is bounded by a few smooth ones. -/
lemma lintegral_ray_sum_le [Nontrivial V] (W : Window) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
    ∀ {ι : Type} [Fintype ι] (g : ι → 𝓢(V, ℂ)) (f : V → 𝓢(V, ℂ)),
      (∀ (σ : Direction V) x, ‖f σ x‖ ≤ ∑ i, ‖g i x‖) → ∀ B, (∀ i, size volume (g i) ≤ B) →
      ∫⁻ σ : Direction V, ∫⁻ E, ‖ray W (f σ) σ E‖ₑ ^ 2 ∂volume ∂directions V ≤
        K * ((Fintype.card ι : ℝ≥0∞) ^ 2 * B) := by
  obtain ⟨K, hK0, hK⟩ := W.exists_bound V
  refine ⟨ENNReal.ofReal K, ENNReal.ofReal_ne_top, fun {ι} _ g f hf B hB => ?_⟩
  set G : V → ℝ≥0∞ := fun x => ENNReal.ofReal ((∑ i, ‖g i x‖) ^ 2) with hG
  have hm : Measurable G :=
    ((continuous_finsetSum _ fun i _ => (g i).continuous.norm).pow 2).measurable.ennreal_ofReal
  have h1 : ∀ (σ : Direction V) (E : ℝ), ‖ray W (f σ) σ E‖ₑ ^ 2 ≤
      ENNReal.ofReal (W.c E ^ 2) * G (√E • (σ : V)) := fun σ E => by
    rw [enorm_sq_eq, ray_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      ENNReal.ofReal_mul (sq_nonneg _)]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (norm_nonneg _) (hf σ (√E • (σ : V))) 2)) _
  have h2 := lintegral_ray_le W hK hm
  have h3 : ∫⁻ x, G x ≤ (Fintype.card ι : ℝ≥0∞) ^ 2 * B :=
    lintegral_sum_sq_le Finset.univ g fun i _ => hB i
  exact ((lintegral_mono fun σ => lintegral_mono fun E => h1 σ E).trans h2).trans
    (mul_le_mul_right h3 _)

lemma lintegral_add_four {α : Type*} [MeasurableSpace α] {μ : Measure α} {f₁ f₂ f₃ f₄ : α → ℝ≥0∞}
    (h₁ : Measurable f₁) (h₂ : Measurable f₂) (h₃ : Measurable f₃) :
    ∫⁻ a, (f₁ a + f₂ a + (f₃ a + f₄ a)) ∂μ =
      ∫⁻ a, f₁ a ∂μ + ∫⁻ a, f₂ a ∂μ + (∫⁻ a, f₃ a ∂μ + ∫⁻ a, f₄ a ∂μ) := by
  rw [lintegral_add_left (f := fun a => f₁ a + f₂ a) (h₁.add h₂), lintegral_add_left h₁,
    lintegral_add_left h₃]

lemma measurable_ray_sq (W : Window) (g : 𝓢(V, ℂ)) :
    Measurable fun z : Direction V × ℝ => ‖ray W g (z.1 : V) z.2‖ₑ ^ 2 := by
  have h1 : Measurable fun z : Direction V × ℝ => W.c z.2 • g (√z.2 • (z.1 : V)) :=
    (W.smooth.continuous.measurable.comp measurable_snd).smul
      (g.continuous.measurable.comp measurable_ray_point)
  exact h1.eNorm.pow_const 2

lemma measurable_slope (h : 𝓢(V, ℂ)) : Measurable fun p : V × V => fderiv ℝ h p.1 p.2 := by
  have h0 : Continuous (fderiv ℝ h) := (h.smooth ⊤).continuous_fderiv (by simp)
  exact ((h0.comp continuous_fst).clm_apply continuous_snd).measurable

lemma measurable_on_ray {k : V × V → ℂ} (hk : Measurable k) :
    Measurable fun z : Direction V × ℝ => k (√z.2 • (z.1 : V), (z.1 : V)) :=
  hk.comp (measurable_ray_point.prodMk (measurable_subtype_coe.comp measurable_fst))

lemma measurable_ray_deriv_sq (W : Window) (h : 𝓢(V, ℂ)) : Measurable fun z : Direction V × ℝ =>
    ‖ray W (∂_{(z.1 : V)} h : 𝓢(V, ℂ)) (z.1 : V) z.2‖ₑ ^ 2 := by
  have h5 : Measurable fun z : Direction V × ℝ => fderiv ℝ h (√z.2 • (z.1 : V)) (z.1 : V) :=
    measurable_on_ray (k := fun p : V × V => fderiv ℝ h p.1 p.2) (measurable_slope h)
  have h2 : Measurable fun z : Direction V × ℝ =>
      W.c z.2 • fderiv ℝ h (√z.2 • (z.1 : V)) (z.1 : V) :=
    (W.smooth.continuous.measurable.comp measurable_snd).smul h5
  have h3 : (fun z : Direction V × ℝ => ‖ray W (∂_{(z.1 : V)} h : 𝓢(V, ℂ)) (z.1 : V) z.2‖ₑ ^ 2)
      = fun z => ‖W.c z.2 • fderiv ℝ h (√z.2 • (z.1 : V)) (z.1 : V)‖ₑ ^ 2 := by
    funext z
    rw [ray_apply, lineDerivOp_apply_eq_fderiv]
  rw [h3]
  exact h2.eNorm.pow_const 2

/-- The size of a ray in one direction. -/
def raySize (W : Window) (g : 𝓢(V, ℂ)) (σ : V) : ℝ≥0∞ := ∫⁻ E, ‖ray W g σ E‖ₑ ^ 2

lemma measurable_raySize (W : Window) (g : 𝓢(V, ℂ)) :
    Measurable fun σ : Direction V => raySize W g σ := (measurable_ray_sq W g).lintegral_prod_right'

lemma measurable_raySize_deriv (W : Window) (h : 𝓢(V, ℂ)) :
    Measurable fun σ : Direction V => raySize W (∂_{(σ : V)} h : 𝓢(V, ℂ)) σ :=
  (measurable_ray_deriv_sq W h).lintegral_prod_right'

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The second derivative of a ray in the energy. -/
lemma lintegral_second_le (W : Window) (h : 𝓢(V, ℂ)) (σ : V) :
    ∫⁻ E, ‖derivCLM ℝ ℂ (derivCLM ℝ ℂ (ray W h σ)) E‖ₑ ^ 2 ≤
      4 * (raySize W.slope.slope h σ + raySize W.slope.half (∂_{σ} h : 𝓢(V, ℂ)) σ +
        (raySize W.half.slope (∂_{σ} h : 𝓢(V, ℂ)) σ +
          raySize W.half.half (∂_{σ} (∂_{σ} h : 𝓢(V, ℂ)) : 𝓢(V, ℂ)) σ)) := by
  have hm : ∀ (W : Window) (g : 𝓢(V, ℂ)), Measurable fun E => ‖ray W g σ E‖ₑ ^ 2 :=
    fun W g => (ray W g σ).continuous.measurable.eNorm.pow_const 2
  have hsecond : derivCLM ℝ ℂ (derivCLM ℝ ℂ (ray W h σ)) =
      ray W.slope.slope h σ + ray W.slope.half (∂_{σ} h : 𝓢(V, ℂ)) σ +
        (ray W.half.slope (∂_{σ} h : 𝓢(V, ℂ)) σ +
          ray W.half.half (∂_{σ} (∂_{σ} h : 𝓢(V, ℂ)) : 𝓢(V, ℂ)) σ) := by
    rw [deriv_ray, map_add, deriv_ray, deriv_ray]
  unfold raySize
  rw [← lintegral_add_four (hm _ _) (hm _ _) (hm _ _), ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun E => ?_
  rw [hsecond]
  simp only [add_apply, enorm_sq_eq]
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (norm_sq_add_four_le _ _ _ _)

/-- **A wave near the centre passes it at about the time zero.** The share at the times `|s| ≥ a`
falls off like `1/a⁴` in the chance, so like `1/a²` in the wave. -/
theorem exists_ray_tail [Nontrivial V] (W : Window) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (u : 𝓢(V, ℂ)) {a : ℝ}, 0 < a →
      ∫⁻ σ : Direction V, ∫⁻ s in {s | a ≤ |s|},
          ‖𝓕 (ray W (𝓕 (nearby u) : 𝓢(V, ℂ)) (σ : V)) s‖ₑ ^ 2 ∂volume
        ∂directions V ≤ ENNReal.ofReal (C * (a ^ 4)⁻¹) * size volume u := by
  obtain ⟨K₁, hK₁, h₁⟩ := lintegral_ray_sum_le (V := V) W.slope.slope
  obtain ⟨K₂, hK₂, h₂⟩ := lintegral_ray_sum_le (V := V) W.slope.half
  obtain ⟨K₃, hK₃, h₃⟩ := lintegral_ray_sum_le (V := V) W.half.slope
  obtain ⟨K₄, hK₄, h₄⟩ := lintegral_ray_sum_le (V := V) W.half.half
  set d : ℝ≥0∞ := (Module.finrank ℝ V : ℝ≥0∞) with hd
  set T : ℝ≥0∞ := ENNReal.ofReal (twice ^ 2)
  set Q : ℝ≥0∞ := 4 * (K₁ * (1 ^ 2 * T) + K₂ * (d ^ 2 * T) + (K₃ * (d ^ 2 * T) +
    K₄ * ((d * d) ^ 2 * T))) with hQ
  have hdt : d ≠ ⊤ := ENNReal.natCast_ne_top _
  have hQt : Q ≠ ⊤ := by
    have hT : T ≠ ⊤ := ENNReal.ofReal_ne_top
    simp only [hQ]
    finiteness
  refine ⟨Q.toReal, ENNReal.toReal_nonneg, fun u a ha => ?_⟩
  set h : 𝓢(V, ℂ) := 𝓕 (nearby u) with hh
  obtain ⟨b₀, b₁, b₂⟩ := size_derivs u
  rw [← hh] at b₀ b₁ b₂
  have hσ : ∀ σ : Direction V, ‖(σ : V)‖ = 1 := fun σ => by simp
  have e₁ := h₁ (ι := Unit) (fun _ => h) (fun _ => h) (fun σ x => by simp) _ fun _ => b₀
  have e₂ := h₂ (fun j => (∂_{axis V j} h : 𝓢(V, ℂ))) (fun σ => (∂_{σ} h : 𝓢(V, ℂ)))
    (fun σ x => norm_lineDeriv_le (hσ σ) h x) _ b₁
  have e₃ := h₃ (fun j => (∂_{axis V j} h : 𝓢(V, ℂ))) (fun σ => (∂_{σ} h : 𝓢(V, ℂ)))
    (fun σ x => norm_lineDeriv_le (hσ σ) h x) _ b₁
  have e₄ := h₄ (fun i : _ × _ => (∂_{axis V i.1} (∂_{axis V i.2} h : 𝓢(V, ℂ)) : 𝓢(V, ℂ)))
    (fun σ => (∂_{σ} (∂_{σ} h : 𝓢(V, ℂ)) : 𝓢(V, ℂ))) (fun σ x => norm_lineDeriv₂_le (hσ σ) h x) _
    fun i => b₂ i.1 i.2
  simp only [Fintype.card_unit, Fintype.card_fin, Fintype.card_prod, Nat.cast_one,
    Nat.cast_mul] at e₁ e₂ e₃ e₄
  have key : ∫⁻ σ : Direction V, ∫⁻ E, ‖derivCLM ℝ ℂ (derivCLM ℝ ℂ (ray W h σ)) E‖ₑ ^ 2 ∂volume
      ∂directions V ≤ Q * size volume u := by
    calc ∫⁻ σ : Direction V, ∫⁻ E, ‖derivCLM ℝ ℂ (derivCLM ℝ ℂ (ray W h σ)) E‖ₑ ^ 2 ∂volume
          ∂directions V
        ≤ ∫⁻ σ : Direction V, 4 * (raySize W.slope.slope h σ +
            raySize W.slope.half (∂_{(σ : V)} h : 𝓢(V, ℂ)) σ +
            (raySize W.half.slope (∂_{(σ : V)} h : 𝓢(V, ℂ)) σ +
              raySize W.half.half (∂_{(σ : V)} (∂_{(σ : V)} h : 𝓢(V, ℂ)) : 𝓢(V, ℂ)) σ))
            ∂directions V := lintegral_mono fun σ => lintegral_second_le W h σ
      _ ≤ 4 * (K₁ * (1 ^ 2 * (T * size volume u)) + K₂ * (d ^ 2 * (T * size volume u)) +
            (K₃ * (d ^ 2 * (T * size volume u)) + K₄ * ((d * d) ^ 2 * (T * size volume u)))) := by
          rw [lintegral_const_mul' _ _ (by simp),
            lintegral_add_four (measurable_raySize _ _) (measurable_raySize_deriv _ _)
              (measurable_raySize_deriv _ _)]
          exact mul_le_mul_right (add_le_add (add_le_add e₁ e₂) (add_le_add e₃ e₄)) _
      _ = _ := by rw [hQ]; ring
  calc ∫⁻ σ : Direction V, ∫⁻ s in {s | a ≤ |s|}, ‖𝓕 (ray W h σ) s‖ₑ ^ 2 ∂volume ∂directions V
      ≤ ∫⁻ σ : Direction V, ENNReal.ofReal ((a ^ 4)⁻¹) *
          ∫⁻ E, ‖derivCLM ℝ ℂ (derivCLM ℝ ℂ (ray W h σ)) E‖ₑ ^ 2 ∂volume ∂directions V :=
        lintegral_mono fun σ => lintegral_fourier_tail _ ha
    _ = ENNReal.ofReal ((a ^ 4)⁻¹) * ∫⁻ σ : Direction V,
          ∫⁻ E, ‖derivCLM ℝ ℂ (derivCLM ℝ ℂ (ray W h σ)) E‖ₑ ^ 2 ∂volume ∂directions V :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((a ^ 4)⁻¹) * (Q * size volume u) := by gcongr
    _ = _ := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hQt]
        ring

/-! ### A wave as a function of direction and time -/

variable (V) in
/-- The functions of a direction and a time. -/
abbrev Passing := Lp ℂ 2 ((directions V).prod (volume : Measure ℝ))

/-- The transform of a ray, as a function of both variables. -/
def pass (W : Window) (h : 𝓢(V, ℂ)) (z : Direction V × ℝ) : ℂ := 𝓕 (ray W h z.1) z.2

lemma stronglyMeasurable_pass (W : Window) (h : 𝓢(V, ℂ)) : StronglyMeasurable (pass W h) := by
  have h1 : pass W h = fun z : Direction V × ℝ =>
      ∫ E : ℝ, Complex.exp ((-2 * Real.pi * (E * z.2) : ℝ) * Complex.I) •
        (W.c E • h (√E • (z.1 : V))) := by
    funext z
    rw [pass, fourier_coe, Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun E => ?_)
    simp only [RCLike.inner_apply, conj_trivial, ray_apply]
    congr 3
    push_cast
    ring
  rw [h1]
  refine StronglyMeasurable.integral_prod_right' (f := fun p : (Direction V × ℝ) × ℝ =>
    Complex.exp ((-2 * Real.pi * (p.2 * p.1.2) : ℝ) * Complex.I) •
      (W.c p.2 • h (√p.2 • (p.1.1 : V)))) ?_
  refine Measurable.stronglyMeasurable ?_
  have h2 : Measurable fun p : (Direction V × ℝ) × ℝ => W.c p.2 • h (√p.2 • (p.1.1 : V)) :=
    (W.smooth.continuous.measurable.comp measurable_snd).smul (h.continuous.measurable.comp
      (measurable_ray_point.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  have h3 : Measurable fun p : (Direction V × ℝ) × ℝ =>
      Complex.exp ((-2 * Real.pi * (p.2 * p.1.2) : ℝ) * Complex.I) := by fun_prop
  exact h3.smul h2

lemma size_pass (W : Window) (h : 𝓢(V, ℂ)) : size ((directions V).prod volume) (pass W h) =
    ∫⁻ σ : Direction V, ∫⁻ E, ‖ray W h σ E‖ₑ ^ 2 ∂volume ∂directions V := by
  rw [size, lintegral_prod _ ((stronglyMeasurable_pass W h).measurable.eNorm.pow_const
    2).aemeasurable]
  exact lintegral_congr fun σ => lintegral_fourier (ray W h σ)

variable (V) in
/-- The shift of the time by `a`, as a map of directions and times. -/
def later (a : ℝ) : Direction V × ℝ ≃ᵐ Direction V × ℝ :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (MeasurableEquiv.addRight (-a))

variable (V) in
lemma measurePreserving_later (a : ℝ) : MeasurePreserving (later V a)
    ((directions V).prod volume) ((directions V).prod volume) :=
  (MeasurePreserving.id _).prod (measurePreserving_add_right volume (-a))

variable (V) in
/-- A wave seen at a later time. -/
def wait (a : ℝ) : Passing V ≃ₗᵢ[ℂ] Passing V := transport _ (measurePreserving_later V a)

lemma wait_ae (a : ℝ) (f : Passing V) :
    wait V a f =ᵐ[(directions V).prod volume] fun z => f (z.1, z.2 + a) := by
  filter_upwards [transport_ae _ (measurePreserving_later V a) f] with z h
  rw [wait, h]
  congr 1
  change ((z.1, z.2 + - -a) : Direction V × ℝ) = _
  rw [neg_neg]

/-- A wave vector's phase on a smooth wave. -/
def phaseSmooth (θ : ℝ) (h : 𝓢(V, ℂ)) : 𝓢(V, ℂ) := smulLeftCLM ℂ (phase θ) h

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma phase_growth (θ : ℝ) : (phase θ : V → ℂ).HasTemperateGrowth := by
  have h1 : (fun ξ : V => -(θ * ‖ξ‖ ^ 2)).HasTemperateGrowth :=
    ((Function.HasTemperateGrowth.const θ).mul (Function.hasTemperateGrowth_norm_sq (H := V))).neg
  exact Complex.hasTemperateGrowth_exp_mul_I.comp h1

lemma phases_smooth (θ : ℝ) (h : 𝓢(V, ℂ)) :
    phases θ (h.toLp 2) = (phaseSmooth θ h).toLp 2 := times_schwartz _ _ (phase_growth θ) h

variable (V) in
/-- A band of energies: a smooth function `χ` between `0` and `1`, and the window that belongs to
it. -/
structure Energies where
  /-- the window -/
  W : Window
  /-- the share of each energy -/
  χ : ℝ → ℝ
  /-- it is smooth -/
  smooth : ContDiff ℝ ∞ χ
  /-- it is between `0` and `1` -/
  nonneg : ∀ E, 0 ≤ χ E
  /-- it is between `0` and `1` -/
  le_one : ∀ E, χ E ≤ 1
  /-- the window counts the wave vectors -/
  sq_eq : ∀ E, 0 < E → W.c E ^ 2 = χ E ^ 2 * weight V E
  /-- outside the window the share is zero -/
  zero : ∀ E, E ∉ Icc W.p W.q → χ E = 0

namespace Energies

variable (B : Energies V)

/-- The share of each wave vector. -/
def share (ξ : V) : ℂ := ((B.χ (‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma continuous_share : Continuous B.share :=
  Complex.continuous_ofReal.comp ((B.smooth.continuous.comp (continuous_norm.pow 2)).pow 2)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma norm_share_le (ξ : V) : ‖B.share ξ‖ ≤ 1 := by
  rw [share, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (B.nonneg _) (B.le_one _)

/-- The map that takes the share of each wave vector. -/
def shares : Wave V →L[ℂ] Wave V :=
  times B.share 1 B.continuous_share.aestronglyMeasurable B.norm_share_le

variable [Nontrivial V]

/-- **The transform keeps the size**, apart from the share of each energy. -/
lemma size_pass_eq (h : 𝓢(V, ℂ)) : size ((directions V).prod volume) (pass B.W h) =
    ∫⁻ x, ENNReal.ofReal (B.χ (‖x‖ ^ 2) ^ 2) * ‖h x‖ₑ ^ 2 := by
  rw [size_pass, ← lintegral_ray B.W B.sq_eq B.smooth.continuous.measurable
    (h.continuous.measurable.eNorm.pow_const 2)]
  refine lintegral_congr fun σ => lintegral_congr fun E => ?_
  rw [enorm_sq_eq, enorm_sq_eq, ray_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    ENNReal.ofReal_mul (sq_nonneg _)]

lemma size_pass_le (h : 𝓢(V, ℂ)) :
    size ((directions V).prod volume) (pass B.W h) ≤ size volume h := by
  rw [size_pass_eq]
  refine lintegral_mono fun x => mul_le_of_le_one_left (zero_le) ?_
  rw [ENNReal.ofReal_le_one]
  exact pow_le_one₀ (B.nonneg _) (B.le_one _)

lemma memLp_pass (h : 𝓢(V, ℂ)) : MemLp (pass B.W h) 2 ((directions V).prod volume) := by
  have h1 := B.size_pass_le h
  rw [size, ← eLpNorm_sq (stronglyMeasurable_pass B.W h).aestronglyMeasurable, size_toLp] at h1
  have h2 := h1.trans_lt ENNReal.ofReal_lt_top
  by_contra h3
  rw [show MemLp (pass B.W h) 2 ((directions V).prod volume) ↔
    eLpNorm (pass B.W h) 2 ((directions V).prod volume) < ⊤ from Iff.rfl, not_lt, top_le_iff] at h3
  rw [h3] at h2
  simp at h2

/-- The transform of a smooth wave. -/
def passSmooth : 𝓢(V, ℂ) →ₗ[ℂ] Passing V where
  toFun h := (B.memLp_pass h).toLp
  map_add' h h' := by
    rw [← MemLp.toLp_add]
    congr 1
    funext z
    change 𝓕 (ray B.W (h + h') z.1) z.2 = 𝓕 (ray B.W h z.1) z.2 + 𝓕 (ray B.W h' z.1) z.2
    rw [ray_add, FourierTransform.fourier_add]
    rfl
  map_smul' c h := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    congr 1
    funext z
    change 𝓕 (ray B.W (c • h) z.1) z.2 = c • 𝓕 (ray B.W h z.1) z.2
    rw [ray_smul, FourierTransform.fourier_smul]
    rfl

lemma norm_passSmooth_sq (h : 𝓢(V, ℂ)) : ENNReal.ofReal (‖B.passSmooth h‖ ^ 2) =
    size ((directions V).prod volume) (pass B.W h) := by
  rw [← size_coe, size, size]
  refine lintegral_congr_ae ?_
  filter_upwards [(B.memLp_pass h).coeFn_toLp] with z hz
  change ‖((B.memLp_pass h).toLp : Passing V) z‖ₑ ^ 2 = _
  rw [hz]

lemma norm_passSmooth_le (h : 𝓢(V, ℂ)) :
    ‖B.passSmooth h‖ ≤ 1 * ‖toLpCLM ℂ (E := V) ℂ 2 volume h‖ := by
  rw [one_mul]
  have h1 := B.size_pass_le h
  rw [← norm_passSmooth_sq, size_toLp, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

/-- **A wave as a function of its direction and of the time at which it passes the centre.** Here
the wave is given by its wave vectors. -/
def passing : Wave V →L[ℂ] Passing V :=
  B.passSmooth.extendOfNorm (toLpCLM ℂ (E := V) ℂ 2 volume).toLinearMap

lemma passing_smooth (h : 𝓢(V, ℂ)) : B.passing (h.toLp 2) = B.passSmooth h :=
  LinearMap.extendOfNorm_eq (f := B.passSmooth) (e := (toLpCLM ℂ (E := V) ℂ 2 volume).toLinearMap)
    (denseRange_toLpCLM ENNReal.ofNat_ne_top) ⟨1, B.norm_passSmooth_le⟩ h

lemma norm_passing_le (x : Wave V) : ‖B.passing x‖ ≤ ‖x‖ := by
  have := LinearMap.norm_extendOfNorm_apply_le (f := B.passSmooth)
    (e := (toLpCLM ℂ (E := V) ℂ 2 volume).toLinearMap)
    (denseRange_toLpCLM ENNReal.ofNat_ne_top) 1 B.norm_passSmooth_le x
  rwa [one_mul] at this

/-- The size of a wave in this form. -/
lemma inner_passing_self (x : Wave V) : ⟪B.passing x, B.passing x⟫_ℂ = ⟪x, B.shares x⟫_ℂ := by
  refine ShortRange.dense_smooth.induction_on
    (p := fun x => ⟪B.passing x, B.passing x⟫_ℂ = ⟪x, B.shares x⟫_ℂ) x
    (isClosed_eq (B.passing.continuous.inner B.passing.continuous)
      (continuous_id.inner B.shares.continuous)) fun h => ?_
  rw [passing_smooth, inner_self_eq_norm_sq_to_K, shares, inner_times_right]
  have h1 := B.norm_passSmooth_sq h
  rw [size_pass_eq] at h1
  have h2 : ∫⁻ x, ENNReal.ofReal (B.χ (‖x‖ ^ 2) ^ 2) * ‖h x‖ₑ ^ 2 =
      ENNReal.ofReal (∫ x, B.χ (‖x‖ ^ 2) ^ 2 * ‖h x‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal]
    · refine lintegral_congr fun x => ?_
      rw [enorm_sq_eq, ENNReal.ofReal_mul (sq_nonneg _)]
    · have h3 := (memLp_two_iff_integrable_sq_norm h.continuous.aestronglyMeasurable).1
        (h.memLp 2 volume)
      refine h3.mono' (((B.smooth.continuous.comp (continuous_norm.pow 2)).pow 2).mul
        (h.continuous.norm.pow 2)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (B.nonneg _) (B.le_one _))
    · exact Eventually.of_forall fun x => by positivity
  rw [h2, ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
    (integral_nonneg fun x => by positivity)] at h1
  have h4 : ((‖B.passSmooth h‖ : ℂ)) ^ 2 =
      ((∫ x, B.χ (‖x‖ ^ 2) ^ 2 * ‖h x‖ ^ 2 : ℝ) : ℂ) := by rw [← h1]; push_cast; rfl
  refine h4.trans ?_
  rw [← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp 2 volume] with x hx
  rw [hx, share, Complex.conj_mul']
  push_cast
  rfl

/-- **From the directions and times back to the wave.** -/
lemma adjoint_passing (x : Wave V) :
    ContinuousLinearMap.adjoint B.passing (B.passing x) = B.shares x := by
  have key : (ContinuousLinearMap.adjoint B.passing ∘L B.passing).toLinearMap =
      B.shares.toLinearMap := by
    refine (ext_inner_map _ _).1 fun y => ?_
    change ⟪ContinuousLinearMap.adjoint B.passing (B.passing y), y⟫_ℂ = ⟪B.shares y, y⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left, inner_passing_self, shares]
    exact (inner_times _ _ (fun x => Complex.conj_ofReal _) y y).symm
  exact congrArg (fun T : Wave V →ₗ[ℂ] Wave V => T x) key

/-! ### The free motion shifts the time -/

omit [Nontrivial V] in
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma pass_phase (θ : ℝ) (h : 𝓢(V, ℂ)) (z : Direction V × ℝ) :
    pass B.W (phaseSmooth θ h) z = pass B.W h (z.1, z.2 + θ / (2 * Real.pi)) := by
  have hσ : ‖(z.1 : V)‖ = 1 := by simp
  rw [pass, pass, fourier_coe, fourier_coe, Real.fourier_eq', Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun E => ?_)
  simp only [RCLike.inner_apply, conj_trivial, ray_apply, phaseSmooth,
    smulLeftCLM_apply_apply (phase_growth θ)]
  by_cases hE : E ∈ Icc B.W.p B.W.q
  · have hE0 : 0 ≤ E := (B.W.p_pos.trans_le hE.1).le
    rw [phase, norm_smul, hσ, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg E),
      Real.sq_sqrt hE0, smul_comm (B.W.c E), smul_smul, ← Complex.exp_add]
    congr 2
    have := Real.pi_ne_zero
    push_cast
    field_simp
    ring
  · rw [B.W.zero E hE, zero_smul, zero_smul, smul_zero, smul_zero]

/-- **The free motion shifts the time at which a wave passes the centre.** -/
theorem passing_phases (θ : ℝ) (x : Wave V) :
    B.passing (phases θ x) = wait V (θ / (2 * Real.pi)) (B.passing x) := by
  refine ShortRange.dense_smooth.induction_on
    (p := fun x => B.passing (phases θ x) = wait V (θ / (2 * Real.pi)) (B.passing x)) x
    (isClosed_eq (B.passing.continuous.comp (phases θ).continuous)
      ((wait V _).continuous.comp B.passing.continuous)) fun h => ?_
  rw [phases_smooth, passing_smooth, passing_smooth]
  refine Lp.ext ?_
  filter_upwards [(B.memLp_pass (phaseSmooth θ h)).coeFn_toLp,
    wait_ae (θ / (2 * Real.pi)) (B.passSmooth h),
    ((measurePreserving_later V (θ / (2 * Real.pi))).symm _).quasiMeasurePreserving.ae
      (B.memLp_pass h).coeFn_toLp] with z h1 h2 h3
  rw [h2]
  refine h1.trans ((B.pass_phase θ h z).trans ?_)
  have e : (later V (θ / (2 * Real.pi))).symm z = (z.1, z.2 + θ / (2 * Real.pi)) := by
    change ((z.1, z.2 + - -(θ / (2 * Real.pi))) : Direction V × ℝ) = _
    rw [neg_neg]
  rw [e] at h3
  exact h3.symm

end Energies

/-! ### The two parts of a wave -/

variable (V) in
/-- A set of times, as a map. -/
def during (T : Set ℝ) (hT : MeasurableSet T) : Passing V →L[ℂ] Passing V :=
  mult (fun z => T.indicator (fun _ => 1) z.2) 1
    (((measurable_const.indicator hT).comp measurable_snd).aestronglyMeasurable)
    fun z => by by_cases h : z.2 ∈ T <;> simp [h]

lemma during_ae {T : Set ℝ} (hT : MeasurableSet T) (f : Passing V) :
    during V T hT f =ᵐ[(directions V).prod volume] fun z =>
      T.indicator (fun _ => (1 : ℂ)) z.2 * f z :=
  mult_ae _ _ f

lemma norm_during_le {T : Set ℝ} (hT : MeasurableSet T) (f : Passing V) :
    ‖during V T hT f‖ ≤ ‖f‖ := (norm_mult_apply_le _ _ f).trans_eq (one_mul _)

lemma inner_during {T : Set ℝ} (hT : MeasurableSet T) (f g : Passing V) :
    ⟪during V T hT f, g⟫_ℂ = ⟪f, during V T hT g⟫_ℂ :=
  inner_mult _ _ (fun z => by by_cases h : z.2 ∈ T <;> simp [h]) f g

/-- What is left at the times of `T`. -/
lemma norm_during_sq {T : Set ℝ} (hT : MeasurableSet T) (f : Passing V) :
    ENNReal.ofReal (‖during V T hT f‖ ^ 2) =
      ∫⁻ z in univ ×ˢ T, ‖f z‖ₑ ^ 2 ∂(directions V).prod volume := by
  rw [← size_coe, size, ← lintegral_indicator (MeasurableSet.univ.prod hT)]
  refine lintegral_congr_ae ?_
  filter_upwards [during_ae hT f] with z hz
  rw [hz]
  by_cases h : z.2 ∈ T
  · rw [indicator_of_mem h, one_mul, indicator_of_mem (show z ∈ univ ×ˢ T from ⟨trivial, h⟩)]
  · rw [indicator_of_notMem h, zero_mul, indicator_of_notMem fun hh : z ∈ univ ×ˢ T => h hh.2]
    simp

/-- A shifted wave at the times of `T` is the wave at the shifted times. -/
lemma norm_during_wait {T T' : Set ℝ} (hT : MeasurableSet T) (hT' : MeasurableSet T') {a : ℝ}
    (h : ∀ s ∈ T, s + a ∈ T') (f : Passing V) :
    ‖during V T hT (wait V a f)‖ ≤ ‖during V T' hT' f‖ := by
  have h1 : during V T hT (wait V a f) =
      during V T hT (wait V a (during V T' hT' f)) := by
    refine Lp.ext ?_
    filter_upwards [during_ae hT (wait V a f),
      during_ae hT (wait V a (during V T' hT' f)), wait_ae a f,
      wait_ae a (during V T' hT' f),
      ((measurePreserving_later V a).symm _).quasiMeasurePreserving.ae
        (during_ae hT' f)] with z h1 h2 h3 h4 h5
    have e : (later V a).symm z = (z.1, z.2 + a) := by
      change ((z.1, z.2 + - -a) : Direction V × ℝ) = _
      rw [neg_neg]
    rw [e] at h5
    rw [h1, h2, h3, h4, h5]
    by_cases hz : z.2 ∈ T
    · rw [indicator_of_mem (h _ hz), one_mul]
    · rw [indicator_of_notMem hz, zero_mul, zero_mul]
  rw [h1]
  exact (norm_during_le hT _).trans_eq (LinearIsometryEquiv.norm_map _ _)

lemma tendsto_during_Ioi (f : Passing V) :
    Tendsto (fun a : ℝ => ‖during V (Ioi a) measurableSet_Ioi f‖) atTop (𝓝 0) := by
  have hf : Measurable fun z => ‖f z‖ₑ ^ 2 := (Lp.stronglyMeasurable f).measurable.eNorm.pow_const 2
  have h1 : Tendsto (fun a : ℝ => ∫⁻ z, (univ ×ˢ Ioi a).indicator (fun z => ‖f z‖ₑ ^ 2) z
      ∂(directions V).prod volume) atTop
        (𝓝 (∫⁻ _ : Direction V × ℝ, 0 ∂(directions V).prod volume)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun z => ‖f z‖ₑ ^ 2)
      (Eventually.of_forall fun a => hf.indicator (MeasurableSet.univ.prod measurableSet_Ioi))
      (Eventually.of_forall fun a => Eventually.of_forall fun z => indicator_le_self _ _ _) ?_
      (Eventually.of_forall fun z => ?_)
    · have := size_coe f
      rw [size] at this
      rw [this]
      exact ENNReal.ofReal_ne_top
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop z.2] with a ha
      rw [indicator_of_notMem fun h : z ∈ univ ×ˢ Ioi a => absurd h.2 (not_lt.2 ha)]
  rw [lintegral_zero] at h1
  have h2 : Tendsto (fun a : ℝ => ENNReal.ofReal (‖during V (Ioi a) measurableSet_Ioi f‖ ^ 2)) atTop
      (𝓝 0) := by
    refine h1.congr fun a => ?_
    rw [norm_during_sq, lintegral_indicator (MeasurableSet.univ.prod measurableSet_Ioi)]
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  have h4 : Tendsto (fun a : ℝ => ‖during V (Ioi a) measurableSet_Ioi f‖ ^ 2) atTop (𝓝 0) :=
    h3.congr fun a => ENNReal.toReal_ofReal (sq_nonneg _)
  have h5 := h4.sqrt
  rw [Real.sqrt_zero] at h5
  exact h5.congr fun a => Real.sqrt_sq (norm_nonneg _)

/-- There is no time before all others. -/
lemma tendsto_during_Iic (f : Passing V) :
    Tendsto (fun a : ℝ => ‖during V (Iic (-a)) measurableSet_Iic f‖) atTop (𝓝 0) := by
  have hf : Measurable fun z => ‖f z‖ₑ ^ 2 := (Lp.stronglyMeasurable f).measurable.eNorm.pow_const 2
  have h1 : Tendsto (fun a : ℝ => ∫⁻ z, (univ ×ˢ Iic (-a)).indicator (fun z => ‖f z‖ₑ ^ 2) z
      ∂(directions V).prod volume) atTop
        (𝓝 (∫⁻ _ : Direction V × ℝ, 0 ∂(directions V).prod volume)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun z => ‖f z‖ₑ ^ 2)
      (Eventually.of_forall fun a => hf.indicator (MeasurableSet.univ.prod measurableSet_Iic))
      (Eventually.of_forall fun a => Eventually.of_forall fun z => indicator_le_self _ _ _) ?_
      (Eventually.of_forall fun z => ?_)
    · have := size_coe f
      rw [size] at this
      rw [this]
      exact ENNReal.ofReal_ne_top
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (-z.2)] with a ha
      rw [indicator_of_notMem fun h : z ∈ univ ×ˢ Iic (-a) =>
        absurd (mem_Iic.1 h.2) (not_le.2 (by linarith))]
  rw [lintegral_zero] at h1
  have h2 : Tendsto (fun a : ℝ => ENNReal.ofReal (‖during V (Iic (-a)) measurableSet_Iic f‖ ^ 2))
      atTop (𝓝 0) := by
    refine h1.congr fun a => ?_
    rw [norm_during_sq, lintegral_indicator (MeasurableSet.univ.prod measurableSet_Iic)]
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  have h4 : Tendsto (fun a : ℝ => ‖during V (Iic (-a)) measurableSet_Iic f‖ ^ 2) atTop (𝓝 0) :=
    h3.congr fun a => ENNReal.toReal_ofReal (sq_nonneg _)
  have h5 := h4.sqrt
  rw [Real.sqrt_zero] at h5
  exact h5.congr fun a => Real.sqrt_sq (norm_nonneg _)

namespace Energies

variable [Nontrivial V] (B : Energies V)

/-- The part of a wave that passes the centre at the times `-s` with `s` in `T`. -/
def part (T : Set ℝ) (hT : MeasurableSet T) : Wave V →L[ℂ] Wave V :=
  (Lp.fourierTransformₗᵢ V ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    ContinuousLinearMap.adjoint B.passing ∘L during V T hT ∘L B.passing ∘L
      (Lp.fourierTransformₗᵢ V ℂ).toContinuousLinearEquiv.toContinuousLinearMap

lemma part_apply {T : Set ℝ} (hT : MeasurableSet T) (x : Wave V) : B.part T hT x =
    𝓕⁻ (ContinuousLinearMap.adjoint B.passing (during V T hT (B.passing (𝓕 x)))) := rfl

lemma inner_part {T : Set ℝ} (hT : MeasurableSet T) (x y : Wave V) :
    ⟪B.part T hT x, y⟫_ℂ = ⟪during V T hT (B.passing (𝓕 x)), B.passing (𝓕 y)⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, ← Lp.inner_fourier_eq, part_apply]
  congr 1
  exact (Lp.fourierTransformₗᵢ V ℂ).apply_symm_apply _

lemma inner_part_comm {T : Set ℝ} (hT : MeasurableSet T) (x y : Wave V) :
    ⟪B.part T hT x, y⟫_ℂ = ⟪x, B.part T hT y⟫_ℂ := by
  rw [inner_part, inner_during, ← inner_conj_symm x, inner_part, inner_conj_symm]

lemma norm_part_le {T : Set ℝ} (hT : MeasurableSet T) (x : Wave V) :
    ‖B.part T hT x‖ ≤ ‖during V T hT (B.passing (𝓕 x))‖ := by
  rw [part_apply]
  refine ((Lp.fourierTransformₗᵢ V ℂ).symm.norm_map _).trans_le ?_
  have h1 : ‖ContinuousLinearMap.adjoint B.passing‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]; exact B.norm_passing_le x
  exact (ContinuousLinearMap.le_of_opNorm_le _ h1 _).trans_eq (one_mul _)

/-- The part of a wave that has passed the centre and moves out. -/
def outgoing : Wave V →L[ℂ] Wave V := B.part (Iic 0) measurableSet_Iic

/-- The part that still moves in. -/
def incoming : Wave V →L[ℂ] Wave V := B.part (Ioi 0) measurableSet_Ioi

/-- **Together they make up the wave**, apart from the share of each energy. -/
theorem outgoing_add_incoming (x : Wave V) :
    B.outgoing x + B.incoming x = 𝓕⁻ (B.shares (𝓕 x)) := by
  rw [outgoing, incoming, part_apply, part_apply, ← FourierTransform.fourierInv_add, ← map_add]
  congr 1
  have h1 : during V (Iic 0) measurableSet_Iic (B.passing (𝓕 x)) +
      during V (Ioi 0) measurableSet_Ioi (B.passing (𝓕 x)) = B.passing (𝓕 x) := by
    refine Lp.ext ?_
    filter_upwards [during_ae measurableSet_Iic (B.passing (𝓕 x)),
      during_ae measurableSet_Ioi (B.passing (𝓕 x)),
      Lp.coeFn_add (during V (Iic 0) measurableSet_Iic (B.passing (𝓕 x)))
        (during V (Ioi 0) measurableSet_Ioi (B.passing (𝓕 x)))] with z h1 h2 h3
    rw [h3, Pi.add_apply, h1, h2, ← add_mul]
    rcases le_or_gt z.2 0 with h | h
    · simp [h]
    · simp [h]
  rw [h1, adjoint_passing]

/-- What a wave near the centre has at long times. -/
lemma exists_tail : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : 𝓢(V, ℂ)) {a : ℝ}, 0 < a → ∀ {T : Set ℝ}
    (hT : MeasurableSet T), (∀ s ∈ T, a ≤ |s|) →
      ‖during V T hT (B.passing (𝓕 (nearMap (u.toLp 2))))‖ ≤
        C * (a ^ 2)⁻¹ * ‖(u.toLp 2 : Wave V)‖ := by
  obtain ⟨C, hC, h⟩ := exists_ray_tail (V := V) B.W
  refine ⟨√C, Real.sqrt_nonneg _, fun u a ha T hT hTa => ?_⟩
  rw [nearMap_smooth, toLp_fourier_eq, passing_smooth]
  have h1 : ENNReal.ofReal (‖during V T hT (B.passSmooth (𝓕 (nearby u)))‖ ^ 2) ≤
      ENNReal.ofReal (C * (a ^ 4)⁻¹ * ‖(u.toLp 2 : Wave V)‖ ^ 2) := by
    rw [norm_during_sq, ENNReal.ofReal_mul (by positivity), ← size_toLp]
    refine le_trans ?_ (h u ha)
    have h2 : ∫⁻ z in univ ×ˢ T, ‖(B.passSmooth (𝓕 (nearby u)) : Passing V) z‖ₑ ^ 2
        ∂(directions V).prod volume =
        ∫⁻ z in univ ×ˢ T, ‖pass B.W (𝓕 (nearby u)) z‖ₑ ^ 2 ∂(directions V).prod volume := by
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [(B.memLp_pass (𝓕 (nearby u))).coeFn_toLp] with z hz
      exact congrArg (fun y => ‖y‖ₑ ^ 2) hz
    rw [h2, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _
      ((stronglyMeasurable_pass B.W _).measurable.eNorm.pow_const 2).aemeasurable]
    exact lintegral_mono fun σ => lintegral_mono_set fun s hs => hTa s hs
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  refine le_of_sq_le_sq (h1.trans (le_of_eq ?_)) (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hC, inv_pow, ← pow_mul]

omit [Nontrivial V] in
lemma inner_nearMap (x y : Wave V) : ⟪nearMap x, y⟫_ℂ = ⟪x, nearMap y⟫_ℂ :=
  inner_times _ _ (fun _ => Complex.conj_ofReal _) x y

/-- A part of a wave near the centre after the free motion. -/
lemma norm_near_part_le {C a : ℝ} {T : Set ℝ} (hT : MeasurableSet T) {θ : ℝ}
    (h : ∀ u : 𝓢(V, ℂ), ‖during V T hT (B.passing (𝓕 (drift (-θ) (nearMap (u.toLp 2)))))‖ ≤
        C * (a ^ 2)⁻¹ * ‖(u.toLp 2 : Wave V)‖) (hC : 0 ≤ C) (x : Wave V) :
    ‖nearMap (drift θ (B.part T hT x))‖ ≤ C * (a ^ 2)⁻¹ * ‖x‖ := by
  have h0 : ∀ z y : Wave V, ⟪z, drift θ y⟫_ℂ = ⟪drift (-θ) z, y⟫_ℂ := fun z y => by
    have e2 : ∀ z : Wave V, drift 0 z = z := fun z => by
      have e := drift_add 0 0 z
      rw [add_zero] at e
      exact ((drift 0).injective e).symm
    have e3 := (drift θ).inner_map_map (drift (-θ) z) y
    rw [← drift_add, add_neg_cancel, e2] at e3
    exact e3
  have h1 : ∀ z : Wave V, ⟪z, nearMap (drift θ (B.part T hT x))⟫_ℂ =
      ⟪during V T hT (B.passing (𝓕 (drift (-θ) (nearMap z)))), B.passing (𝓕 x)⟫_ℂ := fun z => by
    rw [← inner_nearMap, h0, ← inner_part_comm, inner_part]
  refine ShortRange.norm_le_of_smooth (by positivity) fun u => ?_
  rw [h1]
  refine (norm_inner_le_norm _ _).trans ?_
  refine (mul_le_mul (h u) ((B.norm_passing_le _).trans_eq (Lp.norm_fourier_eq x)) (norm_nonneg _)
    (by positivity)).trans (le_of_eq ?_)
  ring

/-- **The share of an outgoing wave near the centre falls off like `1/θ²`**, and so does that of an
incoming wave before. -/
theorem exists_near_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : ℝ, 0 < θ → ∀ x : Wave V,
    ‖nearMap (drift θ (B.outgoing x))‖ ≤ C * (θ ^ 2)⁻¹ * ‖x‖ ∧
      ‖nearMap (drift (-θ) (B.incoming x))‖ ≤ C * (θ ^ 2)⁻¹ * ‖x‖ := by
  obtain ⟨C, hC, h⟩ := B.exists_tail
  have hpi := Real.pi_pos
  refine ⟨C * (2 * Real.pi) ^ 2, by positivity, fun θ hθ x => ?_⟩
  have e : C * (2 * Real.pi) ^ 2 * (θ ^ 2)⁻¹ = C * ((θ / (2 * Real.pi)) ^ 2)⁻¹ := by
    rw [div_pow, inv_div]; ring
  have ha : 0 < θ / (2 * Real.pi) := by positivity
  rw [e]
  constructor
  · refine B.norm_near_part_le measurableSet_Iic (fun u => ?_) hC x
    rw [fourier_drift, passing_phases]
    refine (norm_during_wait measurableSet_Iic (T' := Iic (-(θ / (2 * Real.pi)))) measurableSet_Iic
      (fun s hs => ?_) _).trans (h u ha measurableSet_Iic fun s hs => ?_)
    · rw [mem_Iic] at hs ⊢
      rw [neg_div]; linarith
    · rw [mem_Iic] at hs
      rw [abs_of_nonpos (by linarith)]; linarith
  · refine B.norm_near_part_le measurableSet_Ioi (fun u => ?_) hC x
    rw [neg_neg, fourier_drift, passing_phases]
    refine (norm_during_wait measurableSet_Ioi (T' := Ioi (θ / (2 * Real.pi))) measurableSet_Ioi
      (fun s hs => ?_) _).trans (h u ha measurableSet_Ioi fun s hs => ?_)
    · rw [mem_Ioi] at hs ⊢; linarith
    · rw [mem_Ioi] at hs
      rw [abs_of_pos (by linarith)]; exact hs.le

/-- **After a long time nothing moves in.** -/
theorem tendsto_incoming (x : Wave V) :
    Tendsto (fun θ => B.incoming (drift θ x)) atTop (𝓝 0) := by
  have h1 := (tendsto_during_Ioi (B.passing (𝓕 x))).comp
    (tendsto_id.atTop_div_const (show (0 : ℝ) < 2 * Real.pi by positivity))
  refine squeeze_zero_norm (fun θ => ?_) h1
  refine (B.norm_part_le _ _).trans ?_
  rw [fourier_drift, passing_phases]
  exact norm_during_wait measurableSet_Ioi measurableSet_Ioi
    (fun s hs => by rw [mem_Ioi] at hs ⊢; simp only [id_eq]; linarith) _

/-- A long time ago nothing moved out. -/
theorem tendsto_outgoing (x : Wave V) :
    Tendsto (fun θ => B.outgoing (drift (-θ) x)) atTop (𝓝 0) := by
  have h1 := (tendsto_during_Iic (B.passing (𝓕 x))).comp
    (tendsto_id.atTop_div_const (show (0 : ℝ) < 2 * Real.pi by positivity))
  refine squeeze_zero_norm (fun θ => ?_) h1
  refine (B.norm_part_le _ _).trans ?_
  rw [fourier_drift, passing_phases]
  exact norm_during_wait measurableSet_Iic measurableSet_Iic
    (fun s hs => by rw [mem_Iic] at hs ⊢; simp only [id_eq]; rw [neg_div]; linarith) _

end Energies

end

end PhyslibQuantumMechanics.Dynamics.OutgoingWaves
