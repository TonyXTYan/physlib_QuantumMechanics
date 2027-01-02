/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.OutgoingWaves
import PhyslibQuantumMechanics.Dynamics.StrongCollision
import PhyslibQuantumMechanics.Dynamics.PairMotion
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Two atoms with a strong force are bound or fly apart

## Overview

`ShortRangeForce` shows that two atoms fly apart if the force between them is weak. A strong force
can bind them. This file shows that there is no third case, for a force of any strength. Every state
is a bound part and a part that flies apart freely. And atoms that come in freely always go out
freely: a strong force alone doesn't make them stick.

## Key results

* `isLocal_near` : near the centre, a limited range of wave vectors has room for few states only.
* `isSplit` : a force that is at most `K/(1 + r²)` has all that `StrongCollision` asks for.
* `collision`, `force_ae` : the collision of two atoms with a given potential.
* `exists_scattering` : **every free motion before the collision ends as one free motion after it,
  for a potential of any strength that falls off at least like `1/r²`.**
* `exists_add` : **every state is a bound part and a part that flies apart freely.**

## Hypotheses

Any finite dimension except zero, and a measurable potential `U`, over `ħ`, with
`|U x| ≤ c/(1 + |x|²)` for some number `c`, however large. So the potential is bounded: a repulsive
core may be as high as one likes, but not infinite, and a Coulomb core isn't covered. Only the
relative position of the atoms is treated here.
-/

namespace PhyslibQuantumMechanics.Dynamics.StrongForce

open Filter MeasureTheory Set Metric FourierTransform SchwartzMap EnergyRays FreeWaves
open OutgoingWaves Collision
open scoped Topology ENNReal ContDiff InnerProductSpace ComplexConjugate

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Near the centre there is room for few states -/

/-- The Fourier transform as a map. -/
def toMomentum : Wave V →L[ℂ] Wave V :=
  (Lp.fourierTransformₗᵢ V ℂ).toContinuousLinearEquiv.toContinuousLinearMap

/-- And back. -/
def toPosition : Wave V →L[ℂ] Wave V :=
  (Lp.fourierTransformₗᵢ V ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap

lemma toMomentum_apply (x : Wave V) : toMomentum x = 𝓕 x := rfl

lemma toPosition_apply (x : Wave V) : toPosition x = 𝓕⁻ x := rfl

lemma norm_fourierInv (x : Wave V) : ‖(𝓕⁻ x : Wave V)‖ = ‖x‖ :=
  (Lp.fourierTransformₗᵢ V ℂ).symm.norm_map x

omit [FiniteDimensional ℝ V] in
lemma measurable_near : Measurable (near : V → ℝ) := by
  have h := Complex.continuous_re.comp (near_growth (V := V)).1.continuous
  exact h.measurable

/-- The factor `g` on each wave vector, for a smooth `g`. -/
def filter (g : 𝓢(V, ℂ)) : Wave V →L[ℂ] Wave V :=
  toPosition ∘L times g (SchwartzMap.seminorm ℝ 0 0 g) g.continuous.aestronglyMeasurable
    (fun ξ => norm_le_seminorm ℝ g ξ) ∘L toMomentum

/-- The wave vectors after the filter. -/
lemma fourier_filter (g : 𝓢(V, ℂ)) (x : Wave V) : 𝓕 (filter g x) =
    times g (SchwartzMap.seminorm ℝ 0 0 g) g.continuous.aestronglyMeasurable
      (fun ξ => norm_le_seminorm ℝ g ξ) (𝓕 x) :=
  (Lp.fourierTransformₗᵢ V ℂ).apply_symm_apply _

lemma eq_of_fourier {x y : Wave V} (h : 𝓕 x = 𝓕 y) : x = y :=
  (Lp.fourierTransformₗᵢ V ℂ).injective h

/-- The free motion of a smooth wave. -/
def evolveSmooth (θ : ℝ) (u : 𝓢(V, ℂ)) : 𝓢(V, ℂ) := 𝓕⁻ (phaseSmooth θ (𝓕 u))

lemma drift_smooth (θ : ℝ) (u : 𝓢(V, ℂ)) :
    drift θ (u.toLp 2 : Wave V) = ((evolveSmooth θ u).toLp 2 : Wave V) := by
  refine eq_of_fourier ?_
  rw [fourier_drift, toLp_fourier_eq, phases_smooth, toLp_fourier_eq, evolveSmooth,
    FourierTransform.fourier_fourierInv_eq]

lemma filter_smooth (g u : 𝓢(V, ℂ)) : filter g (u.toLp 2 : Wave V) =
    ((𝓕⁻ (smulLeftCLM ℂ g (𝓕 u)) : 𝓢(V, ℂ)).toLp 2 : Wave V) := by
  refine eq_of_fourier ?_
  rw [fourier_filter, toLp_fourier_eq, toLp_fourier_eq, FourierTransform.fourier_fourierInv_eq]
  exact times_schwartz _ _ g.hasTemperateGrowth (𝓕 u)

/-- The plane wave that reads off the value at `y`. -/
def reader (g : 𝓢(V, ℂ)) (y k : V) : ℂ := conj (PairMotion.plane y k * g k)

lemma memLp_reader (g : 𝓢(V, ℂ)) (y : V) : MemLp (reader g y) 2 (volume : Measure V) := by
  refine (g.memLp 2 volume).of_le ?_ (Eventually.of_forall fun k => ?_)
  · exact (Complex.continuous_conj.comp
      ((PairMotion.continuous_plane y).mul g.continuous)).aestronglyMeasurable
  · rw [reader, RCLike.norm_conj, norm_mul, PairMotion.norm_plane, one_mul]

lemma norm_reader_le (g : 𝓢(V, ℂ)) (y : V) :
    ‖((memLp_reader g y).toLp : Wave V)‖ ≤ ‖(g.toLp 2 : Wave V)‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [(memLp_reader g y).coeFn_toLp, g.coeFn_toLp 2 volume] with k h1 h2
  rw [h1, h2, reader, RCLike.norm_conj, norm_mul, PairMotion.norm_plane, one_mul]

lemma filter_value (g u : 𝓢(V, ℂ)) (y : V) : (𝓕⁻ (smulLeftCLM ℂ g (𝓕 u)) : 𝓢(V, ℂ)) y =
    ⟪((memLp_reader g y).toLp : Wave V), 𝓕 (u.toLp 2 : Wave V)⟫_ℂ := by
  rw [toLp_fourier_eq, L2.inner_def, fourierInv_coe, Real.fourierInv_eq']
  refine integral_congr_ae ?_
  filter_upwards [(memLp_reader g y).coeFn_toLp, (𝓕 u).coeFn_toLp 2 volume] with k h1 h2
  rw [h1, h2, reader, RCLike.inner_apply, Complex.conj_conj,
    smulLeftCLM_apply_apply g.hasTemperateGrowth, smul_eq_mul, smul_eq_mul, PairMotion.plane,
    real_inner_comm]
  ring

/-- What a wave has within the distance `R` of the centre. -/
def within (R : ℝ) (x : Wave V) : ℝ≥0∞ := ∫⁻ y in closedBall 0 R, ‖x y‖ₑ ^ 2

lemma norm_near_sq_le (x : Wave V) {R : ℝ} (hR : 0 ≤ R) : ENNReal.ofReal (‖nearMap x‖ ^ 2) ≤
    within R x + ENNReal.ofReal (((1 + R ^ 2)⁻¹) ^ 2 * ‖x‖ ^ 2) := by
  have hm : Measurable fun y => ‖x y‖ₑ ^ 2 := (Lp.stronglyMeasurable x).measurable.eNorm.pow_const 2
  rw [← size_coe, ENNReal.ofReal_mul (sq_nonneg _), ← size_coe, size, size, within,
    ← lintegral_const_mul _ hm, ← lintegral_indicator measurableSet_closedBall,
    ← lintegral_add_left (hm.indicator measurableSet_closedBall)]
  refine lintegral_mono_ae ?_
  have hn : ∀ y : V, ‖(near y : ℂ)‖ ≤ 1 := fun y => by
    rw [Complex.norm_real, Real.norm_of_nonneg (near_pos y).le]; exact near_le_one y
  filter_upwards [times_ae near_growth.1.continuous.aestronglyMeasurable hn x] with y hy
  have hy' : (nearMap x : Wave V) y = (near y : ℂ) * x y := hy
  rw [hy']
  by_cases h : y ∈ closedBall (0 : V) R
  · rw [indicator_of_mem h]
    refine le_trans ?_ le_self_add
    rw [enorm_sq_eq, enorm_sq_eq, norm_mul]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ 2)
    exact mul_le_of_le_one_left (norm_nonneg _) (hn y)
  · rw [indicator_of_notMem h, zero_add, enorm_sq_eq, enorm_sq_eq,
      ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (near_pos y).le, near_eq]
    have h1 : R ≤ ‖y‖ := by
      rw [mem_closedBall_zero_iff, not_le] at h; exact h.le
    gcongr

/-- Smooth waves are as good as all others when they fade. -/
lemma exists_smooth {x : ℕ → Wave V} (hx : IsFading x) : ∃ u : ℕ → 𝓢(V, ℂ),
    Tendsto (fun j => x j - ((u j).toLp 2 : Wave V)) atTop (𝓝 0) ∧
      IsFading fun j => ((u j).toLp 2 : Wave V) := by
  obtain ⟨M, hM⟩ := hx.bounded
  have hs : ∀ j : ℕ, ∃ u : 𝓢(V, ℂ), ‖x j - (u.toLp 2 : Wave V)‖ ≤ 1 / ((j : ℝ) + 1) := fun j => by
    obtain ⟨u, hu⟩ := (ShortRange.dense_smooth (V := V)).exists_dist_lt (x j)
      (ε := 1 / ((j : ℝ) + 1)) (by positivity)
    exact ⟨u, by rw [dist_eq_norm] at hu; exact hu.le⟩
  choose u hu using hs
  have hd : Tendsto (fun j => x j - ((u j).toLp 2 : Wave V)) atTop (𝓝 0) :=
    squeeze_zero_norm hu tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨u, hd, ⟨M + 1, fun j => ?_⟩, fun f => ?_⟩
  · have h1 : ((u j).toLp 2 : Wave V) = x j - (x j - ((u j).toLp 2 : Wave V)) := by abel
    rw [h1]
    refine (norm_sub_le _ _).trans (add_le_add (hM j) ((hu j).trans ?_))
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  · have h1 := (hx.fade f).sub ((tendsto_const_nhds (x := f)).inner (𝕜 := ℂ) hd)
    rw [inner_zero_right, sub_zero] at h1
    refine h1.congr fun j => ?_
    rw [inner_sub_right, sub_sub_cancel]

lemma within_smooth (R : ℝ) (v : 𝓢(V, ℂ)) :
    within R (v.toLp 2 : Wave V) = ∫⁻ y in closedBall (0 : V) R, ‖v y‖ₑ ^ 2 := by
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [v.coeFn_toLp 2 volume] with y hy
  rw [hy]

/-- Bounded smooth waves that fade at each place fade within each distance. -/
lemma tendsto_within {v : ℕ → 𝓢(V, ℂ)} {S : ℝ} (hv : ∀ j y, ‖v j y‖ ≤ S)
    (h0 : ∀ y, Tendsto (fun j => v j y) atTop (𝓝 0)) (R : ℝ) :
    Tendsto (fun j => within R ((v j).toLp 2 : Wave V)) atTop (𝓝 0) := by
  simp only [within_smooth]
  have h2 := tendsto_lintegral_of_dominated_convergence
    (μ := volume.restrict (closedBall (0 : V) R)) (F := fun j y => ‖v j y‖ₑ ^ 2) (f := fun _ => 0)
    (fun _ => ENNReal.ofReal (S ^ 2))
    (fun j => (v j).continuous.measurable.eNorm.pow_const 2)
    (fun j => Eventually.of_forall fun y => by
      refine (enorm_sq_eq _).trans_le ?_
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hv j y) 2))
    (by
      rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
        rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top.ne))
    (Eventually.of_forall fun y => by
      have h3 := ((h0 y).norm.pow 2)
      rw [norm_zero, zero_pow two_ne_zero] at h3
      have h4 := ENNReal.tendsto_ofReal h3
      rw [ENNReal.ofReal_zero] at h4
      exact h4.congr fun j => (enorm_sq_eq _).symm)
  simpa using h2

/-- Bounded waves that fade within each distance fade near the centre. -/
lemma tendsto_near {w : ℕ → Wave V} {S : ℝ} (hw : ∀ j, ‖w j‖ ≤ S)
    (h0 : ∀ R, Tendsto (fun j => within R (w j)) atTop (𝓝 0)) :
    Tendsto (fun j => nearMap (w j)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  have hfar : Tendsto (fun R : ℝ => ((1 + R ^ 2)⁻¹) ^ 2 * S ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => (1 + R ^ 2)⁻¹) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)).inv_tendsto_atTop
    simpa using (h1.pow 2).mul_const _
  obtain ⟨R, h2, hR⟩ := ((hfar.eventually (gt_mem_nhds (show 0 < ε ^ 2 / 2 by positivity))).and
    (eventually_ge_atTop 0)).exists
  have h3 : ∀ᶠ j in atTop, within R (w j) < ENNReal.ofReal (ε ^ 2 / 2) :=
    (h0 R).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity)))
  filter_upwards [h3] with j h4
  rw [dist_zero_right, norm_norm]
  have h5 := norm_near_sq_le (w j) hR
  have h6 : ENNReal.ofReal (((1 + R ^ 2)⁻¹) ^ 2 * ‖w j‖ ^ 2) ≤ ENNReal.ofReal (ε ^ 2 / 2) := by
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ h2.le)
    gcongr
    exact hw j
  have h7 := h5.trans_lt (ENNReal.add_lt_add_of_lt_of_le ENNReal.ofReal_ne_top h4 h6)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
    ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h7
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h7

/-- The filter on a smooth wave. -/
def smoothed (g u : 𝓢(V, ℂ)) : 𝓢(V, ℂ) := 𝓕⁻ (smulLeftCLM ℂ g (𝓕 u))

lemma filter_toLp (g u : 𝓢(V, ℂ)) :
    filter g (u.toLp 2 : Wave V) = ((smoothed g u).toLp 2 : Wave V) := filter_smooth g u

lemma smoothed_value (g u : 𝓢(V, ℂ)) (y : V) : smoothed g u y =
    ⟪((memLp_reader g y).toLp : Wave V), toMomentum (u.toLp 2 : Wave V)⟫_ℂ := filter_value g u y

lemma norm_smoothed_le (g u : 𝓢(V, ℂ)) (y : V) :
    ‖smoothed g u y‖ ≤ ‖(g.toLp 2 : Wave V)‖ * ‖(u.toLp 2 : Wave V)‖ := by
  rw [smoothed_value]
  refine (norm_inner_le_norm _ _).trans ?_
  exact mul_le_mul (norm_reader_le g y) (Lp.norm_fourier_eq _).le (norm_nonneg _) (norm_nonneg _)

lemma tendsto_smoothed (g : 𝓢(V, ℂ)) {u : ℕ → 𝓢(V, ℂ)}
    (hu : IsFading fun j => ((u j).toLp 2 : Wave V)) (y : V) :
    Tendsto (fun j => smoothed g (u j) y) atTop (𝓝 0) := by
  simp only [smoothed_value]
  exact (hu.map (toMomentum (V := V))).fade _

lemma tendsto_near_of_eq (g : 𝓢(V, ℂ)) {w : ℕ → Wave V} {v : ℕ → 𝓢(V, ℂ)} {M S : ℝ}
    (h : ∀ j, filter g (w j) = ((v j).toLp 2 : Wave V)) (hM : ∀ j, ‖w j‖ ≤ M)
    (hS : ∀ j y, ‖v j y‖ ≤ S) (h0 : ∀ y, Tendsto (fun j => v j y) atTop (𝓝 0)) :
    Tendsto (fun j => nearMap (filter g (w j))) atTop (𝓝 0) := by
  refine tendsto_near (S := ‖filter g‖ * M) (fun j => ?_) fun R => ?_
  · exact ((filter g).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM j) (norm_nonneg _))
  · exact (tendsto_within hS h0 R).congr fun j => by rw [h]

lemma tendsto_near_smooth (g : 𝓢(V, ℂ)) {u : ℕ → 𝓢(V, ℂ)} {w : ℕ → Wave V}
    (hw : ∀ j, w j = ((u j).toLp 2 : Wave V)) (hf : IsFading w) :
    Tendsto (fun j => nearMap (filter g (w j))) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hf.bounded
  have h1 : IsFading fun j => ((u j).toLp 2 : Wave V) := by
    have e : w = fun j => ((u j).toLp 2 : Wave V) := funext hw
    rw [← e]; exact hf
  refine tendsto_near_of_eq g (v := fun j => smoothed g (u j))
    (S := ‖(g.toLp 2 : Wave V)‖ * M) (fun j => ?_) hM (fun j y => ?_)
    (tendsto_smoothed g h1)
  · rw [hw]; exact filter_toLp g (u j)
  · refine (norm_smoothed_le g (u j) y).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← hw]; exact hM j

/-- **Near the centre, a limited range of wave vectors has room for few states only.** So fading
states have less and less there. -/
theorem isLocal_near (g : 𝓢(V, ℂ)) : IsLocal fun x => nearMap (filter g x) := by
  intro x hx
  obtain ⟨u, hd, huf⟩ := exists_smooth hx
  obtain ⟨w, hw⟩ : ∃ w : ℕ → Wave V, ∀ j, w j = ((u j).toLp 2 : Wave V) := ⟨_, fun _ => rfl⟩
  have e : (fun j => ((u j).toLp 2 : Wave V)) = w := funext fun j => (hw j).symm
  have h2 : Tendsto (fun j => x j - w j) atTop (𝓝 0) := by simpa only [hw] using hd
  rw [e] at huf
  have h1 := (tendsto_near_smooth g hw huf).add
    (((nearMap ∘L filter g).continuous.tendsto 0).comp h2)
  rw [map_zero, add_zero] at h1
  refine h1.congr fun j => ?_
  change nearMap (filter g (w j)) + nearMap (filter g (x j - w j)) = nearMap (filter g (x j))
  rw [← map_add, ← map_add, add_sub_cancel]

/-- A map that is as close as one likes to local ones is local. -/
lemma isLocal_of_close {A : Wave V → Wave V} (h : ∀ ε : ℝ, 0 < ε → ∃ A' : Wave V → Wave V,
    IsLocal A' ∧ ∀ x, ‖A x - A' x‖ ≤ ε * ‖x‖) : IsLocal A := by
  intro x hx
  obtain ⟨M, hM⟩ := hx.bounded
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨A', h1, h2⟩ := h (ε / (2 * (M + 1))) (by positivity)
  filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.1 (h1 x hx)).eventually
    (gt_mem_nhds (half_pos hε))] with j h3
  rw [dist_zero_right, norm_norm]
  have h4 : ‖A (x j) - A' (x j)‖ ≤ ε / 2 := by
    refine (h2 (x j)).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [hM j, norm_nonneg (x j)]
  have h5 : A (x j) = (A (x j) - A' (x j)) + A' (x j) := by abel
  rw [h5]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-! ### The mean over time as a factor on each wave vector -/

/-- What the mean over the time leaves of each wave vector. -/
def response (a : ℝ) (ξ : V) : ℂ := (1 + ((a * ‖ξ‖ ^ 2 : ℝ) : ℂ) * Complex.I)⁻¹

lemma re_le_norm_one_add (z : ℝ) : 1 ≤ ‖1 + (z : ℂ) * Complex.I‖ := by
  have := Complex.abs_re_le_norm (1 + (z : ℂ) * Complex.I)
  simpa using this

lemma im_le_norm_one_add (z : ℝ) : |z| ≤ ‖1 + (z : ℂ) * Complex.I‖ := by
  have := Complex.abs_im_le_norm (1 + (z : ℂ) * Complex.I)
  simpa using this

lemma one_add_ne_zero (z : ℝ) : 1 + (z : ℂ) * Complex.I ≠ 0 :=
  norm_pos_iff.1 (one_pos.trans_le (re_le_norm_one_add z))

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma norm_response_le (a : ℝ) (ξ : V) : ‖response a ξ‖ ≤ 1 := by
  rw [response, norm_inv]
  exact inv_le_one_of_one_le₀ (re_le_norm_one_add _)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Low energies stay. -/
lemma le_norm_response {a : ℝ} {ξ : V} (h : |a * ‖ξ‖ ^ 2| ≤ 1) : 1 / 2 ≤ ‖response a ξ‖ := by
  rw [response, norm_inv, one_div]
  refine inv_anti₀ (one_pos.trans_le (re_le_norm_one_add _)) ?_
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, norm_one]
  linarith

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- High energies go. -/
lemma le_norm_one_sub_response {a : ℝ} {ξ : V} (h : 1 ≤ |a * ‖ξ‖ ^ 2|) :
    1 / 2 ≤ ‖1 - response a ξ‖ := by
  set z := a * ‖ξ‖ ^ 2 with hz
  have h0 := one_add_ne_zero z
  have e : 1 - response a ξ = ((z : ℂ) * Complex.I) / (1 + (z : ℂ) * Complex.I) := by
    rw [response, ← hz]
    field_simp
    ring
  rw [e, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    div_le_div_iff₀ two_pos (norm_pos_iff.2 h0), one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, norm_one]
  linarith

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma continuous_response (a : ℝ) : Continuous (response a : V → ℂ) := by
  unfold response
  exact Continuous.inv₀ (by fun_prop) fun ξ => one_add_ne_zero _

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma contDiff_response (a : ℝ) : ContDiff ℝ ∞ (response a : V → ℂ) := by
  unfold response
  refine ContDiff.inv ?_ fun ξ => one_add_ne_zero _
  have h1 : ContDiff ℝ ∞ fun ξ : V => a * ‖ξ‖ ^ 2 := contDiff_const.mul (contDiff_norm_sq ℝ)
  exact contDiff_const.add ((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const)

/-- The factor as a map. -/
def respond (a : ℝ) : Wave V →L[ℂ] Wave V :=
  times (response a) 1 (continuous_response a).aestronglyMeasurable (norm_response_le a)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma integral_response (a : ℝ) (ξ : V) : ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) *
    phase (a * u) ξ = response a ξ := by
  set z := a * ‖ξ‖ ^ 2 with hz
  have h1 : ∀ u : ℝ, (Real.exp (-u) : ℂ) * phase (a * u) ξ =
      Complex.exp (-(1 + (z : ℂ) * Complex.I) * u) := fun u => by
    rw [phase, Complex.ofReal_exp, ← Complex.exp_add, hz]
    congr 1
    push_cast
    ring
  simp only [h1]
  rw [integral_exp_mul_complex_Ioi (by simp) 0, response, ← hz]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [neg_div_neg_eq, one_div]

/-- **The mean over the time takes a share of each wave vector.** -/
lemma fourier_blur (τ δ : ℝ) (x : Wave V) :
    𝓕 (blur (fun t => drift (τ * t)) δ x) = respond (δ * τ) (𝓕 x) := by
  have hc : ∀ x : Wave V, Continuous fun t => drift (τ * t) x := fun x =>
    (continuous_drift x).comp (continuous_const.mul continuous_id)
  have h1 : 𝓕 (blur (fun t => drift (τ * t)) δ x) = blur (fun t => phaseEquiv (τ * t)) δ (𝓕 x) :=
    blur_map (U' := fun t => phaseEquiv (τ * t)) hc toMomentum (fun t x => fourier_drift (τ * t) x)
    δ x
  have hc' : ∀ x : Wave V, Continuous fun t => phaseEquiv (τ * t) x := fun x =>
    (continuous_phases x).comp (continuous_const.mul continuous_id)
  rw [h1]
  refine ext_inner_left ℂ fun y => ?_
  set z := (𝓕 x : Wave V)
  have hi : Integrable (fun ξ => conj (y ξ) * z ξ) (volume : Measure V) := by
    have := L2.integrable_inner (𝕜 := ℂ) y z
    simpa only [RCLike.inner_apply, mul_comm] using this
  have h2 : ⟪y, blur (fun t => phaseEquiv (τ * t)) δ z⟫_ℂ = ∫ u in Ioi (0 : ℝ), ∫ ξ,
      (Real.exp (-u) : ℂ) * phase (δ * τ * u) ξ * (conj (y ξ) * z ξ) := by
    rw [blur]
    refine ((innerSL ℂ y).integral_comp_comm (integrable_blur hc' δ z)).symm.trans ?_
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [innerSL_apply_apply, inner_smul_right]
    have h3 : ⟪y, phaseEquiv (τ * (δ * u)) z⟫_ℂ =
        ∫ ξ, phase (τ * (δ * u)) ξ * (conj (y ξ) * z ξ) :=
      inner_times_right (f := phase (τ * (δ * u))) (M := 1)
        (continuous_phase _).aestronglyMeasurable (fun ξ => (norm_phase _ ξ).le) y z
    rw [h3, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only
    rw [show τ * (δ * u) = δ * τ * u by ring]
    ring
  rw [h2, integral_integral_swap]
  · rw [respond, inner_times_right]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only
    rw [integral_mul_const, integral_response]
  · have h4 := (integrable_weight.norm).mul_prod hi.norm
    refine h4.mono' ?_ (Eventually.of_forall fun q => ?_)
    · have h5 : Continuous fun q : ℝ × V => (Real.exp (-q.1) : ℂ) * phase (δ * τ * q.1) q.2 := by
        unfold phase; fun_prop
      exact h5.aestronglyMeasurable.mul hi.aestronglyMeasurable.comp_snd
    · simp only [Function.uncurry]
      rw [norm_mul, norm_mul, norm_phase, mul_one, Complex.norm_real]

/-- The mean over the time is local near the centre. -/
lemma isLocal_blur {τ δ : ℝ} (hτ : τ ≠ 0) (hδ : δ ≠ 0) :
    IsLocal fun x : Wave V => nearMap (blur (fun t => drift (τ * t)) δ x) := by
  refine isLocal_of_close fun ε hε => ?_
  have ha : 0 < |δ * τ| := abs_pos.2 (mul_ne_zero hδ hτ)
  -- a smooth limit for the wave vectors
  obtain ⟨R, hR, hR0⟩ : ∃ R : ℝ, 1 / (|δ * τ| * R ^ 2) ≤ ε ∧ 0 < R := by
    have h1 : Tendsto (fun R : ℝ => 1 / (|δ * τ| * R ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).const_mul_atTop ha)
    obtain ⟨R, h2, h3⟩ := ((h1.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 0)).exists
    exact ⟨R, h2.le, h3⟩
  let b : ContDiffBump (0 : V) := ⟨R, R + 1, hR0, by linarith⟩
  have hsm : ContDiff ℝ ∞ fun ξ : V => ((b ξ : ℝ) : ℂ) * response (δ * τ) ξ :=
    (Complex.ofRealCLM.contDiff.comp b.contDiff).mul (contDiff_response _)
  have hcs : HasCompactSupport fun ξ : V => ((b ξ : ℝ) : ℂ) * response (δ * τ) ξ := by
    refine HasCompactSupport.mul_right ?_
    exact b.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  let g : 𝓢(V, ℂ) := hcs.toSchwartzMap hsm
  refine ⟨fun x => nearMap (filter g x), isLocal_near g, fun x => ?_⟩
  rw [← map_sub]
  refine (norm_times_apply_le _ _ _).trans ?_
  rw [one_mul]
  have h1 : blur (fun t => drift (τ * t)) δ x - filter g x =
      𝓕⁻ (respond (δ * τ) (𝓕 x) - times g _ g.continuous.aestronglyMeasurable
        (fun ξ => norm_le_seminorm ℝ g ξ) (𝓕 x)) := by
    rw [← fourier_blur]
    change _ = toPosition _
    rw [map_sub]
    congr 1
    exact ((Lp.fourierTransformₗᵢ V ℂ).symm_apply_apply _).symm
  rw [h1, norm_fourierInv, ← Lp.norm_fourier_eq x]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (respond (δ * τ) (𝓕 x)) (times g _
      g.continuous.aestronglyMeasurable (fun ξ => norm_le_seminorm ℝ g ξ) (𝓕 x)),
    times_ae (continuous_response (δ * τ)).aestronglyMeasurable (norm_response_le (δ * τ)) (𝓕 x),
    times_ae g.continuous.aestronglyMeasurable (fun ξ => norm_le_seminorm ℝ g ξ) (𝓕 x)]
    with ξ h2 h3 h4
  rw [h2, Pi.sub_apply, respond, h3, h4, ← sub_mul, norm_mul]
  gcongr
  change ‖response (δ * τ) ξ - ((b ξ : ℝ) : ℂ) * response (δ * τ) ξ‖ ≤ ε
  by_cases h5 : ξ ∈ closedBall (0 : V) R
  · rw [b.one_of_mem_closedBall h5]
    simpa using hε.le
  · have h6 : R < ‖ξ‖ := by rwa [mem_closedBall_zero_iff, not_le] at h5
    have h7 : response (δ * τ) ξ - ((b ξ : ℝ) : ℂ) * response (δ * τ) ξ =
        ((1 - b ξ : ℝ) : ℂ) * response (δ * τ) ξ := by push_cast; ring
    rw [h7, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [b.le_one (x := ξ)])]
    refine (mul_le_of_le_one_left (norm_nonneg _) (by linarith [b.nonneg (x := ξ)])).trans ?_
    refine le_trans ?_ hR
    rw [response, norm_inv, one_div]
    refine inv_anti₀ (by positivity) (le_trans ?_ (im_le_norm_one_add _))
    rw [abs_mul (δ * τ), abs_of_nonneg (sq_nonneg ‖ξ‖)]
    gcongr

/-! ### A band of energies -/

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma contDiffAt_weight {E : ℝ} (hE : 0 < E) : ContDiffAt ℝ ∞ (fun E => √(weight V E)) E := by
  have h1 : ContDiffAt ℝ ∞ (weight V) E :=
    (Real.contDiffAt_rpow_const_of_ne hE.ne').div_const 2
  exact h1.sqrt (weight_pos hE).ne'

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- **There are bands of energies like this**: every energy between `p` and `q` in full. -/
lemma exists_energies {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    ∃ B : Energies V, ∀ E ∈ Icc p q, B.χ E = 1 := by
  let b : ContDiffBump ((p + q) / 2 : ℝ) :=
    ⟨(q - p) / 2 + p / 4, (q - p) / 2 + p / 2, by linarith, by linarith⟩
  have hz : ∀ E, E ∉ Icc (p / 2) (q + p / 2) → b E = 0 := fun E hE => by
    refine b.zero_of_le_dist ?_
    change (q - p) / 2 + p / 2 ≤ dist E ((p + q) / 2)
    rw [Real.dist_eq]
    rw [mem_Icc, not_and_or, not_le, not_le] at hE
    rcases hE with hE | hE
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  let W₀ : Window := ⟨b, p / 2, q + p / 2, b.contDiff, by linarith, hz⟩
  refine ⟨⟨⟨fun E => b E * √(weight V E), p / 2, q + p / 2,
    W₀.contDiff_smul fun _ hE => contDiffAt_weight hE, by linarith,
    fun E hE => by rw [hz E hE, zero_mul]⟩, b, b.contDiff, fun _ => b.nonneg, fun _ => b.le_one,
    fun E hE => ?_, hz⟩, fun E hE => ?_⟩
  · change (b E * √(weight V E)) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (weight_pos hE).le]
  · refine b.one_of_mem_closedBall ?_
    change dist E ((p + q) / 2) ≤ (q - p) / 2 + p / 4
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hE.1, hE.2]

variable [Nontrivial V]

/-- The parts of a wave hold no wave vectors outside the band. -/
lemma exists_filter (B : Energies V) : ∃ g : 𝓢(V, ℂ), ∀ {T : Set ℝ} (hT : MeasurableSet T) x,
    filter g (B.part T hT x) = B.part T hT x := by
  set R := √|B.W.q| + 1
  let b : ContDiffBump (0 : V) := ⟨R, R + 1, by positivity, by linarith⟩
  have hsm : ContDiff ℝ ∞ fun ξ : V => ((b ξ : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hcs : HasCompactSupport fun ξ : V => ((b ξ : ℝ) : ℂ) :=
    b.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  let g : 𝓢(V, ℂ) := hcs.toSchwartzMap hsm
  have hg : ∀ ξ, g ξ = ((b ξ : ℝ) : ℂ) := fun _ => rfl
  refine ⟨g, fun {T} hT x => ?_⟩
  set G : Wave V →L[ℂ] Wave V := times g _ g.continuous.aestronglyMeasurable
    (fun ξ => norm_le_seminorm ℝ g ξ) with hG
  have h1 : ∀ y, B.passing (G y) = B.passing y := fun y => by
    refine ShortRange.dense_smooth.induction_on (p := fun y => B.passing (G y) = B.passing y) y
      (isClosed_eq (B.passing.continuous.comp G.continuous) B.passing.continuous) fun h => ?_
    rw [hG, times_schwartz _ _ g.hasTemperateGrowth, B.passing_smooth, B.passing_smooth]
    have h2 : ∀ σ : Direction V, ray B.W (smulLeftCLM ℂ g h) σ = ray B.W h σ := fun σ => by
      have hσ : ‖(σ : V)‖ = 1 := by simp
      ext E
      rw [ray_apply, ray_apply, smulLeftCLM_apply_apply g.hasTemperateGrowth]
      by_cases hE : E ∈ Icc B.W.p B.W.q
      · have h3 : √E • (σ : V) ∈ closedBall (0 : V) b.rIn := by
          rw [mem_closedBall_zero_iff, norm_smul, hσ, mul_one,
            Real.norm_of_nonneg (Real.sqrt_nonneg E)]
          change √E ≤ √|B.W.q| + 1
          have := Real.sqrt_le_sqrt (hE.2.trans (le_abs_self _))
          linarith
        rw [hg, b.one_of_mem_closedBall h3, Complex.ofReal_one, one_smul]
      · rw [B.W.zero E hE, zero_smul, zero_smul]
    have h4 : pass B.W (smulLeftCLM ℂ g h) = pass B.W h := funext fun z => by
      rw [pass, pass, h2]
    change (B.memLp_pass _).toLp = (B.memLp_pass _).toLp
    simp only [h4]
  have h2 : ∀ f, G (ContinuousLinearMap.adjoint B.passing f) =
      ContinuousLinearMap.adjoint B.passing f := fun f => by
    refine ext_inner_right ℂ fun y => ?_
    have h3 : ⟪G (ContinuousLinearMap.adjoint B.passing f), y⟫_ℂ =
        ⟪ContinuousLinearMap.adjoint B.passing f, G y⟫_ℂ :=
      inner_times _ _ (fun ξ => by rw [hg, Complex.conj_ofReal]) _ y
    rw [h3, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left, h1]
  rw [B.part_apply]
  change 𝓕⁻ (G (𝓕 (𝓕⁻ _ : Wave V))) = _
  have h3 : ∀ f : Wave V, 𝓕 (𝓕⁻ f : Wave V) = f := (Lp.fourierTransformₗᵢ V ℂ).apply_symm_apply
  rw [h3, h2]

omit [Nontrivial V] in
/-- The free motion of a limited range of wave vectors. -/
lemma drift_filter (θ : ℝ) (g : 𝓢(V, ℂ)) (x : Wave V) :
    drift θ (filter g x) = filter (phaseSmooth θ g) x := by
  refine (Lp.fourierTransformₗᵢ V ℂ).injective ?_
  change 𝓕 (drift θ (filter g x)) = 𝓕 (filter (phaseSmooth θ g) x)
  rw [fourier_drift, fourier_filter, fourier_filter]
  refine Lp.ext ?_
  filter_upwards [phases_ae θ (times g _ g.continuous.aestronglyMeasurable
      (fun ξ => norm_le_seminorm ℝ g ξ) (𝓕 x)),
    times_ae g.continuous.aestronglyMeasurable (fun ξ => norm_le_seminorm ℝ g ξ) (𝓕 x),
    times_ae (phaseSmooth θ g).continuous.aestronglyMeasurable
      (fun ξ => norm_le_seminorm ℝ (phaseSmooth θ g) ξ) (𝓕 x)] with ξ h1 h2 h4
  rw [h1, h2, h4, phaseSmooth, smulLeftCLM_apply_apply (phase_growth θ), smul_eq_mul, mul_assoc]

/-- The effect of the force on a part of a wave is local. -/
lemma isLocal_part (B : Energies V) {T : Set ℝ} (hT : MeasurableSet T) (θ : ℝ) :
    IsLocal fun x => nearMap (drift θ (B.part T hT x)) := fun x hx => by
  obtain ⟨g, hg⟩ := exists_filter B
  refine (isLocal_near (phaseSmooth θ g) _ (hx.map (B.part T hT))).congr fun j => ?_
  change nearMap (filter (phaseSmooth θ g) (B.part T hT (x j))) =
    nearMap (drift θ (B.part T hT (x j)))
  rw [← drift_filter, hg]

/-! ### The force -/

omit [Nontrivial V] in
/-- Smooth waves leave each other behind. -/
lemma tendsto_inner_smooth (hV : 0 < Module.finrank ℝ V) (f g : 𝓢(V, ℂ)) :
    Tendsto (fun θ => ⟪(f.toLp 2 : Wave V), drift θ (g.toLp 2 : Wave V)⟫_ℂ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun θ : ℝ => (Real.pi / |θ|) ^ (Module.finrank ℝ V / 2 : ℝ) *
      ((∫ x, ‖f x‖) * ∫ x, ‖g x‖)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun θ : ℝ => Real.pi / |θ|) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_abs_atTop_atTop
    have h3 : (0 : ℝ) < Module.finrank ℝ V / 2 := by positivity
    have h4 := (Real.continuousAt_rpow_const 0 _ (Or.inr h3.le)).tendsto.comp h2
    rw [Real.zero_rpow h3.ne'] at h4
    simpa using h4.mul_const _
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_gt_atTop 0] with θ hθ
  exact norm_inner_drift_le hθ.ne' f g

omit [Nontrivial V] in
lemma norm_inner_close (θ : ℝ) (x y f g : Wave V) : ‖⟪x, drift θ y⟫_ℂ‖ ≤
    ‖x - f‖ * ‖y‖ + ‖f‖ * ‖y - g‖ + ‖⟪f, drift θ g⟫_ℂ‖ := by
  have e : ⟪x, drift θ y⟫_ℂ = ⟪x - f, drift θ y⟫_ℂ + ⟪f, drift θ (y - g)⟫_ℂ +
      ⟪f, drift θ g⟫_ℂ := by
    rw [map_sub, inner_sub_right, inner_sub_left]; ring
  have a := norm_inner_le_norm (𝕜 := ℂ) (x - f) (drift θ y)
  have b := norm_inner_le_norm (𝕜 := ℂ) f (drift θ (y - g))
  rw [LinearIsometryEquiv.norm_map] at a b
  rw [e]
  exact (norm_add₃_le).trans (by gcongr)

omit [Nontrivial V] in
lemma exists_smooth_near (x : Wave V) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : 𝓢(V, ℂ), ‖x - (f.toLp 2 : Wave V)‖ < ε := by
  obtain ⟨f, hf⟩ := (ShortRange.dense_smooth (V := V)).exists_dist_lt x hε
  exact ⟨f, by rw [dist_eq_norm] at hf; exact hf⟩

omit [Nontrivial V] in
/-- All waves leave each other behind. -/
lemma tendsto_inner_drift (hV : 0 < Module.finrank ℝ V) (x y : Wave V) :
    Tendsto (fun θ => ⟪x, drift θ y⟫_ℂ) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨f, hf⟩ := exists_smooth_near x (ε := ε / (3 * (‖y‖ + 1))) (by positivity)
  obtain ⟨g, hg⟩ := exists_smooth_near y (ε := ε / (3 * (‖(f.toLp 2 : Wave V)‖ + 1)))
      (by positivity)
  have h2 := (tendsto_inner_smooth hV f g).norm
  rw [norm_zero] at h2
  filter_upwards [h2.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))] with θ h3
  rw [dist_zero_right, norm_norm]
  refine (norm_inner_close θ x y (f.toLp 2 : Wave V) (g.toLp 2 : Wave V)).trans_lt ?_
  generalize (f.toLp 2 : Wave V) = f' at *
  generalize (g.toLp 2 : Wave V) = g' at *
  rw [lt_div_iff₀ (by positivity)] at hf hg
  have h6 := norm_nonneg (x - f')
  have h7 := norm_nonneg (y - g')
  linarith

lemma norm_part_le' (B : Energies V) {T : Set ℝ} (hT : MeasurableSet T) (x : Wave V) :
    ‖B.part T hT x‖ ≤ ‖x‖ :=
  (B.norm_part_le hT x).trans ((norm_during_le hT _).trans
    ((B.norm_passing_le _).trans_eq (Lp.norm_fourier_eq x)))

omit [Nontrivial V] in
lemma norm_nearMap_le (x : Wave V) : ‖nearMap x‖ ≤ ‖x‖ :=
  (norm_times_apply_le _ _ x).trans_eq (one_mul _)

/-- A number that is at most `1` and at most `D/t²`. -/
lemma le_lorentz {m D t : ℝ} (ht : 0 < t) (h1 : m ≤ 1) (h2 : m ≤ D * (t ^ 2)⁻¹) :
    m ≤ (1 + D) * (1 + t ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)] at *
  linarith

/-- The energies that a band leaves out are very high or very low. -/
lemma norm_rest_le (B : Energies V) {a b : ℝ}
    (hB : ∀ E, 0 < E → 1 < |b * E| → |a * E| < 1 → B.χ E = 1) (x : Wave V) :
    ‖x - B.outgoing x - B.incoming x‖ ≤
      2 * ‖𝓕 x - respond a (𝓕 x)‖ + 2 * ‖respond b (𝓕 x)‖ := by
  set z := (𝓕 x : Wave V) with hz
  have h1 : x - B.outgoing x - B.incoming x = 𝓕⁻ (z - B.shares z) := by
    rw [sub_sub, B.outgoing_add_incoming]
    change _ = toPosition (z - B.shares z)
    rw [map_sub]
    congr 1
    exact ((Lp.fourierTransformₗᵢ V ℂ).symm_apply_apply x).symm
  rw [h1, norm_fourierInv]
  have hp : ∀ᵐ ξ : V, ‖(z - B.shares z : Wave V) ξ‖ ≤
      ‖2 * ‖(z - respond a z : Wave V) ξ‖ + 2 * ‖(respond b z : Wave V) ξ‖‖ := by
    have hne : ∀ᵐ ξ : V, ξ ≠ 0 := by
      simp [ae_iff]
    filter_upwards [Lp.coeFn_sub z (B.shares z), Lp.coeFn_sub z (respond a z),
      times_ae B.continuous_share.aestronglyMeasurable B.norm_share_le z,
      times_ae (continuous_response a).aestronglyMeasurable (norm_response_le a) z,
      times_ae (continuous_response b).aestronglyMeasurable (norm_response_le b) z, hne]
      with ξ h2 h3 h4 h5 h6 h0
    have h4' : (B.shares z : Wave V) ξ = B.share ξ * z ξ := h4
    have h5' : (respond a z : Wave V) ξ = response a ξ * z ξ := h5
    have h6' : (respond b z : Wave V) ξ = response b ξ * z ξ := h6
    rw [h2, h3, Pi.sub_apply, Pi.sub_apply, h4', h5', h6', Real.norm_of_nonneg (by positivity)]
    have e : ∀ w : ℂ, ‖z ξ - w * z ξ‖ = ‖1 - w‖ * ‖z ξ‖ := fun w => by
      rw [← norm_mul]; congr 1; ring
    rw [e, e, norm_mul]
    have hE : 0 < ‖ξ‖ ^ 2 := by positivity
    have h7 : ‖1 - B.share ξ‖ ≤ 2 * ‖1 - response a ξ‖ + 2 * ‖response b ξ‖ := by
      have h8 : ‖1 - B.share ξ‖ ≤ 1 := by
        have h9 : 1 - B.share ξ = ((1 - B.χ (‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
          rw [Energies.share]; push_cast; ring
        have h10 := pow_le_one₀ (n := 2) (B.nonneg (‖ξ‖ ^ 2)) (B.le_one _)
        rw [h9, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith [sq_nonneg (B.χ (‖ξ‖ ^ 2))]
      rcases le_or_gt 1 |a * ‖ξ‖ ^ 2| with h9 | h9
      · have := le_norm_one_sub_response h9
        linarith [norm_nonneg (response b ξ)]
      · rcases le_or_gt |b * ‖ξ‖ ^ 2| 1 with h10 | h10
        · have := le_norm_response h10
          linarith [norm_nonneg (1 - response a ξ)]
        · have h11 : B.share ξ = 1 := by rw [Energies.share, hB _ hE h10 h9]; simp
          rw [h11, sub_self, norm_zero]
          positivity
    calc ‖1 - B.share ξ‖ * ‖z ξ‖ ≤ (2 * ‖1 - response a ξ‖ + 2 * ‖response b ξ‖) * ‖z ξ‖ := by
          gcongr
      _ = _ := by ring
  have h2 := eLpNorm_mono_ae (p := 2) (Lp.aestronglyMeasurable _) hp
  have h0 : ∀ p q : Wave V, eLpNorm (fun ξ => 2 * ‖p ξ‖ + 2 * ‖q ξ‖) 2 volume ≤
      eLpNorm (fun ξ => 2 * ‖p ξ‖) 2 volume + eLpNorm (fun ξ => 2 * ‖q ξ‖) 2 volume := fun p q =>
    eLpNorm_add_le (f := fun ξ => 2 * ‖p ξ‖) (g := fun ξ => 2 * ‖q ξ‖) (by norm_num)
  have h3 := h2.trans (h0 _ _)
  have h4 : ∀ w : Wave V, eLpNorm (fun ξ => 2 * ‖w ξ‖) 2 volume = ENNReal.ofReal (2 * ‖w‖) :=
    fun w => by
      have h5 := eLpNorm_const_smul (2 : ℝ) (fun ξ => ‖w ξ‖) 2 (volume : Measure V)
      have h6 : ((2 : ℝ) • fun ξ => ‖w ξ‖) = fun ξ => 2 * ‖w ξ‖ := rfl
      rw [h6] at h5
      rw [h5, eLpNorm_norm _ (Lp.aestronglyMeasurable w), ENNReal.ofReal_mul zero_le_two,
          Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top w), Real.eNorm_eq_ofReal zero_le_two]
  rw [h4, h4, ← ENNReal.ofReal_add (by positivity) (by positivity)] at h3
  rw [Lp.norm_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h3

/-- **A force that falls off like `1/r²` has all that Enss's argument needs**, whatever its
strength. -/
theorem isSplit (C : Collision (Wave V)) {τ : ℝ} (hτ : 0 < τ)
    (hfree : C.free = fun t => drift (τ * t))
    {K : ℝ} (hK : 0 ≤ K) (hforce : ∀ x, ‖C.force x‖ ≤ K * ‖nearMap x‖) : C.IsSplit := by
  have hlocal : ∀ {A : Wave V → Wave V}, IsLocal (fun x => nearMap (A x)) →
      IsLocal fun x => C.force (A x) := fun {A} h x hx => by
    have h1 := ((h x hx).norm).const_mul K
    rw [norm_zero, mul_zero] at h1
    exact squeeze_zero_norm (fun j => hforce _) h1
  refine ⟨fun x y => ?_, fun δ hδ => ?_, fun δ Δ hδ hΔ => ?_⟩
  · rw [hfree]
    exact (tendsto_inner_drift Module.finrank_pos x y).comp (tendsto_id.const_mul_atTop hτ)
  · rw [hfree]
    exact hlocal (isLocal_blur hτ.ne' hδ)
  · have hδ' : 0 < |δ| * τ := mul_pos (abs_pos.2 hδ) hτ
    have hΔ' : 0 < |Δ| * τ := mul_pos (abs_pos.2 hΔ) hτ
    have hp : 0 < min (1 / (|Δ| * τ)) (1 / (|δ| * τ)) := lt_min (by positivity) (by positivity)
    obtain ⟨B, hB⟩ := exists_energies (V := V) hp
      (min_le_max (a := 1 / (|Δ| * τ)) (b := 1 / (|δ| * τ)))
    obtain ⟨D, hD, hdecay⟩ := B.exists_near_le
    have hbound : ∀ {t : ℝ}, 0 < t → ∀ {y x : Wave V}, ‖y‖ ≤ ‖x‖ →
        ‖nearMap y‖ ≤ D * ((τ * t) ^ 2)⁻¹ * ‖x‖ →
        ‖C.force y‖ ≤ K * (1 + D / τ ^ 2) * (1 + t ^ 2)⁻¹ * ‖x‖ := by
      intro t ht y x h1 h2
      refine (hforce y).trans ?_
      rw [mul_assoc K, mul_assoc K]
      gcongr
      rcases eq_or_lt_of_le (norm_nonneg x) with h0 | h0
      · have h3 : ‖nearMap y‖ ≤ 0 := by
          rw [← h0] at h1
          exact (norm_nearMap_le y).trans h1
        exact h3.trans (by positivity)
      · rw [← div_le_iff₀ h0]
        refine le_lorentz ht ?_ ?_
        · rw [div_le_one h0]; exact (norm_nearMap_le y).trans h1
        · rw [div_le_iff₀ h0]
          refine h2.trans (le_of_eq ?_)
          rw [mul_pow, mul_inv]
          ring
    refine ⟨{ out := B.outgoing
              inn := B.incoming
              inner_out := B.inner_part_comm measurableSet_Iic
              inner_inn := B.inner_part_comm measurableSet_Ioi
              k := fun t => K * (1 + D / τ ^ 2) * (1 + t ^ 2)⁻¹
              integrable := (integrable_inv_one_add_sq.const_mul _).integrableOn
              out_le := fun t ht x => ?_
              inn_le := fun t ht x => ?_
              out_local := fun t _ => ?_
              inn_local := fun t _ => ?_
              inn_leaves := fun x => ?_
              out_leaves := fun x => ?_ }, fun x => ?_⟩
    · rw [hfree]
      refine hbound ht ?_ (hdecay (τ * t) (mul_pos hτ ht) x).1
      rw [LinearIsometryEquiv.norm_map]
      exact norm_part_le' B _ x
    · rw [hfree]
      simp only [mul_neg]
      refine hbound ht ?_ (hdecay (τ * t) (mul_pos hτ ht) x).2
      rw [LinearIsometryEquiv.norm_map]
      exact norm_part_le' B _ x
    · rw [hfree]
      exact hlocal (isLocal_part B _ _)
    · rw [hfree]
      exact hlocal (isLocal_part B _ _)
    · rw [hfree]
      exact (B.tendsto_incoming x).comp (tendsto_id.const_mul_atTop hτ)
    · rw [hfree]
      simp only [mul_neg]
      exact (B.tendsto_outgoing x).comp (tendsto_id.const_mul_atTop hτ)
    · have e : blur C.free = blur (fun t => drift (τ * t)) := by rw [hfree]
      change ‖x - B.outgoing x - B.incoming x‖ ≤
        2 * ‖x - blur C.free δ x‖ + 2 * ‖blur C.free Δ x‖
      rw [e]
      have h1 := norm_rest_le B (a := δ * τ) (b := Δ * τ) (fun E hE h2 h3 => hB E ?_) x
      · rw [← fourier_blur, ← fourier_blur, Lp.norm_fourier_eq] at h1
        have h4 : ‖𝓕 x - 𝓕 (blur (fun t => drift (τ * t)) δ x)‖ =
            ‖x - blur (fun t => drift (τ * t)) δ x‖ := by
          change ‖toMomentum x - toMomentum (blur (fun t => drift (τ * t)) δ x)‖ = _
          rw [← map_sub]
          exact Lp.norm_fourier_eq _
        rw [h4] at h1
        exact h1
      · rw [abs_mul, abs_mul, abs_of_pos hτ, abs_of_pos hE] at h2 h3
        constructor
        · refine (min_le_left _ _).trans ?_
          rw [div_le_iff₀ hΔ']
          linarith [mul_comm E (|Δ| * τ)]
        · refine le_trans ?_ (le_max_right _ _)
          rw [le_div_iff₀ hδ']
          linarith [mul_comm E (|δ| * τ)]

/-! ### Two atoms with a potential of any strength -/

omit [Nontrivial V] in
/-- The waves have a dense sequence. -/
instance separableSpace_wave : TopologicalSpace.SeparableSpace (Wave V) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have := Lp.SecondCountableTopology (p := 2) (E := ℂ) (μ := (volume : Measure V))
  infer_instance

section Potential

variable {U : V → ℝ} (mU : Measurable U) {c : ℝ} (hc : 0 < c) (hU : ∀ x, |U x| ≤ c * near x)

omit [Nontrivial V] [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] in
include hc hU in
lemma norm_potential_le (x : V) : ‖(U x : ℂ)‖ ≤ c := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (hU x).trans (mul_le_of_le_one_right hc.le (near_le_one x))

/-- The potential as a map. -/
def potential : Wave V →L[ℂ] Wave V :=
  times (fun x => (U x : ℂ)) c (Complex.measurable_ofReal.comp mU).aestronglyMeasurable
    (norm_potential_le hc hU)

/-- **The collision of two atoms with the potential `U`**, over `ħ`, in their relative position. The
free motion multiplies the wave vector `ξ` by `exp(-iτt|ξ|²)`, with `τ = 2π²ħ/m` for the reduced
mass `m`. -/
def collision (τ : ℝ) : Collision (Wave V) :=
  Collision.ofForce (fun t => drift (τ * t)) (fun s t x => by rw [mul_add, drift_add])
    (fun x => (continuous_drift x).comp (continuous_const.mul continuous_id))
    (potential mU hc hU) (inner_times _ _ fun _ => Complex.conj_ofReal _) hc
    (norm_times_apply_le _ _)

omit [Nontrivial V] in
lemma collision_free (τ t : ℝ) : (collision mU hc hU τ).free t = drift (τ * t) := rfl

omit [Nontrivial V] in
lemma collision_force (τ : ℝ) (ψ : Wave V) :
    (collision mU hc hU τ).force ψ = potential mU hc hU ψ := Collision.ofForce_force _ _ _ _ _ _ _ ψ

omit [Nontrivial V] in
/-- **The force multiplies the wave by the potential.** -/
theorem force_ae (τ : ℝ) (ψ : Wave V) :
    (collision mU hc hU τ).force ψ =ᵐ[volume] fun x => (U x : ℂ) * ψ x := by
  rw [collision_force]
  exact times_ae _ _ ψ

/-- A potential of any strength has all that the argument needs. -/
theorem isSplit_collision {τ : ℝ} (hτ : 0 < τ) : (collision mU hc hU τ).IsSplit := by
  refine isSplit _ hτ rfl hc.le fun x => ?_
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  have hn : ∀ y : V, ‖(near y : ℂ)‖ ≤ 1 := fun y => by
    rw [Complex.norm_real, Real.norm_of_nonneg (near_pos y).le]; exact near_le_one y
  filter_upwards [force_ae mU hc hU τ x,
    times_ae near_growth.1.continuous.aestronglyMeasurable hn x] with y h1 h2
  have h2' : (nearMap x : Wave V) y = (near y : ℂ) * x y := h2
  rw [h1, h2', norm_mul, norm_mul, ← mul_assoc, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (near_pos y).le, Real.norm_eq_abs]
  gcongr
  exact hU y

/-- **Two atoms with a force of any strength: what comes in freely goes out freely.** The free
motion `φ` long before the collision fixes the free motion `S φ` long after it. The map `S` keeps
all overlaps and reaches every state. So a strong force doesn't capture atoms that come in from far
away, and it doesn't hide any outcome. -/
theorem exists_scattering {τ : ℝ} (hτ : 0 < τ) : ∃ S : Wave V ≃ₗᵢ[ℂ] Wave V,
    (∀ φ, ∃ χ, (collision mU hc hU τ).IsMotion χ ∧
      Tendsto χ atBot (𝓝 φ) ∧ Tendsto χ atTop (𝓝 (S φ))) ∧
    ∀ χ φ, (collision mU hc hU τ).IsMotion χ →
      (Tendsto χ atBot (𝓝 φ) ↔ Tendsto χ atTop (𝓝 (S φ))) :=
  (isSplit_collision mU hc hU hτ).exists_scattering

/-- **Every state is a bound part and a part that flies apart freely**, at right angles to each
other. -/
theorem exists_add {τ : ℝ} (hτ : 0 < τ) (x : Wave V) : ∃ b y φ φ', x = b + y ∧
    b ∈ (collision mU hc hU τ).boundPart ∧ ⟪b, y⟫_ℂ = 0 ∧
      Tendsto ((collision mU hc hU τ).path y) atBot (𝓝 φ) ∧
        Tendsto ((collision mU hc hU τ).path y) atTop (𝓝 φ') :=
  (isSplit_collision mU hc hU hτ).exists_add x

end Potential

end

end PhyslibQuantumMechanics.Dynamics.StrongForce
