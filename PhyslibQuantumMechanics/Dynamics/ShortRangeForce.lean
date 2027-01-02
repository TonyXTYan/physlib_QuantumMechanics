/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.FreeFlight
import PhyslibQuantumMechanics.Dynamics.FreeWaves
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Two atoms with a weak force of short range fly apart

## Overview

`FreeFlight` says when particles fly apart after a collision. This file checks it for two atoms in
three dimensions whose potential falls off faster than `1/r³`. Free waves spread, so their size
where the atoms are close falls off like `t^(-3/2)`, and that has a finite sum.

## Key results

* `Force`, `Force.collision` : a potential of short range and the collision it makes.
* `Force.force_ae` : the force multiplies the wave by the potential.
* `Force.exists_scattering` : **the atoms fly apart if `27π³N²M² < τ³`**, where `M²` bounds the
  potential over `ħ`, `N` bounds its integral and `τ = 2π²ħ/m` for the reduced mass `m`.
* `exists_strength` : **so they do for every weak enough potential that falls off faster than
  `1/r³`**, like the `1/r⁶` attraction of neutral atoms at long distance.

## Hypotheses

Three dimensions, a measurable and bounded potential, and a force that is weak in the sense above.
Only the relative position of the atoms is treated: their centre of mass moves freely on its own.
Strong forces aren't covered. They can bind the atoms, and then not every motion flies apart. Real
atoms repel each other strongly at short distance, so for them this is a model and not a result.

-/

namespace PhyslibQuantumMechanics.Dynamics.ShortRange

open Filter MeasureTheory Set Complex FourierTransform SchwartzMap
open PhyslibQuantumMechanics.QuantumFields FreeWaves
open scoped InnerProductSpace Topology ComplexConjugate

noncomputable section

/-! ### A bound that is flat at first and then falls -/

/-- At most `a` up to the time `T`, and then `b/t^(3/2)`. -/
def bump (a b T t : ℝ) : ℝ := if t ≤ T then a else b * t ^ (-(3 / 2) : ℝ)

lemma measurable_bump (a b T : ℝ) : Measurable (bump a b T) :=
  Measurable.ite measurableSet_Iic measurable_const (by fun_prop)

lemma integral_bump (a b : ℝ) {T : ℝ} (hT : 0 < T) : IntegrableOn (bump a b T) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), bump a b T t = a * T + 2 * b / √T := by
  have h1 : IntegrableOn (bump a b T) (Ioc 0 T) :=
    (integrableOn_const (C := a) (by simp)).congr_fun
      (fun t ht => by rw [bump, ite_eq_left ht.2]) measurableSet_Ioc
  have h2 : IntegrableOn (bump a b T) (Ioi T) :=
    IntegrableOn.congr_fun (f := fun t => b * t ^ (-(3 / 2) : ℝ))
      ((integrableOn_Ioi_rpow_of_lt (by norm_num) hT).const_mul b)
      (fun t ht => by rw [bump, ite_eq_right (not_le.2 ht)]) measurableSet_Ioi
  have h3 : Ioi (0 : ℝ) = Ioc 0 T ∪ Ioi T := (Ioc_union_Ioi_eq_Ioi hT.le).symm
  refine ⟨h3 ▸ h1.union h2, ?_⟩
  rw [h3, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h1 h2]
  have h4 : ∫ t in Ioc 0 T, bump a b T t = a * T := by
    rw [setIntegral_congr_fun (g := fun _ => a) measurableSet_Ioc
      (fun t ht => by rw [bump, ite_eq_left ht.2])]
    simp [hT.le, mul_comm]
  have h5 : ∫ t in Ioi T, bump a b T t = 2 * b / √T := by
    rw [setIntegral_congr_fun (g := fun t => b * t ^ (-(3 / 2) : ℝ)) measurableSet_Ioi
      (fun t ht => by rw [bump, ite_eq_right (not_le.2 ht)]), integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) hT]
    have h6 : T ^ (-(3 / 2) + 1 : ℝ) = (√T)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hT.le]; norm_num
    rw [h6]
    ring
  rw [h4, h5]

lemma integrable_of_le_bump {a b T : ℝ} (hT : 0 < T) {g : ℝ → ℝ} (cg : Continuous g)
    (hg : ∀ t, t ≠ 0 → |g t| ≤ bump a b T |t|) : Integrable g := by
  have h1 : IntegrableOn g (Ioi 0) := (integral_bump a b hT).1.mono'
    cg.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      simpa [abs_of_pos ht'] using hg t ht'.ne')
  have h2 : IntegrableOn (fun t => g (-t)) (Ioi 0) := (integral_bump a b hT).1.mono'
    (cg.comp continuous_neg).aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      simpa [abs_of_pos ht'] using hg (-t) (neg_ne_zero.2 ht'.ne'))
  have h3 : IntegrableOn g (Iio 0) := by
    have := h2.comp_neg_Iio (c := 0)
    simpa using this
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union]
  exact ⟨h3, (integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2 h1⟩

/-! ### Waves are known from their overlaps with smooth ones -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

lemma dense_smooth : DenseRange fun f : 𝓢(V, ℂ) => (f.toLp 2 : Wave V) :=
  denseRange_toLpCLM (F := ℂ) (p := 2) (μ := (volume : Measure V)) (by simp)

lemma norm_le_of_smooth {u : Wave V} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ f : 𝓢(V, ℂ), ‖⟪(f.toLp 2 : Wave V), u⟫_ℂ‖ ≤ K * ‖(f.toLp 2 : Wave V)‖) : ‖u‖ ≤ K := by
  have h1 : ∀ v : Wave V, ‖⟪v, u⟫_ℂ‖ ≤ K * ‖v‖ := fun v =>
    dense_smooth.induction_on (p := fun v => ‖⟪v, u⟫_ℂ‖ ≤ K * ‖v‖) v
      (isClosed_le (by fun_prop) (by fun_prop)) h
  rcases eq_or_ne u 0 with rfl | hu
  · rwa [norm_zero]
  · have h2 := h1 u
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at h2
    exact le_of_mul_le_mul_right h2 (norm_pos_iff.2 hu)

/-! ### The force -/

variable (V) in
/-- A force of short range. The potential is `j w²` in units of `ħ`, so its size is at most `w²`:
`w` is smooth and says how far the force reaches, and `j` is any measurable function between `-1`
and `1`. `S` bounds the height of `w²` and `N` its volume. -/
structure Force where
  /-- the root of the size of the potential -/
  w : V → ℝ
  /-- the potential over its size -/
  j : V → ℝ
  /-- a bound for `w` -/
  M : ℝ
  /-- a bound for the integral of `w²` -/
  N : ℝ
  /-- `w` is smooth and doesn't grow fast -/
  smooth : (fun x => (w x : ℂ)).HasTemperateGrowth
  /-- `j` is measurable -/
  measurable_j : Measurable j
  /-- and between `-1` and `1` -/
  abs_j_le : ∀ x, |j x| ≤ 1
  /-- the height -/
  abs_w_le : ∀ x, |w x| ≤ M
  /-- the height is not zero -/
  M_pos : 0 < M
  /-- the volume is finite -/
  integrable_sq : Integrable fun x => w x ^ 2
  /-- and at most `N` -/
  integral_sq_le : ∫ x, w x ^ 2 ≤ N
  /-- which is not zero -/
  N_pos : 0 < N

namespace Force

variable (F : Force V)

/-- The potential, in units of `ħ`. -/
def potential (x : V) : ℝ := F.j x * F.w x ^ 2

lemma aesm_w : AEStronglyMeasurable (fun x => (F.w x : ℂ)) :=
  F.smooth.1.continuous.aestronglyMeasurable

lemma norm_w_le (x : V) : ‖(F.w x : ℂ)‖ ≤ F.M := by
  rw [Complex.norm_real]; exact F.abs_w_le x

lemma aesm_j : AEStronglyMeasurable (fun x => (F.j x : ℂ)) :=
  (Complex.measurable_ofReal.comp F.measurable_j).aestronglyMeasurable

lemma norm_j_le (x : V) : ‖(F.j x : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real]; exact F.abs_j_le x

/-- The reach of the force as a map on waves. -/
def reach : Wave V →L[ℂ] Wave V := times _ F.M F.aesm_w F.norm_w_le

/-- The sign of the force as a map on waves. -/
def sign : Wave V →L[ℂ] Wave V := times _ 1 F.aesm_j F.norm_j_le

/-- The collision of two atoms in their relative position. The free motion multiplies the wave
vector `ξ` by `exp(-iτt|ξ|²)`. For the reduced mass `m` this is `τ = 2π²ħ/m`. -/
def collision (τ : ℝ) : Collision (Wave V) where
  free t := drift (τ * t)
  free_add s t x := by rw [mul_add, drift_add]
  continuous_free x := (continuous_drift x).comp (continuous_const.mul continuous_id)
  reach := F.reach
  sign := F.sign
  inner_reach := inner_times _ _ fun x => conj_ofReal _
  inner_sign := inner_times _ _ fun x => conj_ofReal _
  norm_sign_le x := (norm_times_apply_le _ _ x).trans_eq (one_mul _)

/-- The force multiplies the wave by the potential. -/
lemma force_ae (τ : ℝ) (ψ : Wave V) :
    (F.collision τ).force ψ =ᵐ[volume] fun x => (F.potential x : ℂ) * ψ x := by
  filter_upwards [times_ae F.aesm_w F.norm_w_le (F.sign (F.reach ψ)),
    times_ae F.aesm_j F.norm_j_le (F.reach ψ), times_ae F.aesm_w F.norm_w_le ψ] with x h1 h2 h3
  change times _ F.M F.aesm_w F.norm_w_le (F.sign (F.reach ψ)) x = _
  rw [h1]
  change _ * times _ 1 F.aesm_j F.norm_j_le (F.reach ψ) x = _
  rw [h2]
  change _ * (_ * times _ F.M F.aesm_w F.norm_w_le ψ x) = _
  rw [h3, potential]
  push_cast
  ring

/-- The smooth wave `f` within the reach of the force. -/
def cut (f : 𝓢(V, ℂ)) : 𝓢(V, ℂ) := smulLeftCLM ℂ (fun x => (F.w x : ℂ)) f

lemma reach_smooth (f : 𝓢(V, ℂ)) : F.reach (f.toLp 2) = (F.cut f).toLp 2 :=
  times_schwartz _ _ F.smooth f

/-- Within the reach of the force a wave has a finite sum. -/
lemma integral_cut_le (f : 𝓢(V, ℂ)) : ∫ x, ‖F.cut f x‖ ≤ √F.N * ‖(f.toLp 2 : Wave V)‖ := by
  have hw : MemLp (fun x => (F.w x : ℂ)) 2 (volume : Measure V) := by
    rw [memLp_two_iff_integrable_sq_norm F.aesm_w]
    simpa [Complex.norm_real] using F.integrable_sq
  have h1 := integral_mul_norm_le_Lp_mul_Lq (μ := (volume : Measure V)) Real.HolderConjugate.two_two
    (f := fun x => (F.w x : ℂ)) (g := f) (by simpa using hw) (by simpa using f.memLp 2 volume)
  have h2 : ∫ x, ‖F.cut f x‖ = ∫ x, ‖(F.w x : ℂ)‖ * ‖f x‖ := by
    congr 1; funext x
    rw [cut, smulLeftCLM_apply_apply F.smooth, norm_smul]
  have h3 : ‖(f.toLp 2 : Wave V)‖ = (∫ x, ‖f x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [norm_toLp' (by simp) (by simp)]; norm_num
  have h4 : (∫ x, ‖(F.w x : ℂ)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ √F.N := by
    rw [← Real.sqrt_eq_rpow]
    refine Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) F.integral_sq_le)
    congr 1; funext x
    rw [Complex.norm_real, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [h2, h3]
  refine h1.trans ?_
  gcongr

/-- How much of a wave is left in reach, as a share of the free spreading. -/
def spread (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (θ : ℝ) : ℝ :=
  (Real.pi / |θ|) ^ (Module.finrank ℝ V / 2 : ℝ)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma spread_nonneg (θ : ℝ) : 0 ≤ spread V θ := by unfold spread; positivity

lemma inner_reach (ψ φ : Wave V) : ⟪F.reach ψ, φ⟫_ℂ = ⟪ψ, F.reach φ⟫_ℂ :=
  inner_times _ _ (fun x => conj_ofReal _) ψ φ

/-- **A smooth wave leaves the reach of the force.** -/
lemma norm_reach_drift_le {θ : ℝ} (hθ : θ ≠ 0) (g : 𝓢(V, ℂ)) :
    ‖F.reach (drift θ (g.toLp 2))‖ ≤ spread V θ * √F.N * ∫ x, ‖g x‖ := by
  have h0 := spread_nonneg (V := V) θ
  have h1 : 0 ≤ ∫ x, ‖g x‖ := integral_nonneg fun _ => norm_nonneg _
  refine norm_le_of_smooth (by positivity) fun f => ?_
  rw [← F.inner_reach, F.reach_smooth]
  refine (norm_inner_drift_le hθ (F.cut f) g).trans ?_
  have h2 := F.integral_cut_le f
  calc spread V θ * ((∫ x, ‖F.cut f x‖) * ∫ x, ‖g x‖)
      ≤ spread V θ * ((√F.N * ‖(f.toLp 2 : Wave V)‖) * ∫ x, ‖g x‖) := by gcongr
    _ = _ := by ring

/-- **A wave in reach of the force comes back into reach with a small share only.** -/
lemma norm_reach_drift_reach_le {θ : ℝ} (hθ : θ ≠ 0) (ψ : Wave V) :
    ‖F.reach (drift θ (F.reach ψ))‖ ≤ spread V θ * F.N * ‖ψ‖ := by
  refine dense_smooth.induction_on
    (p := fun ψ => ‖F.reach (drift θ (F.reach ψ))‖ ≤ spread V θ * F.N * ‖ψ‖) ψ
    (isClosed_le ((F.reach.continuous.comp ((drift θ).continuous.comp F.reach.continuous)).norm)
      (by fun_prop)) fun g => ?_
  have h0 := spread_nonneg (V := V) θ
  rw [F.reach_smooth]
  refine (F.norm_reach_drift_le hθ (F.cut g)).trans ?_
  calc spread V θ * √F.N * ∫ x, ‖F.cut g x‖
      ≤ spread V θ * √F.N * (√F.N * ‖(g.toLp 2 : Wave V)‖) := by
        gcongr; exact F.integral_cut_le g
    _ = spread V θ * (√F.N * √F.N) * ‖(g.toLp 2 : Wave V)‖ := by ring
    _ = _ := by rw [Real.mul_self_sqrt F.N_pos.le]

lemma norm_reach_apply_le (ψ : Wave V) : ‖F.reach ψ‖ ≤ F.M * ‖ψ‖ := norm_times_apply_le _ _ ψ

/-! ### Three dimensions -/

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma spread_three (hV : Module.finrank ℝ V = 3) {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    spread V (τ * t) = (Real.pi / τ) ^ (3 / 2 : ℝ) * |t| ^ (-(3 / 2) : ℝ) := by
  have h1 : Real.pi / |τ * t| = Real.pi / τ * |t|⁻¹ := by
    rw [abs_mul, abs_of_pos hτ, ← div_div, div_eq_mul_inv]
  have h2 : ((3 : ℕ) / 2 : ℝ) = 3 / 2 := by norm_num
  rw [spread, hV, h1, h2, Real.mul_rpow (by positivity) (by positivity),
    Real.inv_rpow (abs_nonneg t), Real.rpow_neg (abs_nonneg t)]

/-- The best time to change from the flat bound to the falling one. -/
lemma exists_time {S p : ℝ} (hS : 0 < S) (hp : 0 < p) (h : 27 * S * p ^ 2 < 1) :
    ∃ T, 0 < T ∧ S * T + 2 * p / √T < 1 := by
  set r := (p / S) ^ (1 / 3 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (div_pos hp hS) _
  have h3 : r ^ 3 = p / S := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hp hS).le]
    norm_num
  have hp' : p = S * r ^ 3 := by rw [h3]; field_simp
  refine ⟨r ^ 2, by positivity, ?_⟩
  rw [Real.sqrt_sq hr0.le, hp']
  have h4 : S * r ^ 2 + 2 * (S * r ^ 3) / r = 3 * S * r ^ 2 := by field_simp; ring
  rw [h4]
  by_contra hc
  have h5 : 1 ≤ (3 * S * r ^ 2) ^ 3 := one_le_pow₀ (not_lt.1 hc)
  have h6 : (3 * S * r ^ 2) ^ 3 = 27 * S * p ^ 2 := by rw [hp']; ring
  linarith

/-- The factor in the spreading of free waves. -/
def pace (τ : ℝ) : ℝ := (Real.pi / τ) ^ (3 / 2 : ℝ)

lemma pace_pos {τ : ℝ} (hτ : 0 < τ) : 0 < pace τ :=
  Real.rpow_pos_of_pos (div_pos Real.pi_pos hτ) _

lemma pace_sq {τ : ℝ} (hτ : 0 < τ) : pace τ ^ 2 = (Real.pi / τ) ^ 3 := by
  rw [pace, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos Real.pi_pos hτ).le, ← Real.rpow_natCast]
  norm_num

lemma share_le (hV : Module.finrank ℝ V = 3) {τ : ℝ} (hτ : 0 < τ) (T : ℝ) {t : ℝ} (ht : t ≠ 0)
    (ψ : Wave V) : ‖F.reach (drift (τ * t) (F.reach ψ))‖ ≤
      bump (F.M ^ 2) (F.N * pace τ) T |t| * ‖ψ‖ := by
  have hM := F.M_pos
  unfold bump
  split_ifs with h1
  · refine (F.norm_reach_apply_le _).trans ?_
    rw [LinearIsometryEquiv.norm_map, sq, mul_assoc]
    gcongr
    exact F.norm_reach_apply_le ψ
  · refine (F.norm_reach_drift_reach_le (mul_ne_zero hτ.ne' ht) ψ).trans (le_of_eq ?_)
    rw [spread_three hV hτ, pace]
    ring

lemma continuous_reach_drift (τ : ℝ) (ψ : Wave V) :
    Continuous fun t => ‖F.reach (drift (τ * t) ψ)‖ := by
  have h1 : Continuous fun t => drift (τ * t) ψ :=
    (continuous_drift ψ).comp (continuous_const.mul continuous_id)
  exact (F.reach.continuous.comp h1).norm

lemma integrable_reach (hV : Module.finrank ℝ V = 3) {τ : ℝ} (hτ : 0 < τ) (g : 𝓢(V, ℂ)) :
    Integrable fun t => ‖F.reach (drift (τ * t) (g.toLp 2))‖ := by
  refine integrable_of_le_bump (a := F.M * ‖(g.toLp 2 : Wave V)‖)
    (b := pace τ * √F.N * ∫ x, ‖g x‖) one_pos (F.continuous_reach_drift τ _) fun t ht => ?_
  rw [abs_norm]
  unfold bump
  split_ifs with h1
  · refine (F.norm_reach_apply_le _).trans (le_of_eq ?_)
    rw [LinearIsometryEquiv.norm_map]
  · refine (F.norm_reach_drift_le (mul_ne_zero hτ.ne' ht) g).trans (le_of_eq ?_)
    rw [spread_three hV hτ, pace]
    ring

/-- **When the force is weak enough.** With `N` the volume and `M²` the height of the potential, it
is enough that `27π³N²M² < τ³`. -/
theorem exists_isWeak (hV : Module.finrank ℝ V = 3) {τ : ℝ} (hτ : 0 < τ)
    (h : 27 * Real.pi ^ 3 * F.N ^ 2 * F.M ^ 2 < τ ^ 3) :
    ∃ k, (F.collision τ).IsWeak k (range fun f : 𝓢(V, ℂ) => (f.toLp 2 : Wave V)) := by
  have hN := F.N_pos
  have hM := F.M_pos
  have hq0 := pace_pos hτ
  have h1 : 27 * F.M ^ 2 * (F.N * pace τ) ^ 2 < 1 := by
    rw [mul_pow, pace_sq hτ, div_pow]
    have : 27 * F.M ^ 2 * (F.N ^ 2 * (Real.pi ^ 3 / τ ^ 3)) =
        27 * Real.pi ^ 3 * F.N ^ 2 * F.M ^ 2 / τ ^ 3 := by ring
    rw [this, div_lt_one (by positivity)]
    exact h
  obtain ⟨T, hT, hlt⟩ := exists_time (by positivity) (by positivity) h1
  have hI := integral_bump (F.M ^ 2) (F.N * pace τ) hT
  refine ⟨bump (F.M ^ 2) (F.N * pace τ) T, measurable_bump _ _ _, fun t => ?_, hI.1, hI.2 ▸ hlt,
    fun t ht ψ => F.share_le hV hτ T ht ψ, dense_smooth, ?_⟩
  · unfold bump
    split_ifs with h2
    · positivity
    · have : 0 ≤ t := hT.le.trans (not_le.1 h2).le
      positivity
  · rintro _ ⟨g, rfl⟩
    exact F.integrable_reach hV hτ g

/-- **Two atoms with a weak force of short range always fly apart freely.** Every motion of their
relative position turns into a free motion long before and long after the collision, and the
scattering map `S` between the two keeps all overlaps and reaches every state. -/
theorem exists_scattering (hV : Module.finrank ℝ V = 3) {τ : ℝ} (hτ : 0 < τ)
    (h : 27 * Real.pi ^ 3 * F.N ^ 2 * F.M ^ 2 < τ ^ 3) :
    ∃ S : Wave V ≃ₗᵢ[ℂ] Wave V, ∀ χ, (F.collision τ).IsMotion χ →
      ∃ φ, Tendsto χ atBot (𝓝 φ) ∧ Tendsto χ atTop (𝓝 (S φ)) :=
  let ⟨_, hk⟩ := F.exists_isWeak hV hτ h
  hk.exists_scattering

end Force

/-- The root of the size of a potential that falls off like `1/r^(2s)`. -/
def envelope (V : Type*) [NormedAddCommGroup V] (s : ℝ) (x : V) : ℝ :=
  (1 + ‖x‖ ^ 2) ^ (-s / 2)

/-- **Any weak force that falls off faster than `1/r³` will do.** For each power `2s > 3` there is
a strength `c` such that two atoms whose potential `U` is measurable and nowhere larger than
`c/(1 + r²)^s` always fly apart freely. This covers the attraction between neutral atoms, which
falls off like `1/r⁶`. -/
theorem exists_strength (hV : Module.finrank ℝ V = 3) {s : ℝ} (hs : 3 / 2 < s) {τ : ℝ}
    (hτ : 0 < τ) : ∃ c : ℝ, 0 < c ∧ ∀ U : V → ℝ, Measurable U →
      (∀ x, |U x| ≤ c * (1 + ‖x‖ ^ 2) ^ (-s)) →
      ∃ F : Force V, F.potential = U ∧
        ∃ S : Wave V ≃ₗᵢ[ℂ] Wave V, ∀ χ, (F.collision τ).IsMotion χ →
          ∃ φ, Tendsto χ atBot (𝓝 φ) ∧ Tendsto χ atTop (𝓝 (S φ)) := by
  have hb : ∀ x : V, 0 < 1 + ‖x‖ ^ 2 := fun x => by positivity
  have he2 : ∀ x : V, envelope V s x ^ 2 = (1 + ‖x‖ ^ 2) ^ (-s) := fun x => by
    rw [envelope, ← Real.rpow_natCast, ← Real.rpow_mul (hb x).le]
    norm_num
  have he0 : ∀ x : V, 0 < envelope V s x := fun x => Real.rpow_pos_of_pos (hb x) _
  have he1 : ∀ x : V, envelope V s x ≤ 1 := fun x =>
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖x‖]) (by linarith)
  have hi : Integrable fun x : V => envelope V s x ^ 2 := by
    have := integrable_rpow_neg_one_add_norm_sq (E := V) (μ := volume) (r := 2 * s)
      (by rw [hV]; push_cast; linarith)
    simpa only [he2, show -(2 * s) / 2 = -s by ring] using this
  set J := (∫ x : V, envelope V s x ^ 2) + 1 with hJ
  have hJ0 : 0 < J := by
    have : 0 ≤ ∫ x : V, envelope V s x ^ 2 := integral_nonneg fun x => sq_nonneg _
    linarith
  obtain ⟨c, hc, hlt⟩ : ∃ c : ℝ, 0 < c ∧ 27 * Real.pi ^ 3 * (c * J) ^ 2 * (√c) ^ 2 < τ ^ 3 := by
    have h1 : Tendsto (fun c : ℝ => 27 * Real.pi ^ 3 * (c * J) ^ 2 * (√c) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun c : ℝ => 27 * Real.pi ^ 3 * (c * J) ^ 2 * (√c) ^ 2 := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨c, h2, h3⟩ := ((h1.eventually (gt_mem_nhds (pow_pos hτ 3))).and
      self_mem_nhdsWithin).exists
    exact ⟨c, h3, h2⟩
  refine ⟨c, hc, fun U mU hU => ?_⟩
  have hsc : 0 < √c := Real.sqrt_pos.2 hc
  have hw2 : ∀ x : V, (√c * envelope V s x) ^ 2 = c * (1 + ‖x‖ ^ 2) ^ (-s) := fun x => by
    rw [mul_pow, Real.sq_sqrt hc.le, he2]
  have hw0 : ∀ x : V, 0 < (√c * envelope V s x) ^ 2 := fun x => by have := he0 x; positivity
  have hsm : (fun x : V => (envelope V s x : ℝ)).HasTemperateGrowth :=
    Function.hasTemperateGrowth_one_add_norm_sq_rpow V (-s / 2)
  let F : Force V :=
    { w := fun x => √c * envelope V s x
      j := fun x => U x / (√c * envelope V s x) ^ 2
      M := √c
      N := c * J
      smooth := by
        have h1 : (fun x : V => √c * envelope V s x).HasTemperateGrowth :=
          (Function.HasTemperateGrowth.const _).mul hsm
        exact (Complex.ofRealCLM.hasTemperateGrowth).comp h1
      measurable_j := mU.div (by
        have : Continuous fun x : V => envelope V s x := hsm.1.continuous
        exact ((continuous_const.mul this).pow 2).measurable)
      abs_j_le := fun x => by
        rw [abs_div, abs_of_pos (hw0 x), div_le_one (hw0 x), hw2]
        exact hU x
      abs_w_le := fun x => by
        rw [abs_of_pos (mul_pos hsc (he0 x))]
        exact mul_le_of_le_one_right hsc.le (he1 x)
      M_pos := hsc
      integrable_sq := by
        simp only [mul_pow]
        exact hi.const_mul _
      integral_sq_le := by
        simp only [mul_pow, integral_const_mul, Real.sq_sqrt hc.le]
        gcongr
        linarith
      N_pos := by positivity }
  refine ⟨F, funext fun x => ?_, F.exists_scattering hV hτ hlt⟩
  change U x / (√c * envelope V s x) ^ 2 * (√c * envelope V s x) ^ 2 = U x
  exact div_mul_cancel₀ _ (hw0 x).ne'

end

end PhyslibQuantumMechanics.Dynamics.ShortRange
