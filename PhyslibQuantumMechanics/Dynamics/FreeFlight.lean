/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.TimeDependent
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Particles that fly apart freely after a collision

## Overview

After a collision two atoms should move as if the force between them weren't there. This file says
when that is true. The force is `W J W`, where `W` says how far it reaches and `J` has the norm `1`
at most. In the time `t` the free motion spreads a state that is in reach of the force, and only a
share `k t` comes back into reach. If these shares add up to less than `1`, the atoms can't stay
together, and every motion turns into a free one.

## Key results

* `Collision` : a free motion and a force.
* `Collision.exists_motion`, `Collision.IsMotion.norm_eq`, `Collision.IsMotion.unique` : each state
  has one motion, and it keeps the norm.
* `Collision.exists_motion_tendsto`, `Collision.exists_motion_tendsto_of_strength` : a free motion
  that leaves the reach of the force is the end of some collision, for a force of any strength.
* `Collision.IsWeak.exists_tendsto` : **with a weak force every motion ends as a free one.**
* `Collision.IsWeak.exists_scattering` : **each collision has one outcome**, and the map from the
  state before to the state after keeps all overlaps and reaches every state.

## Hypotheses

The force is bounded. `IsWeak` asks for the shares `k`, their sum below `1`, and a dense set of
states that stay in reach only for a limited time. A strong attraction can hold the atoms together,
so without `IsWeak` the last two results are false in general.

-/

namespace PhyslibQuantumMechanics.Dynamics

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology ComplexConjugate

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable (H) in
/-- A free motion and a force `W J W`. -/
structure Collision where
  /-- the free motion over the time `t` -/
  free : ℝ → H ≃ₗᵢ[ℂ] H
  /-- the free motion adds up in time -/
  free_add : ∀ s t x, free (s + t) x = free s (free t x)
  /-- it is continuous in time -/
  continuous_free : ∀ x, Continuous fun t => free t x
  /-- the reach of the force -/
  reach : H →L[ℂ] H
  /-- the sign and strength of the force, at most `1` -/
  sign : H →L[ℂ] H
  /-- the reach is a real quantity -/
  inner_reach : ∀ x y, ⟪reach x, y⟫_ℂ = ⟪x, reach y⟫_ℂ
  /-- so is the sign -/
  inner_sign : ∀ x y, ⟪sign x, y⟫_ℂ = ⟪x, sign y⟫_ℂ
  /-- the strength is in the reach -/
  norm_sign_le : ∀ x, ‖sign x‖ ≤ ‖x‖

namespace Collision

variable (C : Collision H)

lemma free_zero (x : H) : C.free 0 x = x := by
  have h := C.free_add 0 0 x
  rw [add_zero] at h
  exact ((C.free 0).injective h).symm

lemma free_neg_free (t : ℝ) (x : H) : C.free (-t) (C.free t x) = x := by
  rw [← C.free_add, neg_add_cancel, C.free_zero]

lemma free_free_neg (t : ℝ) (x : H) : C.free t (C.free (-t) x) = x := by
  rw [← C.free_add, add_neg_cancel, C.free_zero]

/-- The force. -/
def force : H →L[ℂ] H := C.reach ∘L C.sign ∘L C.reach

lemma inner_force (x y : H) : ⟪C.force x, y⟫_ℂ = ⟪x, C.force y⟫_ℂ := by
  simp only [force, ContinuousLinearMap.comp_apply, C.inner_reach, C.inner_sign]

/-- What the force does in the time `dt`, seen from a frame that follows the free motion. -/
def rate (t : ℝ) : H →L[ℂ] H :=
  (-Complex.I) • ((C.free (-t)).toContinuousLinearEquiv.toContinuousLinearMap ∘L C.force ∘L
    (C.free t).toContinuousLinearEquiv.toContinuousLinearMap)

lemma rate_apply (t : ℝ) (x : H) :
    C.rate t x = (-Complex.I) • C.free (-t) (C.force (C.free t x)) := rfl

/-- A motion of the particles, seen from a frame that follows the free motion. The state itself is
`free t (χ t)`. Without a force `χ` stands still. -/
def IsMotion (χ : ℝ → H) : Prop := ∀ t, HasDerivAt χ (C.rate t (χ t)) t

lemma continuous_free_apply {x : ℝ → H} (hx : Continuous x) :
    Continuous fun t => C.free t (x t) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun s => ‖x s - x t‖ + ‖C.free s (x t) - C.free t (x t)‖) (𝓝 t) (𝓝 0) := by
    have a := tendsto_iff_norm_sub_tendsto_zero.1 (hx.tendsto t)
    have b := tendsto_iff_norm_sub_tendsto_zero.1 ((C.continuous_free (x t)).tendsto t)
    simpa using a.add b
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h1
  have e : C.free s (x s) - C.free t (x t) =
      C.free s (x s - x t) + (C.free s (x t) - C.free t (x t)) := by rw [map_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [LinearIsometryEquiv.norm_map]

lemma continuous_rate_apply {x : ℝ → H} (hx : Continuous x) :
    Continuous fun t => C.rate t (x t) := by
  have h1 := C.force.continuous.comp (C.continuous_free_apply hx)
  have h2 : Continuous fun t => C.free (-t) (C.force (C.free t (x t))) := by
    have h3 : Continuous fun s => C.free s (C.force (C.free (-s) (x (-s)))) :=
      C.continuous_free_apply (h1.comp continuous_neg)
    simpa [Function.comp_def] using h3.comp continuous_neg
  exact h2.const_smul (-Complex.I)

lemma norm_force_le (x : H) : ‖C.force x‖ ≤ ‖C.reach‖ * ‖C.reach x‖ :=
  (C.reach.le_opNorm _).trans (by gcongr; exact C.norm_sign_le _)

lemma norm_rate_le (t : ℝ) (x : H) : ‖C.rate t x‖ ≤ ‖C.reach‖ * ‖C.reach (C.free t x)‖ := by
  rw [rate_apply, norm_smul, norm_neg, Complex.norm_I, one_mul, LinearIsometryEquiv.norm_map]
  exact C.norm_force_le _

lemma inner_rate (t : ℝ) (x y : H) : ⟪C.rate t x, y⟫_ℂ = -⟪x, C.rate t y⟫_ℂ := by
  have h1 : ∀ a b, ⟪C.free (-t) a, b⟫_ℂ = ⟪a, C.free t b⟫_ℂ := fun a b => by
    rw [← (C.free t).inner_map_map, C.free_free_neg]
  have h2 : ∀ a b, ⟪C.free t a, b⟫_ℂ = ⟪a, C.free (-t) b⟫_ℂ := fun a b => by
    rw [← (C.free (-t)).inner_map_map, C.free_neg_free]
  rw [rate_apply, rate_apply, inner_smul_left, inner_smul_right, h1, C.inner_force, h2]
  simp

namespace IsMotion

variable {C} {χ η : ℝ → H}

lemma continuous (h : C.IsMotion χ) : Continuous χ :=
  continuous_iff_continuousAt.2 fun t => (h t).continuousAt

lemma sub (h : C.IsMotion χ) (h' : C.IsMotion η) : C.IsMotion fun t => χ t - η t := fun t => by
  rw [map_sub]
  exact (h t).sub (h' t)

/-- Overlaps with a fixed state change only by the force on that state. -/
lemma hasDerivAt_inner (h : C.IsMotion χ) (φ : H) (t : ℝ) :
    HasDerivAt (fun s => ⟪χ s, φ⟫_ℂ) (-⟪χ t, C.rate t φ⟫_ℂ) t := by
  have h1 := (h t).inner ℂ (hasDerivAt_const t φ)
  refine h1.congr_deriv ?_
  rw [inner_zero_right, zero_add, C.inner_rate]

/-- **Motions keep the norm.** -/
theorem norm_eq (h : C.IsMotion χ) (s t : ℝ) : ‖χ s‖ = ‖χ t‖ := by
  have h1 : ∀ r, HasDerivAt (fun s => ⟪χ s, χ s⟫_ℂ) 0 r := fun r => by
    refine ((h r).inner ℂ (h r)).congr_deriv ?_
    rw [C.inner_rate]
    ring
  have h2 := is_const_of_deriv_eq_zero (fun r => (h1 r).differentiableAt)
    (fun r => (h1 r).deriv) s t
  simp only [inner_self_eq_norm_sq_to_K] at h2
  have h3 : ‖χ s‖ ^ 2 = ‖χ t‖ ^ 2 := by exact_mod_cast h2
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3

/-- The distance between two motions doesn't change. -/
lemma norm_sub_eq (h : C.IsMotion χ) (h' : C.IsMotion η) (s t : ℝ) :
    ‖χ s - η s‖ = ‖χ t - η t‖ := (h.sub h').norm_eq s t

/-- There is one motion through a given state at a given time. -/
lemma unique (h : C.IsMotion χ) (h' : C.IsMotion η) {s : ℝ} (hs : χ s = η s) : χ = η := by
  funext t
  have := h.norm_sub_eq h' t s
  rw [hs, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at this
  exact this

end IsMotion

/-- **There is a motion through every state at every time.** -/
theorem exists_motion [CompleteSpace H] (s : ℝ) (x : H) : ∃ χ, C.IsMotion χ ∧ χ s = x := by
  let _ : NormedSpace ℝ H := NormedSpace.complexToReal
  have hb : ∀ t, ‖(C.rate (t + s)).restrictScalars ℝ‖ ≤ ‖C.reach‖ * ‖C.reach‖ := fun t => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    refine (C.norm_rate_le (t + s) y).trans ?_
    rw [mul_assoc]
    gcongr
    refine (C.reach.le_opNorm _).trans (le_of_eq ?_)
    rw [LinearIsometryEquiv.norm_map]
  obtain ⟨α, h0, hα⟩ := exists_solution_of_continuous_apply
    (A := fun t => (C.rate (t + s)).restrictScalars ℝ) (fun y hy => by
      have h1 : Continuous fun t => C.rate t (y (t - s)) :=
        C.continuous_rate_apply (hy.comp (continuous_id.sub continuous_const))
      have h2 := h1.comp (continuous_id.add (continuous_const (y := s)))
      simpa [Function.comp_def] using h2) hb x
  refine ⟨fun t => α (t - s), fun t => ?_, by simpa using h0⟩
  have h1 := (hα (t - s)).comp_sub_const t s
  simpa using h1

/-! ### A collision that ends in a given free motion -/

/-- The rate at which the force changes the free motion of `φ`. -/
def strength (φ : H) (t : ℝ) : ℝ := ‖C.rate t φ‖

lemma continuous_strength (φ : H) : Continuous (C.strength φ) :=
  (C.continuous_rate_apply (continuous_const (y := φ))).norm

lemma IsMotion.norm_sub_sq_le {χ : ℝ → H} (h : C.IsMotion χ) {φ : H} {s t : ℝ} (hs : χ s = φ)
    (hts : t ≤ s) : ‖χ t - φ‖ ^ 2 ≤ 2 * ‖φ‖ * ∫ r in t..s, C.strength φ r := by
  have hcr := C.continuous_rate_apply (continuous_const (y := φ))
  have h1 : ∫ r in t..s, -⟪χ r, C.rate r φ⟫_ℂ = ⟪χ s, φ⟫_ℂ - ⟪χ t, φ⟫_ℂ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h.hasDerivAt_inner φ r)
      ((h.continuous.inner hcr).neg.intervalIntegrable _ _)
  have h2 : ‖⟪χ s, φ⟫_ℂ - ⟪χ t, φ⟫_ℂ‖ ≤ ∫ r in t..s, ‖φ‖ * C.strength φ r := by
    rw [← h1]
    refine intervalIntegral.norm_integral_le_of_norm_le hts (Eventually.of_forall fun r _ => ?_)
      ((continuous_const.mul (C.continuous_strength φ)).intervalIntegrable _ _)
    rw [norm_neg, ← hs, h.norm_eq s r, hs]
    exact norm_inner_le_norm _ _
  rw [intervalIntegral.integral_const_mul] at h2
  have h3 := norm_sub_sq (𝕜 := ℂ) (χ t) φ
  have h4 : ‖χ t‖ = ‖φ‖ := by rw [h.norm_eq t s, hs]
  have h5 : RCLike.re ⟪χ s, φ⟫_ℂ = ‖φ‖ ^ 2 := by rw [hs, inner_self_eq_norm_sq]
  have h6 : RCLike.re (⟪χ s, φ⟫_ℂ - ⟪χ t, φ⟫_ℂ) ≤ ‖⟪χ s, φ⟫_ℂ - ⟪χ t, φ⟫_ℂ‖ := RCLike.re_le_norm _
  rw [map_sub, h5] at h6
  rw [h3, h4]
  nlinarith

/-- **Every free motion that the force changes only by a limited amount is the end of a collision.**
There is a motion that comes ever closer to it, and its state at the time `0` is close to `φ` if the
force does little to `φ`. -/
theorem exists_motion_tendsto_of_strength [CompleteSpace H] {φ : H}
    (hg : IntegrableOn (C.strength φ) (Ioi 0)) :
    ∃ χ, C.IsMotion χ ∧ Tendsto χ atTop (𝓝 φ) ∧
      ‖χ 0 - φ‖ ^ 2 ≤ 2 * ‖φ‖ * ∫ t in Ioi (0 : ℝ), C.strength φ t := by
  have hcg := C.continuous_strength φ
  have hg0 : ∀ t, 0 ≤ C.strength φ t := fun t => norm_nonneg _
  set L := ∫ t in Ioi (0 : ℝ), C.strength φ t with hL
  let ε : ℝ → ℝ := fun t => L - ∫ r in (0 : ℝ)..t, C.strength φ r
  have hlim : Tendsto ε atTop (𝓝 0) := by
    have := (intervalIntegral_tendsto_integral_Ioi 0 hg tendsto_id).const_sub L
    rwa [← hL, sub_self] at this
  have hle : ∀ s, 0 ≤ s → ∫ r in (0 : ℝ)..s, C.strength φ r ≤ L := fun s hs => by
    rw [intervalIntegral.integral_of_le hs]
    exact setIntegral_mono_set hg (Eventually.of_forall hg0)
      (Eventually.of_forall fun x hx => Ioc_subset_Ioi_self hx)
  have hε : ∀ t, 0 ≤ t → 0 ≤ ε t := fun t ht => sub_nonneg.2 (hle t ht)
  let β : ℝ → ℝ := fun t => √(2 * ‖φ‖ * ε t)
  have hβ : Tendsto β atTop (𝓝 0) := by
    have := (hlim.const_mul (2 * ‖φ‖)).sqrt
    rwa [mul_zero, Real.sqrt_zero] at this
  have hclose : ∀ {χ : ℝ → H} {s t : ℝ}, C.IsMotion χ → χ s = φ → 0 ≤ t → t ≤ s →
      ‖χ t - φ‖ ≤ β t := fun {χ s t} h hs ht hts => by
    refine Real.le_sqrt_of_sq_le ((h.norm_sub_sq_le C hs hts).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcg.intervalIntegrable (μ := volume) 0 t) (hcg.intervalIntegrable t s)
    have h2 := hle s (ht.trans hts)
    simp only [ε]
    linarith
  choose χ hχ hχs using fun n : ℕ => C.exists_motion (n : ℝ) φ
  have hdist : ∀ {n m : ℕ}, n ≤ m → ‖χ n 0 - χ m 0‖ ≤ β n := fun {n m} hnm => by
    rw [(hχ n).norm_sub_eq (hχ m) 0 n, hχs, norm_sub_rev]
    exact hclose (hχ m) (hχs m) n.cast_nonneg (by exact_mod_cast hnm)
  have hcauchy : CauchySeq fun n => χ n 0 := by
    refine cauchySeq_of_le_tendsto_0 (fun n : ℕ => 2 * β n) (fun n m N hn hm => ?_) ?_
    · have a := hdist hn
      have b := hdist hm
      rw [dist_eq_norm]
      have e : χ n 0 - χ m 0 = (χ N 0 - χ m 0) - (χ N 0 - χ n 0) := by abel
      rw [e]
      exact (norm_sub_le _ _).trans (by linarith)
    · simpa using (hβ.comp tendsto_natCast_atTop_atTop).const_mul 2
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨χ', hχ', hx0⟩ := C.exists_motion 0 x
  have hfin : ∀ t, 0 ≤ t → ‖χ' t - φ‖ ≤ β t := fun t ht => by
    have h1 : Tendsto (fun n => ‖x - χ n 0‖ + β t) atTop (𝓝 (0 + β t)) := by
      refine Tendsto.add_const _ ?_
      simpa [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.1 hx
    rw [zero_add] at h1
    refine ge_of_tendsto h1 ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)] with n hn
    have h2 : ‖χ' t - χ n t‖ = ‖x - χ n 0‖ := by rw [hχ'.norm_sub_eq (hχ n) t 0, hx0]
    have h3 := hclose (hχ n) (hχs n) ht hn
    have e : χ' t - φ = (χ' t - χ n t) + (χ n t - φ) := by abel
    rw [e]
    exact (norm_add_le _ _).trans (by linarith)
  refine ⟨χ', hχ', ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hβ
    filter_upwards [eventually_ge_atTop 0] with t ht using hfin t ht
  · have h1 := hfin 0 le_rfl
    have h2 : β 0 = √(2 * ‖φ‖ * L) := by simp [β, ε]
    have hL0 : 0 ≤ L := integral_nonneg hg0
    rw [h2] at h1
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).1 h1

/-- **Every free motion on which the force acts only for a limited time is the end of a collision.**
There is a motion that comes ever closer to it. -/
theorem exists_motion_tendsto [CompleteSpace H] {φ : H}
    (hφ : IntegrableOn (fun t => ‖C.reach (C.free t φ)‖) (Ioi 0)) :
    ∃ χ, C.IsMotion χ ∧ Tendsto χ atTop (𝓝 φ) := by
  obtain ⟨χ, h1, h2, -⟩ := C.exists_motion_tendsto_of_strength (φ := φ)
    ((hφ.const_mul ‖C.reach‖).mono' (C.continuous_strength φ).aestronglyMeasurable
      (Eventually.of_forall fun t => by
        rw [strength, Real.norm_of_nonneg (norm_nonneg _)]; exact C.norm_rate_le t φ))
  exact ⟨χ, h1, h2⟩

/-! ### A weak force lets every motion fly apart -/

/-- A quantity that feeds back on itself with a total weight below `1` has a finite total. -/
lemma integrableOn_of_feedback {a a₀ k : ℝ → ℝ} (ca : Continuous a) (ha : ∀ t, 0 ≤ a t)
    (ha₀ : ∀ t, 0 ≤ a₀ t) (hi : IntegrableOn a₀ (Ioi 0)) (mk : Measurable k)
    (hk : ∀ t, 0 ≤ k t) (hki : IntegrableOn k (Ioi 0)) (hκ : ∫ t in Ioi (0 : ℝ), k t < 1)
    (h : ∀ t, 0 < t → a t ≤ a₀ t + ∫ s in (0 : ℝ)..t, k (t - s) * a s) :
    IntegrableOn a (Ioi 0) := by
  set κ := ∫ t in Ioi (0 : ℝ), k t
  have hκ0 : 0 ≤ κ := integral_nonneg hk
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded ((∫ t in Ioi (0 : ℝ), a₀ t) / (1 - κ)) 0
    (b := fun T : ℝ => T) (l := atTop) (fun T => (ca.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    tendsto_id ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  let α : ℝ → ENNReal := (Ioc 0 T).indicator fun s => ENNReal.ofReal (a s)
  let K : ℝ → ENNReal := (Ioi 0).indicator fun r => ENNReal.ofReal (k r)
  have mα : Measurable α := (ca.measurable.ennreal_ofReal).indicator measurableSet_Ioc
  have mK : Measurable K := mk.ennreal_ofReal.indicator measurableSet_Ioi
  have hai : IntegrableOn a (Ioc 0 T) := (ca.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hX : ∫⁻ t, α t = ENNReal.ofReal (∫ t in (0 : ℝ)..T, a t) := by
    rw [lintegral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hT.le,
      ofReal_integral_eq_lintegral_ofReal hai (Eventually.of_forall ha)]
  have hKint : ∫⁻ r, K r = ENNReal.ofReal κ := by
    rw [lintegral_indicator measurableSet_Ioi,
      ofReal_integral_eq_lintegral_ofReal hki (Eventually.of_forall hk)]
  have hpt : ∀ t ∈ Ioc 0 T, ENNReal.ofReal (a t) ≤
      ENNReal.ofReal (a₀ t) + ∫⁻ s, K (t - s) * α s := fun t ht => by
    refine (ENNReal.ofReal_le_ofReal (h t ht.1)).trans (ENNReal.ofReal_add_le.trans ?_)
    gcongr
    rw [intervalIntegral.integral_of_le ht.1.le]
    have h1 : ENNReal.ofReal (∫ s in Ioc 0 t, k (t - s) * a s) ≤
        ∫⁻ s in Ioc 0 t, ENNReal.ofReal (k (t - s) * a s) := by
      by_cases hint : IntegrableOn (fun s => k (t - s) * a s) (Ioc 0 t)
      · rw [ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun s => mul_nonneg (hk _) (ha _))]
      · rw [integral_undef hint]; simp
    refine h1.trans ?_
    rw [← restrict_Ioo_eq_restrict_Ioc,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun s => ?_
    by_cases hs : s ∈ Ioo 0 t
    · have hs1 : t - s ∈ Ioi (0 : ℝ) := sub_pos.2 hs.2
      have hs2 : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
      simp only [indicator_of_mem hs, K, α, indicator_of_mem hs1, indicator_of_mem hs2]
      rw [ENNReal.ofReal_mul (hk _)]
    · simp [indicator_of_notMem hs]
  have hsum : ∫⁻ t, α t ≤ ENNReal.ofReal (∫ t in Ioi (0 : ℝ), a₀ t) +
      ENNReal.ofReal κ * ∫⁻ t, α t := by
    calc ∫⁻ t, α t = ∫⁻ t in Ioc 0 T, ENNReal.ofReal (a t) :=
          lintegral_indicator measurableSet_Ioc _
      _ ≤ ∫⁻ t in Ioc 0 T, (ENNReal.ofReal (a₀ t) + ∫⁻ s, K (t - s) * α s) :=
          setLIntegral_mono' measurableSet_Ioc hpt
      _ = (∫⁻ t in Ioc 0 T, ENNReal.ofReal (a₀ t)) + ∫⁻ t in Ioc 0 T, ∫⁻ s, K (t - s) * α s :=
          lintegral_add_right _ (Measurable.lintegral_prod_right'
            (f := fun q : ℝ × ℝ => K (q.1 - q.2) * α q.2)
            ((mK.comp (measurable_fst.sub measurable_snd)).mul (mα.comp measurable_snd)))
      _ ≤ (∫⁻ t in Ioi 0, ENNReal.ofReal (a₀ t)) + ∫⁻ t, ∫⁻ s, K (t - s) * α s := by
          gcongr
          · exact Ioc_subset_Ioi_self
          · exact Measure.restrict_le_self
      _ = _ := by
          rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall ha₀)]
          congr 1
          rw [lintegral_lintegral_swap ((mK.comp (measurable_fst.sub measurable_snd)).mul
            (mα.comp measurable_snd)).aemeasurable]
          have h2 : ∀ s, ∫⁻ t, K (t - s) * α s = ENNReal.ofReal κ * α s := fun s => by
            have m : Measurable fun t => K (t - s) := mK.comp (measurable_id.sub_const s)
            rw [lintegral_mul_const _ m,
              lintegral_sub_right_eq_self (fun t => K t) s, hKint]
          simp only [h2]
          rw [lintegral_const_mul _ mα]
  have hpos : 0 ≤ ∫ t in (0 : ℝ)..T, a t := intervalIntegral.integral_nonneg hT.le fun t _ => ha t
  have hA : 0 ≤ ∫ t in Ioi (0 : ℝ), a₀ t := integral_nonneg ha₀
  rw [hX, ← ENNReal.ofReal_mul hκ0, ← ENNReal.ofReal_add hA (mul_nonneg hκ0 hpos),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg hA (mul_nonneg hκ0 hpos))] at hsum
  have hn : ∫ t in (0 : ℝ)..T, ‖a t‖ = ∫ t in (0 : ℝ)..T, a t := by
    simp only [Real.norm_of_nonneg (ha _)]
  rw [hn, le_div_iff₀ (by linarith)]
  linarith

/-- The same collision watched backwards in time. -/
def reverse : Collision H where
  free t := C.free (-t)
  free_add s t x := by rw [neg_add, C.free_add]
  continuous_free x := (C.continuous_free x).comp continuous_neg
  reach := C.reach
  sign := -C.sign
  inner_reach := C.inner_reach
  inner_sign x y := by simp [C.inner_sign]
  norm_sign_le x := by simpa using C.norm_sign_le x

lemma reverse_rate (t : ℝ) (x : H) : C.reverse.rate t x = -C.rate (-t) x := by
  simp [rate_apply, reverse, force]

lemma reverse_reverse_isMotion {χ : ℝ → H} (h : C.reverse.IsMotion fun t => χ (-t)) :
    C.IsMotion χ := fun t => by
  have h1 := (h (-t)).scomp t (hasDerivAt_neg t)
  simpa [reverse_rate, Function.comp_def] using h1

lemma IsMotion.reverse {C : Collision H} {χ : ℝ → H} (h : C.IsMotion χ) :
    C.reverse.IsMotion fun t => χ (-t) := fun t => by
  have h1 := (h (-t)).scomp t (hasDerivAt_neg t)
  simpa [reverse_rate, Function.comp_def] using h1

/-- The state at a later time is the free motion of the first one plus what the force has added. -/
lemma IsMotion.reach_le {C : Collision H} [CompleteSpace H] {χ : ℝ → H} (h : C.IsMotion χ)
    {k : ℝ → ℝ} (hk : ∀ t, t ≠ 0 → ∀ y, ‖C.reach (C.free t (C.reach y))‖ ≤ k t * ‖y‖)
    {t : ℝ} (ht : 0 < t) (hki : IntegrableOn (fun s => k (t - s)) (Ioc 0 t)) :
    ‖C.reach (C.free t (χ t))‖ ≤ ‖C.reach (C.free t (χ 0))‖ +
      ∫ s in (0 : ℝ)..t, k (t - s) * ‖C.reach (C.free s (χ s))‖ := by
  have cr := C.continuous_rate_apply h.continuous
  have h1 : ∫ s in (0 : ℝ)..t, C.rate s (χ s) = χ t - χ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s) (cr.intervalIntegrable _ _)
  let L : H →L[ℂ] H := C.reach ∘L (C.free t).toContinuousLinearEquiv.toContinuousLinearMap
  have h2 : C.reach (C.free t (χ t)) = L (χ 0) + ∫ s in (0 : ℝ)..t, L (C.rate s (χ s)) := by
    rw [L.intervalIntegral_comp_comm (cr.intervalIntegrable _ _), h1, map_sub, add_sub_cancel]
    rfl
  have ca : Continuous fun s => ‖C.reach (C.free s (χ s))‖ :=
    (C.reach.continuous.comp (C.continuous_free_apply h.continuous)).norm
  rw [h2]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine intervalIntegral.norm_integral_le_of_norm_le ht.le ?_ ?_
  · have hne : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff]
    filter_upwards [hne] with s hs _
    have h3 : L (C.rate s (χ s)) =
        (-Complex.I) • C.reach (C.free (t - s) (C.reach (C.sign (C.reach (C.free s (χ s)))))) := by
      change C.reach (C.free t (C.rate s (χ s))) = _
      rw [rate_apply, map_smul, map_smul, ← C.free_add, ← sub_eq_add_neg]
      rfl
    rw [h3, norm_smul, norm_neg, Complex.norm_I, one_mul]
    have h4 := hk (t - s) (sub_ne_zero.2 (Ne.symm hs)) (C.sign (C.reach (C.free s (χ s))))
    refine h4.trans ?_
    have h5 := C.norm_sign_le (C.reach (C.free s (χ s)))
    by_cases hz : C.sign (C.reach (C.free s (χ s))) = 0
    · rw [hz, norm_zero, mul_zero]
      by_cases hy : C.reach (C.free s (χ s)) = 0
      · simp [hy]
      · exact mul_nonneg (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans
          (hk (t - s) (sub_ne_zero.2 (Ne.symm hs)) _)) (norm_pos_iff.2 hy)) (norm_nonneg _)
    · have h6 : 0 ≤ k (t - s) :=
        nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h4) (norm_pos_iff.2 hz)
      gcongr
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    exact hki.mul_continuousOn_of_subset ca.continuousOn measurableSet_Ioc isCompact_Icc
      Ioc_subset_Icc_self

/-- **A weak force of short range.** In the time `t` the free motion spreads the particles so far
that a state in reach of the force is in reach again with at most the share `k t`, and these shares
add up to less than `1`. A dense set of states stays in reach only for a limited time. -/
structure IsWeak (k : ℝ → ℝ) (D : Set H) : Prop where
  /-- the shares can be added up -/
  measurable : Measurable k
  /-- they aren't negative -/
  nonneg : ∀ t, 0 ≤ k t
  /-- they have a finite sum -/
  integrable : IntegrableOn k (Ioi 0)
  /-- and it is below `1` -/
  lt_one : ∫ t in Ioi (0 : ℝ), k t < 1
  /-- the share after the time `|t|`, before or after -/
  le : ∀ t, t ≠ 0 → ∀ y, ‖C.reach (C.free t (C.reach y))‖ ≤ k |t| * ‖y‖
  /-- these states are dense -/
  dense : Dense D
  /-- and leave the reach of the force -/
  leaves : ∀ φ ∈ D, Integrable fun t => ‖C.reach (C.free t φ)‖

variable {C} {k : ℝ → ℝ} {D : Set H}

lemma IsWeak.reverse (h : C.IsWeak k D) : C.reverse.IsWeak k D where
  measurable := h.measurable
  nonneg := h.nonneg
  integrable := h.integrable
  lt_one := h.lt_one
  le t ht y := by simpa [Collision.reverse] using h.le (-t) (neg_ne_zero.2 ht) y
  dense := h.dense
  leaves φ hφ := (h.leaves φ hφ).comp_neg

/-- A motion that starts in a state of `D` is in reach of the force for a limited time. -/
theorem IsWeak.integrableOn_reach [CompleteSpace H] (h : C.IsWeak k D) {χ : ℝ → H}
    (hχ : C.IsMotion χ) (h0 : χ 0 ∈ D) :
    IntegrableOn (fun t => ‖C.reach (C.free t (χ t))‖) (Ioi 0) := by
  refine integrableOn_of_feedback (a₀ := fun t => ‖C.reach (C.free t (χ 0))‖)
    (C.reach.continuous.comp (C.continuous_free_apply hχ.continuous)).norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (h.leaves _ h0).integrableOn h.measurable
    h.nonneg h.integrable h.lt_one fun t ht => ?_
  have hki : IntegrableOn (fun s => k (t - s)) (Ioc 0 t) := by
    have h1 : IntervalIntegrable k volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).2
        (h.integrable.mono_set Ioc_subset_Ioi_self)
    have h2 := (h1.comp_sub_left t).symm
    rw [sub_zero, sub_self] at h2
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).1 h2
  have h3 := hχ.reach_le (k := fun t => k |t|) h.le ht (hki.congr_fun (fun s hs => by
    simp only [abs_of_nonneg (sub_nonneg.2 hs.2)]) measurableSet_Ioc)
  refine h3.trans (le_of_eq ?_)
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht.le] at hs
  simp only [abs_of_nonneg (sub_nonneg.2 hs.2)]

/-- **After a collision with a weak force of short range the particles always fly apart freely.**
Seen from a frame that follows the free motion, every motion comes to rest. -/
theorem IsWeak.exists_tendsto [CompleteSpace H] (h : C.IsWeak k D) {χ : ℝ → H}
    (hχ : C.IsMotion χ) : ∃ φ, Tendsto χ atTop (𝓝 φ) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨y, hyD, hy⟩ := Metric.dense_iff.1 h.dense (χ 0) (ε / 3) (by positivity)
  rw [mem_ball_iff_norm] at hyD
  obtain ⟨η, hη, hη0⟩ := C.exists_motion 0 y
  have h1 := h.integrableOn_reach hη (by rwa [hη0])
  have h2 : IntegrableOn (fun t => C.rate t (η t)) (Ioi 0) :=
    (h1.const_mul ‖C.reach‖).mono' (C.continuous_rate_apply hη.continuous).aestronglyMeasurable
      (Eventually.of_forall fun t => C.norm_rate_le t _)
  have h3 := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (fun t _ => hη t) h2
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 h3.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have a := hN n hn
  have b : ∀ t, ‖χ t - η t‖ < ε / 3 := fun t => by
    rw [hχ.norm_sub_eq hη t 0, hη0, norm_sub_rev]; exact hyD
  rw [dist_eq_norm] at a ⊢
  have e : χ n - χ N = (χ n - η n) + (η n - η N) - (χ N - η N) := by abel
  rw [e]
  refine (norm_sub_le _ _).trans_lt ?_
  have := norm_add_le (χ n - η n) (η n - η N)
  linarith [b n, b N]

/-- For every free motion at late times there is one motion that turns into it. -/
theorem IsWeak.existsUnique_tendsto [CompleteSpace H] (h : C.IsWeak k D) (φ : H) :
    ∃! χ, C.IsMotion χ ∧ Tendsto χ atTop (𝓝 φ) := by
  have key : ∀ {χ η : ℝ → H} {a b : H}, C.IsMotion χ → C.IsMotion η → Tendsto χ atTop (𝓝 a) →
      Tendsto η atTop (𝓝 b) → ∀ t, ‖χ t - η t‖ = ‖a - b‖ := fun {χ η a b} h1 h2 h3 h4 t => by
    refine tendsto_nhds_unique ?_ (h3.sub h4).norm
    simp only [h1.norm_sub_eq h2 _ t]
    exact tendsto_const_nhds
  obtain ⟨u, huD, hu⟩ := mem_closure_iff_seq_limit.1 (h.dense φ)
  choose χ hχ hlim using fun n => C.exists_motion_tendsto (h.leaves _ (huD n)).integrableOn
  have hc : CauchySeq fun n => χ n 0 := by
    have := hu.cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [dist_eq_norm, key (hχ _) (hχ _) (hlim _) (hlim _)] using this
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨χ', hχ', hx0⟩ := C.exists_motion 0 x
  obtain ⟨φ', hφ'⟩ := h.exists_tendsto hχ'
  have he : φ' = φ := by
    refine tendsto_nhds_unique (f := u) (l := atTop) ?_ hu
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 := tendsto_iff_norm_sub_tendsto_zero.1 hx
    refine h1.congr fun n => ?_
    rw [← key (hχ n) hχ' (hlim n) hφ' 0, hx0]
  refine ⟨χ', ⟨hχ', he ▸ hφ'⟩, fun η hη => ?_⟩
  refine hη.1.unique hχ' (s := 0) ?_
  have := key hη.1 hχ' hη.2 (he ▸ hφ') 0
  rwa [sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at this

/-- **Every collision has one outcome, and every outcome comes from one collision.** The free motion
`φ` long before the collision fixes the free motion `S φ` long after it. The map `S` is linear,
keeps every overlap and reaches every state, so no atoms are lost and none stay together. -/
theorem IsWeak.exists_scattering [CompleteSpace H] (h : C.IsWeak k D) :
    ∃ S : H ≃ₗᵢ[ℂ] H, ∀ χ, C.IsMotion χ →
      ∃ φ, Tendsto χ atBot (𝓝 φ) ∧ Tendsto χ atTop (𝓝 (S φ)) := by
  have hin : ∀ φ, ∃ χ, C.IsMotion χ ∧ Tendsto χ atBot (𝓝 φ) := fun φ => by
    obtain ⟨χ, ⟨h1, h2⟩, -⟩ := h.reverse.existsUnique_tendsto φ
    refine ⟨fun t => χ (-t), C.reverse_reverse_isMotion (by simpa using h1), ?_⟩
    exact h2.comp tendsto_neg_atBot_atTop
  have hpast : ∀ {χ}, C.IsMotion χ → ∃ φ, Tendsto χ atBot (𝓝 φ) := fun {χ} hχ => by
    obtain ⟨φ, hφ⟩ := h.reverse.exists_tendsto hχ.reverse
    refine ⟨φ, ?_⟩
    simpa [Function.comp_def] using hφ.comp tendsto_neg_atBot_atTop
  choose χ hχ hb using hin
  choose S hS using fun φ => h.exists_tendsto (hχ φ)
  have key : ∀ {χ η : ℝ → H} {a b : H}, C.IsMotion χ → C.IsMotion η → Tendsto χ atBot (𝓝 a) →
      Tendsto η atBot (𝓝 b) → ∀ t, ‖χ t - η t‖ = ‖a - b‖ := fun {χ η a b} h1 h2 h3 h4 t => by
    refine tendsto_nhds_unique ?_ (h3.sub h4).norm
    simp only [h1.norm_sub_eq h2 _ t]
    exact tendsto_const_nhds
  have hsame : ∀ {η : ℝ → H} {a : H}, C.IsMotion η → Tendsto η atBot (𝓝 a) → η = χ a :=
    fun {η a} h1 h2 => h1.unique (hχ a) (s := 0) (by
      have := key h1 (hχ a) h2 (hb a) 0
      rwa [sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at this)
  have hadd : ∀ a b, S (a + b) = S a + S b := fun a b => by
    have h1 : C.IsMotion fun t => χ a t + χ b t := fun t => by
      rw [map_add]; exact (hχ a t).add (hχ b t)
    have h2 := hsame h1 ((hb a).add (hb b))
    refine tendsto_nhds_unique (hS (a + b)) ?_
    rw [← h2]
    exact (hS a).add (hS b)
  have hsmul : ∀ (c : ℂ) a, S (c • a) = c • S a := fun c a => by
    have h1 : C.IsMotion fun t => c • χ a t := fun t => by
      rw [map_smul]; exact (hχ a t).const_smul c
    have h2 := hsame h1 ((hb a).const_smul c)
    refine tendsto_nhds_unique (hS (c • a)) ?_
    rw [← h2]
    exact (hS a).const_smul c
  have hnorm : ∀ a, ‖S a‖ = ‖a‖ := fun a => by
    have h1 := tendsto_nhds_unique (hS a).norm
      (by simp only [(hχ a).norm_eq _ 0]; exact tendsto_const_nhds)
    have h2 := tendsto_nhds_unique (hb a).norm
      (by simp only [(hχ a).norm_eq _ 0]; exact tendsto_const_nhds)
    rw [h1, h2]
  let S' : H →ₗᵢ[ℂ] H := ⟨⟨⟨S, hadd⟩, hsmul⟩, hnorm⟩
  have hsurj : Function.Surjective S' := fun φ => by
    obtain ⟨η, ⟨h1, h2⟩, -⟩ := h.existsUnique_tendsto φ
    obtain ⟨a, ha⟩ := hpast h1
    refine ⟨a, tendsto_nhds_unique (hS a) ?_⟩
    rwa [← hsame h1 ha]
  refine ⟨LinearIsometryEquiv.ofSurjective S' hsurj, fun η hη => ?_⟩
  obtain ⟨a, ha⟩ := hpast hη
  refine ⟨a, ha, ?_⟩
  rw [hsame hη ha]
  exact hS a

end Collision

end

end PhyslibQuantumMechanics.Dynamics
