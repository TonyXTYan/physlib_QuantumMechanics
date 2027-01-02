/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.FibreBound
import PhyslibQuantumMechanics.Dynamics.PairForce
import PhyslibQuantumMechanics.QuantumFields.PairScattering

/-!
# Three particles with weak forces always fly apart

## Overview

With strong forces three particles can stay together, or two of them can. This file shows that with
weak forces none of this happens. Every motion of the three turns into free motion long before and
long after the collision, and each collision has exactly one outcome.

Two of the forces always share a particle. While that particle moves freely between two collisions,
it spreads out, so the chance that it meets the third one falls off like `1/t³`. The sum of all
repeated collisions is then finite. This is where the proof needs that there are only three
particles: with four, two separate pairs don't share one.

## Key results

* `free` : three particles that move freely, each at its own rate.
* `turnRound` : naming the three particles in a different order.
* `small_same`, `small_share` : how much of a state comes back into reach of the same force, and of
  a force that shares a particle.
* `exists_strength` : **three particles with weak forces always fly apart freely**, and each
  collision has one outcome.

## Hypotheses

Three dimensions, three positive rates `τ = 2π²ħ/m`, and a measurable potential for each two of the
particles of at most `c/(1 + r²)ˢ` over `ħ`, for one power `2s > 3` and a small enough `c > 0`. The
file shows that there is such a `c`. It depends on the masses and on `s`. The places of all three
particles are included, so the centre of mass is free to move.
-/

namespace PhyslibQuantumMechanics.Dynamics

open Filter MeasureTheory Set Complex SchwartzMap
open FreeWaves PairMotion Copies PhyslibQuantumMechanics.QuantumFields
open PhyslibQuantumMechanics.QuantumFields.PairScattering
open PhyslibQuantumMechanics.ReferenceFrames.Relativistic
open scoped InnerProductSpace Topology ComplexConjugate

noncomputable section

/-! ### A force is weak if its reach comes back with a small share -/

/-- A force is weak if what it reaches comes back into reach with a share that is small and falls
off like `1/t^(3/2)`. -/
theorem Collision.exists_isWeak_of_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (C : Collision H) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + 2 * b < 1)
    (h0 : ∀ x, C.reach x = 0 → x = 0)
    (h1 : ∀ t x, ‖C.reach (C.free t (C.reach x))‖ ≤ a * ‖x‖)
    (h2 : ∀ t, t ≠ 0 → ∀ x,
      ‖C.reach (C.free t (C.reach x))‖ ≤ b * |t| ^ (-(3 / 2) : ℝ) * ‖x‖) :
    ∃ k, C.IsWeak k (range C.reach) := by
  have hI := ShortRange.integral_bump a b one_pos
  have hle : ∀ t, t ≠ 0 → ∀ y,
      ‖C.reach (C.free t (C.reach y))‖ ≤ ShortRange.bump a b 1 |t| * ‖y‖ := fun t ht y => by
    unfold ShortRange.bump
    split_ifs
    · exact h1 t y
    · exact h2 t ht y
  refine ⟨ShortRange.bump a b 1, ShortRange.measurable_bump _ _ _, fun t => ?_, hI.1, ?_, hle, ?_,
    ?_⟩
  · unfold ShortRange.bump
    split_ifs with h
    · exact ha
    · have : 0 ≤ t := zero_le_one.trans (not_le.1 h).le
      positivity
  · rw [hI.2, Real.sqrt_one, mul_one, div_one]
    exact hab
  · have e : range C.reach = (LinearMap.range C.reach.toLinearMap : Set H) := rfl
    rw [e, Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_orthogonal] at hx
    refine h0 x (inner_self_eq_zero (𝕜 := ℂ).1 ?_)
    rw [← C.inner_reach]
    exact hx _ ⟨C.reach x, rfl⟩
  · rintro _ ⟨y, rfl⟩
    refine ShortRange.integrable_of_le_bump (a := a * ‖y‖) (b := b * ‖y‖) one_pos
      (C.reach.continuous.comp (C.continuous_free _)).norm fun t ht => ?_
    rw [abs_norm]
    refine (hle t ht y).trans (le_of_eq ?_)
    unfold ShortRange.bump
    split_ifs <;> ring

namespace WeakTrio

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Three particles that move freely -/

variable (V) in
/-- The size of a region of three positions. -/
abbrev places : Measure (V × V × V) := (volume : Measure V).prod (both V)

variable (V) in
/-- The wave functions of three particles. -/
abbrev Triple := Lp ℂ 2 (places V)

variable {B : Type*} [Countable B] (u : HilbertBasis B ℂ (Wave V))

/-- The functions of three positions as copies of the waves of the first particle. -/
def inFirst : Copies (B × B) (Wave V) (Triple V) := first u (productBasis u u)

/-- And as copies of the functions of the positions of the other two. -/
def inRest : Copies B (Pair V) (Triple V) := second u (productBasis u u)

lemma inFirst_lift (A : Wave V →L[ℂ] Wave V) (f : Wave V) (x : Pair V) :
    (inFirst u).lift A (product f x) = product (A f) x := first_lift _ _ A f x

lemma inRest_lift (A : Pair V →L[ℂ] Pair V) (f : Wave V) (x : Pair V) :
    (inRest u).lift A (product f x) = product f (A x) := second_lift _ _ A f x

lemma first_rest (A : Wave V →L[ℂ] Wave V) (A' : Pair V →L[ℂ] Pair V) (x : Triple V) :
    (inFirst u).lift A ((inRest u).lift A' x) = (inRest u).lift A' ((inFirst u).lift A x) :=
  first_second u (productBasis u u) A A' x

include u in
/-- Two maps are the same if they agree on products of three waves. -/
lemma ext_three {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] {A A' : Triple V →L[ℂ] G}
    (h : ∀ f g k : Wave V, A (product f (product g k)) = A' (product f (product g k))) : A = A' :=
  ext_product u (productBasis u u) fun f x =>
    congrArg (fun T : Pair V →L[ℂ] G => T x) (ext_product u u (A := A ∘L withLeft f)
      (A' := A' ∘L withLeft f) fun g k => h f g k)

/-- **Three particles that move freely**, each at its own rate. -/
def free (τ : Fin 3 → ℝ) (t : ℝ) : Triple V ≃ₗᵢ[ℂ] Triple V :=
  ((inFirst u).liftEquiv (drift (τ 0 * t))).trans
    ((inRest u).liftEquiv (pairFree u u (τ 1) (τ 2) t))

lemma free_apply (τ : Fin 3 → ℝ) (t : ℝ) (x : Triple V) : free u τ t x =
    (inRest u).lift (asMap (pairFree u u (τ 1) (τ 2) t))
      ((inFirst u).lift (asMap (drift (τ 0 * t))) x) := rfl

lemma free_product (τ : Fin 3 → ℝ) (t : ℝ) (f g k : Wave V) :
    free u τ t (product f (product g k)) =
      product (drift (τ 0 * t) f) (product (drift (τ 1 * t) g) (drift (τ 2 * t) k)) := by
  rw [free_apply, inFirst_lift, inRest_lift, asMap_apply, asMap_apply, pairFree_product]

lemma free_add (τ : Fin 3 → ℝ) (s t : ℝ) (x : Triple V) :
    free u τ (s + t) x = free u τ s (free u τ t x) := by
  have h : asMap (free u τ (s + t)) = asMap (free u τ s) ∘L asMap (free u τ t) :=
    ext_three u fun f g k => by
      rw [ContinuousLinearMap.comp_apply, asMap_apply, asMap_apply, asMap_apply, free_product,
        free_product, free_product, mul_add, mul_add, mul_add, drift_add, drift_add, drift_add]
  exact congrArg (fun T : Triple V →L[ℂ] Triple V => T x) h

lemma continuous_free (τ : Fin 3 → ℝ) (x : Triple V) : Continuous fun t => free u τ t x := by
  have h1 : Continuous fun t => (inFirst u).liftEquiv (drift (τ 0 * t)) x :=
    (inFirst u).continuous_liftEquiv (A := fun t => drift (τ 0 * t))
      (fun f => (continuous_drift f).comp (continuous_const.mul continuous_id)) x
  have h2 : ∀ y, Continuous fun t => (inRest u).liftEquiv (pairFree u u (τ 1) (τ 2) t) y :=
    (inRest u).continuous_liftEquiv fun f => continuous_pairFree u u (τ 1) (τ 2) f
  have h3 := continuous_moving h2 h1
  exact h3

/-! ### Naming the particles in a different order -/

/-- The places of the particles, with the first one named last. -/
def turnPlaces : V × V × V ≃ᵐ V × V × V :=
  (MeasurableEquiv.prodComm (α := V) (β := V × V)).trans MeasurableEquiv.prodAssoc

lemma measurePreserving_turnPlaces :
    MeasurePreserving (turnPlaces (V := V)) (places V) (places V) :=
  (measurePreserving_prodAssoc volume volume volume).comp Measure.measurePreserving_swap

/-- **Naming the particles in a different order.** -/
def turnRound : Triple V ≃ₗᵢ[ℂ] Triple V := transport turnPlaces measurePreserving_turnPlaces

lemma turnRound_ae (x : Triple V) :
    turnRound x =ᵐ[places V] fun q => x (q.2.2, q.1, q.2.1) := transport_ae _ _ x

lemma product_three_ae (f g k : Wave V) : product f (product g k) =ᵐ[places V]
    fun q => f q.1 * (g q.2.1 * k q.2.2) := by
  filter_upwards [product_ae f (product g k),
    Measure.quasiMeasurePreserving_snd.ae (product_ae g k)] with q h1 h2
  rw [h1, h2]

lemma turnRound_product (f g k : Wave V) :
    turnRound (product f (product g k)) = product g (product k f) := by
  refine Lp.ext ?_
  filter_upwards [turnRound_ae (product f (product g k)),
    (measurePreserving_turnPlaces.symm _).quasiMeasurePreserving.ae (product_three_ae f g k),
    product_three_ae g k f] with q h1 h2 h3
  rw [h1, h3]
  refine Eq.trans h2 ?_
  change f q.2.2 * (g q.1 * k q.2.1) = _
  ring

/-- Each particle keeps its rate. -/
lemma turnRound_free (τ : Fin 3 → ℝ) (t : ℝ) (x : Triple V) :
    turnRound (free u τ t x) = free u (fun i => τ (i + 1)) t (turnRound x) := by
  have h : asMap turnRound ∘L asMap (free u τ t) =
      asMap (free u (fun i => τ (i + 1)) t) ∘L asMap turnRound := ext_three u fun f g k => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, asMap_apply, asMap_apply,
      asMap_apply, asMap_apply, free_product, turnRound_product, turnRound_product, free_product]
    rfl
  exact congrArg (fun T : Triple V →L[ℂ] Triple V => T x) h

/-- A map on the second particle. -/
lemma rest_one (A : Wave V →L[ℂ] Wave V) (x : Triple V) :
    turnRound ((inRest u).lift ((one u u).lift A) x) = (inFirst u).lift A (turnRound x) := by
  have h : asMap turnRound ∘L (inRest u).lift ((one u u).lift A) =
      (inFirst u).lift A ∘L asMap turnRound := ext_three u fun f g k => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, asMap_apply, asMap_apply,
      inRest_lift, one_lift, turnRound_product, turnRound_product, inFirst_lift]
  exact congrArg (fun T : Triple V →L[ℂ] Triple V => T x) h

/-- A map on the third particle. -/
lemma rest_two (A : Wave V →L[ℂ] Wave V) (x : Triple V) :
    (inRest u).lift ((two u u).lift A) (turnRound x) = turnRound ((inFirst u).lift A x) := by
  have h : (inRest u).lift ((two u u).lift A) ∘L asMap turnRound =
      asMap turnRound ∘L (inFirst u).lift A := ext_three u fun f g k => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, asMap_apply, asMap_apply,
      inFirst_lift, turnRound_product, turnRound_product, inRest_lift, two_lift]
  exact congrArg (fun T : Triple V →L[ℂ] Triple V => T x) h

/-! ### The distances -/

/-- The vector between two of the particles. Number `i` leaves particle `i` out. -/
def between : Fin 3 → V × V × V → V
  | 0, q => q.2.1 - q.2.2
  | 1, q => q.2.2 - q.1
  | 2, q => q.1 - q.2.1

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma continuous_between (i : Fin 3) : Continuous (between (V := V) i) := by
  match i with
  | 0 => exact (by fun_prop : Continuous fun q : V × V × V => q.2.1 - q.2.2)
  | 1 => exact (by fun_prop : Continuous fun q : V × V × V => q.2.2 - q.1)
  | 2 => exact (by fun_prop : Continuous fun q : V × V × V => q.1 - q.2.1)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma between_turn (i : Fin 3) (q : V × V × V) :
    between i (q.2.2, q.1, q.2.1) = between (i + 2) q := by
  fin_cases i <;> rfl

/-! ### The reach of each force -/

variable (s : ℝ)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma envelope_pos (x : V) : 0 < ShortRange.envelope V s x :=
  Real.rpow_pos_of_pos (by positivity) _

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma envelope_sq (x : V) : ShortRange.envelope V s x ^ 2 = (1 + ‖x‖ ^ 2) ^ (-s) := by
  rw [ShortRange.envelope, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma continuous_envelope : Continuous (ShortRange.envelope V s) :=
  (Function.hasTemperateGrowth_one_add_norm_sq_rpow V (-s / 2)).1.continuous

variable {s} (hs : 3 / 2 < s)

include hs in
lemma integrable_envelope (hV : Module.finrank ℝ V = 3) :
    Integrable fun x : V => ShortRange.envelope V s x ^ 2 := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := V) (μ := volume) (r := 2 * s)
    (by rw [hV]; push_cast; linarith)
  simpa only [envelope_sq, show -(2 * s) / 2 = -s by ring] using h

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
include hs in
lemma norm_envelope_le (x : V) : ‖(ShortRange.envelope V s x : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (envelope_pos s x).le]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖x‖]) (by linarith)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma continuous_ofReal_envelope : Continuous fun x : V => (ShortRange.envelope V s x : ℂ) :=
  Complex.continuous_ofReal.comp (continuous_envelope s)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma continuous_shareAt (i : Fin 3) :
    Continuous fun q : V × V × V => (ShortRange.envelope V s (between i q) : ℂ) :=
  continuous_ofReal_envelope.comp (continuous_between i)

/-- What is in reach of the force number `i`. -/
def share (i : Fin 3) : Triple V →L[ℂ] Triple V :=
  mult (fun q : V × V × V => (ShortRange.envelope V s (between i q) : ℂ)) 1
    (continuous_shareAt i).measurable.aestronglyMeasurable fun _ => norm_envelope_le hs _

lemma share_ae (i : Fin 3) (x : Triple V) : share hs i x =ᵐ[places V]
    fun q => (ShortRange.envelope V s (between i q) : ℂ) * x q := mult_ae _ _ x

lemma norm_share_le (i : Fin 3) (x : Triple V) : ‖share hs i x‖ ≤ ‖x‖ :=
  (norm_mult_apply_le _ _ x).trans_eq (one_mul _)

lemma turnRound_share (i : Fin 3) (x : Triple V) :
    turnRound (share hs i x) = share hs (i + 2) (turnRound x) := by
  refine Lp.ext ?_
  filter_upwards [turnRound_ae (share hs i x),
    (measurePreserving_turnPlaces.symm _).quasiMeasurePreserving.ae (share_ae hs i x),
    share_ae hs (i + 2) (turnRound x), turnRound_ae x] with q h1 h2 h3 h4
  rw [h1, h3, h4]
  refine Eq.trans h2 ?_
  change (ShortRange.envelope V s (between i (q.2.2, q.1, q.2.1)) : ℂ) * x (q.2.2, q.1, q.2.1) = _
  rw [between_turn]

/-- The first particle doesn't feel the force between the other two. -/
lemma share_zero_first (A : Wave V →L[ℂ] Wave V) (x : Triple V) :
    share hs 0 ((inFirst u).lift A x) = (inFirst u).lift A (share hs 0 x) := by
  have mg : Measurable fun y : V × V => (ShortRange.envelope V s (y.1 - y.2) : ℂ) :=
    (continuous_ofReal_envelope.comp (by fun_prop)).measurable
  have h := first_mult_snd u (productBasis u u) A mg (fun _ => norm_envelope_le hs _) x
  exact h.symm

/-- The second particle doesn't feel the force between the other two. -/
lemma share_one_second (A : Wave V →L[ℂ] Wave V) (x : Triple V) :
    share hs 1 ((inRest u).lift ((one u u).lift A) x) =
      (inRest u).lift ((one u u).lift A) (share hs 1 x) := by
  refine turnRound.injective ?_
  rw [turnRound_share, rest_one, rest_one, turnRound_share]
  exact share_zero_first u hs A _

/-- The third particle doesn't feel the force between the other two. -/
lemma share_two_third (A : Wave V →L[ℂ] Wave V) (x : Triple V) :
    share hs 2 ((inRest u).lift ((two u u).lift A) x) =
      (inRest u).lift ((two u u).lift A) (share hs 2 x) := by
  obtain ⟨y, rfl⟩ := turnRound.surjective x
  have h : ∀ z : Triple V, share hs 2 (turnRound z) = turnRound (share hs 0 z) := fun z =>
    (turnRound_share hs 0 z).symm
  rw [rest_two, h, h, rest_two, share_zero_first]

/-! ### How much comes back into reach -/

/-- What was in reach of the force `j` comes into reach of the force `i` with a share that falls off
like `1/t^(3/2)`. -/
def Small (τ : Fin 3 → ℝ) (i j : Fin 3) : Prop := ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, t ≠ 0 → ∀ x : Triple V,
  ‖share hs i (free u τ t (share hs j x))‖ ≤ K * |t| ^ (-(3 / 2) : ℝ) * ‖x‖

variable {u hs} in
lemma Small.turn {τ : Fin 3 → ℝ} {i j : Fin 3}
    (h : Small u hs (fun i => τ (i + 1)) (i + 2) (j + 2)) : Small u hs τ i j := by
  obtain ⟨K, hK, h⟩ := h
  refine ⟨K, hK, fun t ht x => ?_⟩
  have h1 := h t ht (turnRound x)
  rwa [← turnRound_share, ← turnRound_free, ← turnRound_share, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map] at h1

/-- The force of a particle that stands still at `z`. -/
def forceAt (hV : Module.finrank ℝ V = 3) (z : V) : ShortRange.Force V where
  w x := ShortRange.envelope V s (x - z)
  j _ := 0
  M := 1
  N := (∫ x : V, ShortRange.envelope V s x ^ 2) + 1
  smooth := by
    have h1 : (fun x : V => (ShortRange.envelope V s x : ℂ)).HasTemperateGrowth :=
      Complex.ofRealCLM.hasTemperateGrowth.comp
        (Function.hasTemperateGrowth_one_add_norm_sq_rpow V (-s / 2))
    exact h1.comp (Function.HasTemperateGrowth.id.sub (Function.HasTemperateGrowth.const z))
  measurable_j := measurable_const
  abs_j_le _ := by simp
  abs_w_le x := by
    have h := norm_envelope_le hs (x - z)
    rwa [Complex.norm_real, Real.norm_eq_abs] at h
  M_pos := one_pos
  integrable_sq := (integrable_envelope hs hV).comp_sub_right z
  integral_sq_le := by
    rw [integral_sub_right_eq_self (fun x : V => ShortRange.envelope V s x ^ 2) z]
    linarith
  N_pos := by
    have : 0 ≤ ∫ x : V, ShortRange.envelope V s x ^ 2 := integral_nonneg fun x => sq_nonneg _
    linarith

/-- A wave that was in reach of one force comes into reach of another one with a small share. -/
lemma reach_cross (F G : ShortRange.Force V) {θ : ℝ} (hθ : θ ≠ 0) (x : Wave V) :
    ‖F.reach (drift θ (G.reach x))‖ ≤ ShortRange.Force.spread V θ * (√F.N * √G.N) * ‖x‖ := by
  refine ShortRange.dense_smooth.induction_on
    (p := fun x => ‖F.reach (drift θ (G.reach x))‖ ≤
      ShortRange.Force.spread V θ * (√F.N * √G.N) * ‖x‖) x
    (isClosed_le ((F.reach.continuous.comp ((drift θ).continuous.comp G.reach.continuous)).norm)
      (by fun_prop)) fun g => ?_
  have h0 := ShortRange.Force.spread_nonneg (V := V) θ
  rw [G.reach_smooth]
  refine (F.norm_reach_drift_le hθ (G.cut g)).trans ?_
  calc ShortRange.Force.spread V θ * √F.N * ∫ x, ‖G.cut g x‖
      ≤ ShortRange.Force.spread V θ * √F.N * (√G.N * ‖(g.toLp 2 : Wave V)‖) := by
        gcongr; exact G.integral_cut_le g
    _ = _ := by ring

/-- The bound in `small_same` and `small_share`, for the rate `τ` of what spreads. -/
def size (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (s τ : ℝ) : ℝ :=
  ShortRange.Force.pace τ * ((∫ x : V, ShortRange.envelope V s x ^ 2) + 1)

lemma size_nonneg {τ : ℝ} (hτ : 0 < τ) : 0 ≤ size V s τ := by
  have h1 := (ShortRange.Force.pace_pos hτ).le
  have h2 : 0 ≤ ∫ x : V, ShortRange.envelope V s x ^ 2 := integral_nonneg fun x => sq_nonneg _
  unfold size
  positivity

lemma forceAt_cross (hV : Module.finrank ℝ V = 3) (z z' : V) {τ : ℝ} (hτ : 0 < τ) {t : ℝ}
    (ht : t ≠ 0) (x : Wave V) : ‖(forceAt hs hV z).reach (drift (τ * t)
      ((forceAt hs hV z').reach x))‖ ≤ size V s τ * |t| ^ (-(3 / 2) : ℝ) * ‖x‖ := by
  refine (reach_cross _ _ (mul_ne_zero hτ.ne' ht) x).trans (le_of_eq ?_)
  have h1 : √(forceAt hs hV z).N * √(forceAt hs hV z').N =
      (∫ x : V, ShortRange.envelope V s x ^ 2) + 1 :=
    Real.mul_self_sqrt (forceAt hs hV z).N_pos.le
  rw [h1, ShortRange.Force.spread_three hV hτ, size, ShortRange.Force.pace]
  ring

/-- **The same force again.** The two particles have to come together once more. -/
theorem small_same (hV : Module.finrank ℝ V = 3) {τ : Fin 3 → ℝ} (h : 0 < τ 1 + τ 2) :
    Small u hs τ 0 0 := by
  refine ⟨size V s (τ 1 + τ 2), size_nonneg h, fun t ht x => ?_⟩
  have me : Measurable fun x : V => (ShortRange.envelope V s x : ℂ) :=
    continuous_ofReal_envelope.measurable
  have h0 : ∀ y, share hs 0 y = (inRest u).lift (apart me (norm_envelope_le hs)) y := fun y =>
    congrArg (fun T : Triple V →L[ℂ] Triple V => T y) (ext_product (A := share hs 0)
      (A' := (inRest u).lift (apart me (norm_envelope_le hs))) u (productBasis u u) fun f k => by
        rw [inRest_lift]
        refine Lp.ext ?_
        filter_upwards [share_ae hs 0 (product f k), product_ae f k,
          product_ae f (apart me (norm_envelope_le hs) k),
          Measure.quasiMeasurePreserving_snd.ae (apart_ae me (norm_envelope_le hs) k)]
          with q e1 e2 e3 e4
        have e4' : (apart me (norm_envelope_le hs) k : Pair V) q.2 =
          (ShortRange.envelope V s (q.2.1 - q.2.2) : ℂ) * k q.2 := e4
        rw [e1, e2, e3, e4']
        change (ShortRange.envelope V s (q.2.1 - q.2.2) : ℂ) * (f q.1 * k q.2) = _
        ring)
  have h2 : ∀ y : Pair V, ‖apart me (norm_envelope_le hs) (pairFree u u (τ 1) (τ 2) t
      (apart me (norm_envelope_le hs) y))‖ ≤
        size V s (τ 1 + τ 2) * |t| ^ (-(3 / 2) : ℝ) * ‖y‖ := fun y => by
    rw [apart_eq u u h, apart_eq u u h, pairFree_eq u u h, ← centreFree_lift,
      LinearIsometryEquiv.norm_map, Copies.lift_comp, Copies.lift_comp]
    have := size_nonneg (V := V) (s := s) h
    refine (byRelative u u h).norm_lift_le (by positivity) (fun f => ?_) _
    have e : ∀ f : Wave V, onWave me (norm_envelope_le hs) f = (forceAt hs hV 0).reach f :=
      fun f => by
        refine Lp.ext ?_
        filter_upwards [times_ae me.aestronglyMeasurable (norm_envelope_le hs) f,
          times_ae (forceAt hs hV 0).aesm_w (forceAt hs hV 0).norm_w_le f] with x e1 e2
        refine e1.trans (Eq.trans ?_ e2.symm)
        change _ = (ShortRange.envelope V s (x - 0) : ℂ) * f x
        rw [sub_zero]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e, e, asMap_apply]
    exact forceAt_cross hs hV 0 0 h ht f
  rw [h0, free_apply, h0, ← first_rest, ← first_rest, ← liftEquiv_apply,
    LinearIsometryEquiv.norm_map, Copies.lift_comp, Copies.lift_comp]
  have := size_nonneg (V := V) (s := s) h
  refine (inRest u).norm_lift_le (by positivity) (fun y => ?_) _
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, asMap_apply]
  exact h2 y

/-- A bound for each place of the other two particles is one for all three. -/
lemma fibre_three {W W' : V × V × V → ℂ} (mW : Measurable W) (mW' : Measurable W')
    (hW : ∀ q, ‖W q‖ ≤ 1) (hW' : ∀ q, ‖W' q‖ ≤ 1) (A : Wave V →L[ℂ] Wave V) {C : ℝ} (hC : 0 ≤ C)
    (cW : ∀ x, Continuous fun y => W (x, y)) (cW' : ∀ x, Continuous fun y => W' (x, y))
    (h : ∀ y f, ‖mult (fun x => W (x, y)) 1 (mW.comp measurable_prodMk_right).aestronglyMeasurable
      (fun _ => hW _) (A (mult (fun x => W' (x, y)) 1
        (mW'.comp measurable_prodMk_right).aestronglyMeasurable (fun _ => hW' _) f))‖ ≤ C * ‖f‖)
    (x : Triple V) : ‖(mult W 1 mW.aestronglyMeasurable hW : Triple V →L[ℂ] Triple V)
      ((inFirst u).lift A ((mult W' 1 mW'.aestronglyMeasurable hW' :
        Triple V →L[ℂ] Triple V) x))‖ ≤ C * ‖x‖ :=
  fibre_bound u (productBasis u u) mW mW' hW hW' A hC cW cW' h x

/-- With the other two particles at fixed places, a force on the first one is that of a particle
that stands still. -/
lemma exists_forceAt (hV : Module.finrank ℝ V = 3) {i : Fin 3} (hi : i ≠ 0) (y : V × V) :
    ∃ z : V, ∀ f : Wave V,
      mult (fun x => (ShortRange.envelope V s (between i (x, y)) : ℂ)) 1
        ((continuous_shareAt i).measurable.comp measurable_prodMk_right).aestronglyMeasurable
          (fun _ => norm_envelope_le hs _) f = (forceAt hs hV z).reach f := by
  obtain ⟨z, hz⟩ : ∃ z : V, ∀ x, ShortRange.envelope V s (between i (x, y)) =
      ShortRange.envelope V s (x - z) := by
    match i, hi with
    | 1, _ => exact ⟨y.2, fun x => by
        change ShortRange.envelope V s (y.2 - x) = _
        rw [ShortRange.envelope, ShortRange.envelope, norm_sub_rev]⟩
    | 2, _ => exact ⟨y.1, fun x => rfl⟩
  refine ⟨z, fun f => Lp.ext ?_⟩
  filter_upwards [mult_ae (μ := (volume : Measure V)) ((continuous_shareAt i).measurable.comp
    (measurable_prodMk_right (y := y))).aestronglyMeasurable (fun _ => norm_envelope_le hs _) f,
    times_ae (forceAt hs hV z).aesm_w (forceAt hs hV z).norm_w_le f] with x e1 e2
  refine e1.trans (Eq.trans ?_ e2.symm)
  change (ShortRange.envelope V s (between i (x, y)) : ℂ) * f x =
    (ShortRange.envelope V s (x - z) : ℂ) * f x
  rw [hz]

/-- The bound when only the shared particle moves. -/
lemma share_drift_share (hV : Module.finrank ℝ V = 3) {τ : ℝ} (hτ : 0 < τ) {t : ℝ} (ht : t ≠ 0)
    {i j : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0) (x : Triple V) :
    ‖share hs i ((inFirst u).lift (asMap (drift (τ * t))) (share hs j x))‖ ≤
      size V s τ * |t| ^ (-(3 / 2) : ℝ) * ‖x‖ := by
  have h0 := size_nonneg (V := V) (s := s) hτ
  have cs : ∀ (i : Fin 3) (x : V), Continuous fun y : V × V =>
      (ShortRange.envelope V s (between i (x, y)) : ℂ) := fun i x =>
    (continuous_shareAt i).comp (continuous_const.prodMk continuous_id)
  have hC : 0 ≤ size V s τ * |t| ^ (-(3 / 2) : ℝ) := by positivity
  refine fibre_three u (continuous_shareAt i).measurable (continuous_shareAt j).measurable
    (fun _ => norm_envelope_le hs _) (fun _ => norm_envelope_le hs _) (asMap (drift (τ * t))) hC
    (cs i) (cs j) (fun y f => ?_) x
  obtain ⟨z, hz⟩ := exists_forceAt hs hV hi y
  obtain ⟨z', hz'⟩ := exists_forceAt hs hV hj y
  rw [hz, hz', asMap_apply]
  exact forceAt_cross hs hV z z' hτ ht f

/-- A map on the second and one on the third particle don't disturb each other. -/
lemma second_third (A A' : Wave V →L[ℂ] Wave V) (x : Triple V) :
    (inRest u).lift ((two u u).lift A) ((inRest u).lift ((one u u).lift A') x) =
      (inRest u).lift ((one u u).lift A') ((inRest u).lift ((two u u).lift A) x) := by
  have h : (two u u).lift A ∘L (one u u).lift A' = (one u u).lift A' ∘L (two u u).lift A :=
    ContinuousLinearMap.ext fun y => (one_two u u A' A y).symm
  rw [Copies.lift_comp, Copies.lift_comp, h]

/-- The free motion, one particle after the other. -/
lemma free_split (τ : Fin 3 → ℝ) (t : ℝ) (x : Triple V) : free u τ t x =
    (inRest u).lift ((two u u).lift (asMap (drift (τ 2 * t))))
      ((inRest u).lift ((one u u).lift (asMap (drift (τ 1 * t))))
        ((inFirst u).lift (asMap (drift (τ 0 * t))) x)) := by
  have h : asMap (pairFree u u (τ 1) (τ 2) t) = (two u u).lift (asMap (drift (τ 2 * t))) ∘L
      (one u u).lift (asMap (drift (τ 1 * t))) :=
    ContinuousLinearMap.ext fun y => pairFree_apply u u (τ 1) (τ 2) t y
  rw [free_apply, h, ← Copies.lift_comp]

lemma norm_second (θ : ℝ) (x : Triple V) :
    ‖(inRest u).lift ((one u u).lift (asMap (drift θ))) x‖ = ‖x‖ :=
  LinearIsometryEquiv.norm_map ((inRest u).liftEquiv ((one u u).liftEquiv (drift θ))) x

lemma norm_third (θ : ℝ) (x : Triple V) :
    ‖(inRest u).lift ((two u u).lift (asMap (drift θ))) x‖ = ‖x‖ :=
  LinearIsometryEquiv.norm_map ((inRest u).liftEquiv ((two u u).liftEquiv (drift θ))) x

/-- **The next force shares the first particle with the last one.** This particle has spread out
in between. -/
theorem small_share (hV : Module.finrank ℝ V = 3) {τ : Fin 3 → ℝ} (h : 0 < τ 0) :
    Small u hs τ 1 2 ∧ Small u hs τ 2 1 := by
  refine ⟨⟨size V s (τ 0), size_nonneg h, fun t ht x => ?_⟩,
    ⟨size V s (τ 0), size_nonneg h, fun t ht x => ?_⟩⟩
  · rw [free_split, second_third, share_one_second, norm_second, ← first_rest, ← share_two_third]
    refine (share_drift_share u hs hV h ht (by decide) (by decide) _).trans (le_of_eq ?_)
    rw [norm_third]
  · rw [free_split, share_two_third, norm_third, ← first_rest, ← share_one_second]
    refine (share_drift_share u hs hV h ht (by decide) (by decide) _).trans (le_of_eq ?_)
    rw [norm_second]

/-- **All of them.** -/
theorem small (hV : Module.finrank ℝ V = 3) : ∀ {τ : Fin 3 → ℝ}, (∀ i, 0 < τ i) → ∀ i j,
    Small u hs τ i j := by
  have a : ∀ {τ : Fin 3 → ℝ}, (∀ i, 0 < τ i) → Small u hs τ 0 0 ∧ Small u hs τ 1 2 ∧
      Small u hs τ 2 1 := fun {τ} h =>
    ⟨small_same u hs hV (add_pos (h 1) (h 2)), small_share u hs hV (h 0)⟩
  have b : ∀ {τ : Fin 3 → ℝ}, (∀ i, 0 < τ i) → Small u hs τ 1 1 ∧ Small u hs τ 2 0 ∧
      Small u hs τ 0 2 := fun {τ} h => by
    have h' := a (τ := fun i => τ (i + 1)) fun i => h _
    exact ⟨Small.turn (i := 1) (j := 1) h'.1, Small.turn (i := 2) (j := 0) h'.2.1,
      Small.turn (i := 0) (j := 2) h'.2.2⟩
  have c : ∀ {τ : Fin 3 → ℝ}, (∀ i, 0 < τ i) → Small u hs τ 2 2 ∧ Small u hs τ 0 1 ∧
      Small u hs τ 1 0 := fun {τ} h => by
    have h' := b (τ := fun i => τ (i + 1)) fun i => h _
    exact ⟨Small.turn (i := 2) (j := 2) h'.1, Small.turn (i := 0) (j := 1) h'.2.1,
      Small.turn (i := 1) (j := 0) h'.2.2⟩
  intro τ h i j
  match i, j with
  | 0, 0 => exact (a h).1
  | 0, 1 => exact (c h).2.1
  | 0, 2 => exact (b h).2.2
  | 1, 0 => exact (c h).2.2
  | 1, 1 => exact (b h).1
  | 1, 2 => exact (a h).2.1
  | 2, 0 => exact (b h).2.1
  | 2, 1 => exact (a h).2.2
  | 2, 2 => exact (c h).1

/-! ### All three forces at once -/

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
variable (s) in
/-- How near the three particles are to each other, in all. -/
def nearness (q : V × V × V) : ℝ := √(∑ i, ShortRange.envelope V s (between i q) ^ 2)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma sum_sq_pos (q : V × V × V) : 0 < ∑ i, ShortRange.envelope V s (between i q) ^ 2 :=
  Finset.sum_pos (fun _ _ => pow_pos (envelope_pos s _) 2) Finset.univ_nonempty

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma nearness_pos (q : V × V × V) : 0 < nearness s q := Real.sqrt_pos.2 (sum_sq_pos q)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma nearness_sq (q : V × V × V) :
    nearness s q ^ 2 = ∑ i, ShortRange.envelope V s (between i q) ^ 2 :=
  Real.sq_sqrt (sum_sq_pos q).le

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
include hs in
lemma norm_nearness_le (q : V × V × V) : ‖(nearness s q : ℂ)‖ ≤ 2 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (nearness_pos q).le]
  refine (pow_le_pow_iff_left₀ (nearness_pos q).le zero_le_two two_ne_zero).1 ?_
  rw [nearness_sq]
  have h : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      ShortRange.envelope V s (between i q) ^ 2 ≤ 1 := fun i _ => by
    have h1 := norm_envelope_le hs (between i q)
    rw [Complex.norm_real, Real.norm_of_nonneg (envelope_pos s _).le] at h1
    exact pow_le_one₀ (envelope_pos s _).le h1
  refine (Finset.sum_le_sum h).trans ?_
  norm_num

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma continuous_nearness : Continuous fun q : V × V × V => (nearness s q : ℂ) := by
  refine Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp ?_)
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_envelope s).comp (continuous_between i)).pow 2

/-- What is in reach of any of the three forces. -/
def whole : Triple V →L[ℂ] Triple V :=
  mult (fun q : V × V × V => (nearness s q : ℂ)) 2
    continuous_nearness.measurable.aestronglyMeasurable fun _ => norm_nearness_le hs _

lemma whole_ae (x : Triple V) : whole hs x =ᵐ[places V] fun q => (nearness s q : ℂ) * x q :=
  mult_ae _ _ x

omit [MeasurableSpace V] [BorelSpace V] in
lemma continuous_partOf (i : Fin 3) : Continuous fun q : V × V × V =>
    (ShortRange.envelope V s (between i q) : ℂ) / nearness s q :=
  (continuous_shareAt i).div continuous_nearness fun q => by
    exact_mod_cast (nearness_pos q).ne'

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma norm_partOf_le (i : Fin 3) (q : V × V × V) :
    ‖(ShortRange.envelope V s (between i q) : ℂ) / nearness s q‖ ≤ 1 := by
  rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (envelope_pos s _).le,
    Real.norm_of_nonneg (nearness_pos q).le, div_le_one (nearness_pos q)]
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum (f := fun i => ShortRange.envelope V s (between i q) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

variable (s) in
/-- The part of the reach that comes from the force number `i`. -/
def partOf (i : Fin 3) : Triple V →L[ℂ] Triple V :=
  mult (fun q : V × V × V => (ShortRange.envelope V s (between i q) : ℂ) / nearness s q) 1
    (continuous_partOf i).measurable.aestronglyMeasurable fun _ => norm_partOf_le _ _

lemma partOf_ae (i : Fin 3) (x : Triple V) : partOf s i x =ᵐ[places V]
    fun q => (ShortRange.envelope V s (between i q) : ℂ) / nearness s q * x q := mult_ae _ _ x

lemma norm_partOf_apply_le (i : Fin 3) (x : Triple V) : ‖partOf s i x‖ ≤ ‖x‖ :=
  (norm_mult_apply_le _ _ x).trans_eq (one_mul _)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma nearness_eq (q : V × V × V) : (nearness s q : ℂ) =
    ∑ i, (ShortRange.envelope V s (between i q) : ℂ) * (ShortRange.envelope V s (between i q) /
      nearness s q) := by
  have h : (nearness s q : ℂ) ≠ 0 := by exact_mod_cast (nearness_pos q).ne'
  have h1 : (nearness s q : ℂ) ^ 2 = ∑ i, (ShortRange.envelope V s (between i q) : ℂ) ^ 2 := by
    exact_mod_cast nearness_sq q
  have h2 : ∑ i, (ShortRange.envelope V s (between i q) : ℂ) *
      (ShortRange.envelope V s (between i q) / nearness s q) =
        (∑ i, (ShortRange.envelope V s (between i q) : ℂ) ^ 2) / nearness s q := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2, ← h1]
  field_simp

/-- The whole reach, first the parts. -/
lemma whole_eq (x : Triple V) : whole hs x = ∑ i, share hs i (partOf s i x) := by
  refine Lp.ext ?_
  have h1 : ∀ᵐ q ∂(places V), ∀ i, share hs i (partOf s i x) q =
      (ShortRange.envelope V s (between i q) : ℂ) * partOf s i x q :=
    ae_all_iff.2 fun i => share_ae hs i (partOf s i x)
  have h2 : ∀ᵐ q ∂(places V), ∀ i, partOf s i x q =
      (ShortRange.envelope V s (between i q) : ℂ) / nearness s q * x q :=
    ae_all_iff.2 fun i => partOf_ae i x
  filter_upwards [whole_ae hs x, Lp.coeFn_finsetSum (Finset.univ : Finset (Fin 3))
    fun i => share hs i (partOf s i x), h1, h2] with q e1 e2 e3 e4
  rw [e1, e2, Finset.sum_apply, nearness_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e3, e4, mul_assoc]

/-- The whole reach, first the forces. -/
lemma whole_eq' (x : Triple V) : whole hs x = ∑ i, partOf s i (share hs i x) := by
  rw [whole_eq]
  refine Finset.sum_congr rfl fun i _ => Lp.ext ?_
  filter_upwards [share_ae hs i (partOf s i x), partOf_ae i x, partOf_ae i (share hs i x),
    share_ae hs i x] with q e1 e2 e3 e4
  rw [e1, e2, e3, e4]
  ring

/-- **Of what was in reach of any force, a small share comes back into reach of any force.** -/
theorem exists_whole_le (hV : Module.finrank ℝ V = 3) {τ : Fin 3 → ℝ} (h : ∀ i, 0 < τ i) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, t ≠ 0 → ∀ x : Triple V,
      ‖whole hs (free u τ t (whole hs x))‖ ≤ K * |t| ^ (-(3 / 2) : ℝ) * ‖x‖ := by
  choose K hK hle using fun i j => small u hs hV h i j
  refine ⟨∑ i, ∑ j, K i j, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hK i j,
    fun t ht x => ?_⟩
  rw [whole_eq' hs (free u τ t (whole hs x)), Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_partOf_apply_le i _).trans ?_
  rw [whole_eq hs x, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (hle i j t ht _).trans ?_
  have := hK i j
  gcongr
  exact norm_partOf_apply_le j x

/-! ### The collision -/

section Forces

variable {c : ℝ} (hc : 0 < c) {U : Fin 3 → V → ℝ} (mU : ∀ i, Measurable (U i))
  (hU : ∀ i x, |U i x| ≤ c * (1 + ‖x‖ ^ 2) ^ (-s))

variable (c U) in
/-- The total potential, over what the reach allows. -/
def signAt (s : ℝ) (q : V × V × V) : ℝ := (∑ i, U i (between i q)) / (c * nearness s q ^ 2)

include mU in
lemma measurable_signAt : Measurable fun q : V × V × V => (signAt c U s q : ℂ) := by
  refine Complex.measurable_ofReal.comp (Measurable.div ?_ ?_)
  · have h : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        Measurable fun q : V × V × V => U i (between i q) := fun i _ =>
      (mU i).comp (continuous_between i).measurable
    exact Finset.measurable_sum _ h
  · have h : Measurable fun q : V × V × V => nearness s q :=
      (Complex.measurable_re.comp continuous_nearness.measurable)
    exact (h.pow_const 2).const_mul c

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
include hc hU in
lemma norm_signAt_le (q : V × V × V) : ‖(signAt c U s q : ℂ)‖ ≤ 1 := by
  have h := mul_pos hc (pow_pos (nearness_pos (s := s) q) 2)
  rw [Complex.norm_real, Real.norm_eq_abs, signAt, abs_div, abs_of_pos h, div_le_one h,
    nearness_sq, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [envelope_sq]
  exact hU i _

/-- **The collision of three particles**, with a potential for each two of them. Potential number
`i` is between the two particles other than `i`. -/
def collision (τ : Fin 3 → ℝ) : Collision (Triple V) where
  free := free u τ
  free_add := free_add u τ
  continuous_free := continuous_free u τ
  reach := (√c : ℂ) • whole hs
  sign := mult (fun q : V × V × V => (signAt c U s q : ℂ)) 1
    (measurable_signAt mU).aestronglyMeasurable (norm_signAt_le hc hU)
  inner_reach x y := by
    rw [smul_apply, smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    congr 1
    exact inner_mult _ _ (fun _ => Complex.conj_ofReal _) x y
  inner_sign := inner_mult _ _ fun _ => Complex.conj_ofReal _
  norm_sign_le x := (norm_mult_apply_le _ _ x).trans_eq (one_mul _)

/-- **The force multiplies the wave by the sum of the three potentials.** -/
theorem force_ae (τ : Fin 3 → ℝ) (x : Triple V) :
    (collision u hs hc mU hU τ).force x =ᵐ[places V]
      fun q => ((∑ i, U i (between i q) : ℝ) : ℂ) * x q := by
  set J : Triple V →L[ℂ] Triple V := mult (fun q : V × V × V => (signAt c U s q : ℂ)) 1
    (measurable_signAt mU).aestronglyMeasurable (norm_signAt_le hc hU) with hJ
  have h0 : (collision u hs hc mU hU τ).force x =
      (√c : ℂ) • whole hs (J ((√c : ℂ) • whole hs x)) := rfl
  rw [h0, map_smul, map_smul, smul_smul]
  filter_upwards [Lp.coeFn_smul ((√c : ℂ) * (√c : ℂ)) (whole hs (J (whole hs x))),
    whole_ae hs (J (whole hs x)), mult_ae (measurable_signAt mU).aestronglyMeasurable
      (norm_signAt_le hc hU) (whole hs x), whole_ae hs x] with q e1 e2 e3 e4
  have e3' : J (whole hs x) q = (signAt c U s q : ℂ) * whole hs x q := e3
  have h1 : (√c : ℂ) * (√c : ℂ) = c := by
    exact_mod_cast Real.mul_self_sqrt hc.le
  have h2 : (∑ i, U i (between i q)) = c * (nearness s q * (signAt c U s q * nearness s q)) := by
    have hn := (nearness_pos (s := s) q).ne'
    rw [signAt]
    field_simp
  rw [e1, Pi.smul_apply, e2, e3', e4, h1, h2, smul_eq_mul]
  push_cast
  ring

end Forces

include hs in
/-- **Three particles with weak forces always fly apart freely.** For each power `2s > 3` and any
masses there is a strength `c` such that this holds for all measurable potentials of at most
`c/(1 + r²)ˢ`. Every motion of the three turns into a free motion long before and long after the
collision. The map `S` between the two keeps all overlaps and reaches every state, so each collision
has exactly one outcome. -/
theorem exists_strength (hV : Module.finrank ℝ V = 3) {τ : Fin 3 → ℝ} (hτ : ∀ i, 0 < τ i) :
    ∃ c : ℝ, 0 < c ∧ ∀ U : Fin 3 → V → ℝ, (∀ i, Measurable (U i)) →
      (∀ i x, |U i x| ≤ c * (1 + ‖x‖ ^ 2) ^ (-s)) →
      ∃ C : Collision (Triple V), (∀ t, C.free t = free u τ t) ∧
        (∀ x, C.force x =ᵐ[places V] fun q => ((∑ i, U i (between i q) : ℝ) : ℂ) * x q) ∧
        ∃ S : Triple V ≃ₗᵢ[ℂ] Triple V, ∀ χ, C.IsMotion χ →
          ∃ φ, Tendsto χ atBot (𝓝 φ) ∧ Tendsto χ atTop (𝓝 (S φ)) := by
  obtain ⟨K, hK, hle⟩ := exists_whole_le u hs hV hτ
  have hc : 0 < (5 + 2 * K)⁻¹ := by positivity
  refine ⟨(5 + 2 * K)⁻¹, hc, fun U mU hU => ⟨collision u hs hc mU hU τ, fun _ => rfl,
    force_ae u hs hc mU hU τ, ?_⟩⟩
  set c := (5 + 2 * K)⁻¹ with hcdef
  have hr : ∀ x, (collision u hs hc mU hU τ).reach x = (√c : ℂ) • whole hs x := fun _ => rfl
  have hback : ∀ t x, ‖(collision u hs hc mU hU τ).reach ((collision u hs hc mU hU τ).free t
      ((collision u hs hc mU hU τ).reach x))‖ = c * ‖whole hs (free u τ t (whole hs x))‖ :=
    fun t x => by
      change ‖(√c : ℂ) • whole hs (free u τ t ((√c : ℂ) • whole hs x))‖ = _
      rw [map_smul, map_smul, smul_smul, norm_smul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg c), Real.mul_self_sqrt hc.le]
  have hlt : 4 * c + 2 * (c * K) < 1 := by
    have h1 : c * (5 + 2 * K) = 1 := inv_mul_cancel₀ (by positivity)
    linarith
  refine Exists.elim ((collision u hs hc mU hU τ).exists_isWeak_of_le (a := 4 * c) (b := c * K)
    (by positivity) (by positivity) hlt (fun x hx => ?_) (fun t x => ?_) fun t ht x => ?_)
      fun k hk => hk.exists_scattering
  · rw [hr] at hx
    have h1 : whole hs x = 0 := (smul_eq_zero.1 hx).resolve_left (by
      exact_mod_cast (Real.sqrt_pos.2 hc).ne')
    refine Lp.ext ?_
    filter_upwards [whole_ae hs x, Lp.coeFn_zero ℂ 2 (places V)] with q e1 e2
    rw [h1, e2] at e1
    rw [e2]
    refine (mul_eq_zero.1 e1.symm).resolve_left ?_
    exact_mod_cast (nearness_pos q).ne'
  · rw [hback]
    have h1 := norm_mult_apply_le continuous_nearness.measurable.aestronglyMeasurable
      (fun q => norm_nearness_le hs q) (free u τ t (whole hs x))
    have h2 := norm_mult_apply_le continuous_nearness.measurable.aestronglyMeasurable
      (fun q => norm_nearness_le hs q) x
    rw [LinearIsometryEquiv.norm_map] at h1
    have h3 : ‖whole hs (free u τ t (whole hs x))‖ ≤ 2 * (2 * ‖x‖) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 zero_le_two)
    calc c * ‖whole hs (free u τ t (whole hs x))‖ ≤ c * (2 * (2 * ‖x‖)) := by gcongr
      _ = 4 * c * ‖x‖ := by ring
  · rw [hback]
    calc c * ‖whole hs (free u τ t (whole hs x))‖
        ≤ c * (K * |t| ^ (-(3 / 2) : ℝ) * ‖x‖) := by gcongr; exact hle t ht x
      _ = _ := by ring

end WeakTrio

end

end PhyslibQuantumMechanics.Dynamics
