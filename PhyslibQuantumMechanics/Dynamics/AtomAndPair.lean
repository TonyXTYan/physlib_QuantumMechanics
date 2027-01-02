/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.StrongForce
import PhyslibQuantumMechanics.Dynamics.StrongCopies
import PhyslibQuantumMechanics.Dynamics.PairForce
import PhyslibQuantumMechanics.QuantumFields.PairScattering

/-!
# A third particle that leaves a pair behind

## Overview

`ManyParticles` shows that all particles can end up free. With three particles there are other ends:
two of them stay together, for instance as a bound pair, and the third one leaves. This file shows
that each of these ends occurs, for forces of any strength. Whatever the pair does inside and
whatever free motion the third particle has, there is exactly one collision that ends like this.

The proof uses that a free wave in three dimensions spreads over a growing volume. So the chance to
find the third particle near the pair falls off like `1/t³`, whatever the pair does meanwhile.

## Key results

* `Collision.evolve_nested` : the motion with two forces is the motion with the second one, seen
  from the motion with the first one.
* `Trio.evolve_inPair` : with its own force alone the pair moves on its own, and the third particle
  moves freely.
* `norm_meet_le` : how much the third particle still feels of the pair.
* `Trio.attracting` : an example with any strength.
* `Trio.existsUnique_end` : **each of these motions is the end of exactly one collision of the
  three**, and `Trio.existsUnique_beginning` : and the beginning of exactly one.

## Hypotheses

Three dimensions, without the motion of the centre of mass. `x` is the vector between the two
particles of the pair, and `r` the one from their centre to the third particle (Jacobi coordinates).
The rates are positive. The potential in the pair and those between the third particle and each of
the two are measurable and at most `c/(1 + r²)` for some `c > 0`, however large. `a` and `b` are the
shares of the two masses in the pair, any numbers here. It isn't proved that every motion ends in
one of these ways.
-/

namespace PhyslibQuantumMechanics.Dynamics

open Filter MeasureTheory Set Complex SchwartzMap FourierTransform
open FreeWaves PairMotion Copies OutgoingWaves PhyslibQuantumMechanics.ManyParticles
open PhyslibQuantumMechanics.QuantumFields PhyslibQuantumMechanics.Dynamics.ShortRange
open scoped InnerProductSpace Topology ComplexConjugate ENNReal

noncomputable section

/-! ### One force inside another -/

namespace Collision

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The product rule for a state that moves while it is followed. -/
lemma hasDerivAt_path_apply (C : Collision H) {y : ℝ → H} {y' : H} {t : ℝ}
    (hy : HasDerivAt y y' t) : HasDerivAt (fun s => C.path (y s) s)
      (C.path y' t + C.rate t (C.path (y t) t)) t := by
  have hsub : ∀ (a b : H) s, C.path (a - b) s = C.path a s - C.path b s := fun a b s => by
    rw [sub_eq_add_neg, C.path_add, ← neg_one_smul ℂ b, C.path_smul, neg_one_smul, ← sub_eq_add_neg]
  have hreal : ∀ (c : ℝ) (a : H) s, C.path (c • a) s = c • C.path a s := fun c a s => by
    have h1 : ∀ z : H, c • z = (c : ℂ) • z := fun z => (Complex.coe_smul c z).symm
    rw [h1, h1, C.path_smul]
  have hn : ∀ (a : H) s, ‖C.path a s‖ = ‖a‖ := fun a s => by
    rw [(C.path_isMotion a).norm_eq s 0, C.path_zero]
  have h1 := hasDerivAt_iff_tendsto_slope.1 (C.path_isMotion (y t) t)
  have h2 := hasDerivAt_iff_tendsto_slope.1 hy
  have h3 : Tendsto (fun s => C.path y' s) (𝓝[≠] t) (𝓝 (C.path y' t)) :=
    ((C.path_isMotion y').continuous.tendsto t).mono_left nhdsWithin_le_nhds
  have h4 : Tendsto (fun s => C.path (slope y t s - y') s) (𝓝[≠] t) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [hn]
    exact tendsto_iff_norm_sub_tendsto_zero.1 h2
  rw [hasDerivAt_iff_tendsto_slope]
  have h5 := (h4.add h3).add h1
  rw [zero_add] at h5
  refine h5.congr fun s => ?_
  rw [← C.path_add, sub_add_cancel, slope_def_module, slope_def_module, slope_def_module, hreal,
    hsub, ← smul_add]
  congr 1
  abel

/-- **The motion with two forces is the motion with the second one, seen from the motion with the
first one.** `C` has both forces, `C₁` the first one, and the free motion of `C₂` is the full motion
of `C₁`. -/
theorem evolve_nested {C C₁ C₂ : Collision H} (h₁ : ∀ t x, C.free t x = C₁.free t x)
    (h₂ : ∀ t x, C₂.free t x = C₁.evolve t x) (hF : ∀ x, C.force x = C₁.force x + C₂.force x)
    (t : ℝ) (x : H) : C.evolve t x = C₂.evolve t x := by
  have hm : C.IsMotion fun t => C₁.path (C₂.path x t) t := fun t => by
    refine (C₁.hasDerivAt_path_apply (C₂.path_isMotion x t)).congr_deriv ?_
    set η := C₂.path x t
    have e1 : C₂.free t η = C₁.free t (C₁.path η t) := h₂ t η
    have e2 : C₁.path (C₂.rate t η) t = (-I) • C.free (-t) (C₂.force (C.free t (C₁.path η t))) := by
      have e3 : C₁.path (C₂.rate t η) t = C₁.free (-t) (C₂.free t (C₂.rate t η)) := by
        rw [h₂, C₁.evolve_apply, C₁.free_neg_free]
      rw [e3, C₂.rate_apply, map_smul, map_smul, C₂.free_free_neg, e1, h₁, h₁]
    rw [e2, C₁.rate_apply, C.rate_apply, hF, map_add, smul_add, h₁, h₁, h₁, add_comm]
  have h3 := congrFun hm.eq_path t
  simp only [C₂.path_zero, C₁.path_zero] at h3
  rw [C.evolve_apply, ← h3, C₂.evolve_apply, h₂, h₁, C₁.evolve_apply]

omit [CompleteSpace H] in
/-- It is enough to look at states that together make up the whole space. -/
lemma hasOutgoing_of_span {C : Collision H} {s : Set H}
    (hs : ∀ z ∈ s, IntegrableOn (C.strength z) (Ioi 0))
    (hd : Dense (Submodule.span ℂ s : Set H)) : C.HasOutgoing := by
  refine hd.mono fun z hz => ?_
  refine Submodule.span_induction (p := fun z _ => IntegrableOn (C.strength z) (Ioi 0))
    hs ?_ ?_ ?_ hz
  · have : C.strength 0 = fun _ => 0 := funext fun t => by simp [strength]
    rw [this]
    exact integrableOn_zero
  · intro a b _ _ ha hb
    refine (ha.add hb).mono' (C.continuous_strength _).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [strength, norm_norm, map_add]
    exact norm_add_le _ _
  · intro c a _ ha
    have : C.strength (c • a) = fun t => ‖c‖ * C.strength a t := funext fun t => by
      rw [strength, map_smul, norm_smul, strength]
    rw [this]
    exact ha.const_mul _

end Collision

/-! ### How much the third particle still feels -/

section Meet

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

lemma evolveSmooth_eq (θ : ℝ) (u : 𝓢(V, ℂ)) (x : V) :
    StrongForce.evolveSmooth θ u x = Spreading.evolve (I * θ) u x := by
  rw [StrongForce.evolveSmooth, fourierInv_coe, Real.fourierInv_eq', Spreading.evolve]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [phaseSmooth, smulLeftCLM_apply_apply (phase_growth θ), smul_eq_mul, smul_eq_mul, phase,
    ← mul_assoc, ← Complex.exp_add, real_inner_comm]
  congr 2
  push_cast
  ring

/-- A free wave is nowhere higher than `(π/|θ|)^(d/2)` times its integral at the start. -/
lemma norm_evolveSmooth_le {θ : ℝ} (hθ : θ ≠ 0) (g : 𝓢(V, ℂ)) (x : V) :
    ‖StrongForce.evolveSmooth θ g x‖ ≤
    (Real.pi / |θ|) ^ (Module.finrank ℝ V / 2 : ℝ) * ∫ y, ‖g y‖ := by
  rw [evolveSmooth_eq, Spreading.evolve_eq hθ, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (g.integrable.norm.const_mul _)
    (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Spreading.norm_kernel hθ]

lemma ae_drift_le {θ : ℝ} (hθ : θ ≠ 0) (g : 𝓢(V, ℂ)) : ∀ᵐ x : V,
    ‖(drift θ (g.toLp 2 : Wave V) : Wave V) x‖ ≤
      (Real.pi / |θ|) ^ (Module.finrank ℝ V / 2 : ℝ) * ∫ y, ‖g y‖ := by
  rw [StrongForce.drift_smooth]
  filter_upwards [(StrongForce.evolveSmooth θ g).coeFn_toLp 2 volume] with x h3
  rw [h3]
  exact norm_evolveSmooth_le hθ g x

/-- The reach of a potential, squared and added up over the space. -/
def room (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] : ℝ := ∫ x : V, near x ^ 2

lemma room_nonneg : 0 ≤ room V := integral_nonneg fun _ => sq_nonneg _

lemma integrable_near_sq (hV : Module.finrank ℝ V = 3) : Integrable fun x : V => near x ^ 2 := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := V) (μ := volume) (r := 4)
    (by rw [hV]; norm_num)
  refine h.congr (Eventually.of_forall fun x => ?_)
  have h0 : 0 ≤ 1 + ‖x‖ ^ 2 := by positivity
  simp only
  rw [near_eq, show (-4 / 2 : ℝ) = -2 by norm_num, Real.rpow_neg h0, Real.rpow_two, inv_pow]

lemma lintegral_near (hV : Module.finrank ℝ V = 3) (z : V) :
    ∫⁻ r : V, ENNReal.ofReal (near (r + z) ^ 2) = ENNReal.ofReal (room V) := by
  rw [room, ofReal_integral_eq_lintegral_ofReal (integrable_near_sq hV)
    (Eventually.of_forall fun _ => sq_nonneg _)]
  exact lintegral_add_right_eq_self (fun r : V => ENNReal.ofReal (near r ^ 2)) z

lemma norm_sq_eq_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : Lp ℂ 2 μ) :
    ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.eNorm_def]
  have := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (f := (f : α → ℂ)) (μ := μ) two_ne_zero
  simpa using this (Lp.aestronglyMeasurable f)

variable {W : V × V → ℝ} {K : ℝ} (hK : 0 ≤ K) {a b : ℝ}
  (hW : ∀ q, |W q| ≤ K * (near (q.2 + a • q.1) + near (q.2 - b • q.1)))

include hK hW in
/-- **What the third particle still feels of the pair**: at most its greatest height times the reach
of the forces, whatever the state `f` of the pair is. -/
theorem norm_meet_le (hV : Module.finrank ℝ V = 3) {M : ℝ} (mW : Measurable fun q => (W q : ℂ))
    (hM : ∀ q, ‖(W q : ℂ)‖ ≤ M) (f g : Wave V) {m : ℝ} (hm : 0 ≤ m)
    (hg : ∀ᵐ r : V, ‖g r‖ ≤ m) :
    ‖mult (fun q => (W q : ℂ)) M mW.aestronglyMeasurable hM (product f g : Pair V)‖ ≤
      2 * K * √(room V) * ‖f‖ * m := by
  have h0 : 0 ≤ 2 * K * √(room V) * ‖f‖ * m := by positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) h0 two_ne_zero).1 ?_
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), norm_sq_eq_lintegral]
  have hfm : Measurable fun y => ‖f y‖ₑ ^ 2 :=
    (Lp.stronglyMeasurable f).measurable.eNorm.pow_const 2
  have hnm : Measurable (near : V → ℝ) := StrongForce.measurable_near
  have h1 : ∀ᵐ q ∂(both V), ‖(mult (fun q => (W q : ℂ)) M mW.aestronglyMeasurable hM
      (product f g : Pair V)) q‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * K ^ 2 * m ^ 2) * (‖f q.1‖ₑ ^ 2 *
        (ENNReal.ofReal (near (q.2 + a • q.1) ^ 2) +
          ENNReal.ofReal (near (q.2 - b • q.1) ^ 2))) := by
    filter_upwards [mult_ae mW.aestronglyMeasurable hM (product f g : Pair V), product_ae f g,
      Measure.quasiMeasurePreserving_snd.ae hg] with q e1 e2 e3
    rw [e1, e2, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    set n₁ := near (q.2 + a • q.1)
    set n₂ := near (q.2 - b • q.1)
    have p1 : 0 ≤ n₁ := (near_pos _).le
    have p2 : 0 ≤ n₂ := (near_pos _).le
    calc (|W q| * (‖f q.1‖ * ‖g q.2‖)) ^ 2
        ≤ (K * (n₁ + n₂) * (‖f q.1‖ * m)) ^ 2 := by
          have := hW q
          gcongr
      _ = K ^ 2 * m ^ 2 * ‖f q.1‖ ^ 2 * (n₁ + n₂) ^ 2 := by ring
      _ ≤ K ^ 2 * m ^ 2 * ‖f q.1‖ ^ 2 * (2 * (n₁ ^ 2 + n₂ ^ 2)) := by
          gcongr
          nlinarith [sq_nonneg (n₁ - n₂)]
      _ = 2 * K ^ 2 * m ^ 2 * (‖f q.1‖ ^ 2 * (n₁ ^ 2 + n₂ ^ 2)) := by ring
  refine (lintegral_mono_ae h1).trans ?_
  have hmeas : Measurable fun q : V × V => ‖f q.1‖ₑ ^ 2 *
      (ENNReal.ofReal (near (q.2 + a • q.1) ^ 2) + ENNReal.ofReal (near (q.2 - b • q.1) ^ 2)) := by
    have m1 : Measurable fun q : V × V => ENNReal.ofReal (near (q.2 + a • q.1) ^ 2) :=
      ((hnm.comp (by fun_prop)).pow_const 2).ennreal_ofReal
    have m2 : Measurable fun q : V × V => ENNReal.ofReal (near (q.2 - b • q.1) ^ 2) :=
      ((hnm.comp (by fun_prop)).pow_const 2).ennreal_ofReal
    exact (hfm.comp measurable_fst).mul (m1.add m2)
  rw [lintegral_const_mul _ hmeas, lintegral_prod _ hmeas.aemeasurable]
  have h2 : ∀ y : V, ∫⁻ r : V, ‖f y‖ₑ ^ 2 * (ENNReal.ofReal (near (r + a • y) ^ 2) +
      ENNReal.ofReal (near (r - b • y) ^ 2)) =
        ‖f y‖ₑ ^ 2 * (ENNReal.ofReal (room V) + ENNReal.ofReal (room V)) := fun y => by
    have m1 : Measurable fun r : V => ENNReal.ofReal (near (r + a • y) ^ 2) :=
      ((hnm.comp (by fun_prop)).pow_const 2).ennreal_ofReal
    have m2 : Measurable fun r : V => ENNReal.ofReal (near (r - b • y) ^ 2) :=
      ((hnm.comp (by fun_prop)).pow_const 2).ennreal_ofReal
    have h3 : ∫⁻ r : V, ENNReal.ofReal (near (r - b • y) ^ 2) = ENNReal.ofReal (room V) := by
      simp only [sub_eq_add_neg]
      exact lintegral_near hV _
    refine (lintegral_const_mul _ (m1.add m2)).trans ?_
    refine congrArg (‖f y‖ₑ ^ 2 * ·) ((lintegral_add_left m1 _).trans ?_)
    rw [lintegral_near hV, h3]
  simp only [h2]
  rw [lintegral_mul_const _ hfm, ← norm_sq_eq_lintegral,
      ← ENNReal.ofReal_add room_nonneg room_nonneg,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have h3 : √(room V) ^ 2 = room V := Real.sq_sqrt room_nonneg
  rw [mul_pow, mul_pow, mul_pow, mul_pow, h3]
  ring

end Meet

/-! ### Three particles -/

/-- Three particles without the motion of their centre of mass. The pair has the vector `x` between
its two particles, and `r` goes from the pair to the third particle. -/
structure Trio (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] where
  /-- `2π²ħ/m` for the reduced mass in the pair -/
  ratePair : ℝ
  /-- it is positive -/
  ratePair_pos : 0 < ratePair
  /-- `2π²ħ/m` for the reduced mass of the pair and the third particle -/
  rateThird : ℝ
  /-- it is positive -/
  rateThird_pos : 0 < rateThird
  /-- the potential in the pair over `ħ` -/
  within : V → ℝ
  /-- the potential between the third particle and the one at `-a x` -/
  toOne : V → ℝ
  /-- the potential between the third particle and the one at `b x` -/
  toOther : V → ℝ
  /-- the place of one particle of the pair -/
  a : ℝ
  /-- the place of the other one -/
  b : ℝ
  measurable_within : Measurable within
  measurable_toOne : Measurable toOne
  measurable_toOther : Measurable toOther
  /-- the strength of the potentials, of any size -/
  strength : ℝ
  /-- it is positive -/
  strength_pos : 0 < strength
  /-- the potentials fall off at least like `1/r²` -/
  within_le : ∀ x, |within x| ≤ strength * near x
  toOne_le : ∀ x, |toOne x| ≤ strength * near x
  toOther_le : ∀ x, |toOther x| ≤ strength * near x

namespace Trio

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (P : Trio V)

/-- **The conditions can be met**, for any masses and any strength: an attraction `-c/(1 + r²)`
between each two particles. -/
def attracting {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (a b : ℝ) {c : ℝ} (hc : 0 < c) : Trio V :=
  have hm : Measurable fun x : V => -(c * near x) := (StrongForce.measurable_near.const_mul c).neg
  have hle : ∀ x : V, |-(c * near x)| ≤ c * near x := fun x => by
    rw [abs_neg, abs_of_nonneg (mul_nonneg hc.le (near_pos x).le)]
  ⟨τ, hτ, σ, hσ, fun x => -(c * near x), fun x => -(c * near x), fun x => -(c * near x), a, b,
    hm, hm, hm, c, hc, hle, hle, hle⟩

/-- What the third particle feels of the pair. -/
def outer (q : V × V) : ℝ := P.toOne (q.2 + P.a • q.1) + P.toOther (q.2 - P.b • q.1)

lemma measurable_outer : Measurable fun q => (P.outer q : ℂ) :=
  Complex.measurable_ofReal.comp ((P.measurable_toOne.comp (by fun_prop)).add
    (P.measurable_toOther.comp (by fun_prop)))

omit [FiniteDimensional ℝ V] [BorelSpace V] in
lemma outer_le (q : V × V) : |P.outer q| ≤
    P.strength * (near (q.2 + P.a • q.1) + near (q.2 - P.b • q.1)) := by
  rw [mul_add]
  exact (abs_add_le _ _).trans (add_le_add (P.toOne_le _) (P.toOther_le _))

omit [FiniteDimensional ℝ V] [BorelSpace V] in
lemma norm_outer_le (q : V × V) : ‖(P.outer q : ℂ)‖ ≤ 2 * P.strength := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  refine (P.outer_le q).trans ?_
  have h1 := near_le_one (q.2 + P.a • q.1)
  have h2 := near_le_one (q.2 - P.b • q.1)
  have h3 := P.strength_pos
  nlinarith

/-- The whole potential. -/
def whole (q : V × V) : ℝ := P.within q.1 + P.outer q

lemma measurable_whole : Measurable fun q => (P.whole q : ℂ) := by
  have h : (fun q => (P.whole q : ℂ)) = fun q => (P.within q.1 : ℂ) + (P.outer q : ℂ) :=
    funext fun q => Complex.ofReal_add _ _
  rw [h]
  exact (Complex.measurable_ofReal.comp (P.measurable_within.comp measurable_fst)).add
    P.measurable_outer

omit [FiniteDimensional ℝ V] [BorelSpace V] in
lemma norm_whole_le (q : V × V) : ‖(P.whole q : ℂ)‖ ≤ 3 * P.strength := by
  have h1 := P.norm_outer_le q
  rw [Complex.norm_real, Real.norm_eq_abs] at h1 ⊢
  have h2 := (P.within_le q.1).trans (mul_le_of_le_one_right P.strength_pos.le (near_le_one _))
  have h3 := abs_add_le (P.within q.1) (P.outer q)
  rw [whole]
  linarith

/-- The motion inside the pair. -/
def pair : Collision (Wave V) :=
  StrongForce.collision P.measurable_within P.strength_pos P.within_le P.ratePair

variable {B F : Type*} [Countable F] (u : HilbertBasis B ℂ (Wave V)) (v : HilbertBasis F ℂ (Wave V))

/-- The three particles with the force in the pair alone. -/
def inPair : Collision (Pair V) :=
  Collision.ofForce (pairFree u v P.ratePair P.rateThird)
    (QuantumFields.PairScattering.pairFree_add u v _ _)
    (QuantumFields.PairScattering.continuous_pairFree u v _ _)
    (onFirst (Complex.measurable_ofReal.comp P.measurable_within)
      (StrongForce.norm_potential_le P.strength_pos P.within_le))
    (inner_mult _ _ fun _ => Complex.conj_ofReal _) P.strength_pos (norm_mult_apply_le _ _)

lemma inPair_free (t : ℝ) :
    (P.inPair u v).free t = pairFree u v P.ratePair P.rateThird t := rfl

lemma inPair_force (x : Pair V) : (P.inPair u v).force x =
    onFirst (Complex.measurable_ofReal.comp P.measurable_within)
      (StrongForce.norm_potential_le P.strength_pos P.within_le) x :=
  Collision.ofForce_force _ _ _ _ _ _ _ x

/-- **The collision of the three particles**, with all three forces. -/
def collision : Collision (Pair V) :=
  Collision.ofForce (pairFree u v P.ratePair P.rateThird)
    (QuantumFields.PairScattering.pairFree_add u v _ _)
    (QuantumFields.PairScattering.continuous_pairFree u v _ _)
    (mult (fun q => (P.whole q : ℂ)) _ P.measurable_whole.aestronglyMeasurable P.norm_whole_le)
    (inner_mult _ _ fun _ => Complex.conj_ofReal _) (by linarith [P.strength_pos])
    (norm_mult_apply_le _ _)

lemma collision_free (t : ℝ) :
    (P.collision u v).free t = pairFree u v P.ratePair P.rateThird t := rfl

lemma collision_force (x : Pair V) : (P.collision u v).force x = mult (fun q => (P.whole q : ℂ)) _
    P.measurable_whole.aestronglyMeasurable P.norm_whole_le x :=
  Collision.ofForce_force _ _ _ _ _ _ _ x

/-- **The force multiplies the wave by the sum of the three potentials.** -/
theorem force_ae (ψ : Pair V) : (P.collision u v).force ψ =ᵐ[both V] fun q =>
    ((P.within q.1 + (P.toOne (q.2 + P.a • q.1) + P.toOther (q.2 - P.b • q.1)) : ℝ) : ℂ) * ψ q := by
  rw [collision_force]
  exact mult_ae _ _ ψ

/-- The same collision, followed from the motion with the force in the pair alone. -/
def leaving : Collision (Pair V) :=
  Collision.ofForce (P.inPair u v).evolve (P.inPair u v).evolve_add (P.inPair u v).continuous_evolve
    (mult (fun q => (P.outer q : ℂ)) _ P.measurable_outer.aestronglyMeasurable P.norm_outer_le)
    (inner_mult _ _ fun _ => Complex.conj_ofReal _) (by linarith [P.strength_pos])
    (norm_mult_apply_le _ _)

lemma leaving_free (t : ℝ) : (P.leaving u v).free t = (P.inPair u v).evolve t := rfl

lemma leaving_force (x : Pair V) : (P.leaving u v).force x = mult (fun q => (P.outer q : ℂ)) _
    P.measurable_outer.aestronglyMeasurable P.norm_outer_le x :=
  Collision.ofForce_force _ _ _ _ _ _ _ x

/-- **With its own force alone the pair moves on its own, and the third particle moves freely.** -/
theorem evolve_inPair (t : ℝ) (f g : Wave V) : (P.inPair u v).evolve t (product f g) =
    product (P.pair.evolve t f) (drift (P.rateThird * t) g) := by
  have hG : ∀ t A x, (two u v).liftEquiv (drift (P.rateThird * t)) ((one u v).lift A x) =
      (one u v).lift A ((two u v).liftEquiv (drift (P.rateThird * t)) x) := fun t A x =>
    (one_two u v A (asMap (drift (P.rateThird * t))) x).symm
  have hf : ∀ t x, (P.inPair u v).free t x = (two u v).liftEquiv (drift (P.rateThird * t))
      ((one u v).lift (asMap (P.pair.free t)) x) := fun t x => rfl
  have hF : ∀ x, (P.inPair u v).force x = (one u v).lift P.pair.force x := fun x => by
    have h1 : P.pair.force = onWave (Complex.measurable_ofReal.comp P.measurable_within)
        (StrongForce.norm_potential_le P.strength_pos P.within_le) :=
      ContinuousLinearMap.ext fun f => StrongForce.collision_force _ _ _ _ f
    rw [h1, one_onWave, inPair_force]
  rw [Collision.evolve_apply, Strong.frame_lift (one u v) hG hf hF, hf, one_lift, one_lift]
  change (two u v).lift (asMap (drift (P.rateThird * t))) _ = _
  rw [two_lift, asMap_apply, asMap_apply, Strong.frame_apply, ← Collision.evolve_apply]

/-- Both ways to follow the three particles give the same motion. -/
theorem evolve_collision (t : ℝ) (x : Pair V) :
    (P.collision u v).evolve t x = (P.leaving u v).evolve t x := by
  refine Collision.evolve_nested (C₁ := P.inPair u v)
    (fun t x => by rw [collision_free, inPair_free]) (fun t x => by rw [leaving_free])
    (fun x => ?_) t x
  rw [collision_force, inPair_force, leaving_force]
  refine Lp.ext ?_
  filter_upwards [mult_ae P.measurable_whole.aestronglyMeasurable P.norm_whole_le x,
    mult_ae P.measurable_outer.aestronglyMeasurable P.norm_outer_le x,
    mult_ae ((Complex.measurable_ofReal.comp P.measurable_within).comp
      measurable_fst).aestronglyMeasurable
      (fun q : V × V => StrongForce.norm_potential_le P.strength_pos P.within_le q.1) x,
    Lp.coeFn_add (onFirst (Complex.measurable_ofReal.comp P.measurable_within)
      (StrongForce.norm_potential_le P.strength_pos P.within_le) x)
      (mult (fun q => (P.outer q : ℂ)) _ P.measurable_outer.aestronglyMeasurable
        P.norm_outer_le x)] with q h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2]
  refine Eq.trans ?_ (congrArg (· + (P.outer q : ℂ) * x q) h3.symm)
  simp only [whole, Function.comp_apply]
  push_cast
  ring

/-- **The third particle leaves**: what it feels of the pair adds up to a finite amount over all
times, whatever the pair does. -/
theorem integrable_strength (hV : Module.finrank ℝ V = 3) (f : Wave V) (g : 𝓢(V, ℂ)) :
    Integrable ((P.leaving u v).strength (product f (g.toLp 2))) := by
  have hτ := P.rateThird_pos
  have hs := P.strength_pos
  set I := ∫ y, ‖g y‖
  have hI : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  refine integrable_of_le_bump (T := 1)
    (a := 2 * P.strength * ‖(product f (g.toLp 2) : Pair V)‖)
    (b := 2 * P.strength * √(room V) * ‖f‖ * (Force.pace P.rateThird * I)) one_pos
    ((P.leaving u v).continuous_strength _) fun t ht => ?_
  rw [Collision.strength, abs_norm, Collision.norm_rate]
  have h1 : (P.leaving u v).force ((P.leaving u v).free t (product f (g.toLp 2))) =
      mult (fun q => (P.outer q : ℂ)) _ P.measurable_outer.aestronglyMeasurable P.norm_outer_le
        (product (P.pair.evolve t f) (drift (P.rateThird * t) (g.toLp 2)) : Pair V) := by
    rw [← P.evolve_inPair u v, leaving_force, leaving_free]
  rw [h1]
  unfold bump
  split_ifs with h2
  · refine (norm_mult_apply_le _ _ _).trans (le_of_eq ?_)
    rw [norm_product, norm_product, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  · have h3 := ae_drift_le (mul_ne_zero hτ.ne' ht) g
    have h4 : (Real.pi / |P.rateThird * t|) ^ (Module.finrank ℝ V / 2 : ℝ) =
        Force.pace P.rateThird * |t| ^ (-(3 / 2) : ℝ) :=
      Force.spread_three hV hτ t
    rw [h4] at h3
    have hp : 0 ≤ Force.pace P.rateThird := (Force.pace_pos hτ).le
    refine (norm_meet_le hs.le P.outer_le hV P.measurable_outer P.norm_outer_le _ _
      (by positivity) h3).trans (le_of_eq ?_)
    rw [LinearIsometryEquiv.norm_map]
    ring

include u v in
/-- Products with a smooth wave for the third particle make up the whole space. -/
lemma dense_products : Dense (Submodule.span ℂ
    {x : Pair V | ∃ (f : Wave V) (g : 𝓢(V, ℂ)), x = product f (g.toLp 2)} : Set (Pair V)) := by
  set S := Submodule.span ℂ {x : Pair V | ∃ (f : Wave V) (g : 𝓢(V, ℂ)), x = product f (g.toLp 2)}
  have h1 : ∀ f g : Wave V, (product f g : Pair V) ∈ S.topologicalClosure := fun f g => by
    refine dense_smooth.induction_on
      (p := fun g => (product f g : Pair V) ∈ S.topologicalClosure) g ?_ fun h => ?_
    · exact (Submodule.isClosed_topologicalClosure S).preimage (withLeft f).continuous
    · exact S.le_topologicalClosure (Submodule.subset_span ⟨f, h, rfl⟩)
  have h2 := QuantumFields.productBasis u v |>.dense_span
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff, ← h2]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
    (Submodule.isClosed_topologicalClosure S)
  rintro _ ⟨p, rfl⟩
  rw [productBasis_apply]
  exact h1 _ _

theorem hasOutgoing (hV : Module.finrank ℝ V = 3) : (P.leaving u v).HasOutgoing :=
  Collision.hasOutgoing_of_span (by
    rintro _ ⟨f, g, rfl⟩
    exact (P.integrable_strength u v hV f g).integrableOn) (dense_products u v)

theorem hasOutgoing_reverse (hV : Module.finrank ℝ V = 3) : (P.leaving u v).reverse.HasOutgoing :=
  Collision.hasOutgoing_of_span (by
    rintro _ ⟨f, g, rfl⟩
    have h1 : (P.leaving u v).reverse.strength (product f (g.toLp 2)) =
        fun t => (P.leaving u v).strength (product f (g.toLp 2)) (-t) := by
      funext t
      rw [Collision.strength, Collision.reverse_rate, norm_neg, Collision.strength]
    rw [h1]
    exact (P.integrable_strength u v hV f g).comp_neg.integrableOn) (dense_products u v)

lemma norm_evolve_sub (t : ℝ) (x φ : Pair V) :
    ‖(P.collision u v).evolve t x - (P.inPair u v).evolve t φ‖ =
      ‖(P.leaving u v).path x t - φ‖ := by
  rw [evolve_collision, Collision.evolve_apply]
  change ‖(P.inPair u v).evolve t _ - _‖ = _
  rw [← map_sub, LinearIsometryEquiv.norm_map]

/-- **The third particle can leave, whatever it leaves behind.** Take any motion where the pair
moves with its own force and the third particle moves freely. There is exactly one collision of the
three particles that ends like this, for forces of any strength. By `evolve_inPair` this motion is
`f` evolving in the pair, for instance a bound state that only turns its phase, and a free wave. -/
theorem existsUnique_end (hV : Module.finrank ℝ V = 3) (φ : Pair V) :
    ∃! x, Tendsto (fun t => ‖(P.collision u v).evolve t x - (P.inPair u v).evolve t φ‖)
      atTop (𝓝 0) := by
  simp only [norm_evolve_sub]
  refine ⟨(P.hasOutgoing u v hV).start φ,
    tendsto_iff_norm_sub_tendsto_zero.1 ((P.hasOutgoing u v hV).tendsto_start φ), fun x hx => ?_⟩
  exact ((P.hasOutgoing u v hV).start_eq (tendsto_iff_norm_sub_tendsto_zero.2 hx)).symm

/-- **And it can come in like this**: each of these motions is the beginning of exactly one
collision. -/
theorem existsUnique_beginning (hV : Module.finrank ℝ V = 3) (φ : Pair V) :
    ∃! x, Tendsto (fun t => ‖(P.collision u v).evolve t x - (P.inPair u v).evolve t φ‖)
      atBot (𝓝 0) := by
  simp only [norm_evolve_sub]
  have h := P.hasOutgoing_reverse u v hV
  refine ⟨h.start φ, tendsto_iff_norm_sub_tendsto_zero.1 ?_, fun x hx => ?_⟩
  · refine ((h.tendsto_start φ).comp tendsto_neg_atBot_atTop).congr fun t => ?_
    rw [Function.comp_apply, Collision.path_reverse, neg_neg]
  · refine (h.start_eq ?_).symm
    refine ((tendsto_iff_norm_sub_tendsto_zero.2 hx).comp tendsto_neg_atTop_atBot).congr fun t => ?_
    rw [Function.comp_apply, Collision.path_reverse]

end Trio

end

end PhyslibQuantumMechanics.Dynamics
