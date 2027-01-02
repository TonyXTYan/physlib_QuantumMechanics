/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.ShortRangeForce
import PhyslibQuantumMechanics.Dynamics.TwoWaves
import PhyslibQuantumMechanics.ReferenceFrames.MassShell
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# The free motion of two particles is that of their centre of mass and of their relative position

## Overview

Two free particles each move on their own. In other variables that is one particle for the relative
position and one for the centre of mass. This file proves it for every square-integrable function of
two positions. The variables are the relative position and the total momentum, since the motion of
the centre of mass only turns the phase of each total momentum.

## Key results

* `pairFree` : the free motion of two particles.
* `relative` : from two positions to the relative position and the total momentum. It keeps all
  overlaps and reaches every state.
* `relative_pairFree` : **the free motion splits.**

## Hypotheses

A particle of the mass `m` has the rate `τ = 2π²ħ/m`, because wave vectors are counted per turn. The
sum of the two rates is positive. The relative motion then has the rate `τ₁ + τ₂`, which belongs to
the reduced mass, and the centre of mass has the rate `τ₁τ₂/(τ₁ + τ₂)`, which belongs to the sum of
the masses.
-/

namespace PhyslibQuantumMechanics.Dynamics.PairMotion

open Filter MeasureTheory Set Complex FourierTransform SchwartzMap FreeWaves Copies
open PhyslibQuantumMechanics.QuantumFields PhyslibQuantumMechanics.ReferenceFrames.Relativistic
open scoped InnerProductSpace Topology ComplexConjugate

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable (V) in
/-- The wave functions of two particles. -/
abbrev Pair := Lp ℂ 2 ((volume : Measure V).prod (volume : Measure V))

/-! ### Plane waves shift the momentum -/

/-- The plane wave with the wave vector `k`. -/
def plane (k x : V) : ℂ := cexp ((2 * Real.pi * ⟪k, x⟫_ℝ : ℝ) * I)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma continuous_plane (k : V) : Continuous (plane k) := by unfold plane; fun_prop

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma norm_plane (k x : V) : ‖plane k x‖ = 1 := norm_exp_ofReal_mul_I _

/-- The plane wave as a map on waves. -/
def wavePlane (k : V) : Wave V →L[ℂ] Wave V :=
  times (plane k) 1 (continuous_plane k).aestronglyMeasurable fun x => (norm_plane k x).le

lemma measurePreserving_shift (k : V) :
    MeasurePreserving (MeasurableEquiv.addRight k) (volume : Measure V) volume :=
  measurePreserving_add_right volume k

/-- The shift of a wave by `k`. -/
def shift (k : V) : Wave V ≃ₗᵢ[ℂ] Wave V := transport _ (measurePreserving_shift k)

lemma shift_ae (k : V) (ψ : Wave V) : shift k ψ =ᵐ[volume] fun p => ψ (p - k) := by
  filter_upwards [transport_ae _ (measurePreserving_shift k) ψ] with p h
  rw [shift, h]
  simp [sub_eq_add_neg]

lemma fourierInv_sub (k : V) (f : V → ℂ) (x : V) :
    𝓕⁻ (fun p => f (p - k)) x = plane k x * 𝓕⁻ f x := by
  rw [Real.fourierInv_eq', Real.fourierInv_eq', ← integral_const_mul,
    ← integral_add_right_eq_self _ k]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [add_sub_cancel_right, smul_eq_mul]
  rw [plane, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [inner_add_left]
  push_cast
  ring

/-- A shift of the momentum is a plane wave in space. -/
lemma fourierInv_shift (k : V) (ψ : Wave V) : 𝓕⁻ (shift k ψ) = wavePlane k (𝓕⁻ ψ) := by
  refine ShortRange.dense_smooth.induction_on
    (p := fun ψ => 𝓕⁻ (shift k ψ) = wavePlane k (𝓕⁻ ψ)) ψ ?_ fun f => ?_
  · exact isClosed_eq ((Lp.fourierTransformₗᵢ V ℂ).symm.continuous.comp (shift k).continuous)
      ((wavePlane k).continuous.comp (Lp.fourierTransformₗᵢ V ℂ).symm.continuous)
  · have h1 : shift k (f.toLp 2) = (compSubConstCLM ℂ k f).toLp 2 := by
      refine Lp.ext ?_
      filter_upwards [shift_ae k (f.toLp 2), (compSubConstCLM ℂ k f).coeFn_toLp 2 volume,
        (measurePreserving_sub_right volume k).quasiMeasurePreserving.ae
          (f.coeFn_toLp 2 volume)] with p h1 h2 h3
      rw [h1, h2, h3]
      rfl
    rw [h1, toLp_fourierInv_eq, toLp_fourierInv_eq]
    refine Lp.ext ?_
    filter_upwards [(𝓕⁻ (compSubConstCLM ℂ k f)).coeFn_toLp 2 volume,
      times_ae (continuous_plane k).aestronglyMeasurable (fun x => (norm_plane k x).le)
        ((𝓕⁻ f).toLp 2), (𝓕⁻ f).coeFn_toLp 2 volume] with x h2 h3 h4
    rw [h2, wavePlane, h3, h4, fourierInv_coe, fourierInv_coe]
    exact fourierInv_sub k f x

/-! ### The momenta of the pair -/

/-- From the momenta of two particles to the momentum of their relative motion and the total one.
The first particle has the share `a` of the total when nothing moves between them. -/
def split (a b : ℝ) (hab : a + b = 1) : V × V ≃ᵐ V × V where
  toFun p := (b • p.1 - a • p.2, p.1 + p.2)
  invFun q := (q.1 + a • q.2, b • q.2 - q.1)
  left_inv p := by
    have h : b = 1 - a := by linarith
    subst h
    ext <;> simp only <;> module
  right_inv q := by
    have h : b = 1 - a := by linarith
    subst h
    ext <;> simp only <;> module
  measurable_toFun := by
    change Measurable fun p : V × V => (b • p.1 - a • p.2, p.1 + p.2)
    fun_prop
  measurable_invFun := by
    change Measurable fun q : V × V => (q.1 + a • q.2, b • q.2 - q.1)
    fun_prop

lemma measurePreserving_split (a b : ℝ) (hab : a + b = 1) :
    MeasurePreserving (split a b hab) ((volume : Measure V).prod volume) (volume.prod volume) := by
  have h1 := measurePreserving_prod_add_swap (volume : Measure V) volume
  have h2 : MeasurePreserving (fun q : V × V => (q.1, q.2 - a • q.1))
      ((volume : Measure V).prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun P p => p - a • P) (by fun_prop)
      (Eventually.of_forall fun P => (measurePreserving_sub_right volume (a • P)).map_eq)
  have h3 := (Measure.measurePreserving_swap (μ := (volume : Measure V)) (ν := volume)).comp
    (h2.comp (Measure.measurePreserving_swap.comp
      (measurePreserving_prod_add (volume : Measure V) volume)))
  convert h3 using 1
  funext p
  have h : b = 1 - a := by linarith
  subst h
  ext
  · change (1 - a) • p.1 - a • p.2 = p.1 - a • (p.1 + p.2)
    module
  · rfl

/-! ### From two positions to the relative position and the total momentum -/

variable {B F : Type*} [Countable F] (u : HilbertBasis B ℂ (Wave V)) (v : HilbertBasis F ℂ (Wave V))

variable (V) in
/-- The Fourier transform of a wave. -/
def fourierWave : Wave V ≃ₗᵢ[ℂ] Wave V := Lp.fourierTransformₗᵢ V ℂ

/-- The functions of two positions as copies of the waves of the first particle. -/
def one : Copies F (Wave V) (Pair V) := first u v

/-- The functions of two positions as copies of the waves of the second particle. -/
def two : Copies B (Wave V) (Pair V) := second u v

lemma one_lift (A : Wave V →L[ℂ] Wave V) (f g : Wave V) :
    (one u v).lift A (product f g) = product (A f) g := first_lift u v A f g

lemma two_lift (A : Wave V →L[ℂ] Wave V) (f g : Wave V) :
    (two u v).lift A (product f g) = product f (A g) := second_lift u v A f g

lemma one_two (A A' : Wave V →L[ℂ] Wave V) (x : Pair V) :
    (one u v).lift A ((two u v).lift A' x) = (two u v).lift A' ((one u v).lift A x) :=
  first_second u v A A' x

/-- Both positions turned into momenta. -/
def fourierBoth : Pair V ≃ₗᵢ[ℂ] Pair V :=
  ((one u v).liftEquiv (fourierWave V)).trans
    ((two u v).liftEquiv (fourierWave V))

lemma fourierBoth_apply (x : Pair V) : fourierBoth u v x =
    (two u v).lift (asMap (fourierWave V)) ((one u v).lift (asMap (fourierWave V)) x) := rfl

lemma fourierBoth_product (f g : Wave V) : fourierBoth u v (product f g) = product (𝓕 f) (𝓕 g) := by
  rw [fourierBoth_apply, one_lift, two_lift]
  rfl

/-- The momenta of the two particles turned into the relative and the total momentum. -/
def toTotal (a b : ℝ) (hab : a + b = 1) : Pair V ≃ₗᵢ[ℂ] Pair V :=
  transport (split a b hab) (measurePreserving_split a b hab)

lemma toTotal_ae (a b : ℝ) (hab : a + b = 1) (x : Pair V) :
    toTotal a b hab x =ᵐ[(volume : Measure V).prod volume]
      fun q => x (q.1 + a • q.2, b • q.2 - q.1) :=
  transport_ae _ (measurePreserving_split a b hab) x

/-- **The pair as a function of the relative position and the total momentum.** -/
def relative (a b : ℝ) (hab : a + b = 1) : Pair V ≃ₗᵢ[ℂ] Pair V :=
  ((fourierBoth u v).trans (toTotal a b hab)).trans
    ((one u v).liftEquiv (fourierWave V).symm)

lemma relative_apply (a b : ℝ) (hab : a + b = 1) (x : Pair V) : relative u v a b hab x =
    (one u v).lift (asMap (fourierWave V).symm)
      (toTotal a b hab (fourierBoth u v x)) := rfl

/-! ### The free motion splits -/

/-- A factor for each of the two variables. -/
lemma phases_both_ae (α β : ℝ) (x : Pair V) :
    (one u v).lift (phases α) ((two u v).lift (phases β) x) =ᵐ[(volume : Measure V).prod volume]
      fun q => phase α q.1 * phase β q.2 * x q := by
  have hm : AEStronglyMeasurable (fun q : V × V => phase α q.1 * phase β q.2)
      ((volume : Measure V).prod volume) :=
    (((continuous_phase α).comp continuous_fst).mul
      ((continuous_phase β).comp continuous_snd)).aestronglyMeasurable
  have hn : ∀ q : V × V, ‖phase α q.1 * phase β q.2‖ ≤ 1 := fun q => by
    rw [norm_mul, norm_phase, norm_phase, one_mul]
  have h : (one u v).lift (phases α) ∘L (two u v).lift (phases β) = mult _ 1 hm hn :=
    ext_product u v fun f g => by
      change (one u v).lift (phases α) ((two u v).lift (phases β) (product f g)) = _
      rw [two_lift, one_lift]
      refine Lp.ext ?_
      filter_upwards [product_ae (phases α f) (phases β g), mult_ae hm hn (product f g),
        product_ae f g, Measure.quasiMeasurePreserving_fst.ae (phases_ae α f),
        Measure.quasiMeasurePreserving_snd.ae (phases_ae β g)] with q h1 h2 h3 h4 h5
      rw [h1, h2, h3, h4, h5]
      ring
  have h1 := mult_ae hm hn x
  rw [← h] at h1
  exact h1

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma phase_split {τ₁ τ₂ : ℝ} (h : 0 < τ₁ + τ₂) (t : ℝ) (q P : V) :
    phase (τ₁ * t) (q + (τ₂ / (τ₁ + τ₂)) • P) * phase (τ₂ * t) ((τ₁ / (τ₁ + τ₂)) • P - q) =
      phase ((τ₁ + τ₂) * t) q * phase (τ₁ * τ₂ / (τ₁ + τ₂) * t) P := by
  rw [phase, phase, phase, phase, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [← add_mul, ← add_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
  congr 2
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_right, inner_smul_left,
    real_inner_comm q P, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  simp only [conj_trivial]
  field_simp
  ring

/-- The energy of two particles is that of their relative motion and that of the whole. -/
lemma phases_toTotal {τ₁ τ₂ : ℝ} (h : 0 < τ₁ + τ₂) (hab : τ₂ / (τ₁ + τ₂) + τ₁ / (τ₁ + τ₂) = 1)
    (t : ℝ) (x : Pair V) :
    toTotal _ _ hab ((one u v).lift (phases (τ₁ * t)) ((two u v).lift (phases (τ₂ * t)) x)) =
      (one u v).lift (phases ((τ₁ + τ₂) * t))
        ((two u v).lift (phases (τ₁ * τ₂ / (τ₁ + τ₂) * t)) (toTotal _ _ hab x)) := by
  refine Lp.ext ?_
  filter_upwards [toTotal_ae _ _ hab
      ((one u v).lift (phases (τ₁ * t)) ((two u v).lift (phases (τ₂ * t)) x)),
    ((measurePreserving_split _ _ hab).symm _).quasiMeasurePreserving.ae
      (phases_both_ae u v (τ₁ * t) (τ₂ * t) x),
    phases_both_ae u v ((τ₁ + τ₂) * t) (τ₁ * τ₂ / (τ₁ + τ₂) * t) (toTotal _ _ hab x),
    toTotal_ae _ _ hab x] with q h1 h2 h3 h4
  rw [h1, h3, h4]
  refine h2.trans ?_
  exact congrArg (· * (fun q => x (q.1 + (τ₂ / (τ₁ + τ₂)) • q.2, (τ₁ / (τ₁ + τ₂)) • q.2 - q.1)) q)
    (phase_split h t q.1 q.2)

lemma shares_add {τ₁ τ₂ : ℝ} (h : 0 < τ₁ + τ₂) : τ₂ / (τ₁ + τ₂) + τ₁ / (τ₁ + τ₂) = 1 := by
  field_simp
  ring

/-- The free motion of two particles: each moves on its own. -/
def pairFree (τ₁ τ₂ t : ℝ) : Pair V ≃ₗᵢ[ℂ] Pair V :=
  ((one u v).liftEquiv (drift (τ₁ * t))).trans ((two u v).liftEquiv (drift (τ₂ * t)))

lemma pairFree_apply (τ₁ τ₂ t : ℝ) (x : Pair V) : pairFree u v τ₁ τ₂ t x =
    (two u v).lift (asMap (drift (τ₂ * t))) ((one u v).lift (asMap (drift (τ₁ * t))) x) := rfl

lemma pairFree_product (τ₁ τ₂ t : ℝ) (f g : Wave V) : pairFree u v τ₁ τ₂ t (product f g) =
    product (drift (τ₁ * t) f) (drift (τ₂ * t) g) := by
  rw [pairFree_apply, one_lift, two_lift]
  rfl

lemma fourierBoth_pairFree (τ₁ τ₂ t : ℝ) (x : Pair V) : fourierBoth u v (pairFree u v τ₁ τ₂ t x) =
    (one u v).lift (phases (τ₁ * t)) ((two u v).lift (phases (τ₂ * t)) (fourierBoth u v x)) := by
  have h : asMap (fourierBoth u v) ∘L asMap (pairFree u v τ₁ τ₂ t) =
      (one u v).lift (phases (τ₁ * t)) ∘L (two u v).lift (phases (τ₂ * t)) ∘L
        asMap (fourierBoth u v) := ext_product u v fun f g => by
    change fourierBoth u v (pairFree u v τ₁ τ₂ t (product f g)) = (one u v).lift (phases (τ₁ * t))
      ((two u v).lift (phases (τ₂ * t)) (fourierBoth u v (product f g)))
    rw [pairFree_product, fourierBoth_product, fourierBoth_product, two_lift, one_lift,
      fourier_drift, fourier_drift]
  exact congrArg (fun T : Pair V →L[ℂ] Pair V => T x) h

/-- **The free motion splits**: the relative position moves as one particle with the rate `τ₁ + τ₂`,
and the total momentum only gets a phase. -/
theorem relative_pairFree {τ₁ τ₂ : ℝ} (h : 0 < τ₁ + τ₂)
    (hab : τ₂ / (τ₁ + τ₂) + τ₁ / (τ₁ + τ₂) = 1) (t : ℝ) (x : Pair V) :
    relative u v _ _ hab (pairFree u v τ₁ τ₂ t x) =
      (two u v).lift (phases (τ₁ * τ₂ / (τ₁ + τ₂) * t))
        ((one u v).lift (asMap (drift ((τ₁ + τ₂) * t))) (relative u v _ _ hab x)) := by
  rw [relative_apply, relative_apply, fourierBoth_pairFree, phases_toTotal u v h, Copies.lift_comp,
    Copies.lift_comp, one_two]
  congr 3
  refine ContinuousLinearMap.ext fun f => ?_
  change (fourierWave V).symm (phases _ f) = (fourierWave V).symm
    (phases _ (fourierWave V ((fourierWave V).symm f)))
  rw [LinearIsometryEquiv.apply_symm_apply]

end

end PhyslibQuantumMechanics.Dynamics.PairMotion
