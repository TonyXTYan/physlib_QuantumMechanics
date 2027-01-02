/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.PairMotion

/-!
# A force between two particles acts only on their relative position

## Overview

The potential between two particles depends on `x₁ - x₂`. This file shows that multiplying by such a
function leaves the centre of mass alone, in the variables of `PairMotion`. It is shown for plane
waves first. They tell all bounded functions apart, because they fix the density that a state has.

## Key results

* `apart` : multiplying by a function of `x₁ - x₂`.
* `relative_apart` : **it is the same function of the relative position, for every total momentum.**

## Hypotheses

The function is measurable and bounded.
-/

namespace PhyslibQuantumMechanics.Dynamics.PairMotion

open Filter MeasureTheory Set Complex FourierTransform FreeWaves Copies
open PhyslibQuantumMechanics.QuantumFields PhyslibQuantumMechanics.ReferenceFrames.Relativistic
open scoped InnerProductSpace Topology ComplexConjugate

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable {B F : Type*} [Countable F] (u : HilbertBasis B ℂ (Wave V)) (v : HilbertBasis F ℂ (Wave V))

variable (V) in
/-- The size of a region of two positions. -/
abbrev both : Measure (V × V) := (volume : Measure V).prod volume

section Functions

variable {h : V → ℂ} {M : ℝ} (mh : Measurable h) (hh : ∀ x, ‖h x‖ ≤ M)

/-- Multiplying by a function of `x₁ - x₂`. -/
def apart : Pair V →L[ℂ] Pair V :=
  mult (fun q : V × V => h (q.1 - q.2)) M (mh.comp (by fun_prop)).aestronglyMeasurable fun _ => hh _

lemma apart_ae (x : Pair V) : apart mh hh x =ᵐ[both V] fun q => h (q.1 - q.2) * x q :=
  mult_ae _ _ x

/-- Multiplying by a function of the first variable. -/
def onFirst : Pair V →L[ℂ] Pair V :=
  mult (fun q : V × V => h q.1) M (mh.comp measurable_fst).aestronglyMeasurable fun _ => hh _

/-- Multiplying a wave by a function. -/
def onWave : Wave V →L[ℂ] Wave V := times h M mh.aestronglyMeasurable hh

lemma one_onWave : (one u v).lift (onWave mh hh) = onFirst mh hh := ext_product u v fun f g => by
  rw [one_lift]
  refine Lp.ext ?_
  filter_upwards [product_ae (onWave mh hh f) g,
    mult_ae (mh.comp measurable_fst).aestronglyMeasurable (fun _ => hh _) (product f g),
    product_ae f g, Measure.quasiMeasurePreserving_fst.ae (times_ae mh.aestronglyMeasurable hh f)]
    with q h1 h2 h3 h4
  rw [h1]
  refine Eq.trans ?_ h2.symm
  rw [h3]
  exact (congrArg (· * g q.2) h4).trans (mul_assoc _ _ _)

end Functions

/-! ### Plane waves -/

omit [FiniteDimensional ℝ V] in
lemma measurable_plane (k : V) : Measurable (plane k) := (continuous_plane k).measurable

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma plane_sub (k x y : V) : plane k (x - y) = plane k x * plane (-k) y := by
  rw [plane, plane, plane, ← Complex.exp_add, inner_sub_right, inner_neg_left]
  congr 1
  push_cast
  ring

lemma apart_plane_product (k : V) (f g : Wave V) :
    apart (measurable_plane k) (fun x => (norm_plane k x).le) (product f g) =
      product (wavePlane k f) (wavePlane (-k) g) := by
  refine Lp.ext ?_
  filter_upwards [apart_ae (measurable_plane k) (fun x => (norm_plane k x).le) (product f g),
    product_ae f g, product_ae (wavePlane k f) (wavePlane (-k) g),
    Measure.quasiMeasurePreserving_fst.ae
      (times_ae (continuous_plane k).aestronglyMeasurable (fun x => (norm_plane k x).le) f),
    Measure.quasiMeasurePreserving_snd.ae
      (times_ae (continuous_plane (-k)).aestronglyMeasurable (fun x => (norm_plane (-k) x).le) g)]
    with q h1 h2 h3 h4 h5
  rw [h1, h2, h3, plane_sub]
  refine Eq.trans ?_ (congrArg₂ (· * ·) h4 h5).symm
  ring

lemma fourier_wavePlane (k : V) (f : Wave V) : fourierWave V (wavePlane k f) =
    shift k (fourierWave V f) := by
  have h := fourierInv_shift k (fourierWave V f)
  change (fourierWave V).symm (shift k (fourierWave V f)) =
    wavePlane k ((fourierWave V).symm (fourierWave V f)) at h
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  rw [← h, LinearIsometryEquiv.apply_symm_apply]

lemma measurePreserving_shiftFirst (k : V) : MeasurePreserving (MeasurableEquiv.prodCongr
    (MeasurableEquiv.addRight k) (MeasurableEquiv.refl V)) (both V) (both V) :=
  (measurePreserving_shift k).prod (MeasurePreserving.id volume)

/-- A shift of the first variable. -/
lemma one_shift_ae (k : V) (x : Pair V) :
    (one u v).lift (asMap (shift k)) x =ᵐ[both V] fun q => x (q.1 - k, q.2) := by
  have h : (one u v).lift (asMap (shift k)) =
      asMap (transport _ (measurePreserving_shiftFirst k)) := ext_product u v fun f g => by
    rw [one_lift, asMap_apply, asMap_apply]
    refine Lp.ext ?_
    filter_upwards [product_ae (shift k f) g,
      transport_ae _ (measurePreserving_shiftFirst k) (product f g),
      ((measurePreserving_shiftFirst k).symm _).quasiMeasurePreserving.ae (product_ae f g),
      Measure.quasiMeasurePreserving_fst.ae (shift_ae k f)] with q h1 h2 h3 h4
    rw [h1, h4, h2]
    refine Eq.trans ?_ h3.symm
    rw [sub_eq_add_neg]
    rfl
  rw [h]
  filter_upwards [transport_ae _ (measurePreserving_shiftFirst k) x] with q h1
  refine h1.trans ?_
  rw [sub_eq_add_neg]
  rfl

/-- Opposite shifts of the two momenta shift the momentum of the relative motion. -/
lemma toTotal_shift (a b : ℝ) (hab : a + b = 1) (k : V) (f g : Wave V) :
    toTotal a b hab (product (shift k f) (shift (-k) g)) =
      (one u v).lift (asMap (shift k)) (toTotal a b hab (product f g)) := by
  have hq := (measurePreserving_split a b hab (V := V)).symm _ |>.quasiMeasurePreserving
  have hs := ((measurePreserving_sub_right (volume : Measure V) k).prod
    (MeasurePreserving.id (volume : Measure V))).quasiMeasurePreserving
  refine Lp.ext ?_
  filter_upwards [toTotal_ae a b hab (product (shift k f) (shift (-k) g)),
    hq.ae (product_ae (shift k f) (shift (-k) g)),
    hq.ae (Measure.quasiMeasurePreserving_fst.ae (shift_ae k f)),
    hq.ae (Measure.quasiMeasurePreserving_snd.ae (shift_ae (-k) g)),
    one_shift_ae u v k (toTotal a b hab (product f g)),
    hs.ae (toTotal_ae a b hab (product f g)), hs.ae (hq.ae (product_ae f g))]
    with q h1 h2 h3 h4 h5 h6 h7
  rw [h1, h5]
  refine h2.trans (((congrArg₂ (· * ·) h3 h4)).trans ?_)
  refine Eq.trans ?_ (h6.trans h7).symm
  change f (q.1 + a • q.2 - k) * g (b • q.2 - q.1 - -k) =
    f (q.1 - k + a • q.2) * g (b • q.2 - (q.1 - k))
  congr 2 <;> abel

/-- A plane wave in `x₁ - x₂` is a plane wave in the relative position. -/
lemma relative_apart_plane (a b : ℝ) (hab : a + b = 1) (k : V) (x : Pair V) :
    relative u v a b hab (apart (measurable_plane k) (fun x => (norm_plane k x).le) x) =
      (one u v).lift (wavePlane k) (relative u v a b hab x) := by
  have h : asMap (relative u v a b hab) ∘L
      apart (measurable_plane k) (fun x => (norm_plane k x).le) =
      (one u v).lift (wavePlane k) ∘L asMap (relative u v a b hab) := ext_product u v fun f g => by
    change relative u v a b hab (apart (measurable_plane k) (fun x => (norm_plane k x).le)
      (product f g)) = (one u v).lift (wavePlane k) (relative u v a b hab (product f g))
    rw [apart_plane_product, relative_apply, relative_apply, fourierBoth_product,
      fourierBoth_product]
    change (one u v).lift _ (toTotal a b hab (product (fourierWave V (wavePlane k f))
      (fourierWave V (wavePlane (-k) g)))) = (one u v).lift _ ((one u v).lift _
        (toTotal a b hab (product (fourierWave V f) (fourierWave V g))))
    rw [fourier_wavePlane, fourier_wavePlane, toTotal_shift u v, Copies.lift_comp,
      Copies.lift_comp]
    congr 2
    exact ContinuousLinearMap.ext fun f => fourierInv_shift k f
  exact congrArg (fun T : Pair V →L[ℂ] Pair V => T x) h

/-! ### Any function of the distance -/

/-- The relative position is found with the same chances either way. -/
lemma density_eq (a b : ℝ) (hab : a + b = 1) (x : Pair V) :
    (density x).map (fun q : V × V => q.1 - q.2) =
      (density (relative u v a b hab x)).map Prod.fst := by
  have hm : Measurable fun q : V × V => q.1 - q.2 := by fun_prop
  refine Measure.ext_of_charFun (funext fun k => ?_)
  have e : ∀ y : V, cexp (⟪y, k⟫_ℝ * I) = plane ((2 * Real.pi)⁻¹ • k) y := fun y => by
    rw [plane, inner_smul_left, real_inner_comm]
    congr 3
    simp only [conj_trivial]
    field_simp
  have mp := measurable_plane ((2 * Real.pi)⁻¹ • k)
  have np : ∀ x, ‖plane ((2 * Real.pi)⁻¹ • k) x‖ ≤ 1 := fun x => (norm_plane _ x).le
  rw [charFun_apply, charFun_apply]
  simp only [e]
  rw [integral_map hm.aemeasurable mp.aestronglyMeasurable,
    integral_map measurable_fst.aemeasurable mp.aestronglyMeasurable]
  have h1 := inner_mult_self (mp.comp hm).aestronglyMeasurable (fun _ => np _) x
  have h2 := inner_mult_self (mp.comp measurable_fst).aestronglyMeasurable (fun _ => np _)
    (relative u v a b hab x)
  refine h1.symm.trans (Eq.trans ?_ h2)
  have h3 := relative_apart_plane u v a b hab ((2 * Real.pi)⁻¹ • k) x
  have h4 := congrArg (fun T : Pair V →L[ℂ] Pair V => T (relative u v a b hab x))
    (one_onWave u v mp np)
  rw [← (relative u v a b hab).inner_map_map]
  exact congrArg (fun z => ⟪relative u v a b hab x, z⟫_ℂ) (h3.trans h4)

/-- **A force that depends on the distance acts on the relative position alone.** -/
theorem relative_apart (a b : ℝ) (hab : a + b = 1) {h : V → ℂ} {M : ℝ} (mh : Measurable h)
    (hh : ∀ x, ‖h x‖ ≤ M) (x : Pair V) : relative u v a b hab (apart mh hh x) =
      (one u v).lift (onWave mh hh) (relative u v a b hab x) := by
  have hm : Measurable fun q : V × V => q.1 - q.2 := by fun_prop
  have key : (apart mh hh : Pair V →L[ℂ] Pair V).toLinearMap =
      (asMap (relative u v a b hab).symm ∘L onFirst mh hh ∘L
        asMap (relative u v a b hab)).toLinearMap := by
    refine (ext_inner_map _ _).1 fun y => ?_
    rw [← inner_conj_symm, ← inner_conj_symm _ y]
    congr 1
    have h1 := inner_mult_self (mh.comp hm).aestronglyMeasurable (fun _ => hh _) y
    have h2 := inner_mult_self (mh.comp measurable_fst).aestronglyMeasurable (fun _ => hh _)
      (relative u v a b hab y)
    have h3 := congrArg (fun ν : Measure V => ∫ r, h r ∂ν) (density_eq u v a b hab y)
    rw [integral_map hm.aemeasurable mh.aestronglyMeasurable,
      integral_map measurable_fst.aemeasurable mh.aestronglyMeasurable] at h3
    refine h1.trans (h3.trans (h2.symm.trans ?_))
    change _ = ⟪y, (relative u v a b hab).symm (onFirst mh hh (relative u v a b hab y))⟫_ℂ
    have h5 := (relative u v a b hab).inner_map_map y
      ((relative u v a b hab).symm (onFirst mh hh (relative u v a b hab y)))
    rw [LinearIsometryEquiv.apply_symm_apply] at h5
    exact h5
  have h1 := congrArg (fun T : Pair V →ₗ[ℂ] Pair V => relative u v a b hab (T x)) key
  refine h1.trans ?_
  change relative u v a b hab ((relative u v a b hab).symm
    (onFirst mh hh (relative u v a b hab x))) = _
  rw [LinearIsometryEquiv.apply_symm_apply, one_onWave]

end

end PhyslibQuantumMechanics.Dynamics.PairMotion
