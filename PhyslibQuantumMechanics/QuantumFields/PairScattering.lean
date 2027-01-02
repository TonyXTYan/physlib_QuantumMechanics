/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.KineticEnergy
import PhyslibQuantumMechanics.Dynamics.PairForce
import PhyslibQuantumMechanics.QuantumFields.PairSector

/-!
# One boson and one fermion fly apart after a collision

## Overview

`ShortRangeForce` shows for the relative position of two particles that a weak force lets them fly
apart freely. This file adds the centre of mass. The state is now a function of two positions, as in
the field theory of `PairSector`.

## Key results

* `pairCollision` : two free particles with a potential between them, and `pairForce_ae` : the force
  multiplies by the potential at `x₁ - x₂`.
* `pairFree_eq` : the free motion is that of the centre of mass and that of the relative position.
* `exists_scattering` : **with a weak force the two fly apart freely, and only their relative motion
  is scattered.**

## Hypotheses

Three dimensions, a positive sum of the two rates `τ = 2π²ħ/m`, and a weak force of short range:
`27π³N²M² < (τ₁ + τ₂)³`, where `M²` and `N` bound the height and the integral of the potential over
`ħ`.
-/

namespace PhyslibQuantumMechanics.QuantumFields.PairScattering

open Filter MeasureTheory Set Complex
open PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Dynamics.FreeWaves
open PhyslibQuantumMechanics.Dynamics.PairMotion PhyslibQuantumMechanics.Dynamics.Copies
open PhyslibQuantumMechanics.Dynamics.ShortRange PhyslibQuantumMechanics.ManyParticles
open scoped InnerProductSpace Topology ComplexConjugate

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable {B F : Type*} [Countable F] (u : HilbertBasis B ℂ (Wave V)) (v : HilbertBasis F ℂ (Wave V))

/-! ### The collision of two particles -/

lemma continuous_rate_drift (τ : ℝ) (f : Wave V) : Continuous fun t => drift (τ * t) f :=
  (continuous_drift f).comp (continuous_const.mul continuous_id)

lemma pairFree_add (τ₁ τ₂ s t : ℝ) (x : Pair V) : pairFree u v τ₁ τ₂ (s + t) x =
    pairFree u v τ₁ τ₂ s (pairFree u v τ₁ τ₂ t x) := by
  have h : ∀ τ : ℝ, asMap (drift (τ * s)) ∘L asMap (drift (τ * t)) =
      asMap (drift (V := V) (τ * (s + t))) := fun τ => ContinuousLinearMap.ext fun f => by
    change drift (τ * s) (drift (τ * t) f) = drift (τ * (s + t)) f
    rw [mul_add, drift_add]
  rw [pairFree_apply, pairFree_apply, pairFree_apply, one_two, Copies.lift_comp, h,
    Copies.lift_comp, h]

lemma continuous_pairFree (τ₁ τ₂ : ℝ) (x : Pair V) :
    Continuous fun t => pairFree u v τ₁ τ₂ t x := by
  have h1 := (one u v).continuous_liftEquiv (continuous_rate_drift (V := V) τ₁) x
  have h2 : ∀ y, Continuous fun t => (two u v).liftEquiv (drift (τ₂ * t)) y :=
    (two u v).continuous_liftEquiv (continuous_rate_drift (V := V) τ₂)
  have h3 := continuous_moving h2 h1
  exact h3

variable (W : Force V)

lemma measurable_w : Measurable fun x => (W.w x : ℂ) := W.smooth.1.continuous.measurable

lemma measurable_j : Measurable fun x => (W.j x : ℂ) :=
  Complex.measurable_ofReal.comp W.measurable_j

/-- **Two particles that collide.** Each moves freely on its own, and the force between them is the
potential at `x₁ - x₂`. -/
def pairCollision (τ₁ τ₂ : ℝ) : Collision (Pair V) where
  free := pairFree u v τ₁ τ₂
  free_add := pairFree_add u v τ₁ τ₂
  continuous_free := continuous_pairFree u v τ₁ τ₂
  reach := apart (measurable_w W) W.norm_w_le
  sign := apart (measurable_j W) W.norm_j_le
  inner_reach := inner_mult _ _ fun _ => Complex.conj_ofReal _
  inner_sign := inner_mult _ _ fun _ => Complex.conj_ofReal _
  norm_sign_le x := (norm_mult_apply_le _ _ x).trans_eq (one_mul _)

/-- The force multiplies the wave function by the potential at the distance of the particles. -/
lemma pairForce_ae (τ₁ τ₂ : ℝ) (x : Pair V) : (pairCollision u v W τ₁ τ₂).force x =ᵐ[both V]
    fun q => (W.potential (q.1 - q.2) : ℂ) * x q := by
  filter_upwards [apart_ae (measurable_w W) W.norm_w_le (apart (measurable_j W) W.norm_j_le
      (apart (measurable_w W) W.norm_w_le x)),
    apart_ae (measurable_j W) W.norm_j_le (apart (measurable_w W) W.norm_w_le x),
    apart_ae (measurable_w W) W.norm_w_le x] with q h1 h2 h3
  refine h1.trans ?_
  rw [h2, h3, Force.potential]
  push_cast
  ring

lemma collision_free (τ t : ℝ) : (W.collision τ).free t = drift (τ * t) := rfl

/-- The pair as copies of the relative motion, one for each state of the centre of mass. -/
def byRelative {τ₁ τ₂ : ℝ} (h : 0 < τ₁ + τ₂) : Copies F (Wave V) (Pair V) :=
  (one u v).move (relative u v _ _ (shares_add h)).symm

lemma byRelative_lift {τ₁ τ₂ : ℝ} (h : 0 < τ₁ + τ₂) (A : Wave V →L[ℂ] Wave V) (x : Pair V) :
    (byRelative u v h).lift A x = (relative u v _ _ (shares_add h)).symm
      ((one u v).lift A (relative u v _ _ (shares_add h) x)) := by
  rw [byRelative, move_lift, LinearIsometryEquiv.symm_symm]

/-- The free motion of the centre of mass. -/
def centreFree {τ₁ τ₂ : ℝ} (h : 0 < τ₁ + τ₂) (t : ℝ) : Pair V ≃ₗᵢ[ℂ] Pair V :=
  ((relative u v _ _ (shares_add h)).trans
    ((two u v).liftEquiv (phaseEquiv (τ₁ * τ₂ / (τ₁ + τ₂) * t)))).trans
      (relative u v _ _ (shares_add h)).symm

lemma centreFree_apply {τ₁ τ₂ : ℝ} (h : 0 < τ₁ + τ₂) (t : ℝ) (x : Pair V) :
    centreFree u v h t x = (relative u v _ _ (shares_add h)).symm
      ((two u v).lift (phases (τ₁ * τ₂ / (τ₁ + τ₂) * t)) (relative u v _ _ (shares_add h) x)) := rfl

/-- The centre of mass and the relative motion don't disturb each other. -/
lemma centreFree_lift {τ₁ τ₂ : ℝ} (h : 0 < τ₁ + τ₂) (t : ℝ) (A : Wave V →L[ℂ] Wave V) (x : Pair V) :
    centreFree u v h t ((byRelative u v h).lift A x) =
      (byRelative u v h).lift A (centreFree u v h t x) := by
  rw [centreFree_apply, byRelative_lift, byRelative_lift, centreFree_apply,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply, one_two]

/-- **Each particle moves freely: so do the centre of mass and the relative position.** -/
theorem pairFree_eq {τ₁ τ₂ : ℝ} (h : 0 < τ₁ + τ₂) (t : ℝ) (x : Pair V) : pairFree u v τ₁ τ₂ t x =
    centreFree u v h t ((byRelative u v h).lift (asMap (drift ((τ₁ + τ₂) * t))) x) := by
  rw [centreFree_apply, byRelative_lift, LinearIsometryEquiv.apply_symm_apply,
    ← relative_pairFree u v h, LinearIsometryEquiv.symm_apply_apply]

lemma apart_eq {τ₁ τ₂ : ℝ} (h : 0 < τ₁ + τ₂) {f : V → ℂ} {M : ℝ} (mf : Measurable f)
    (hf : ∀ x, ‖f x‖ ≤ M) (x : Pair V) :
    apart mf hf x = (byRelative u v h).lift (onWave mf hf) x := by
  rw [byRelative_lift, ← relative_apart, LinearIsometryEquiv.symm_apply_apply]

/-- **Two particles with a weak force fly apart freely.** Each collision has one outcome, and the
map `T` from the state before to the state after is that of the relative motion alone, whatever the
centre of mass does. -/
theorem exists_scattering (hV : Module.finrank ℝ V = 3) {τ₁ τ₂ : ℝ} (h : 0 < τ₁ + τ₂)
    (hW : 27 * Real.pi ^ 3 * W.N ^ 2 * W.M ^ 2 < (τ₁ + τ₂) ^ 3) :
    ∃ T : Wave V ≃ₗᵢ[ℂ] Wave V, (∀ χ, (W.collision (τ₁ + τ₂)).IsMotion χ →
        ∃ φ, Tendsto χ atBot (𝓝 φ) ∧ Tendsto χ atTop (𝓝 (T φ))) ∧
      ∀ χ, (pairCollision u v W τ₁ τ₂).IsMotion χ → ∃ φ, Tendsto χ atBot (𝓝 φ) ∧
        Tendsto χ atTop (𝓝 ((byRelative u v h).lift (asMap T) φ)) := by
  obtain ⟨k, hk⟩ := W.exists_isWeak hV h hW
  obtain ⟨T, hT⟩ := hk.exists_scattering
  have hf : ∀ t x, (pairCollision u v W τ₁ τ₂).free t x = centreFree u v h t
      ((byRelative u v h).lift (asMap ((W.collision (τ₁ + τ₂)).free t)) x) := fun t x => by
    rw [collision_free]
    exact pairFree_eq u v h t x
  have hr : ∀ x, (pairCollision u v W τ₁ τ₂).reach x =
      (byRelative u v h).lift (W.collision (τ₁ + τ₂)).reach x :=
    apart_eq u v h (measurable_w W) W.norm_w_le
  have hs : ∀ x, (pairCollision u v W τ₁ τ₂).sign x =
      (byRelative u v h).lift (W.collision (τ₁ + τ₂)).sign x :=
    apart_eq u v h (measurable_j W) W.norm_j_le
  have hw := (byRelative u v h).isWeak hk (pairCollision u v W τ₁ τ₂) (centreFree u v h)
    (centreFree_lift u v h) hf hr
  obtain ⟨T', hT'⟩ := hw.exists_scattering
  have he := (byRelative u v h).scattering_eq hk (pairCollision u v W τ₁ τ₂) (centreFree u v h)
    (centreFree_lift u v h) hf hr hs hT hT'
  refine ⟨T, hT, fun χ hχ => ?_⟩
  obtain ⟨φ, h1, h2⟩ := hT' χ hχ
  exact ⟨φ, h1, he φ ▸ h2⟩

end

end PhyslibQuantumMechanics.QuantumFields.PairScattering
