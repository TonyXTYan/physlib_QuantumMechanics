/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.ReferenceFrames.MassShell
import PhyslibQuantumMechanics.ReferenceFrames.VelocitySpace

/-!
# The rest frame of a relativistic quantum particle in space

## Overview

The laboratory sees the particles A and B with the four-velocities `a` and `b` in `d` space dimensions.
In the rest frame of A, the particle B has the velocity `L(a)⁻¹ b` and the laboratory has the opposite of
`a`. Here `L(a)` is the boost without a turn. In a superposition of velocities of A, each part of the
state gets its own boost. Along one line this is `RapidityFrame`.

## Key results

* `boostTo_reverse` : the boost to the opposite velocity undoes the boost.
* `spacePlace`, `spaceFrame`, `spaceFrame_ae` : **the unitary to the rest frame of A** on states that are
  square-integrable for `dᵈp / E`.
* `spacePlace_symm_apply` : the way back follows the same rule, with the laboratory in the role of A.
* `spacePlace_three` : **three changes in a row do not give the state back. All velocities are turned by
  one Wigner rotation.** A velocity fixes a rest frame only up to a turn of its axes.
* `spacePlace_three_ne` : an example where the turn isn't trivial.

## Hypotheses

Velocities are four-velocities in units of `c`. The momentum of a particle of mass `m` is `m c` times the
space part, so the masses drop out. Spin is not treated here. That A sees the others by this rule is the
definition of the frame.
-/

namespace PhyslibQuantumMechanics.ReferenceFrames.Relativistic

open MeasureTheory Lorentz LorentzGroup Real
open Lorentz.Vector (minkowskiProduct minkowskiProduct_invariant minkowskiProduct_toCoord spatialPart
  apply_sub apply_smul basis_apply)
open scoped Lorentz.Vector
open scoped ENNReal

variable {d : ℕ}

/-! ## A. The laboratory as A sees it -/

/-- **A sees the laboratory move the other way.** -/
theorem boostTo_inv_smul_zero (a : Velocity d) : (boostTo a)⁻¹ • (0 : Velocity d) = reverse a := by
  rw [← Velocity.ofSpatialPart_spatialPart ((boostTo a)⁻¹ • (0 : Velocity d)), reverse]
  congr 1
  have h : ((boostTo a)⁻¹ • (0 : Velocity d)).1 = (2 * ⟪a.1, rest d⟫ₘ) • rest d - a.1 := by
    change (generalizedBoost 0 a)⁻¹ • rest d = _
    rw [generalizedBoost_inv]
    exact generalizedBoost_apply_snd a 0
  rw [h]
  ext i
  simp [rest_eq, apply_sub, apply_smul, basis_apply]

/-- **The boost to the opposite velocity undoes the boost.** -/
theorem boostTo_reverse (a : Velocity d) : boostTo (reverse a) = (boostTo a)⁻¹ := by
  have h := generalizedBoost_conj (boostTo a)⁻¹ a 0
  rw [boostTo_inv_smul, boostTo_inv_smul_zero] at h
  apply Subtype.ext
  change generalizedBoost 0 (reverse a) = (generalizedBoost 0 a)⁻¹
  rw [← h]
  change (generalizedBoost 0 a)⁻¹ * generalizedBoost a 0 * (generalizedBoost 0 a)⁻¹⁻¹ = _
  rw [generalizedBoost_inv, generalizedBoost_inv, mul_assoc, ← generalizedBoost_inv, inv_mul_cancel,
    mul_one]

/-! ## B. The change of frame -/

/-- From the velocities of A and B for the laboratory to those of B and the laboratory for A. -/
noncomputable def spacePlace : Velocity d × Velocity d ≃ Velocity d × Velocity d where
  toFun p := ((boostTo p.1)⁻¹ • p.2, reverse p.1)
  invFun q := (reverse q.2, (boostTo q.2)⁻¹ • q.1)
  left_inv p := by
    ext1
    · simp
    · change (boostTo (reverse p.1))⁻¹ • (boostTo p.1)⁻¹ • p.2 = p.2
      rw [boostTo_reverse, inv_inv, smul_inv_smul]
  right_inv q := by
    ext1
    · change (boostTo (reverse q.2))⁻¹ • (boostTo q.2)⁻¹ • q.1 = q.1
      rw [boostTo_reverse, inv_inv, smul_inv_smul]
    · simp

theorem spacePlace_apply (p : Velocity d × Velocity d) :
    spacePlace p = ((boostTo p.1)⁻¹ • p.2, reverse p.1) := rfl

theorem spacePlace_symm_apply (q : Velocity d × Velocity d) :
    spacePlace.symm q = (reverse q.2, (boostTo q.2)⁻¹ • q.1) := rfl

/-- **The laboratory is a frame like any other.** -/
theorem spacePlace_symm_eq_swap (q : Velocity d × Velocity d) :
    spacePlace.symm q = (spacePlace q.swap).swap := rfl

/-- A boost of the laboratory along with everything it sees: B keeps its speed for A, and its direction
is turned by a Wigner rotation. -/
theorem spacePlace_smul (Λ : restricted d) (p : Velocity d × Velocity d) :
    (spacePlace (Λ • p.1, Λ • p.2)).1 = wigner Λ p.1 • (spacePlace p).1 := by
  simp only [spacePlace_apply, wigner, mul_smul, smul_inv_smul]

instance : SecondCountableTopology (Velocity d) :=
  inferInstanceAs (SecondCountableTopology (Subtype (· ∈ Velocity d)))

instance : BorelSpace (Velocity d) := inferInstanceAs (BorelSpace (Subtype (· ∈ Velocity d)))

/-- Every open set of velocities has a positive measure. -/
instance : (velocityMeasure d).IsOpenPosMeasure := by
  refine ⟨fun U hU hne h0 => ?_⟩
  have hc := Velocity.continuous_ofSpatialPart (d := d)
  rw [velocityMeasure, Measure.map_apply hc.measurable hU.measurableSet] at h0
  have h1 := (withDensity_absolutelyContinuous' (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (f := fun p => ENNReal.ofReal (√(1 + ‖p‖ ^ 2))⁻¹) (by fun_prop)
    (.of_forall fun p => (ENNReal.ofReal_pos.2 (by positivity)).ne')) h0
  obtain ⟨u, hu⟩ := hne
  refine (hU.preimage hc).measure_ne_zero volume ⟨u.1.spatialPart, ?_⟩ h1
  rw [Set.mem_preimage, Velocity.ofSpatialPart_spatialPart]
  exact hu

theorem continuous_boostTo_inv_smul :
    Continuous fun p : Velocity d × Velocity d => (boostTo p.1)⁻¹ • p.2 := by
  have h : (fun p : Velocity d × Velocity d => ((boostTo p.1)⁻¹ • p.2).1) = fun p =>
      p.2.1 + (2 * ⟪p.2.1, p.1.1⟫ₘ) • rest d -
        (⟪p.2.1, p.1.1 + rest d⟫ₘ / (1 + ⟪p.1.1, rest d⟫ₘ)) • (p.1.1 + rest d) := by
    funext p
    change (generalizedBoost 0 p.1)⁻¹ • p.2.1 = _
    rw [generalizedBoost_inv, generalizedBoost_apply_expand]
  refine continuous_induced_rng.2 ?_
  change Continuous fun p : Velocity d × Velocity d => ((boostTo p.1)⁻¹ • p.2).1
  rw [h]
  have h1 : Continuous fun p : Velocity d × Velocity d => p.1.1 := continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun p : Velocity d × Velocity d => p.2.1 := continuous_subtype_val.comp continuous_snd
  have hp {f g : Velocity d × Velocity d → Lorentz.Vector d} (hf : Continuous f) (hg : Continuous g) :
      Continuous fun p => ⟪f p, g p⟫ₘ := by
    simp only [minkowskiProduct_toCoord]; fun_prop
  exact (h2.add ((continuous_const.mul (hp h2 h1)).smul continuous_const)).sub
    (((hp h2 (h1.add continuous_const)).div (continuous_const.add (hp h1 continuous_const))
      fun p => Velocity.one_add_minkowskiProduct_ne_zero p.1 0).smul (h1.add continuous_const))

theorem continuous_spacePlace_symm : Continuous fun q : Velocity d × Velocity d =>
    (reverse q.2, (boostTo q.2)⁻¹ • q.1) := by
  have h1 : Continuous fun q : Velocity d × Velocity d => reverse q.2 :=
    continuous_reverse.comp continuous_snd
  have h2 : Continuous fun q : Velocity d × Velocity d => (boostTo q.2)⁻¹ • q.1 :=
    Continuous.comp (g := fun p : Velocity d × Velocity d => (boostTo p.1)⁻¹ • p.2) (f := Prod.swap)
      continuous_boostTo_inv_smul continuous_swap
  exact h1.prodMk h2

/-- `spacePlace` as a measurable equivalence. -/
noncomputable def spacePlaceEquiv (d : ℕ) : Velocity d × Velocity d ≃ᵐ Velocity d × Velocity d where
  toEquiv := spacePlace
  measurable_toFun := (continuous_boostTo_inv_smul.prodMk
    (continuous_reverse.comp continuous_fst)).measurable
  measurable_invFun := continuous_spacePlace_symm.measurable

theorem measurePreserving_spacePlace :
    MeasurePreserving (spacePlaceEquiv d) ((velocityMeasure d).prod (velocityMeasure d))
      ((velocityMeasure d).prod (velocityMeasure d)) := by
  have h := (measurePreserving_reverse (d := d)).skew_product (μc := velocityMeasure d)
    (μd := velocityMeasure d) (g := fun a b => (boostTo a)⁻¹ • b)
    continuous_boostTo_inv_smul.measurable
    (.of_forall fun a => (measurePreserving_move (boostTo a)⁻¹).map_eq)
  exact Measure.measurePreserving_swap.comp h

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The change to the rest frame of A** in space. -/
noncomputable def spaceFrame :
    Lp F 2 ((velocityMeasure d).prod (velocityMeasure d)) ≃ₗᵢ[ℂ]
      Lp F 2 ((velocityMeasure d).prod (velocityMeasure d)) :=
  transport (spacePlaceEquiv d) measurePreserving_spacePlace

/-- The amplitude for B at `q.1` and the laboratory at `q.2` is the laboratory's amplitude for A at the
opposite of `q.2` and B at `L(q.2)⁻¹ q.1`. -/
theorem spaceFrame_ae (ψ : Lp F 2 ((velocityMeasure d).prod (velocityMeasure d))) :
    spaceFrame ψ =ᵐ[(velocityMeasure d).prod (velocityMeasure d)]
      fun q => ψ (reverse q.2, (boostTo q.2)⁻¹ • q.1) :=
  transport_ae _ measurePreserving_spacePlace ψ

/-! ## C. Three changes in a row -/

/-- **Round the three frames the velocities come back turned.** The turn is the inverse of the Wigner
rotation of the boost to A for the velocity that A sees of B. -/
theorem spacePlace_three (a b : Velocity d) :
    spacePlace (spacePlace (spacePlace (a, b))) =
      ((wigner (boostTo a) ((boostTo a)⁻¹ • b))⁻¹ • a, (wigner (boostTo a) ((boostTo a)⁻¹ • b))⁻¹ • b) := by
  obtain ⟨w, rfl⟩ : ∃ w, b = boostTo a • w := ⟨(boostTo a)⁻¹ • b, (smul_inv_smul _ _).symm⟩
  rw [inv_smul_smul]
  set W := wigner (boostTo a) w with hW
  -- what B sees of the laboratory
  have hL : boostTo a * boostTo w = boostTo (boostTo a • w) * W := by rw [hW, wigner]; group
  have hW0 : W⁻¹ • (0 : Velocity d) = 0 := by rw [inv_smul_eq_iff, hW, wigner_smul_zero]
  have hc : (boostTo w)⁻¹ • reverse a = W⁻¹ • reverse (boostTo a • w) := by
    rw [← boostTo_inv_smul_zero, ← boostTo_inv_smul_zero, ← mul_smul, ← mul_smul, ← mul_inv_rev,
      ← mul_inv_rev, hL]
  have hb : boostTo (W⁻¹ • reverse (boostTo a • w)) = W⁻¹ * (boostTo (boostTo a • w))⁻¹ * W := by
    have h := generalizedBoost_conj W⁻¹ 0 (reverse (boostTo a • w))
    rw [hW0] at h
    rw [← boostTo_reverse]
    apply Subtype.ext
    refine h.symm.trans ?_
    change W.1⁻¹ * _ * (W.1⁻¹)⁻¹ = W.1⁻¹ * _ * W.1
    rw [inv_inv]; rfl
  simp only [spacePlace_apply, inv_smul_smul]
  rw [hc]
  ext1
  · change (boostTo (W⁻¹ • reverse (boostTo a • w)))⁻¹ • reverse w = W⁻¹ • a
    rw [hb, ← boostTo_inv_smul_zero, ← mul_smul]
    have e : (W⁻¹ * (boostTo (boostTo a • w))⁻¹ * W)⁻¹ * (boostTo w)⁻¹ = W⁻¹ * boostTo a := by
      have : boostTo (boostTo a • w) = boostTo a * boostTo w * W⁻¹ := by rw [hL]; group
      rw [this]; group
    rw [e, mul_smul, boostTo_smul_zero]
  · change reverse (W⁻¹ • reverse (boostTo a • w)) = W⁻¹ • boostTo a • w
    rw [← boostTo_inv_smul_zero, hb]
    have e : (W⁻¹ * (boostTo (boostTo a • w))⁻¹ * W)⁻¹ = W⁻¹ * boostTo (boostTo a • w) * W := by group
    rw [e, mul_smul, hW, wigner_smul_zero, mul_smul, boostTo_smul_zero]

/-- Along one line they do come back. -/
theorem spacePlace_three_ray {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (a b : ℝ) :
    spacePlace (spacePlace (spacePlace (ray n hn a, ray n hn b))) = (ray n hn a, ray n hn b) := by
  have h : (boostTo (ray n hn a))⁻¹ • ray n hn b = ray n hn (b - a) := by
    rw [inv_smul_eq_iff, boostTo_ray_smul_ray, add_sub_cancel]
  rw [spacePlace_three, h, wigner_ray, inv_one, one_smul, one_smul]

/-- **In two or more dimensions they need not.** Here A moves along `m` and sees B move at a right
angle. -/
theorem spacePlace_three_ne {n m : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (h : inner ℝ n m = 0) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    spacePlace (spacePlace (spacePlace (ray m hm b, boostTo (ray m hm b) • ray n hn a))) ≠
      (ray m hm b, boostTo (ray m hm b) • ray n hn a) := by
  intro e
  rw [spacePlace_three, inv_smul_smul] at e
  set W := wigner (boostTo (ray m hm b)) (ray n hn a) with hW
  have e1 : W • ray m hm b = ray m hm b := (inv_smul_eq_iff.1 (congrArg Prod.fst e)).symm
  have h0 : W.1 • rest d = rest d := congrArg Subtype.val (wigner_smul_zero (boostTo (ray m hm b)) (ray n hn a))
  have hs : sinh b ≠ 0 := fun h => hb (sinh_eq_zero.1 h)
  -- a turn that keeps the velocity of A keeps its direction
  have h1 : W.1 • spaceVec m = spaceVec m := by
    have h2 := congrArg Subtype.val e1
    rw [smul_velocity_val, ray_val, Lorentz.Vector.smul_add, smul_scalar, smul_scalar, h0] at h2
    exact smul_right_injective _ hs (add_left_cancel h2)
  have h3 := wigner_perpendicular_sin hn hm h a b
  have h4 : ⟪W.1 • spaceVec n, spaceVec m⟫ₘ = ⟪spaceVec n, spaceVec m⟫ₘ :=
    (congrArg (fun z => ⟪W.1 • spaceVec n, z⟫ₘ) h1).symm.trans (minkowskiProduct_invariant _ _ _)
  rw [← hW, h4, product_spaceVec, h, neg_neg, eq_comm, div_eq_zero_iff] at h3
  rcases h3 with h3 | h3
  · rcases mul_eq_zero.1 h3 with h3 | h3
    · exact ha (sinh_eq_zero.1 h3)
    · exact hs h3
  · have := mul_pos (cosh_pos a) (cosh_pos b); linarith

end PhyslibQuantumMechanics.ReferenceFrames.Relativistic
