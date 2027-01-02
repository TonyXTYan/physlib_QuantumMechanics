/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import PhyslibQuantumMechanics.ReferenceFrames.WignerRotation

/-!
# The invariant measure on velocities in space

## Overview

The states of a free relativistic particle in space are square-integrable for `dᵈp / E`. In units of the
rest mass the momentum is the space part `p` of the four-velocity, and the measure is
`dᵈp / √(1 + p²)`. This file proves that Lorentz transformations keep it, in any number `d` of space
dimensions.

## Key results

* `velocityMeasure` : the measure `dᵈp / √(1 + p²)` on four-velocities.
* `lintegral_cone` : a mean over the region `0 < x·x ≤ 1` of spacetime that depends only on the
  direction of `x` is, up to a constant, a mean with this measure.
* `measurePreserving_move` : **proper orthochronous Lorentz transformations keep `dᵈp / E`.**
* `measurePreserving_reverse` : so does `p ↦ -p`.

## How

A Lorentz transformation has determinant `±1`, so it keeps the volume of spacetime and the region
`0 < x·x ≤ 1`. The directions in that region then have a measure that is invariant. With
`x = s (√(1 + p²), p)` the volume is `sᵈ ds dᵈp / √(1 + p²)`.
-/

namespace PhyslibQuantumMechanics.ReferenceFrames.Relativistic

open MeasureTheory Lorentz LorentzGroup Real Set
open Lorentz.Vector (minkowskiProduct minkowskiProduct_invariant minkowskiProduct_toCoord
  minkowskiProduct_self_eq_timeComponent_spatialPart timeComponent spatialPart spatialCLM apply_add
  apply_smul apply_sum actionCLM actionCLM_apply smul_basis basis_apply basis_repr_apply)
open scoped Lorentz.Vector
open scoped ENNReal

variable {d : ℕ}

/-! ## A. Spacetime as time and space -/

noncomputable instance : MeasurableSpace (Lorentz.Vector d) := borel _

instance : BorelSpace (Lorentz.Vector d) := ⟨rfl⟩

/-- Time and space together as a four-vector. -/
noncomputable def joinL (d : ℕ) : (ℝ × EuclideanSpace ℝ (Fin d)) ≃L[ℝ] Lorentz.Vector d :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => ⟨fun μ => Sum.elim (fun _ => q.1) (fun i => q.2 i) μ⟩
      invFun := fun x => (x.timeComponent, x.spatialPart)
      map_add' := fun p q => by
        apply Lorentz.Vector.ext_of_apply; rintro (i | i) <;> simp [apply_add]
      map_smul' := fun r q => by
        apply Lorentz.Vector.ext_of_apply; rintro (i | i) <;> simp [apply_smul]
      left_inv := fun q => by ext <;> simp [timeComponent]
      right_inv := fun x => by
        apply Lorentz.Vector.ext_of_apply; rintro (i | i)
        · fin_cases i; rfl
        · rfl }

@[simp] theorem joinL_time (q : ℝ × EuclideanSpace ℝ (Fin d)) : joinL d q (Sum.inl 0) = q.1 := rfl

@[simp] theorem joinL_spatialPart (q : ℝ × EuclideanSpace ℝ (Fin d)) :
    (joinL d q).spatialPart = q.2 := rfl

theorem product_joinL (q : ℝ × EuclideanSpace ℝ (Fin d)) :
    ⟪joinL d q, joinL d q⟫ₘ = q.1 ^ 2 - ‖q.2‖ ^ 2 := by
  rw [minkowskiProduct_self_eq_timeComponent_spatialPart, joinL_spatialPart]
  simp [timeComponent]

/-- The volume of spacetime. -/
noncomputable def spacetimeVolume (d : ℕ) : Measure (Lorentz.Vector d) :=
  ((volume : Measure ℝ).prod volume).map (joinL d)

instance : (spacetimeVolume d).IsAddHaarMeasure := by
  unfold spacetimeVolume; exact (joinL d).isAddHaarMeasure_map _

theorem det_actionCLM (Λ : LorentzGroup d) :
    LinearMap.det (actionCLM Λ : Lorentz.Vector d →ₗ[ℝ] Lorentz.Vector d) = Λ.1.det := by
  rw [← LinearMap.det_toMatrix Lorentz.Vector.basis]
  congr 1
  ext μ ν
  rw [LinearMap.toMatrix_apply]
  rw [ContinuousLinearMap.coe_coe, actionCLM_apply, basis_repr_apply, smul_basis, apply_sum]
  simp [basis_apply]

/-- **Lorentz transformations keep the volume of spacetime.** -/
theorem measurePreserving_action (Λ : LorentzGroup d) :
    MeasurePreserving (fun x : Lorentz.Vector d => Λ • x) (spacetimeVolume d) (spacetimeVolume d) := by
  have hd : |LinearMap.det (actionCLM Λ : Lorentz.Vector d →ₗ[ℝ] Lorentz.Vector d)| = 1 := by
    rw [det_actionCLM]
    rcases det_eq_one_or_neg_one Λ with h | h <;> simp [h]
  have h0 : LinearMap.det (actionCLM Λ : Lorentz.Vector d →ₗ[ℝ] Lorentz.Vector d) ≠ 0 := by
    intro h; rw [h] at hd; simp at hd
  refine ⟨(actionCLM Λ).continuous.measurable, ?_⟩
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (spacetimeVolume d) h0
  rw [abs_inv, hd, inv_one, ENNReal.ofReal_one, one_smul] at h
  exact h

/-! ## B. Directions in spacetime -/

/-- The events in the future of the origin, up to one unit of proper time. -/
def futureCone (d : ℕ) : Set (Lorentz.Vector d) := {x | 0 < x (Sum.inl 0) ∧ 0 < ⟪x, x⟫ₘ ∧ ⟪x, x⟫ₘ ≤ 1}

theorem continuous_self_product : Continuous fun x : Lorentz.Vector d => ⟪x, x⟫ₘ := by
  simp only [minkowskiProduct_toCoord]; fun_prop

theorem measurableSet_futureCone : MeasurableSet (futureCone d) := by
  have h0 : Continuous fun x : Lorentz.Vector d => x (Sum.inl 0) := by fun_prop
  exact (measurableSet_lt (f := fun _ => (0 : ℝ)) measurable_const h0.measurable).inter
    ((measurableSet_lt (f := fun _ => (0 : ℝ)) measurable_const continuous_self_product.measurable).inter
      (measurableSet_le (g := fun _ => (1 : ℝ)) continuous_self_product.measurable measurable_const))

/-- The four-velocity of a body that goes from the origin to `x`. -/
noncomputable def direction (x : Lorentz.Vector d) : Velocity d :=
  Velocity.ofSpatialPart ((√⟪x, x⟫ₘ)⁻¹ • x.spatialPart)

theorem measurable_direction : Measurable (direction (d := d)) := by
  have hs : Continuous fun x : Lorentz.Vector d => x.spatialPart := (spatialCLM d).continuous
  exact Velocity.continuous_ofSpatialPart.measurable.comp
    ((continuous_self_product.measurable.sqrt.inv).smul hs.measurable)

theorem direction_val {x : Lorentz.Vector d} (hx : x ∈ futureCone d) :
    (direction x).1 = (√⟪x, x⟫ₘ)⁻¹ • x := by
  obtain ⟨h0, h1, -⟩ := hx
  have hs := sqrt_pos.2 h1
  have hv : (√⟪x, x⟫ₘ)⁻¹ • x ∈ Velocity d := by
    rw [Velocity.mem_iff]
    constructor
    · simp only [map_smul, smul_apply, smul_eq_mul]
      have := mul_self_sqrt h1.le
      field_simp
      nlinarith
    · change 0 < ((√⟪x, x⟫ₘ)⁻¹ • x) (Sum.inl 0)
      rw [apply_smul]; positivity
  have h := Velocity.ofSpatialPart_spatialPart ⟨_, hv⟩
  have e : ((√⟪x, x⟫ₘ)⁻¹ • x).spatialPart = (√⟪x, x⟫ₘ)⁻¹ • x.spatialPart := by
    ext i; simp [apply_smul]
  rw [direction, ← e]
  exact congrArg Subtype.val h

theorem smul_mem_futureCone (Λ : restricted d) {x : Lorentz.Vector d} (hx : x ∈ futureCone d) :
    Λ.1 • x ∈ futureCone d := by
  have h := Velocity.timeComponent_pos (Λ • direction x)
  rw [smul_velocity_val, direction_val hx, smul_scalar] at h
  change 0 < ((√⟪x, x⟫ₘ)⁻¹ • Λ.1 • x) (Sum.inl 0) at h
  rw [apply_smul] at h
  have hs := sqrt_pos.2 hx.2.1
  exact ⟨pos_of_mul_pos_right h (by positivity), by simpa using hx.2.1, by simpa using hx.2.2⟩

theorem direction_smul (Λ : restricted d) {x : Lorentz.Vector d} (hx : x ∈ futureCone d) :
    direction (Λ.1 • x) = Λ • direction x := by
  apply Velocity.ext
  rw [direction_val (smul_mem_futureCone Λ hx), smul_velocity_val, direction_val hx, smul_scalar,
    minkowskiProduct_invariant]

theorem preimage_futureCone (Λ : restricted d) :
    (fun x : Lorentz.Vector d => Λ.1 • x) ⁻¹' futureCone d = futureCone d := by
  ext x
  refine ⟨fun h => ?_, smul_mem_futureCone Λ⟩
  have h' := smul_mem_futureCone Λ⁻¹ h
  have e : ((Λ⁻¹ : restricted d).1 • Λ.1 • x : Lorentz.Vector d) = x := inv_smul_smul Λ.1 x
  rwa [e] at h'

/-- The share of the directions in the region `0 < x·x ≤ 1`. -/
noncomputable def coneMeasure (d : ℕ) : Measure (Velocity d) :=
  ((spacetimeVolume d).restrict (futureCone d)).map direction

theorem continuous_move (Λ : restricted d) : Continuous (move Λ) :=
  ((actionCLM Λ.1).continuous.comp continuous_subtype_val).subtype_mk _

/-- The measure of directions is invariant. -/
theorem measurePreserving_cone (Λ : restricted d) :
    MeasurePreserving (move Λ) (coneMeasure d) (coneMeasure d) := by
  refine ⟨(continuous_move Λ).measurable, ?_⟩
  have h := (measurePreserving_action Λ.1).restrict_preimage (measurableSet_futureCone (d := d))
  rw [preimage_futureCone] at h
  rw [coneMeasure, Measure.map_map (continuous_move Λ).measurable measurable_direction]
  conv_rhs => rw [← h.map_eq, Measure.map_map measurable_direction h.measurable]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_futureCone] with x hx
  exact (direction_smul Λ hx).symm

/-! ## C. In momenta -/

/-- **The invariant measure** `dᵈp / √(1 + p²)` on the four-velocities, with `p` the space part. For a
particle of mass `m` the momentum is `m c p`. -/
noncomputable def velocityMeasure (d : ℕ) : Measure (Velocity d) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
    fun p => ENNReal.ofReal (√(1 + ‖p‖ ^ 2))⁻¹).map Velocity.ofSpatialPart

instance : SFinite (velocityMeasure d) := by unfold velocityMeasure; infer_instance

theorem lintegral_velocityMeasure {f : Velocity d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u, f u ∂velocityMeasure d =
      ∫⁻ p : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (√(1 + ‖p‖ ^ 2))⁻¹ * f (Velocity.ofSpatialPart p) := by
  have hm := Velocity.continuous_ofSpatialPart (d := d).measurable
  have hc : Measurable fun p => f (Velocity.ofSpatialPart p) := hf.comp hm
  rw [velocityMeasure, lintegral_map hf hm, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hc]
  rfl

/-- The constant `∫₀¹ sᵈ ds`. -/
noncomputable def radial (d : ℕ) : ℝ≥0∞ := ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ d)

theorem radial_ne_zero : radial d ≠ 0 := by
  rw [radial, ← pos_iff_ne_zero, setLIntegral_pos_iff (by fun_prop)]
  have : Function.support (fun s : ℝ => ENNReal.ofReal (s ^ d)) ∩ Ioc 0 1 = Ioc 0 1 := by
    refine inter_eq_right.2 fun s hs => ?_
    simpa using pow_pos hs.1 d
  rw [this]; simp

theorem radial_ne_top : radial d ≠ ∞ := by
  refine ne_top_of_le_ne_top (b := ∫⁻ _ in Ioc (0 : ℝ) 1, 1) (by simp) ?_
  refine setLIntegral_mono (by fun_prop) fun s hs => ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (pow_le_one₀ hs.1.le hs.2)

/-- At a fixed place `y`, the proper time `s` runs over the same region as the time `t`. -/
private theorem image_time {r : ℝ} :
    (fun s => √(s ^ 2 + r ^ 2)) '' Ioc 0 1 = {t : ℝ | 0 < t ∧ 0 < t ^ 2 - r ^ 2 ∧ t ^ 2 - r ^ 2 ≤ 1} := by
  ext t
  constructor
  · rintro ⟨s, ⟨h0, h1⟩, rfl⟩
    have e : √(s ^ 2 + r ^ 2) ^ 2 = s ^ 2 + r ^ 2 := sq_sqrt (by positivity)
    refine ⟨sqrt_pos.2 (by positivity), ?_, ?_⟩ <;> dsimp only <;> rw [e]
    · simpa using by positivity
    · nlinarith
  · rintro ⟨h0, h1, h2⟩
    refine ⟨√(t ^ 2 - r ^ 2), ⟨sqrt_pos.2 h1, sqrt_le_one.2 h2⟩, ?_⟩
    dsimp only
    rw [sq_sqrt h1.le, sub_add_cancel, sqrt_sq h0.le]

private theorem lintegral_time (r : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in {t : ℝ | 0 < t ∧ 0 < t ^ 2 - r ^ 2 ∧ t ^ 2 - r ^ 2 ≤ 1}, g (√(t ^ 2 - r ^ 2)) =
      ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s / √(s ^ 2 + r ^ 2)) * g s := by
  rw [← image_time, lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun s => s / √(s ^ 2 + r ^ 2))
    measurableSet_Ioc]
  · refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have h0 := hs.1
    rw [sq_sqrt (by positivity), add_sub_cancel_right, sqrt_sq h0.le, abs_of_nonneg (by positivity)]
  · intro s hs
    have h0 := hs.1
    have h := (((hasDerivAt_pow 2 s).add_const (r ^ 2)).sqrt (by positivity)).hasDerivWithinAt
      (s := Ioc 0 1)
    convert h using 1
    push_cast
    field_simp
  · intro s hs t ht h
    dsimp only at h
    rw [sqrt_inj (by positivity) (by positivity), add_left_inj] at h
    exact (pow_left_inj₀ hs.1.le ht.1.le two_ne_zero).1 h

private theorem lintegral_place {s : ℝ} (hs : 0 < s) {F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ y, ENNReal.ofReal (s / √(s ^ 2 + ‖y‖ ^ 2)) * F (s⁻¹ • y) =
      ENNReal.ofReal (s ^ d) * ∫⁻ p, ENNReal.ofReal (√(1 + ‖p‖ ^ 2))⁻¹ * F p := by
  have h := Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (inv_ne_zero hs.ne')
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hs d)] at h
  have hm : Measurable fun p : EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (√(1 + ‖p‖ ^ 2))⁻¹ * F p := by fun_prop
  rw [← smul_eq_mul, ← lintegral_smul_measure, ← h, lintegral_map hm (by fun_prop)]
  refine lintegral_congr fun y => ?_
  congr 2
  rw [norm_smul, norm_inv, norm_of_nonneg hs.le]
  have e : s ^ 2 + ‖y‖ ^ 2 = s ^ 2 * (1 + (s⁻¹ * ‖y‖) ^ 2) := by field_simp
  rw [e, sqrt_mul (by positivity), sqrt_sq hs.le]
  field_simp

/-- **Directions of spacetime in terms of momenta.** -/
theorem lintegral_cone {f : Velocity d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u, f u ∂coneMeasure d = radial d * ∫⁻ u, f u ∂velocityMeasure d := by
  set F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun p => f (Velocity.ofSpatialPart p) with hFd
  have hF : Measurable F := hf.comp Velocity.continuous_ofSpatialPart.measurable
  have hj : Measurable (joinL d) := (joinL d).continuous.measurable
  have hS : MeasurableSet (joinL d ⁻¹' futureCone d) := hj measurableSet_futureCone
  have hg : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin d) => f (direction (joinL d q)) :=
    hf.comp (measurable_direction.comp hj)
  have hd : Measurable fun x : Lorentz.Vector d => f (direction x) := hf.comp measurable_direction
  rw [coneMeasure, lintegral_map hf measurable_direction, spacetimeVolume,
    Measure.restrict_map hj measurableSet_futureCone, lintegral_map hd hj,
    ← lintegral_indicator hS, lintegral_prod_symm _ (hg.indicator hS).aemeasurable]
  have h1 (y : EuclideanSpace ℝ (Fin d)) :
      ∫⁻ t, (joinL d ⁻¹' futureCone d).indicator (fun q => f (direction (joinL d q))) (t, y) =
        ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s / √(s ^ 2 + ‖y‖ ^ 2)) * F (s⁻¹ • y) := by
    rw [← lintegral_time ‖y‖ fun s => F (s⁻¹ • y), ← lintegral_indicator (by measurability)]
    refine lintegral_congr fun t => ?_
    have hmem : (t, y) ∈ joinL d ⁻¹' futureCone d ↔
        t ∈ {t : ℝ | 0 < t ∧ 0 < t ^ 2 - ‖y‖ ^ 2 ∧ t ^ 2 - ‖y‖ ^ 2 ≤ 1} := by
      simp only [mem_preimage, futureCone, mem_ofPred_eq, product_joinL, joinL_time]
    by_cases ht : (t, y) ∈ joinL d ⁻¹' futureCone d
    · rw [indicator_of_mem ht, indicator_of_mem (hmem.1 ht)]
      simp only [direction, product_joinL, joinL_spatialPart, hFd]
    · rw [indicator_of_notMem ht, indicator_of_notMem (fun h => ht (hmem.2 h))]
  simp only [h1]
  rw [lintegral_lintegral_swap (by fun_prop), radial, lintegral_velocityMeasure hf,
    ← lintegral_mul_const _ (by fun_prop)]
  exact setLIntegral_congr_fun measurableSet_Ioc fun s hs => lintegral_place hs.1 hF

theorem coneMeasure_eq : coneMeasure d = radial d • velocityMeasure d := by
  ext s hs
  have h := lintegral_cone (d := d) ((measurable_const (a := (1 : ℝ≥0∞))).indicator hs)
  simpa [lintegral_indicator hs] using h

/-- **Proper orthochronous Lorentz transformations keep `dᵈp / E`.** -/
theorem measurePreserving_move (Λ : restricted d) :
    MeasurePreserving (move Λ) (velocityMeasure d) (velocityMeasure d) := by
  refine ⟨(continuous_move Λ).measurable, ?_⟩
  have h := (measurePreserving_cone Λ).map_eq
  rw [coneMeasure_eq, Measure.map_smul _ (continuous_move Λ).measurable.aemeasurable] at h
  have h2 := congrArg (fun μ => (radial d)⁻¹ • μ) h
  simpa [smul_smul, ENNReal.inv_mul_cancel radial_ne_zero radial_ne_top] using h2

/-- The opposite velocity. -/
noncomputable def reverse (u : Velocity d) : Velocity d := Velocity.ofSpatialPart (-u.1.spatialPart)

theorem spatialPart_reverse (u : Velocity d) : (reverse u).1.spatialPart = -u.1.spatialPart :=
  Velocity.spatialPart_ofSpatialPart _

@[simp] theorem reverse_reverse (u : Velocity d) : reverse (reverse u) = u := by
  rw [reverse, spatialPart_reverse, neg_neg, Velocity.ofSpatialPart_spatialPart]

theorem continuous_reverse : Continuous (reverse (d := d)) :=
  Velocity.continuous_ofSpatialPart.comp ((spatialCLM d).continuous.comp continuous_subtype_val).neg

/-- Exchanging left and right keeps the measure too. -/
theorem measurePreserving_reverse :
    MeasurePreserving (reverse (d := d)) (velocityMeasure d) (velocityMeasure d) := by
  refine ⟨continuous_reverse.measurable, ?_⟩
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hc : Measurable fun u : Velocity d => f (reverse u) := hf.comp continuous_reverse.measurable
  rw [lintegral_map hf continuous_reverse.measurable, lintegral_velocityMeasure hc, lintegral_velocityMeasure hf,
    ← lintegral_neg_eq_self]
  refine lintegral_congr fun p => ?_
  rw [norm_neg, reverse, Velocity.spatialPart_ofSpatialPart, neg_neg]

end PhyslibQuantumMechanics.ReferenceFrames.Relativistic
