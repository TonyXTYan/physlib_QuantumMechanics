/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Sums over all momenta for a point contact in three dimensions

## Overview

A point contact in three dimensions couples all momenta, and the sum of `1/p²` over them has no
limit. This file computes what is left when that part is taken away.

## Key results

* `integral_gap` : `∫ (1/p² - 1/(p² + κ²)) d³p = 2π²κ`.
* `integral_ball` : up to the momentum `L` the sum of `1/p²` is `4πL`.
* `integral_green_mul` : the overlap of two waves with the energies `-κ²` and `-l²`.

## Hypotheses

Three dimensions, `κ > 0` and `l > 0`.

-/

namespace PhyslibQuantumMechanics.Dynamics.Contact

open MeasureTheory Set Metric
open scoped Topology

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The size of a wave with the energy `-κ²` as a function of its momentum `p`. -/
def green (κ : ℝ) (p : V) : ℝ := (‖p‖ ^ 2 + κ ^ 2)⁻¹

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma denom_pos {κ : ℝ} (hκ : 0 < κ) (p : V) : 0 < ‖p‖ ^ 2 + κ ^ 2 := by positivity

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma green_pos {κ : ℝ} (hκ : 0 < κ) (p : V) : 0 < green κ p := inv_pos.2 (denom_pos hκ p)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma green_le {κ : ℝ} (hκ : 0 < κ) (p : V) : green κ p ≤ (κ ^ 2)⁻¹ := by
  exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg ‖p‖])

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma continuous_green {κ : ℝ} (hκ : 0 < κ) : Continuous (green κ : V → ℝ) :=
  ((continuous_norm.pow 2).add continuous_const).inv₀ fun p => (denom_pos hκ p).ne'

/-- In three dimensions a sum over all directions gives the factor `4πp²`. -/
lemma integral_radial (hV : Module.finrank ℝ V = 3) (f : ℝ → ℝ) :
    ∫ p : V, f ‖p‖ = 4 * Real.pi * ∫ y in Ioi (0 : ℝ), y ^ 2 * f y := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h1 : (volume : Measure V).real (ball 0 1) = Real.pi * 4 / 3 := by
    rw [Measure.real, InnerProductSpace.volume_ball_of_dim_odd (k := 1) (by rw [hV]), hV]
    simp [Nat.doubleFactorial]
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [integral_fun_norm_addHaar volume f, h1, hV]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_one_sub_one]
  push_cast
  ring

/-- The part of `1/p²` that the energy `-κ²` takes away. -/
def gap (κ : ℝ) (y : ℝ) : ℝ := κ ^ 2 * ((y ^ 2)⁻¹ * (y ^ 2 + κ ^ 2)⁻¹)

lemma gap_nonneg (κ y : ℝ) : 0 ≤ gap κ y := by unfold gap; positivity

lemma radial_gap {κ : ℝ} (hκ : 0 < κ) : ∀ y ∈ Ioi (0 : ℝ), y ^ 2 * gap κ y =
    (1 + (κ⁻¹ * y) ^ 2)⁻¹ := fun y hy => by
  have : 0 < y := hy
  unfold gap
  field_simp
  ring

lemma integrable_gap (hV : Module.finrank ℝ V = 3) {κ : ℝ} (hκ : 0 < κ) :
    Integrable fun p : V => gap κ ‖p‖ := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [integrable_fun_norm_addHaar volume, hV]
  refine IntegrableOn.congr_fun (f := fun y => (1 + (κ⁻¹ * y) ^ 2)⁻¹) ?_
    (fun y hy => (radial_gap hκ y hy).symm) measurableSet_Ioi
  exact (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hκ.ne')).integrableOn

/-- **The sum behind a point contact is finite once the part without energy is taken away.** -/
theorem integral_gap (hV : Module.finrank ℝ V = 3) {κ : ℝ} (hκ : 0 < κ) :
    ∫ p : V, gap κ ‖p‖ = 2 * Real.pi ^ 2 * κ := by
  rw [integral_radial hV, setIntegral_congr_fun measurableSet_Ioi (radial_gap hκ),
    integral_comp_mul_left_Ioi (fun y => (1 + y ^ 2)⁻¹) 0 (inv_pos.2 hκ), mul_zero,
    integral_Ioi_inv_one_add_sq, Real.arctan_zero, smul_eq_mul, inv_inv]
  ring

/-- Without a cut-off the sum of `1/p²` grows with the largest momentum `L`. -/
theorem integral_ball (hV : Module.finrank ℝ V = 3) {L : ℝ} (hL : 0 < L) :
    ∫ p in ball (0 : V) L, (‖p‖ ^ 2)⁻¹ = 4 * Real.pi * L := by
  have h1 : ∫ p in ball (0 : V) L, (‖p‖ ^ 2)⁻¹ =
      ∫ p : V, (Iio L).indicator (fun y : ℝ => (y ^ 2)⁻¹) ‖p‖ := by
    rw [← integral_indicator measurableSet_ball]
    congr 1; funext p
    by_cases h : ‖p‖ < L
    · rw [indicator_of_mem (by simpa using h), indicator_of_mem (by simpa using h)]
    · rw [indicator_of_notMem (by simpa using h), indicator_of_notMem (by simpa using h)]
  rw [h1, integral_radial hV]
  congr 1
  have h2 : ∀ y ∈ Ioi (0 : ℝ), y ^ 2 * (Iio L).indicator (fun y : ℝ => (y ^ 2)⁻¹) y =
      (Iio L).indicator (fun _ => (1 : ℝ)) y := fun y hy => by
    have : 0 < y := hy
    by_cases h : y < L
    · rw [indicator_of_mem (by simpa using h), indicator_of_mem (by simpa using h)]
      exact mul_inv_cancel₀ (by positivity)
    · rw [indicator_of_notMem (by simpa using h), indicator_of_notMem (by simpa using h), mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi h2, setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio]
  simp [hL.le]

lemma ae_ne_zero (hV : Module.finrank ℝ V = 3) : ∀ᵐ p : V, p ≠ 0 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact Measure.ae_ne volume 0

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma gap_eq {κ : ℝ} (hκ : 0 < κ) {p : V} (hp : p ≠ 0) :
    gap κ ‖p‖ = (‖p‖ ^ 2)⁻¹ - green κ p := by
  have : 0 < ‖p‖ := norm_pos_iff.2 hp
  unfold gap green
  field_simp
  ring

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma green_sub {κ l : ℝ} (hκ : 0 < κ) (hl : 0 < l) (p : V) :
    green κ p - green l p = (l ^ 2 - κ ^ 2) * (green κ p * green l p) := by
  have h1 := (denom_pos hκ p).ne'
  have h2 := (denom_pos hl p).ne'
  unfold green
  field_simp
  ring

lemma integrable_green_mul (hV : Module.finrank ℝ V = 3) {κ l : ℝ} (hκ : 0 < κ) (hl : 0 < l) :
    Integrable fun p : V => green κ p * green l p := by
  refine ((integrable_gap hV hκ).const_mul (κ ^ 2)⁻¹).mono'
    ((continuous_green hκ).mul (continuous_green hl)).aestronglyMeasurable ?_
  filter_upwards [ae_ne_zero hV] with p hp
  have h0 : 0 < ‖p‖ := norm_pos_iff.2 hp
  rw [Real.norm_of_nonneg (mul_pos (green_pos hκ p) (green_pos hl p)).le]
  have h1 : (κ ^ 2)⁻¹ * gap κ ‖p‖ = green κ p * (‖p‖ ^ 2)⁻¹ := by
    unfold gap green; field_simp
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (green_pos hκ p).le
  unfold green
  gcongr
  nlinarith [sq_nonneg l]

/-- **The overlap of two bound waves.** -/
theorem integral_green_mul (hV : Module.finrank ℝ V = 3) {κ l : ℝ} (hκ : 0 < κ) (hl : 0 < l) :
    (l ^ 2 - κ ^ 2) * ∫ p : V, green κ p * green l p = 2 * Real.pi ^ 2 * (l - κ) := by
  rw [← integral_const_mul]
  have h1 : ∫ p : V, (l ^ 2 - κ ^ 2) * (green κ p * green l p) =
      ∫ p : V, (gap l ‖p‖ - gap κ ‖p‖) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero hV] with p hp
    rw [← green_sub hκ hl, gap_eq hκ hp, gap_eq hl hp]
    ring
  rw [h1, integral_sub (integrable_gap hV hl) (integrable_gap hV hκ), integral_gap hV hl,
    integral_gap hV hκ]
  ring

end

end PhyslibQuantumMechanics.Dynamics.Contact
