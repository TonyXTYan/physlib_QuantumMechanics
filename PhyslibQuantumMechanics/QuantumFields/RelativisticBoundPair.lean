/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.QuantumFields.RelativisticRange
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Bound pairs of relativistic particles that meet at a point

## Overview

For Newtonian particles a contact with any positive scattering length `a` binds a pair. This file
asks the same for two relativistic particles of mass `m` that collide again and again.

The answer changes once `a` is close to the Compton wavelength `1/m`. A shorter `a` binds the pair
more tightly, and at `a = π/(2m)` the binding has used up the whole rest energy. Below that no bound
pair is left. The amplitude has a pole at a negative square of the energy instead, which means that
the vacuum of this sum isn't stable. So a contact between relativistic points can't be both
positive and arbitrarily weak.

## Key results

* `integral_below`, `integral_spacelike` : the sum over the momenta in between, for a pair below
  threshold and for a negative square of the total energy.
* `bound_pair_iff` : **a bound pair exists exactly if `π/2 < m a`.** Its total energy is
  `2 m sin φ`.
* `bound_pair_unique` : there is at most one.
* `exists_spacelike` : if `0 < m a < π/2` there is a pole at a negative square of the energy.

## Hypotheses

Units have `ħ = c = 1`, and both `m` and `a` are positive. Only the repeated collisions of one pair
are summed, so this isn't the full `φ⁴` theory. The sum is the whole answer only if there are very
many kinds of particle. That a pole of the amplitude is a state of the pair is the usual reading and
isn't proved here. Atoms have a size, so nothing here holds for them when `a` is that short.
-/

namespace PhyslibQuantumMechanics.QuantumFields.Relativistic

open Filter Topology MeasureTheory Set Real

noncomputable section

variable {m a : ℝ}

/-- **Below threshold** the same sum has no pole. With `κ = m cos φ` the pair has the total energy
`2 m sin φ`. -/
theorem integral_below (hm : 0 < m) {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π / 2) :
    ∫ p in Ioi (0 : ℝ), 1 / (shell m p * (p ^ 2 + (m * cos φ) ^ 2)) =
      φ / (m * cos φ * (m * sin φ)) := by
  have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hsc := sin_sq_add_cos_sq φ
  let G : ℝ → ℝ := fun p => (m * cos φ * (m * sin φ))⁻¹ *
    arctan (tan φ * (p / shell m p))
  have hlim : Tendsto G atTop (𝓝 (φ / (m * cos φ * (m * sin φ)))) := by
    have h := (tendsto_shell_div m).inv₀ one_ne_zero
    simp only [inv_div, inv_one] at h
    have h2 := ((continuous_arctan.tendsto _).comp (h.const_mul (tan φ))).const_mul
      (m * cos φ * (m * sin φ))⁻¹
    rw [mul_one, arctan_tan (by linarith) h1] at h2
    rw [div_eq_inv_mul]
    exact h2
  have hG : G 0 = 0 := by simp [G]
  refine (?_ : _ = φ / _ - G 0).trans (by rw [hG, sub_zero])
  refine integral_Ioi_of_hasDerivAt_of_nonneg' (fun p _ => ?_) (fun p _ => ?_) hlim
  · have hE := shell_pos hm p
    have e := shell_sq m p
    have hd := ((((hasDerivAt_id p).div (hasDerivAt_shell hm p) hE.ne').const_mul
      (tan φ)).arctan).const_mul (m * cos φ * (m * sin φ))⁻¹
    refine hd.congr_deriv ?_
    simp only [id, Pi.div_apply]
    rw [tan_eq_sin_div_cos]
    have e2 : (1 * shell m p - p * (p / shell m p)) / shell m p ^ 2 =
        m ^ 2 / shell m p ^ 3 := by
      field_simp
      linear_combination e
    have e3 : 1 + (sin φ / cos φ * (p / shell m p)) ^ 2 =
        (p ^ 2 + (m * cos φ) ^ 2) / (cos φ ^ 2 * shell m p ^ 2) := by
      field_simp
      linear_combination cos φ ^ 2 * e + p ^ 2 * hsc
    rw [e2, e3]
    field_simp
  · have hE := shell_pos hm p
    positivity

/-- At a spacelike total momentum: with `κ = m cosh η` the square of the total energy of the pair is
`-(2 m sinh η)²`. -/
theorem integral_spacelike (hm : 0 < m) {η : ℝ} (h0 : 0 < η) :
    ∫ p in Ioi (0 : ℝ), 1 / (shell m p * (p ^ 2 + (m * cosh η) ^ 2)) =
      η / (m * cosh η * (m * sinh η)) := by
  have hs : 0 < sinh η := sinh_pos_iff.2 h0
  have hc : 0 < cosh η := cosh_pos η
  have hsc := cosh_sq η
  have hlt : sinh η < cosh η := sinh_lt_cosh η
  let G : ℝ → ℝ := fun p => (2 * (m * cosh η * (m * sinh η)))⁻¹ *
    (log (cosh η + sinh η * (p / shell m p)) - log (cosh η - sinh η * (p / shell m p)))
  have hlim : Tendsto G atTop (𝓝 (η / (m * cosh η * (m * sinh η)))) := by
    have h := (tendsto_shell_div m).inv₀ one_ne_zero
    simp only [inv_div, inv_one] at h
    have a1 := ((h.const_mul (sinh η)).const_add (cosh η)).log (by positivity)
    have a2 := ((h.const_mul (sinh η)).const_sub (cosh η)).log (by linarith)
    have h2 := (a1.sub a2).const_mul (2 * (m * cosh η * (m * sinh η)))⁻¹
    rw [mul_one, cosh_add_sinh, cosh_sub_sinh, log_exp, log_exp] at h2
    convert h2 using 2
    field_simp
    ring
  have hG : G 0 = 0 := by simp [G]
  refine (?_ : _ = η / _ - G 0).trans (by rw [hG, sub_zero])
  refine integral_Ioi_of_hasDerivAt_of_nonneg' (fun p hp => ?_) (fun p _ => ?_) hlim
  · have hE := shell_pos hm p
    have e := shell_sq m p
    have hp0 : 0 ≤ p := hp
    have hq : p / shell m p ≤ 1 := (div_le_one hE).2 (le_sqrt_of_sq_le (by nlinarith))
    have hq0 : 0 ≤ p / shell m p := by positivity
    have n1 : 0 < cosh η + sinh η * (p / shell m p) := by positivity
    have n2 : 0 < cosh η - sinh η * (p / shell m p) := by nlinarith
    have hd0 := (hasDerivAt_id p).div (hasDerivAt_shell hm p) hE.ne'
    have hd := (((hd0.const_mul (sinh η)).const_add (cosh η)).log n1.ne').sub
      (((hd0.const_mul (sinh η)).const_sub (cosh η)).log n2.ne') |>.const_mul
      (2 * (m * cosh η * (m * sinh η)))⁻¹
    refine hd.congr_deriv ?_
    simp only [id, Pi.div_apply]
    have e2 : (1 * shell m p - p * (p / shell m p)) / shell m p ^ 2 =
        m ^ 2 / shell m p ^ 3 := by
      field_simp
      linear_combination e
    have e3 : (cosh η + sinh η * (p / shell m p)) * (cosh η - sinh η * (p / shell m p)) =
        (p ^ 2 + (m * cosh η) ^ 2) / shell m p ^ 2 := by
      field_simp
      linear_combination cosh η ^ 2 * e + p ^ 2 * hsc
    rw [e2]
    have e4 : sinh η * (m ^ 2 / shell m p ^ 3) / (cosh η + sinh η * (p / shell m p)) -
        -(sinh η * (m ^ 2 / shell m p ^ 3)) / (cosh η - sinh η * (p / shell m p)) =
        2 * cosh η * sinh η * m ^ 2 / shell m p ^ 3 /
        ((cosh η + sinh η * (p / shell m p)) * (cosh η - sinh η * (p / shell m p))) := by
      rw [div_sub_div _ _ n1.ne' n2.ne']
      congr 1
      ring
    rw [e4, e3]
    field_simp
  · have hE := shell_pos hm p
    positivity

/-- The inverse amplitude of the repeated collisions, up to a factor, where the momentum `k` of
`repeated` is continued to `k² = -κ²`. The square of the total energy is `4 (m² - κ²)`, and a zero
is a pole of the amplitude. -/
def belowThreshold (m a κ : ℝ) : ℝ :=
  -(1 / (m * a)) + 2 / π * (κ ^ 2 * ∫ p in Ioi (0 : ℝ), 1 / (shell m p * (p ^ 2 + κ ^ 2)))

lemma belowThreshold_cos (hm : 0 < m) (a : ℝ) {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π / 2) :
    belowThreshold m a (m * cos φ) = -(1 / (m * a)) + 2 / π * (φ * cos φ / sin φ) := by
  have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  rw [belowThreshold, integral_below hm h0 h1]
  field_simp

lemma belowThreshold_cosh (hm : 0 < m) (a : ℝ) {η : ℝ} (h0 : 0 < η) :
    belowThreshold m a (m * cosh η) = -(1 / (m * a)) + 2 / π * (η * cosh η / sinh η) := by
  have hs : 0 < sinh η := sinh_pos_iff.2 h0
  have hc : 0 < cosh η := cosh_pos η
  rw [belowThreshold, integral_spacelike hm h0]
  field_simp

/-- `φ cot φ` falls from `1` to `0`. -/
lemma strictAntiOn_cot : StrictAntiOn (fun φ => φ * cos φ / sin φ) (Ioo 0 (π / 2)) := by
  have hs : ∀ φ ∈ Ioo 0 (π / 2), 0 < sin φ := fun φ h =>
    sin_pos_of_pos_of_lt_pi h.1 (by linarith [pi_pos, h.2])
  have hd : ∀ φ ∈ Ioo 0 (π / 2), HasDerivAt (fun φ => φ * cos φ / sin φ)
      ((sin φ * cos φ - φ) / sin φ ^ 2) φ := fun φ h => by
    refine (((hasDerivAt_id φ).mul (hasDerivAt_cos φ)).div (hasDerivAt_sin φ)
      (hs φ h).ne').congr_deriv ?_
    simp only [id, Pi.mul_apply]
    congr 1
    linear_combination -φ * sin_sq_add_cos_sq φ
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun φ h => (hd φ h).continuousAt.continuousWithinAt) fun φ h => ?_
  rw [interior_Ioo] at h
  rw [(hd φ h).deriv]
  have h1 := hs φ h
  have h2 := sin_lt h.1
  have h3 : sin φ * cos φ ≤ sin φ := mul_le_of_le_one_right h1.le (cos_le_one φ)
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- **The repeated collisions bind a pair exactly if the scattering length is more than `π/2`
Compton wavelengths.** The total energy of the pair is `2 m sin φ`. -/
theorem bound_pair_iff (hm : 0 < m) (ha : 0 < a) :
    (∃ φ, 0 < φ ∧ φ < π / 2 ∧ belowThreshold m a (m * cos φ) = 0) ↔ π / 2 < m * a := by
  have hπ := pi_pos
  have hma : 0 < m * a := by positivity
  constructor
  · rintro ⟨φ, h0, h1, h⟩
    rw [belowThreshold_cos hm a h0 h1] at h
    have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi h0 (by linarith)
    have hc : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
    have ht := lt_tan h0 h1
    rw [tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht
    have hlt : φ * cos φ / sin φ < 1 := (div_lt_one hs).2 ht
    have h2 : 1 / (m * a) < 2 / π := by
      have := mul_lt_mul_of_pos_left hlt (by positivity : 0 < 2 / π)
      linarith
    rw [div_lt_div_iff₀ hma hπ] at h2
    linarith
  · intro h
    set y := π / 2 / (m * a) with hy
    have hy0 : 0 < y := by positivity
    have hy1 : y < 1 := (div_lt_one hma).2 h
    let α := arccos y
    have hα0 : 0 < α := arccos_pos.2 hy1
    have hα1 : α < π / 2 := arccos_lt_pi_div_two.2 hy0
    have hcα : cos α = y := cos_arccos (by linarith) hy1.le
    have hsα : 0 < sin α := sin_pos_of_pos_of_lt_pi hα0 (by linarith)
    have hcont : ContinuousOn (fun φ => φ * cos φ / sin φ) (Icc α (π / 2)) := fun φ hφ => by
      have : sin φ ≠ 0 := (sin_pos_of_pos_of_lt_pi (hα0.trans_le hφ.1) (by linarith [hφ.2])).ne'
      exact (ContinuousAt.div (by fun_prop) (by fun_prop) this).continuousWithinAt
    obtain ⟨φ, hφ, he⟩ := intermediate_value_Icc' hα1.le hcont (show y ∈ Icc _ _ by
      simp only [cos_pi_div_two, mul_zero, zero_div]
      refine ⟨hy0.le, ?_⟩
      rw [le_div_iff₀ hsα, hcα]
      have := (sin_lt hα0).le
      nlinarith)
    have h2 : φ < π / 2 := lt_of_le_of_ne hφ.2 fun h => by
      simp only [h, cos_pi_div_two, mul_zero, zero_div] at he
      exact hy0.ne he
    refine ⟨φ, hα0.trans_le hφ.1, h2, ?_⟩
    rw [belowThreshold_cos hm a (hα0.trans_le hφ.1) h2]
    simp only at he
    rw [he, hy]
    field_simp
    ring

/-- There is at most one such pair. -/
theorem bound_pair_unique (hm : 0 < m) {φ χ : ℝ} (hφ : φ ∈ Ioo 0 (π / 2)) (hχ : χ ∈ Ioo 0 (π / 2))
    (h : belowThreshold m a (m * cos φ) = 0) (h' : belowThreshold m a (m * cos χ) = 0) :
    φ = χ := by
  have hπ := pi_pos
  rw [belowThreshold_cos hm a hφ.1 hφ.2] at h
  rw [belowThreshold_cos hm a hχ.1 hχ.2] at h'
  refine strictAntiOn_cot.injOn hφ hχ ?_
  exact mul_left_cancel₀ (by positivity : (2 / π : ℝ) ≠ 0) (by linarith)

/-- **With a smaller positive scattering length the vacuum isn't stable.** The amplitude then has a
pole where the square of the total energy is negative, `-(2 m sinh η)²`. -/
theorem exists_spacelike (hm : 0 < m) (ha : 0 < a) (h : m * a < π / 2) :
    ∃ η, 0 < η ∧ belowThreshold m a (m * cosh η) = 0 := by
  have hπ := pi_pos
  have hma : 0 < m * a := by positivity
  set y := π / 2 / (m * a) with hy
  have hy1 : 1 < y := (one_lt_div hma).2 h
  let α := arcosh y
  have hα0 : 0 < α := arcosh_pos hy1
  have hcα : cosh α = y := cosh_arcosh hy1.le
  have hαy : α ≤ y := (self_le_sinh_iff.2 hα0.le).trans ((sinh_lt_cosh α).le.trans hcα.le)
  have hcont : ContinuousOn (fun η => η * cosh η / sinh η) (Icc α y) := fun η hη => by
    have : sinh η ≠ 0 := (sinh_pos_iff.2 (hα0.trans_le hη.1)).ne'
    exact (ContinuousAt.div (by fun_prop) (by fun_prop) this).continuousWithinAt
  obtain ⟨η, hη, he⟩ := intermediate_value_Icc hαy hcont (show y ∈ Icc _ _ by
    have hsα := sinh_pos_iff.2 hα0
    have hsy := sinh_pos_iff.2 (by linarith : 0 < y)
    constructor
    · rw [div_le_iff₀ hsα, hcα]
      have := self_le_sinh_iff.2 hα0.le
      nlinarith
    · rw [le_div_iff₀ hsy]
      have := (sinh_lt_cosh y).le
      nlinarith)
  have h0 : 0 < η := hα0.trans_le hη.1
  refine ⟨η, h0, ?_⟩
  rw [belowThreshold_cosh hm a h0]
  simp only at he
  rw [he, hy]
  field_simp
  ring

end

end PhyslibQuantumMechanics.QuantumFields.Relativistic
