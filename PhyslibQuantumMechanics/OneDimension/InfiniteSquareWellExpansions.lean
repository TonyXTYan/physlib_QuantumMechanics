/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.OneDimension.InfiniteSquareWellCompleteness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Expanding shapes in the levels of the infinite square well

## Overview

Amplitudes `cₙ = ⟨ψₙ, f⟩` for a few shapes in the well `0 ≤ x ≤ 1`, and for a level of a narrow well
after the well has been widened suddenly.

## Key results

* `triangle_coeff`, `triangle_first`, `triangle_energy` : the triangle with its apex in the
  middle has `cₙ = 4√6 sin(nπ/2)/(nπ)²`, `|c₁|² = 96/π⁴` and mean energy `(12/π²) E₁`.
* `plateau_coeff`, `plateau_first`, `plateau_energy_diverges` : a flat wave on the middle third
  has `cₙ = (√6/nπ)(cos(nπ/3) - cos(2nπ/3))`, `|c₁|² = 6/π²`, and no finite mean energy.
* `sine_squared_first`, `sine_squared_energy` : `√(8/3) sin²(πx)` has `|c₁|² = 256/(27π²)` and
  mean energy `(4/3) E₁`.
* `widening_coeff` : level `j` of the well `[0, 1]` has amplitude
  `[S(j - n/R) - S(j + n/R)]/√R` on level `n` of `[0, R]`, with `S(u) = sin(πu)/(πu)`.
* `widening_matching`, `widening_two_to_one` : the matching level `n = Rj` has probability `1/R`;
  from level 2 to a well of double width, level 1 has probability `128/(225π²)`.
* `widening_mean_energy` : the mean energy does not change in the sudden widening.
-/

namespace PhyslibQuantumMechanics.InfiniteSquareWell

open Real Set intervalIntegral MeasureTheory Filter
open scoped Topology

/-! ## A. Integrals -/

lemma wavenumber_one (n : ℕ) : wavenumber 1 n = n * π := by simp [wavenumber]

lemma eigenfunction_one (n : ℕ) (x : ℝ) : eigenfunction 1 n x = √2 * sin (n * π * x) := by
  simp [eigenfunction, wavenumber_one]

/-- `∫ₐᵇ x sin(cx) dx` by its antiderivative `sin(cx)/c² - x cos(cx)/c`. -/
lemma integral_x_mul_sin {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    ∫ x in a..b, x * sin (c * x) =
      (sin (c * b) / c ^ 2 - b * cos (c * b) / c) - (sin (c * a) / c ^ 2 - a * cos (c * a) / c) := by
  have h : ∀ x ∈ uIcc a b, HasDerivAt (fun x => sin (c * x) / c ^ 2 - x * cos (c * x) / c)
      (x * sin (c * x)) x := fun x _ => by
    have h1 := hasDerivAt_const_mul' c x
    refine ((h1.sin.div_const (c ^ 2)).sub
      (((hasDerivAt_id x).mul h1.cos).div_const c)).congr_deriv ?_
    simp only [id]; field_simp; ring
  rw [integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by fun_prop) _ _)]

/-- `∫ₐᵇ sin(cx) dx = (cos(ca) - cos(cb))/c`. -/
lemma integral_sin_mul_ab {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    ∫ x in a..b, sin (c * x) = (cos (c * a) - cos (c * b)) / c := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => sin x) hc, integral_sin]
  simp; ring

/-! ## B. A triangle -/

/-- The triangle `√12 min(x, 1-x)`. -/
noncomputable def triangle (x : ℝ) : ℝ := √12 * min x (1 - x)

lemma triangle_left {x : ℝ} (hx : x ≤ 1 / 2) : triangle x = √12 * x := by
  rw [triangle, min_eq_left (by linarith)]

lemma triangle_right {x : ℝ} (hx : 1 / 2 ≤ x) : triangle x = √12 * (1 - x) := by
  rw [triangle, min_eq_right (by linarith)]

@[fun_prop] lemma continuous_triangle : Continuous triangle := by unfold triangle; fun_prop

/-- `cₙ = 4√6 sin(nπ/2)/(nπ)²`. -/
theorem triangle_coeff {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..1, eigenfunction 1 n x * triangle x =
      4 * √6 * sin (n * π / 2) / (n * π) ^ 2 := by
  have hc : (n : ℝ) * π ≠ 0 := by have := pi_pos; positivity
  have hi : ∀ a b, IntervalIntegrable (fun x => eigenfunction 1 n x * triangle x) volume a b :=
    fun a b => Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← integral_add_adjacent_intervals (hi 0 (1 / 2)) (hi (1 / 2) 1)]
  have e1 : ∫ x in (0 : ℝ)..(1 / 2), eigenfunction 1 n x * triangle x =
      ∫ x in (0 : ℝ)..(1 / 2), √2 * √12 * (x * sin (n * π * x)) :=
    integral_congr fun x hx => by
      rw [uIcc_of_le (by norm_num)] at hx
      rw [triangle_left hx.2, eigenfunction_one]; ring
  have e2 : ∫ x in (1 / 2 : ℝ)..1, eigenfunction 1 n x * triangle x =
      ∫ x in (1 / 2 : ℝ)..1, √2 * √12 * (sin (n * π * x) - x * sin (n * π * x)) :=
    integral_congr fun x hx => by
      rw [uIcc_of_le (by norm_num)] at hx
      rw [triangle_right hx.1, eigenfunction_one]; ring
  rw [e1, e2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_x_mul_sin hc,
    integral_x_mul_sin hc, integral_sin_mul_ab hc]
  have h6 : √2 * √12 = 2 * √6 := by
    rw [← sqrt_mul (by norm_num), show (2 : ℝ) * 12 = 2 ^ 2 * 6 by norm_num,
      sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  rw [h6, mul_one, sin_nat_mul_pi, show (n : ℝ) * π * (1 / 2) = n * π / 2 by ring]
  simp only [mul_zero, sin_zero, zero_mul, zero_div, sub_zero]
  field_simp
  ring

/-- `|c₁|² = 96/π⁴`. -/
theorem triangle_first :
    (∫ x in (0 : ℝ)..1, eigenfunction 1 1 x * triangle x) ^ 2 = 96 / π ^ 4 := by
  have h : √(6 : ℝ) ^ 2 = 6 := sq_sqrt (by norm_num)
  rw [triangle_coeff le_rfl]
  simp only [Nat.cast_one, one_mul, sin_pi_div_two, mul_one]
  rw [div_pow, mul_pow, h]; ring

/-- **Mean energy of the triangle**: `∑ Eₙ |cₙ|² = (12/π²) E₁`. -/
theorem triangle_energy (ħ m : ℝ) :
    HasSum (fun n => energy ħ m 1 n * (∫ x in (0 : ℝ)..1, eigenfunction 1 n x * triangle x) ^ 2)
      (12 / π ^ 2 * energy ħ m 1 1) := by
  set g : ℝ → ℂ := fun x => ((if x < 1 / 2 then √12 else -√12 : ℝ) : ℂ) with hg
  have h12 : √(12 : ℝ) ^ 2 = 12 := sq_sqrt (by norm_num)
  have gn : ∀ x, ‖g x‖ ^ 2 = 12 := fun x => by
    simp only [hg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    split_ifs <;> simp [h12]
  have gm : MemLp g 2 (volume.restrict (Ioc 0 1)) := by
    refine MemLp.of_bound (Measurable.aestronglyMeasurable ?_) √12 (Eventually.of_forall fun x => ?_)
    · exact Complex.measurable_ofReal.comp
        (Measurable.ite measurableSet_Iio measurable_const measurable_const)
    · rw [← sqrt_sq (norm_nonneg (g x)), gn x]
  have dt : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun x => (triangle x : ℂ)) (g x) (Ioi x) x := by
    intro x hx
    have key : HasDerivWithinAt triangle (if x < 1 / 2 then √12 else -√12) (Ioi x) x := by
      split_ifs with h
      · have h1 : HasDerivAt (fun x => √12 * x) √12 x := by
          simpa using (hasDerivAt_id x).const_mul √12
        refine (h1.congr_of_eventuallyEq ?_).hasDerivWithinAt
        filter_upwards [Iio_mem_nhds h] with y hy using triangle_left (le_of_lt hy)
      · have h1 : HasDerivAt (fun x => √12 * (1 - x)) (-√12) x := by
          simpa using ((hasDerivAt_id x).const_sub 1).const_mul √12
        refine h1.hasDerivWithinAt.congr (fun y hy => ?_) ?_
        · exact triangle_right (by have : x < y := hy; linarith)
        · exact triangle_right (by linarith)
    exact key.ofReal_comp
  have h := hasSum_mean_energy one_pos ħ m (f := fun x => (triangle x : ℂ)) (g := g)
    (by fun_prop) dt gm (by simp [triangle]) (by simp [triangle])
  convert h using 1
  · funext n; rw [coeff_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · simp_rw [gn]
    have := pi_ne_zero
    simp only [intervalIntegral.integral_const, energy, wavenumber_one, Nat.cast_one, smul_eq_mul]
    field_simp; ring

/-! ## C. A plateau -/

/-- The flat wave `√3` on the middle third: `cₙ = (√6/nπ)(cos(nπ/3) - cos(2nπ/3))`. -/
theorem plateau_coeff {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (1 / 3 : ℝ)..(2 / 3), eigenfunction 1 n x * √3 =
      √6 / (n * π) * (cos (n * π / 3) - cos (2 * n * π / 3)) := by
  have hc : (n : ℝ) * π ≠ 0 := by have := pi_pos; positivity
  have h6 : √2 * √3 = √6 := by rw [← sqrt_mul (by norm_num)]; norm_num
  have e : ∀ x, eigenfunction 1 n x * √3 = √2 * √3 * sin (n * π * x) := fun x => by
    rw [eigenfunction_one]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, integral_sin_mul_ab hc, h6,
    show (n : ℝ) * π * (1 / 3) = n * π / 3 by ring,
    show (n : ℝ) * π * (2 / 3) = 2 * n * π / 3 by ring]
  ring

lemma cos_diff_first : cos (π / 3) - cos (2 * π / 3) = 1 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; norm_num

/-- `|c₁|² = 6/π²`. -/
theorem plateau_first :
    (∫ x in (1 / 3 : ℝ)..(2 / 3), eigenfunction 1 1 x * √3) ^ 2 = 6 / π ^ 2 := by
  have h : √(6 : ℝ) ^ 2 = 6 := sq_sqrt (by norm_num)
  rw [plateau_coeff le_rfl]
  simp only [Nat.cast_one, one_mul, mul_one]
  rw [cos_diff_first, mul_one, div_pow, h]

/-- **The plateau has no finite mean energy**: the terms `n² |cₙ|²` of the energy sum do not tend to
zero, because of the jumps at the edges. -/
theorem plateau_energy_diverges :
    ¬ Summable fun n : ℕ => (n : ℝ) ^ 2 *
      (∫ x in (1 / 3 : ℝ)..(2 / 3), eigenfunction 1 n x * √3) ^ 2 := by
  intro h
  have hπ := pi_pos
  have h0 := h.tendsto_atTop_zero
  have hs : Tendsto (fun j : ℕ => 6 * j + 1) atTop atTop :=
    tendsto_atTop_mono (fun j => (by simp only [id]; omega : id j ≤ 6 * j + 1)) tendsto_id
  have h1 := h0.comp hs
  have e : ∀ j : ℕ, ((6 * j + 1 : ℕ) : ℝ) ^ 2 *
      (∫ x in (1 / 3 : ℝ)..(2 / 3), eigenfunction 1 (6 * j + 1) x * √3) ^ 2 = 6 / π ^ 2 := fun j => by
    have h6 : √(6 : ℝ) ^ 2 = 6 := sq_sqrt (by norm_num)
    have hj : ((6 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [plateau_coeff (by omega)]
    have c1 : ((6 * j + 1 : ℕ) : ℝ) * π / 3 = π / 3 + (j : ℕ) * (2 * π) := by push_cast; ring
    have c2 : 2 * ((6 * j + 1 : ℕ) : ℝ) * π / 3 = 2 * π / 3 + ((2 * j : ℕ) : ℝ) * (2 * π) := by
      push_cast; ring
    rw [c1, c2, cos_add_nat_mul_two_pi, cos_add_nat_mul_two_pi, cos_diff_first, mul_one, div_pow,
      h6]
    field_simp
  have h2 : Tendsto (fun _ : ℕ => 6 / π ^ 2) atTop (𝓝 0) := h1.congr e
  have h3 := tendsto_const_nhds_iff.mp h2
  exact absurd h3 (by positivity)

/-! ## D. A squared sine -/

/-- The wave `√(8/3) sin²(πx)`. -/
noncomputable def sineSquared (x : ℝ) : ℝ := √(8 / 3) * sin (π * x) ^ 2

@[fun_prop] lemma continuous_sineSquared : Continuous sineSquared := by
  unfold sineSquared; fun_prop

lemma sineSquared_eq (x : ℝ) : sineSquared x = √(8 / 3) / 2 * (1 - cos (2 * π * x)) := by
  rw [sineSquared, show 2 * π * x = 2 * (π * x) by ring, cos_two_mul, ← sin_sq_add_cos_sq (π * x)]
  ring

/-- `|c₁|² = 256/(27π²)`. -/
theorem sine_squared_first :
    (∫ x in (0 : ℝ)..1, eigenfunction 1 1 x * sineSquared x) ^ 2 = 256 / (27 * π ^ 2) := by
  have hπ := pi_ne_zero
  have e : ∀ x, eigenfunction 1 1 x * sineSquared x = √2 * √(8 / 3) * sin (π * x) ^ 3 := fun x => by
    rw [eigenfunction_one, sineSquared]; push_cast; rw [one_mul]; ring
  have h3 : ∫ x in (0 : ℝ)..1, sin (π * x) ^ 3 = 4 / (3 * π) := by
    have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt
        (fun x => (-cos (π * x) + cos (π * x) ^ 3 / 3) / π) (sin (π * x) ^ 3) x := fun x _ => by
      have h1 := (hasDerivAt_const_mul' π x).cos
      refine ((h1.neg.add ((h1.pow 3).div_const 3)).div_const π).congr_deriv ?_
      push_cast; field_simp
      linear_combination (-sin (π * x)) * sin_sq_add_cos_sq (π * x)
    rw [integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp; field_simp; norm_num
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, h3, mul_pow, mul_pow, sq_sqrt (by norm_num),
    sq_sqrt (by norm_num)]
  field_simp; norm_num

/-- **Mean energy of the squared sine**: `(4/3) E₁`. -/
theorem sine_squared_energy (ħ m : ℝ) :
    HasSum (fun n => energy ħ m 1 n * (∫ x in (0 : ℝ)..1, eigenfunction 1 n x * sineSquared x) ^ 2)
      (4 / 3 * energy ħ m 1 1) := by
  have hπ := pi_ne_zero
  have h83 : √(8 / 3 : ℝ) ^ 2 = 8 / 3 := sq_sqrt (by norm_num)
  set g : ℝ → ℝ := fun x => √(8 / 3) * (π * sin (2 * π * x)) with hg
  have cg : Continuous g := by fun_prop
  have ds : ∀ x, HasDerivAt sineSquared (g x) x := fun x => by
    have h1 := ((hasDerivAt_const_mul' (2 * π) x).cos.const_sub 1).const_mul (√(8 / 3) / 2)
    have e : sineSquared = fun x => √(8 / 3) / 2 * (1 - cos (2 * π * x)) := funext sineSquared_eq
    rw [e]
    exact h1.congr_deriv (by simp only [hg]; ring)
  have h := hasSum_mean_energy one_pos ħ m (f := fun x => (sineSquared x : ℂ))
    (g := fun x => (g x : ℂ)) (by fun_prop) (fun x _ => ((ds x).ofReal_comp).hasDerivWithinAt)
    (memLp_ofReal_continuous cg 1) (by simp [sineSquared]) (by simp [sineSquared])
  convert h using 1
  · funext n; rw [coeff_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · have e : ∀ x, ‖((g x : ℝ) : ℂ)‖ ^ 2 = 8 / 3 * π ^ 2 * sin (2 * π * x) ^ 2 := fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp only [hg]; rw [mul_pow, mul_pow, h83]; ring
    simp_rw [e]
    have h2 : ∫ x in (0 : ℝ)..1, sin (2 * π * x) ^ 2 = 1 / 2 := by
      have h3 := integral_eigenfunction_mul (L := 1) one_pos (n := 2) (k := 2) (by norm_num)
        (by norm_num)
      have h4 : √(2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
      have e2 : ∀ x, eigenfunction 1 2 x * eigenfunction 1 2 x = 2 * sin (2 * π * x) ^ 2 :=
        fun x => by
          rw [eigenfunction_one]; push_cast
          linear_combination sin (2 * π * x) ^ 2 * h4
      simp_rw [e2] at h3
      rw [intervalIntegral.integral_const_mul, ite_true] at h3
      linarith
    rw [intervalIntegral.integral_const_mul, h2]
    simp only [energy, wavenumber_one, Nat.cast_one]
    field_simp; ring

/-! ## E. A sudden widening -/

/-- `S(u) = sin(πu)/(πu)`, with `S(0) = 1`. -/
noncomputable def S (u : ℝ) : ℝ := sinc (π * u)

lemma integral_cos_eq_S (u : ℝ) : ∫ x in (0 : ℝ)..1, cos (π * u * x) = S u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [S]
  have h : π * u ≠ 0 := mul_ne_zero pi_ne_zero hu
  rw [integral_cos_mul h, mul_one, S, sinc_of_ne_zero h]

/-- **Amplitudes after a sudden widening.** Level `j` of the well `[0, 1]`, zero beyond `1`, has the
amplitude `[S(j - n/R) - S(j + n/R)]/√R` on level `n` of the well `[0, R]`. -/
theorem widening_coeff (R : ℝ) (j n : ℕ) :
    ∫ x in (0 : ℝ)..1, eigenfunction 1 j x * eigenfunction R n x =
      (S (j - n / R) - S (j + n / R)) / √R := by
  have h2 : √2 * √(2 / R) = 2 / √R := by
    rw [sqrt_div (by norm_num)]
    have h3 : √(2 : ℝ) * √2 = 2 := mul_self_sqrt (by norm_num)
    rw [← mul_div_assoc, h3]
  have e : ∀ x, eigenfunction 1 j x * eigenfunction R n x =
      1 / √R * (cos (π * (j - n / R) * x) - cos (π * (j + n / R) * x)) := fun x => by
    rw [eigenfunction_one]
    simp only [eigenfunction, wavenumber]
    rw [show π * (j - n / R) * x = j * π * x - n * π / R * x by ring,
      show π * (j + n / R) * x = j * π * x + n * π / R * x by ring, cos_sub, cos_add]
    linear_combination (sin (j * π * x) * sin (n * π / R * x)) * h2
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_cos_eq_S, integral_cos_eq_S]
  ring

lemma S_zero : S 0 = 1 := by simp [S]

lemma S_int {k : ℤ} (hk : k ≠ 0) : S k = 0 := by
  have h : π * (k : ℝ) ≠ 0 := mul_ne_zero pi_ne_zero (by exact_mod_cast hk)
  rw [S, sinc_of_ne_zero h, mul_comm, sin_int_mul_pi, zero_div]

/-- **The matching level.** If the width grows by a whole factor `R`, the level `n = Rj` with the same
wave number has probability `1/R`. -/
theorem widening_matching {R j : ℕ} (hR : 1 ≤ R) (hj : 1 ≤ j) :
    (∫ x in (0 : ℝ)..1, eigenfunction 1 j x * eigenfunction R (R * j) x) ^ 2 = 1 / R := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  rw [widening_coeff R]
  have e : ((R * j : ℕ) : ℝ) / R = j := by push_cast; field_simp
  rw [e, sub_self, S_zero, show (j : ℝ) + j = ((2 * j : ℤ) : ℝ) by push_cast; ring,
    S_int (by omega), sub_zero, div_pow, sq_sqrt hR'.le, one_pow]

/-- From level 2 to a well of double width, level 1 has probability `128/(225π²)`. -/
theorem widening_two_to_one :
    (∫ x in (0 : ℝ)..1, eigenfunction 1 2 x * eigenfunction 2 1 x) ^ 2 = 128 / (225 * π ^ 2) := by
  have hπ := pi_ne_zero
  rw [widening_coeff 2]
  have h1 : S ((2 : ℕ) - (1 : ℕ) / 2) = -(2 / (3 * π)) := by
    have e : π * ((2 : ℕ) - (1 : ℕ) / 2 : ℝ) = π / 2 + π := by push_cast; ring
    rw [S, e, sinc_of_ne_zero (by positivity), sin_add_pi, sin_pi_div_two]
    field_simp; norm_num
  have h2 : S ((2 : ℕ) + (1 : ℕ) / 2) = 2 / (5 * π) := by
    have e : π * ((2 : ℕ) + (1 : ℕ) / 2 : ℝ) = π / 2 + 2 * π := by push_cast; ring
    rw [S, e, sinc_of_ne_zero (by positivity), sin_add_two_pi, sin_pi_div_two]
    field_simp; norm_num
  rw [h1, h2, div_pow, sq_sqrt (by norm_num)]
  field_simp; norm_num

/-- Level `j` of the well `[0, 1]`, continued by zero. -/
noncomputable def narrow (j : ℕ) (x : ℝ) : ℝ := if x ≤ 1 then eigenfunction 1 j x else 0

lemma continuous_narrow (j : ℕ) : Continuous (narrow j) := by
  refine Continuous.if_le (continuous_eigenfunction j) continuous_const continuous_id
    continuous_const fun x hx => ?_
  rw [hx]; exact eigenfunction_L one_ne_zero j

/-- **The mean energy does not change** when the well is suddenly widened to `[0, R]`: the energies
of the new levels, weighted with the new probabilities, add up to the old level `Eⱼ`. -/
theorem widening_mean_energy {R : ℝ} (hR : 1 ≤ R) (ħ m : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    HasSum (fun n => energy ħ m R n *
      (∫ x in (0 : ℝ)..1, eigenfunction R n x * eigenfunction 1 j x) ^ 2) (energy ħ m 1 j) := by
  have hR0 : 0 < R := by linarith
  set g : ℝ → ℝ := fun x => if x < 1 then eigenfunctionDeriv 1 j x else 0 with hg
  have gm : MemLp (fun x => (g x : ℂ)) 2 (volume.restrict (Ioc 0 R)) := by
    have e : (fun x => (g x : ℂ)) =
        (Iio (1 : ℝ)).indicator fun x => (eigenfunctionDeriv 1 j x : ℂ) := by
      funext x; simp only [hg, indicator, mem_Iio]; split_ifs <;> simp
    rw [e]
    exact (memLp_ofReal_continuous (continuous_eigenfunctionDeriv j) R).indicator
      measurableSet_Iio.nullMeasurableSet
  have dn : ∀ x ∈ Ioo (0 : ℝ) R,
      HasDerivWithinAt (fun x => (narrow j x : ℂ)) (g x : ℂ) (Ioi x) x := by
    intro x _
    have key : HasDerivWithinAt (narrow j) (g x) (Ioi x) x := by
      rcases lt_or_ge x 1 with h | h
      · have e : g x = eigenfunctionDeriv 1 j x := ite_eq_left h
        rw [e]
        refine ((hasDerivAt_eigenfunction' j x).congr_of_eventuallyEq ?_).hasDerivWithinAt
        filter_upwards [Iio_mem_nhds h] with y hy
        exact ite_eq_left (le_of_lt hy)
      · have e : g x = 0 := ite_eq_right (not_lt.mpr h)
        rw [e]
        refine (hasDerivWithinAt_const x (Ioi x) (0 : ℝ)).congr (fun y hy => ?_) ?_
        · exact ite_eq_right (not_le.mpr (lt_of_le_of_lt h hy))
        · rcases h.eq_or_lt with h1 | h1
          · rw [narrow, ite_eq_left h1.symm.le, ← h1, eigenfunction_L one_ne_zero]
          · exact ite_eq_right (not_le.mpr h1)
    exact key.ofReal_comp
  have hend : narrow j R = 0 := by
    rcases hR.eq_or_lt with h1 | h1
    · rw [narrow, ite_eq_left h1.symm.le, ← h1, eigenfunction_L one_ne_zero]
    · exact ite_eq_right (not_le.mpr h1)
  have h := hasSum_mean_energy hR0 ħ m (f := fun x => (narrow j x : ℂ)) (g := fun x => (g x : ℂ))
    (Complex.continuous_ofReal.comp (continuous_narrow j)).continuousOn dn gm
    (by simp [narrow]) (by simp [hend])
  have tail : ∀ (F : ℝ → ℝ → ℝ), (∀ x, F x 0 = 0) → ∀ u v : ℝ → ℝ, Continuous (fun x => F x (v x)) →
      (∀ x, x < 1 → u x = v x) → (∀ x, 1 < x → u x = 0) →
      ∫ x in (0 : ℝ)..R, F x (u x) = ∫ x in (0 : ℝ)..1, F x (v x) := by
    intro F hF u v hc hlt hgt
    have h1 : ∫ x in (0 : ℝ)..1, F x (u x) = ∫ x in (0 : ℝ)..1, F x (v x) :=
      integral_congr_Ioo_of_le zero_le_one fun x hx => by rw [hlt x hx.2]
    have h2 : ∫ x in (1 : ℝ)..R, F x (u x) = ∫ x in (1 : ℝ)..R, (0 : ℝ) :=
      integral_congr_Ioo_of_le hR fun x hx => by rw [hgt x hx.1, hF]
    have i1 : IntervalIntegrable (fun x => F x (u x)) volume 0 1 := by
      refine (hc.intervalIntegrable 0 1).congr_ae ?_
      rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [hlt x hx.2]
    have i2 : IntervalIntegrable (fun x => F x (u x)) volume 1 R := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      rw [uIoc_of_le hR]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [hgt x hx.1, hF]
    rw [← integral_add_adjacent_intervals i1 i2, h1, h2]; simp
  convert h using 1
  · funext n
    rw [coeff_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    congr 2
    exact (tail (fun x y => eigenfunction R n x * y) (fun x => mul_zero _) (narrow j)
      (eigenfunction 1 j) (by fun_prop) (fun x hx => ite_eq_left hx.le)
      (fun x hx => ite_eq_right (not_le.mpr hx))).symm
  · have e : ∀ x, ‖((g x : ℝ) : ℂ)‖ ^ 2 = g x ^ 2 := fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [e]
    rw [tail (fun _ y => y ^ 2) (fun _ => by norm_num) g (eigenfunctionDeriv 1 j) (by fun_prop)
      (fun x hx => ite_eq_left hx) (fun x hx => ite_eq_right (not_lt.mpr hx.le)),
      integral_deriv_sq one_pos hj, energy]
    ring

end PhyslibQuantumMechanics.InfiniteSquareWell
