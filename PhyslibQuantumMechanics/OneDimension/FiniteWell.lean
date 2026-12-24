/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Bound states of the finite square well

## Overview

The potential is `0` for `|x| < b` and `V₀` outside. A bound state of energy `0 < E < V₀` has wave
number `k` inside and decay constant `κ` outside. The two numbers `u = kb`, `v = κb` obey
`u² + v² = D²` with `D² = 2mV₀b²/ħ²`, and matching value and slope at `b` gives a second equation.

## Key results

* `circle_condition` : `(kb)² + (κb)² = D²`.
* `even_matching`, `odd_matching` : a nonzero even wave matches at `b` exactly when
  `κ = k tan kb`, an odd one exactly when `κ = -k cot kb`.
* `isLevel_iff_cos` : on the `n`-th quarter wave, `nπ/2 < u < (n+1)π/2`, the condition reads
  `u = D cos(u - nπ/2)`.
* `exists_unique_level`, `ncard_levels` : there is one level on the `n`-th quarter wave when
  `nπ/2 < D`, none otherwise, so **the number of bound states is `⌈2D/π⌉`**, at least one.
* `level_lt_hardBox` : each level lies below the matching level of the box with hard walls.
* `odd_normalisation`, `even_normalisation` : the wave with inner amplitude `C` is normalised
  when `C² (b + 1/κ) = 1`.
* `tail_probability` : given that the particle is outside, the distance `s` from the edge has
  density `2κ e^{-2κs}`, and lies in `[l, l+w]` with probability `e^{-2κl}(1 - e^{-2κw})`.

## Hypotheses

`D > 0`. Level counting is stated for the matching equations; the edge `u = D` (a wave that does
not decay) is excluded.
-/

namespace PhyslibQuantumMechanics.FiniteWell

open Real Set MeasureTheory

/-! ## A. Matching -/

/-- `(kb)² + (κb)² = D²` with `D² = 2mV₀b²/ħ²`, `E = ħ²k²/2m` and `V₀ - E = ħ²κ²/2m`. -/
theorem circle_condition {ħ m E V₀ k κ b : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0)
    (hk : E = ħ ^ 2 * k ^ 2 / (2 * m)) (hκ : V₀ - E = ħ ^ 2 * κ ^ 2 / (2 * m)) :
    (k * b) ^ 2 + (κ * b) ^ 2 = 2 * m * V₀ * b ^ 2 / ħ ^ 2 := by
  have : V₀ = ħ ^ 2 * κ ^ 2 / (2 * m) + ħ ^ 2 * k ^ 2 / (2 * m) := by rw [← hκ, ← hk]; ring
  rw [this]; field_simp; ring

/-- **Even states.** `A cos kx` inside and `B e^{-κ(x-b)}` outside match in value and slope at `b`,
with a nonzero wave, exactly when `κ cos kb = k sin kb`. -/
theorem even_matching (k κ b : ℝ) :
    (∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧ A * cos (k * b) = B ∧ -(A * (k * sin (k * b))) = -(κ * B)) ↔
      κ * cos (k * b) = k * sin (k * b) := by
  constructor
  · rintro ⟨A, B, hne, h1, h2⟩
    have hA : A ≠ 0 := by
      rintro rfl
      simp only [zero_mul] at h1
      rcases hne with h | h
      · exact h rfl
      · exact h h1.symm
    refine mul_left_cancel₀ hA ?_
    linear_combination κ * h1 + h2
  · intro h
    exact ⟨1, cos (k * b), Or.inl one_ne_zero, by ring, by linear_combination h⟩

/-- **Odd states.** `A sin kx` inside and `B e^{-κ(x-b)}` outside match exactly when
`κ sin kb = -k cos kb`. -/
theorem odd_matching (k κ b : ℝ) :
    (∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧ A * sin (k * b) = B ∧ A * (k * cos (k * b)) = -(κ * B)) ↔
      κ * sin (k * b) = -(k * cos (k * b)) := by
  constructor
  · rintro ⟨A, B, hne, h1, h2⟩
    have hA : A ≠ 0 := by
      rintro rfl
      simp only [zero_mul] at h1
      rcases hne with h | h
      · exact h rfl
      · exact h h1.symm
    refine mul_left_cancel₀ hA ?_
    linear_combination κ * h1 + h2
  · intro h
    exact ⟨1, sin (k * b), Or.inl one_ne_zero, by ring, by linear_combination h⟩

/-- `u = kb` is a level of the well of strength `D`: `0 < u < D` and, with `v = √(D² - u²)`,
`v cos u = u sin u` (even) or `v sin u = -u cos u` (odd). -/
def IsLevel (D u : ℝ) : Prop :=
  0 < u ∧ u < D ∧ (√(D ^ 2 - u ^ 2) * cos u = u * sin u ∨ √(D ^ 2 - u ^ 2) * sin u = -(u * cos u))

/-- Where the tangent exists, the even condition is `u tan u = √(D² - u²)` and the odd one is
`-u cot u = √(D² - u²)`. -/
theorem isLevel_iff_tan {D u : ℝ} (hc : cos u ≠ 0) (hs : sin u ≠ 0) :
    IsLevel D u ↔ 0 < u ∧ u < D ∧
      (u * tan u = √(D ^ 2 - u ^ 2) ∨ -(u * (cos u / sin u)) = √(D ^ 2 - u ^ 2)) := by
  refine and_congr_right fun _ => and_congr_right fun _ => or_congr ?_ ?_
  · rw [tan_eq_sin_div_cos]
    constructor <;> intro h
    · field_simp; linarith
    · field_simp at h; linarith
  · constructor <;> intro h
    · field_simp; linarith
    · field_simp at h; linarith

/-- With `a = u - nπ/2` between 0 and `π/2`, both conditions become `√(D² - u²) cos a = u sin a`,
and this says `u = D cos a`. -/
lemma sqrt_mul_cos_iff {D u a : ℝ} (hu : 0 < u) (huD : u < D) (h0 : 0 < a) (h1 : a < π / 2) :
    √(D ^ 2 - u ^ 2) * cos a = u * sin a ↔ u = D * cos a := by
  have hc : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hs : 0 < sin a := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hD : 0 < D := hu.trans huD
  have hr : 0 ≤ D ^ 2 - u ^ 2 := by nlinarith
  have hsq := sq_sqrt hr
  have h2 := sin_sq_add_cos_sq a
  constructor
  · intro h
    have h3 : u ^ 2 = (D * cos a) ^ 2 := by
      have h4 : (√(D ^ 2 - u ^ 2) * cos a) ^ 2 = (u * sin a) ^ 2 := by rw [h]
      rw [mul_pow, hsq] at h4
      linear_combination (-u ^ 2) * h2 - h4
    exact (pow_left_inj₀ hu.le (by positivity) two_ne_zero).mp h3
  · intro h
    have h3 : D ^ 2 - u ^ 2 = (D * sin a) ^ 2 := by rw [h]; linear_combination (-D ^ 2) * h2
    rw [h3, sqrt_sq (by positivity)]
    linear_combination (-sin a) * h

lemma quarter_cases (n : ℕ) (u : ℝ) :
    (cos u = cos (n * (π / 2)) * cos (u - n * (π / 2)) - sin (n * (π / 2)) * sin (u - n * (π / 2))) ∧
    (sin u = sin (n * (π / 2)) * cos (u - n * (π / 2)) +
      cos (n * (π / 2)) * sin (u - n * (π / 2))) := by
  constructor
  · rw [← cos_add]; congr 1; ring
  · rw [← sin_add]; congr 1; ring

/-- **One condition for both kinds of state.** On the `n`-th quarter wave, `u` is a level exactly
when `u = D cos(u - nπ/2)`. Even `n` gives the even states and odd `n` the odd ones. -/
theorem isLevel_iff_cos {D u : ℝ} (hu : 0 < u) (huD : u < D) {n : ℕ} (h0 : n * (π / 2) < u)
    (h1 : u < (n + 1) * (π / 2)) : IsLevel D u ↔ u = D * cos (u - n * (π / 2)) := by
  set a := u - n * (π / 2) with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  have ha1 : a < π / 2 := by rw [ha]; linarith
  have hc : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith, ha1⟩
  have hs : 0 < sin a := sin_pos_of_pos_of_lt_pi ha0 (by linarith [pi_pos])
  rw [← sqrt_mul_cos_iff hu huD ha0 ha1]
  set v := √(D ^ 2 - u ^ 2) with hv
  have hv0 : 0 < v := sqrt_pos.mpr (by nlinarith [hu.trans huD])
  obtain ⟨ec, es⟩ := quarter_cases n u
  rw [← ha] at ec es
  -- the wrong parity would need `v sin a = -(u cos a)`
  have hno : v * sin a ≠ -(u * cos a) := by
    have := mul_pos hv0 hs; have := mul_pos hu hc
    intro h; linarith
  have hiff : (v * cos u = u * sin u ∨ v * sin u = -(u * cos u)) ↔ v * cos a = u * sin a := by
    obtain ⟨j, hj⟩ := Nat.even_or_odd' n
    have hsgn : cos (j * π) ≠ 0 := by
      rw [cos_nat_mul_pi]; exact pow_ne_zero _ (by norm_num)
    rcases hj with hj | hj
    · have e : (n : ℝ) * (π / 2) = j * π := by rw [hj]; push_cast; ring
      rw [e, sin_nat_mul_pi] at ec es
      rw [ec, es]
      constructor
      · rintro (h | h)
        · exact mul_left_cancel₀ hsgn (by linear_combination h)
        · exact absurd (mul_left_cancel₀ hsgn (by linear_combination h)) hno
      · intro h; left; linear_combination cos (j * π) * h
    · have e : (n : ℝ) * (π / 2) = j * π + π / 2 := by rw [hj]; push_cast; ring
      rw [e, cos_add_pi_div_two, sin_add_pi_div_two, sin_nat_mul_pi] at ec es
      rw [ec, es]
      constructor
      · rintro (h | h)
        · exact absurd (mul_left_cancel₀ hsgn (by linear_combination -h)) hno
        · exact mul_left_cancel₀ hsgn (by linear_combination h)
      · intro h; right; linear_combination cos (j * π) * h
  rw [← hiff]
  exact ⟨fun h => h.2.2, fun h => ⟨hu, huD, h⟩⟩

/-! ## B. Counting -/

/-- **One level on each quarter wave** that starts below `D`. -/
theorem exists_unique_level {D : ℝ} {n : ℕ} (hn : n * (π / 2) < D) :
    ∃! u, IsLevel D u ∧ n * (π / 2) < u ∧ u < (n + 1) * (π / 2) := by
  have hπ := pi_pos
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hD : 0 < D := lt_of_le_of_lt (by positivity) hn
  set g : ℝ → ℝ := fun u => u - D * cos (u - n * (π / 2)) with hg
  have cg : Continuous g := by fun_prop
  have hmono : StrictMonoOn g (Icc (n * (π / 2)) ((n + 1) * (π / 2))) := by
    intro x hx y hy hxy
    have : cos (y - n * (π / 2)) < cos (x - n * (π / 2)) :=
      strictAntiOn_cos ⟨by linarith [hx.1], by linarith [hx.2]⟩
        ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)
    have := mul_lt_mul_of_pos_left this hD
    simp only [hg]; linarith
  have h0 : g (n * (π / 2)) < 0 := by simp only [hg, sub_self, cos_zero]; linarith
  have h1 : 0 < g ((n + 1) * (π / 2)) := by
    have : (n + 1 : ℝ) * (π / 2) - n * (π / 2) = π / 2 := by ring
    simp only [hg, this, cos_pi_div_two]; nlinarith
  have hle : (n : ℝ) * (π / 2) ≤ (n + 1) * (π / 2) := by nlinarith
  obtain ⟨u, hu, hgu⟩ := intermediate_value_Ioo hle cg.continuousOn ⟨h0, h1⟩
  have key : ∀ w, n * (π / 2) < w → w < (n + 1) * (π / 2) → (IsLevel D w ↔ g w = 0) :=
    fun w hw0 hw1 => by
      have hwpos : 0 < w := lt_of_le_of_lt (by positivity) hw0
      constructor
      · intro h
        have := (isLevel_iff_cos hwpos h.2.1 hw0 hw1).mp h
        simp only [hg]; linarith
      · intro h
        have h2 : w = D * cos (w - n * (π / 2)) := by simp only [hg] at h; linarith
        have hlt : cos (w - n * (π / 2)) < 1 := by
          rw [← cos_zero]
          exact strictAntiOn_cos ⟨le_rfl, hπ.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
        have hwD : w < D := by
          calc w = D * cos (w - n * (π / 2)) := h2
            _ < D * 1 := mul_lt_mul_of_pos_left hlt hD
            _ = D := mul_one D
        exact (isLevel_iff_cos hwpos hwD hw0 hw1).mpr h2
  refine ⟨u, ⟨(key u hu.1 hu.2).mpr hgu, hu.1, hu.2⟩, ?_⟩
  rintro w ⟨hw, hw0, hw1⟩
  have hgw := (key w hw0 hw1).mp hw
  exact hmono.injOn ⟨hw0.le, hw1.le⟩ ⟨hu.1.le, hu.2.le⟩ (hgw.trans hgu.symm)

/-- No level sits exactly on a multiple of `π/2`. -/
lemma not_isLevel_quarter {D : ℝ} (n : ℕ) : ¬ IsLevel D (n * (π / 2)) := by
  rintro ⟨h0, h1, h⟩
  have hv : 0 < √(D ^ 2 - (n * (π / 2)) ^ 2) := sqrt_pos.mpr (by nlinarith [h0.trans h1])
  obtain ⟨j, hj⟩ := Nat.even_or_odd' n
  have hsgn : cos (j * π) ≠ 0 := by rw [cos_nat_mul_pi]; exact pow_ne_zero _ (by norm_num)
  rcases hj with hj | hj
  · have e : (n : ℝ) * (π / 2) = j * π := by rw [hj]; push_cast; ring
    rw [e] at h h0 hv
    rw [sin_nat_mul_pi] at h
    rcases h with h | h
    · exact absurd (by linarith : √(D ^ 2 - (j * π) ^ 2) * cos (j * π) = 0)
        (mul_ne_zero hv.ne' hsgn)
    · exact absurd (by linarith : j * π * cos (j * π) = 0) (mul_ne_zero h0.ne' hsgn)
  · have e : (n : ℝ) * (π / 2) = j * π + π / 2 := by rw [hj]; push_cast; ring
    rw [e] at h h0 hv
    rw [cos_add_pi_div_two, sin_add_pi_div_two, sin_nat_mul_pi] at h
    rcases h with h | h
    · exact absurd (by linarith : (j * π + π / 2) * cos (j * π) = 0) (mul_ne_zero h0.ne' hsgn)
    · exact absurd (by linarith : √(D ^ 2 - (j * π + π / 2) ^ 2) * cos (j * π) = 0)
        (mul_ne_zero hv.ne' hsgn)

/-- Every level lies strictly inside one quarter wave, numbered by `⌊2u/π⌋`. -/
lemma level_quarter {D u : ℝ} (h : IsLevel D u) :
    ⌊2 * u / π⌋₊ * (π / 2) < u ∧ u < (⌊2 * u / π⌋₊ + 1) * (π / 2) := by
  have hπ := pi_pos
  have h0 : 0 ≤ 2 * u / π := by have := h.1; positivity
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one (2 * u / π)
  constructor
  · have h3 : (⌊2 * u / π⌋₊ : ℝ) * (π / 2) ≤ u := by
      calc (⌊2 * u / π⌋₊ : ℝ) * (π / 2) ≤ 2 * u / π * (π / 2) := by gcongr
        _ = u := by field_simp
    refine lt_of_le_of_ne h3 fun h4 => ?_
    exact not_isLevel_quarter ⌊2 * u / π⌋₊ (h4.symm ▸ h)
  · calc u = 2 * u / π * (π / 2) := by field_simp
      _ < _ := by gcongr

/-- **The number of bound states is `⌈2D/π⌉`.** -/
theorem ncard_levels (D : ℝ) : {u | IsLevel D u}.ncard = ⌈2 * D / π⌉₊ := by
  have hπ := pi_pos
  have hlt : ∀ n : ℕ, n < ⌈2 * D / π⌉₊ ↔ n * (π / 2) < D := fun n => by
    rw [Nat.lt_ceil, lt_div_iff₀ hπ]
    constructor <;> intro h <;> linarith
  have himg : (fun u => ⌊2 * u / π⌋₊) '' {u | IsLevel D u} =
      (Finset.range ⌈2 * D / π⌉₊ : Set ℕ) := by
    ext n
    simp only [mem_image, mem_ofPred_eq, Finset.coe_range, mem_Iio]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [hlt]; exact (level_quarter hu).1.trans hu.2.1
    · intro hn
      obtain ⟨u, ⟨hu, hu0, hu1⟩, -⟩ := exists_unique_level ((hlt n).mp hn)
      refine ⟨u, hu, ?_⟩
      rw [Nat.floor_eq_iff (by have := hu.1; positivity)]
      constructor
      · rw [le_div_iff₀ hπ]; linarith
      · rw [div_lt_iff₀ hπ]; linarith
  have hinj : InjOn (fun u => ⌊2 * u / π⌋₊) {u | IsLevel D u} := by
    intro u hu w hw h
    have h1 := level_quarter hu
    have h2 := level_quarter hw
    simp only at h
    rw [← h] at h2
    have hn : (⌊2 * u / π⌋₊ : ℝ) * (π / 2) < D := h1.1.trans hu.2.1
    exact (exists_unique_level hn).unique ⟨hu, h1⟩ ⟨hw, h2⟩
  rw [← hinj.ncard_image, himg, ncard_coe_finset, Finset.card_range]

/-- There is always at least one bound state. -/
theorem one_le_ncard_levels {D : ℝ} (hD : 0 < D) : 1 ≤ {u | IsLevel D u}.ncard := by
  have := pi_pos
  rw [ncard_levels D, Nat.one_le_ceil_iff]; positivity

/-- **Below the hard box.** The level on the `n`-th quarter wave (`n = 0, 1, …`) has `u` below
`(n+1)π/2`, the value for level `n + 1` of a box of width `2b` with hard walls. -/
theorem level_lt_hardBox {D u : ℝ} (h : IsLevel D u) :
    u < ((⌊2 * u / π⌋₊ + 1 : ℕ) : ℝ) * (π / 2) := by
  push_cast; exact (level_quarter h).2

/-- In terms of energy, `E = ħ²u²/(2mb²)` is below `ħ²((n+1)π/2)²/(2mb²)`. -/
theorem energy_lt_hardBox {ħ m b D u : ℝ} (hħ : ħ ≠ 0) (hm : 0 < m) (hb : b ≠ 0)
    (h : IsLevel D u) :
    ħ ^ 2 * u ^ 2 / (2 * m * b ^ 2) <
      ħ ^ 2 * (((⌊2 * u / π⌋₊ + 1 : ℕ) : ℝ) * (π / 2)) ^ 2 / (2 * m * b ^ 2) := by
  have h1 := level_lt_hardBox h
  have h2 : u ^ 2 < (((⌊2 * u / π⌋₊ + 1 : ℕ) : ℝ) * (π / 2)) ^ 2 :=
    pow_lt_pow_left₀ h1 h.1.le two_ne_zero
  have h3 : 0 < ħ ^ 2 := by positivity
  gcongr

/-! ## C. Normalisation and tails -/

lemma integral_sin_sq_mul {k : ℝ} (hk : k ≠ 0) (b : ℝ) :
    ∫ x in (-b)..b, sin (k * x) ^ 2 = b - sin (k * b) * cos (k * b) / k := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => sin x ^ 2) hk, integral_sin_sq]
  simp only [mul_neg, sin_neg, cos_neg, smul_eq_mul]
  field_simp; ring

lemma integral_cos_sq_mul {k : ℝ} (hk : k ≠ 0) (b : ℝ) :
    ∫ x in (-b)..b, cos (k * x) ^ 2 = b + sin (k * b) * cos (k * b) / k := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x ^ 2) hk, integral_cos_sq]
  simp only [mul_neg, sin_neg, cos_neg, smul_eq_mul]
  field_simp; ring

/-- `∫_b^∞ e^{-2κ(x-b)} dx = 1/(2κ)`. -/
lemma integral_tail {κ : ℝ} (hκ : 0 < κ) (b : ℝ) :
    ∫ x in Ioi b, exp (-(2 * κ) * (x - b)) = 1 / (2 * κ) := by
  have h : ∀ x, exp (-(2 * κ) * (x - b)) = exp (2 * κ * b) * exp (-(2 * κ) * x) := fun x => by
    rw [← exp_add]; congr 1; ring
  simp_rw [h]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(2 * κ) < 0)]
  have : exp (2 * κ * b) * exp (-(2 * κ) * b) = 1 := by rw [← exp_add]; simp
  have e : ∀ z : ℝ, exp (2 * κ * b) * (-z / -(2 * κ)) = exp (2 * κ * b) * z / (2 * κ) := fun z => by
    field_simp
  rw [e, this]

/-- **Normalisation of an odd state.** With `C sin kx` inside and tails that start at
`±C sin kb`, the total is `C² (b + 1/κ)`. The two tails have the same weight. -/
theorem odd_normalisation {k κ b C : ℝ} (hk : k ≠ 0) (hκ : 0 < κ)
    (h : κ * sin (k * b) = -(k * cos (k * b))) :
    (∫ x in (-b)..b, (C * sin (k * x)) ^ 2) +
        2 * ∫ x in Ioi b, (C * sin (k * b)) ^ 2 * exp (-(2 * κ) * (x - b)) =
      C ^ 2 * (b + 1 / κ) := by
  simp only [mul_pow]
  rw [intervalIntegral.integral_const_mul, integral_sin_sq_mul hk, integral_const_mul,
    integral_tail hκ]
  have hs := sin_sq_add_cos_sq (k * b)
  generalize sin (k * b) = s at *
  generalize cos (k * b) = c at *
  field_simp
  linear_combination (-(C ^ 2 * c)) * h + (C ^ 2 * k) * hs

/-- **Normalisation of an even state**, again `C² (b + 1/κ)`. -/
theorem even_normalisation {k κ b C : ℝ} (hk : k ≠ 0) (hκ : 0 < κ)
    (h : κ * cos (k * b) = k * sin (k * b)) :
    (∫ x in (-b)..b, (C * cos (k * x)) ^ 2) +
        2 * ∫ x in Ioi b, (C * cos (k * b)) ^ 2 * exp (-(2 * κ) * (x - b)) =
      C ^ 2 * (b + 1 / κ) := by
  simp only [mul_pow]
  rw [intervalIntegral.integral_const_mul, integral_cos_sq_mul hk, integral_const_mul,
    integral_tail hκ]
  have hs := sin_sq_add_cos_sq (k * b)
  generalize sin (k * b) = s at *
  generalize cos (k * b) = c at *
  field_simp
  linear_combination (C ^ 2 * s) * h + (C ^ 2 * k) * hs

/-- The density `2κ e^{-2κs}` of the distance outside the well is normalised. -/
theorem tail_density_normalised {κ : ℝ} (hκ : 0 < κ) :
    ∫ s in Ioi (0 : ℝ), 2 * κ * exp (-(2 * κ) * s) = 1 := by
  have h := integral_tail hκ 0
  simp only [sub_zero] at h
  rw [integral_const_mul, h]; field_simp

/-- **Probability of a window outside the well**, `e^{-2κl}(1 - e^{-2κw})`. -/
theorem tail_probability (κ l w : ℝ) :
    ∫ s in l..(l + w), 2 * κ * exp (-(2 * κ) * s) =
      exp (-(2 * κ) * l) * (1 - exp (-(2 * κ) * w)) := by
  have hd : ∀ s ∈ uIcc l (l + w), HasDerivAt (fun s => -exp (-(2 * κ) * s))
      (2 * κ * exp (-(2 * κ) * s)) s := fun s _ => by
    have h1 : HasDerivAt (fun s => -(2 * κ) * s) (-(2 * κ)) s := by
      simpa using (hasDerivAt_id s).const_mul (-(2 * κ))
    exact h1.exp.neg.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _), mul_add, exp_add]
  ring

end PhyslibQuantumMechanics.FiniteWell
