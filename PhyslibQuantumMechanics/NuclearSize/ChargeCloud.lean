/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The attraction lost to a nucleus of finite size

## Overview

An electron inside the charge of a nucleus is attracted less than by a point charge. A spherical
nuclear charge of total one is described by the distribution `μ` of its radius, a probability
measure on `[0, ∞)`, so a shell, a ball and a smooth density are all covered. An electron at
distance `r` then feels `∫ 1/max(r, s) dμ(s)` in place of `1/r`.

With `n(r)` the electron density, averaged over directions, the lost attraction is
`W = ∫₀^∞ 4πr² n(r) (1/r - ∫ 1/max(r, s) dμ(s)) dr`. The first-order shift of the level is `Z e² W`.

## Key results

* `shell_average` : the average of `1/|x - y|` over the directions of `y` is `1/max(|x|, |y|)`.
* `lostAttraction_eq` : `W` is the mean over `μ` of the value for a shell.
* `lostAttraction_const` : for a constant density `W = (2π/3) n₀ ⟨r²⟩`.
* `lostAttraction_sub_le` : if `|n(r) - n₀| ≤ K r`, the error of that is at most `(π/3) K ⟨r³⟩`.
* `lostAttraction_cusp` : if `|n(r) - n₀ - n₁ r| ≤ K r²`, then `W` is `(2π/3) n₀ ⟨r²⟩ + (π/3) n₁ ⟨r³⟩`
  up to `(π/5) K ⟨r⁴⟩`.
* `lostAttraction_le_of_vanish` : if `|n(r)| ≤ K rᵐ`, then `|W| ≤ 4π K ⟨r^(m+2)⟩ / ((m+2)(m+3))`.

Relativity, QED, nuclear polarisation and deformed nuclei are not treated.
-/

namespace PhyslibQuantumMechanics.NuclearSize

open Real Set MeasureTheory

/-! ## A. The shell theorem -/

/-- **Newton's shell theorem.** Averaged over the directions of `y`, with `t` the cosine of the angle
between `x` and `y`, `1/|x - y|` is `1/max(|x|, |y|)`. The case of equal lengths is included. -/
theorem shell_average {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (1 / 2) * ∫ t in (-1 : ℝ)..1, 1 / √(r ^ 2 + s ^ 2 - 2 * r * s * t) = 1 / max r s := by
  have hrs : 0 < r * s := mul_pos hr hs
  have hq : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 < r ^ 2 + s ^ 2 - 2 * r * s * t := fun t ht => by
    nlinarith [sq_nonneg (r - s), mul_pos hrs (sub_pos.2 ht.2)]
  have hc : ContinuousOn (fun t : ℝ => -√(r ^ 2 + s ^ 2 - 2 * r * s * t) / (r * s)) (Icc (-1) 1) := by
    fun_prop
  have hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt
      (fun t : ℝ => -√(r ^ 2 + s ^ 2 - 2 * r * s * t) / (r * s))
      (1 / √(r ^ 2 + s ^ 2 - 2 * r * s * t)) t := fun t ht => by
    have h0 := hq t ht
    have h1 : HasDerivAt (fun t : ℝ => r ^ 2 + s ^ 2 - 2 * r * s * t) (-(2 * r * s)) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * r * s)).const_sub (r ^ 2 + s ^ 2)
    have h2 := ((h1.sqrt h0.ne').neg).div_const (r * s)
    refine h2.congr_deriv ?_
    have h3 : √(r ^ 2 + s ^ 2 - 2 * r * s * t) ≠ 0 := (sqrt_pos.2 h0).ne'
    field_simp
  have hi : IntervalIntegrable (fun t : ℝ => 1 / √(r ^ 2 + s ^ 2 - 2 * r * s * t)) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact intervalIntegral.integrableOn_deriv_of_nonneg hc hd fun t _ => by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hc hd hi]
  have e1 : r ^ 2 + s ^ 2 - 2 * r * s * 1 = (r - s) ^ 2 := by ring
  have e2 : r ^ 2 + s ^ 2 - 2 * r * s * -1 = (r + s) ^ 2 := by ring
  rw [e1, e2, sqrt_sq_eq_abs, sqrt_sq (by positivity)]
  rcases le_total r s with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; field_simp; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; field_simp; ring

/-! ## B. One shell -/

/-- The attraction that an electron at distance `r` loses when unit charge sits on a shell of radius
`s` and not at the centre. -/
noncomputable def deficit (s r : ℝ) : ℝ := 1 / r - 1 / max r s

lemma deficit_of_le {s r : ℝ} (h : s ≤ r) : deficit s r = 0 := by
  rw [deficit, max_eq_left h, sub_self]

lemma deficit_of_ge {s r : ℝ} (h : r ≤ s) : deficit s r = 1 / r - 1 / s := by
  rw [deficit, max_eq_right h]

lemma deficit_nonneg {s r : ℝ} (hr : 0 < r) : 0 ≤ deficit s r :=
  sub_nonneg.2 (one_div_le_one_div_of_le hr (le_max_left r s))

lemma measurable_deficit : Measurable fun p : ℝ × ℝ => deficit p.2 p.1 := by
  unfold deficit; fun_prop

/-- The attraction lost to a shell of radius `s`, for the electron density `n`. -/
noncomputable def shellLoss (n : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), 4 * π * r ^ 2 * n r * deficit s r

/-- Only the inside of the shell counts. -/
lemma shellLoss_eq (n : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    shellLoss n s = ∫ r in (0 : ℝ)..s, 4 * π * r ^ 2 * n r * (1 / r - 1 / s) := by
  rw [shellLoss, intervalIntegral.integral_of_le hs]
  have h : ∀ r ∈ Ioi (0 : ℝ) \ Ioc 0 s, 4 * π * r ^ 2 * n r * deficit s r = 0 := fun r hr => by
    have : s ≤ r := by
      by_contra h; exact hr.2 ⟨hr.1, (not_le.1 h).le⟩
    rw [deficit_of_le this, mul_zero]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self h]
  exact setIntegral_congr_fun measurableSet_Ioc fun r hr => by
    simp only [deficit_of_ge hr.2]

lemma integral_pow_deficit {s : ℝ} (hs : 0 ≤ s) (m : ℕ) :
    ∫ r in (0 : ℝ)..s, 4 * π * r ^ 2 * r ^ m * (1 / r - 1 / s) =
      4 * π * s ^ (m + 2) / ((m + 2) * (m + 3)) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  have h : ∀ r ∈ uIcc (0 : ℝ) s, 4 * π * r ^ 2 * r ^ m * (1 / r - 1 / s) =
      4 * π * r ^ (m + 1) - 4 * π / s * r ^ (m + 2) := fun r _ => by
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · field_simp; ring
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  have h1 : ((m : ℝ) + 2) ≠ 0 := by positivity
  have h2 : ((m : ℝ) + 3) ≠ 0 := by positivity
  have h3 : ((m : ℝ) + 1 + 1) ≠ 0 := by positivity
  have h4 : ((m : ℝ) + 2 + 1) ≠ 0 := by positivity
  push_cast
  rw [zero_pow (by omega), zero_pow (by omega)]
  field_simp
  ring

lemma intervalIntegrable_pow_deficit (c s : ℝ) (m : ℕ) :
    IntervalIntegrable (fun r : ℝ => 4 * π * r ^ 2 * (c * r ^ m) * (1 / r - 1 / s)) volume 0 s := by
  have h : (fun r : ℝ => 4 * π * r ^ 2 * (c * r ^ m) * (1 / r - 1 / s)) =
      fun r => 4 * π * c * r ^ (m + 1) - 4 * π * c / s * r ^ (m + 2) := by
    funext r
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · field_simp; ring
  rw [h]
  exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- A density `c rᵐ` loses `4π c s^(m+2)/((m+2)(m+3))` to a shell of radius `s`. -/
theorem shellLoss_pow {s : ℝ} (hs : 0 ≤ s) (c : ℝ) (m : ℕ) :
    shellLoss (fun r => c * r ^ m) s = 4 * π * c * s ^ (m + 2) / ((m + 2) * (m + 3)) := by
  rw [shellLoss_eq _ hs]
  have h : ∀ r : ℝ, 4 * π * r ^ 2 * (c * r ^ m) * (1 / r - 1 / s) =
      c * (4 * π * r ^ 2 * r ^ m * (1 / r - 1 / s)) := fun r => by ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, integral_pow_deficit hs]
  ring

/-- **Bound for a shell.** If `|n(r)| ≤ K rᵐ`, the loss to a shell of radius `s` is at most
`4π K s^(m+2)/((m+2)(m+3))`. -/
theorem abs_shellLoss_le {n : ℝ → ℝ} {K : ℝ} {m : ℕ} (hn : ∀ r, 0 < r → |n r| ≤ K * r ^ m) {s : ℝ}
    (hs : 0 ≤ s) : |shellLoss n s| ≤ 4 * π * K * s ^ (m + 2) / ((m + 2) * (m + 3)) := by
  rw [← shellLoss_pow hs K m, shellLoss_eq _ hs, shellLoss_eq _ hs, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hs ?_ (intervalIntegrable_pow_deficit K s m)
  refine Filter.Eventually.of_forall fun r hr => ?_
  have h1 : 0 ≤ 1 / r - 1 / s := sub_nonneg.2 (one_div_le_one_div_of_le hr.1 hr.2)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg (by positivity)]
  have := hn r hr.1
  gcongr

/-! ## C. A spherical charge -/

/-- The attraction lost to a spherical charge whose radius is distributed as `μ`. -/
noncomputable def lostAttraction (μ : Measure ℝ) (n : ℝ → ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), 4 * π * r ^ 2 * n r * (1 / r - ∫ s, 1 / max r s ∂μ)

variable {μ : Measure ℝ}

lemma integrable_inv_max [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r) :
    Integrable (fun s => 1 / max r s) μ := by
  refine (integrable_const (1 / r)).mono'
    (by fun_prop : Measurable fun s => 1 / max r s).aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le hr (le_max_left r s)

lemma integral_deficit [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r) :
    ∫ s, deficit s r ∂μ = 1 / r - ∫ s, 1 / max r s ∂μ := by
  simp only [deficit]
  rw [integral_sub (integrable_const _) (integrable_inv_max hr)]
  simp

lemma integrableOn_deficit {n : ℝ → ℝ} (hm : Measurable n) {M : ℝ} (hM : ∀ r, 0 < r → |n r| ≤ M)
    {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun r => 4 * π * r ^ 2 * n r * deficit s r) (Ioi 0) := by
  have h0 : IntegrableOn (fun r => 4 * π * r ^ 2 * n r * deficit s r) (Ioc 0 s) := by
    have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).1
      (intervalIntegrable_pow_deficit M s 0)
    refine h1.mono' ?_ ?_
    · have : Measurable fun r => deficit s r := by unfold deficit; fun_prop
      exact ((by fun_prop : Measurable fun r : ℝ => 4 * π * r ^ 2).mul hm |>.mul this).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun r hr => ?_)
      have h2 : 0 ≤ 1 / r - 1 / s := sub_nonneg.2 (one_div_le_one_div_of_le hr.1 hr.2)
      rw [deficit_of_ge hr.2, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h2,
        abs_of_nonneg (by positivity), pow_zero, mul_one]
      have := hM r hr.1
      gcongr
  refine h0.of_forall_sdiff_eq_zero measurableSet_Ioi fun r hr => ?_
  have : s ≤ r := by
    by_contra h; exact hr.2 ⟨hr.1, (not_le.1 h).le⟩
  rw [deficit_of_le this, mul_zero]

lemma integrable_deficit_prod [IsProbabilityMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (h2 : Integrable (fun s => s ^ 2) μ) {n : ℝ → ℝ} (hm : Measurable n) {M : ℝ}
    (hM : ∀ r, 0 < r → |n r| ≤ M) :
    Integrable (fun p : ℝ × ℝ => 4 * π * p.1 ^ 2 * n p.1 * deficit p.2 p.1)
      ((volume.restrict (Ioi 0)).prod μ) := by
  have hmeas : Measurable fun p : ℝ × ℝ => 4 * π * p.1 ^ 2 * n p.1 * deficit p.2 p.1 :=
    ((by fun_prop : Measurable fun p : ℝ × ℝ => 4 * π * p.1 ^ 2).mul (hm.comp measurable_fst)).mul
      measurable_deficit
  rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
  refine ⟨hμ.mono fun s hs => integrableOn_deficit hm hM hs, ?_⟩
  refine (h2.const_mul (4 * π * M / 6)).mono' hmeas.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
  refine hμ.mono fun s hs => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have e : ∫ r in Ioi (0 : ℝ), ‖4 * π * r ^ 2 * n r * deficit s r‖ = shellLoss (fun r => |n r|) s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    simp only [Real.norm_eq_abs]
    rw [abs_mul, abs_mul, abs_of_nonneg (deficit_nonneg hr),
      abs_of_nonneg (by positivity : 0 ≤ 4 * π * r ^ 2)]
  rw [e]
  have h3 := abs_shellLoss_le (n := fun r => |n r|) (K := M) (m := 0)
    (fun r hr => by simpa using hM r hr) hs
  refine (le_abs_self _).trans (h3.trans (le_of_eq ?_))
  norm_num; ring

/-- **Average over the charge.** The loss to a spherical charge is the mean of the losses to its
shells. -/
theorem lostAttraction_eq [IsProbabilityMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (h2 : Integrable (fun s => s ^ 2) μ) {n : ℝ → ℝ} (hm : Measurable n) {M : ℝ}
    (hM : ∀ r, 0 < r → |n r| ≤ M) : lostAttraction μ n = ∫ s, shellLoss n s ∂μ := by
  have h := integral_integral_swap (f := fun r s => 4 * π * r ^ 2 * n r * deficit s r)
    (integrable_deficit_prod hμ h2 hm hM)
  simp only [shellLoss]
  rw [← h, lostAttraction]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [integral_const_mul, integral_deficit hr]

/-- **The size correction.** For a constant electron density `n₀` the lost attraction is exactly
`(2π/3) n₀ ⟨r²⟩`: only the mean square radius of the charge counts, not its shape. -/
theorem lostAttraction_const [IsProbabilityMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (h2 : Integrable (fun s => s ^ 2) μ) (n₀ : ℝ) :
    lostAttraction μ (fun _ => n₀) = 2 * π / 3 * n₀ * ∫ s, s ^ 2 ∂μ := by
  rw [lostAttraction_eq hμ h2 measurable_const (M := |n₀|) fun _ _ => le_rfl, ← integral_const_mul]
  refine integral_congr_ae (hμ.mono fun s hs => ?_)
  have h := shellLoss_pow hs n₀ 0
  simp only [pow_zero, mul_one] at h
  simp only [h]
  norm_num; ring

/-- **The next term.** Let the electron density near the nucleus be `n₀ + n₁ r` up to `K r²`. Then the
lost attraction is `(2π/3) n₀ ⟨r²⟩ + (π/3) n₁ ⟨r³⟩` up to `(π/5) K ⟨r⁴⟩`. In an atom `n₁ = -2Z n₀` by
Kato's cusp condition, which is not used here. -/
theorem lostAttraction_cusp [IsProbabilityMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (h2 : Integrable (fun s => s ^ 2) μ) (h3 : Integrable (fun s => s ^ 3) μ)
    (h4 : Integrable (fun s => s ^ 4) μ) {n : ℝ → ℝ} (hm : Measurable n) {M : ℝ}
    (hM : ∀ r, 0 < r → |n r| ≤ M) {n₀ n₁ K : ℝ} (hn : ∀ r, 0 < r → |n r - (n₀ + n₁ * r)| ≤ K * r ^ 2) :
    |lostAttraction μ n - (2 * π / 3 * n₀ * ∫ s, s ^ 2 ∂μ + π / 3 * n₁ * ∫ s, s ^ 3 ∂μ)| ≤
      π / 5 * K * ∫ s, s ^ 4 ∂μ := by
  have key : ∀ s, 0 ≤ s → |shellLoss n s - (2 * π / 3 * n₀ * s ^ 2 + π / 3 * n₁ * s ^ 3)| ≤
      π / 5 * K * s ^ 4 := fun s hs => by
    have i0 := integrableOn_deficit hm hM hs
    have i1 : IntegrableOn (fun r => 4 * π * r ^ 2 * (n₀ * r ^ 0) * deficit s r) (Ioi 0) :=
      integrableOn_deficit (M := |n₀|) (by fun_prop) (fun r _ => by simp) hs
    have i2 : IntegrableOn (fun r => 4 * π * r ^ 2 * (n₁ * r ^ 1) * deficit s r) (Ioi 0) := by
      have h0 : IntegrableOn (fun r => 4 * π * r ^ 2 * (n₁ * r ^ 1) * deficit s r) (Ioc 0 s) := by
        refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs).1
          (intervalIntegrable_pow_deficit n₁ s 1)).congr_fun (fun r hr => ?_) measurableSet_Ioc
        simp only [deficit_of_ge hr.2]
      refine h0.of_forall_sdiff_eq_zero measurableSet_Ioi fun r hr => ?_
      have : s ≤ r := by
        by_contra h; exact hr.2 ⟨hr.1, (not_le.1 h).le⟩
      rw [deficit_of_le this, mul_zero]
    have e : shellLoss (fun r => n r - (n₀ + n₁ * r)) s =
        shellLoss n s - (shellLoss (fun r => n₀ * r ^ 0) s + shellLoss (fun r => n₁ * r ^ 1) s) := by
      have i12 : IntegrableOn (fun r => 4 * π * r ^ 2 * (n₀ * r ^ 0) * deficit s r +
          4 * π * r ^ 2 * (n₁ * r ^ 1) * deficit s r) (Ioi 0) := i1.add i2
      simp only [shellLoss]
      rw [← integral_add i1 i2, ← integral_sub i0 i12]
      exact integral_congr_ae (Filter.Eventually.of_forall fun r => by simp only; ring)
    have h := abs_shellLoss_le (n := fun r => n r - (n₀ + n₁ * r)) hn hs
    rw [e, shellLoss_pow hs, shellLoss_pow hs] at h
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
    · congr 1; norm_num; ring
    · norm_num; ring
  have iS : Integrable (fun s => shellLoss n s) μ :=
    (integrable_deficit_prod hμ h2 hm hM).integral_prod_right
  have i23 : Integrable (fun s => 2 * π / 3 * n₀ * s ^ 2 + π / 3 * n₁ * s ^ 3) μ :=
    (h2.const_mul _).add (h3.const_mul _)
  rw [lostAttraction_eq hμ h2 hm hM, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (h2.const_mul _) (h3.const_mul _), ← integral_sub iS i23, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (h4.const_mul _) (hμ.mono fun s hs => ?_)
  simpa [Real.norm_eq_abs] using key s hs

/-- **Error of the size correction.** If the electron density differs from its value `n₀` at the
nucleus by at most `K r`, the lost attraction differs from `(2π/3) n₀ ⟨r²⟩` by at most
`(π/3) K ⟨r³⟩`. -/
theorem lostAttraction_sub_le [IsProbabilityMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (h2 : Integrable (fun s => s ^ 2) μ) (h3 : Integrable (fun s => s ^ 3) μ) {n : ℝ → ℝ}
    (hm : Measurable n) {M : ℝ} (hM : ∀ r, 0 < r → |n r| ≤ M) {n₀ K : ℝ}
    (hn : ∀ r, 0 < r → |n r - n₀| ≤ K * r) :
    |lostAttraction μ n - 2 * π / 3 * n₀ * ∫ s, s ^ 2 ∂μ| ≤ π / 3 * K * ∫ s, s ^ 3 ∂μ := by
  have key : ∀ s, 0 ≤ s → |shellLoss n s - 2 * π / 3 * n₀ * s ^ 2| ≤ π / 3 * K * s ^ 3 :=
    fun s hs => by
    have i0 := integrableOn_deficit hm hM hs
    have i1 : IntegrableOn (fun r => 4 * π * r ^ 2 * (n₀ * r ^ 0) * deficit s r) (Ioi 0) :=
      integrableOn_deficit (M := |n₀|) (by fun_prop) (fun r _ => by simp) hs
    have e : shellLoss (fun r => n r - n₀) s = shellLoss n s - shellLoss (fun r => n₀ * r ^ 0) s := by
      simp only [shellLoss]
      rw [← integral_sub i0 i1]
      exact integral_congr_ae (Filter.Eventually.of_forall fun r => by simp only; ring)
    have h := abs_shellLoss_le (n := fun r => n r - n₀) (m := 1) (K := K)
      (fun r hr => by simpa using hn r hr) hs
    rw [e, shellLoss_pow hs] at h
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
    · congr 1; norm_num; ring
    · norm_num; ring
  have iS : Integrable (fun s => shellLoss n s) μ :=
    (integrable_deficit_prod hμ h2 hm hM).integral_prod_right
  rw [lostAttraction_eq hμ h2 hm hM, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub iS (h2.const_mul _), ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (h3.const_mul _) (hμ.mono fun s hs => ?_)
  simpa [Real.norm_eq_abs] using key s hs

/-- **States that avoid the nucleus.** If the electron density is at most `K rᵐ`, as for `m = 2l` with
orbital angular momentum `l`, the loss is at most `4π K ⟨r^(m+2)⟩/((m+2)(m+3))`. -/
theorem lostAttraction_le_of_vanish [IsProbabilityMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (h2 : Integrable (fun s => s ^ 2) μ) {m : ℕ} (hmm : Integrable (fun s => s ^ (m + 2)) μ)
    {n : ℝ → ℝ} (hm : Measurable n) {M : ℝ} (hM : ∀ r, 0 < r → |n r| ≤ M) {K : ℝ}
    (hn : ∀ r, 0 < r → |n r| ≤ K * r ^ m) :
    |lostAttraction μ n| ≤ 4 * π * K / ((m + 2) * (m + 3)) * ∫ s, s ^ (m + 2) ∂μ := by
  rw [lostAttraction_eq hμ h2 hm hM, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hmm.const_mul _) (hμ.mono fun s hs => ?_)
  rw [Real.norm_eq_abs]
  exact (abs_shellLoss_le hn hs).trans (le_of_eq (by ring))

/-- The lost attraction is not negative when the electron density is not. -/
theorem lostAttraction_nonneg [IsProbabilityMeasure μ] {n : ℝ → ℝ} (hn : ∀ r, 0 < r → 0 ≤ n r) :
    0 ≤ lostAttraction μ n := by
  refine setIntegral_nonneg measurableSet_Ioi fun r hr => ?_
  have hr' : (0 : ℝ) < r := hr
  rw [← integral_deficit hr]
  have := integral_nonneg (μ := μ) fun s => deficit_nonneg (s := s) hr'
  have := hn r hr
  positivity

end PhyslibQuantumMechanics.NuclearSize
