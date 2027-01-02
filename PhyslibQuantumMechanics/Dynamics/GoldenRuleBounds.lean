/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.GoldenRule

/-!
# The golden rule at finite time and at a band edge

## Overview

The squared sinc kernel is even. At energy E₀ it sees only the mean of the
weights at E₀ + r and E₀ − r. At a jump the limiting rate therefore uses the
mean of the two one-sided limits. The value assigned at E₀ itself is immaterial.

Near resonance we control the error by the variation of this mean. Away from
resonance the first probability per unit weight is at most 4/r². This gives
an explicit error at each positive time and allows weights that grow with energy.

## Key results

* `firstRate_error_le` separates the local variation from the tails.
* `firstRate_error_le_of_bounded` bounds the tail term by 8C/(δt).
* `tendsto_firstRate_of_weighted` admits unbounded densities such as √E.
* `tendsto_firstRate_of_sides` gives half the interior rate at a sharp band edge.
* `bandEdge_error_le` gives an explicit error for a finite rectangular band.

## Hypotheses

Assume ħ > 0, W measurable and W(E)/(1 + E²) integrable on the real line.
The relevant local regularity is specified in each theorem. These rates
come from the first-order amplitude.
-/

namespace PhyslibQuantumMechanics.Dynamics.Transitions

open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section

variable {ħ t E₀ A C δ η : ℝ} {W : ℝ → ℝ}

/-- The mean spectral weight at equal detunings on either side of E₀. -/
def meanWeight (E₀ : ℝ) (W : ℝ → ℝ) (r : ℝ) : ℝ := (W (E₀ + r) + W (E₀ - r)) / 2

private lemma meanWeight_neg (E₀ : ℝ) (W : ℝ → ℝ) (r : ℝ) :
    meanWeight E₀ W (-r) = meanWeight E₀ W r := by
  simp [meanWeight, sub_eq_add_neg, add_comm]

private lemma meanWeight_abs (E₀ : ℝ) (W : ℝ → ℝ) (r : ℝ) :
    meanWeight E₀ W |r| = meanWeight E₀ W r := by
  rcases le_total 0 r with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, meanWeight_neg]

private lemma measurable_meanWeight (hm : Measurable W) (E₀ : ℝ) :
    Measurable (meanWeight E₀ W) :=
  ((hm.comp (measurable_const.add measurable_id)).add
    (hm.comp (measurable_const.sub measurable_id))).div_const 2

private lemma weighted_shift (hw : Integrable (fun E => W E / (1 + E ^ 2))) (E₀ : ℝ) :
    Integrable (fun r => W (E₀ + r) / (1 + r ^ 2)) := by
  have hb (r : ℝ) : ‖(1 + (E₀ + r) ^ 2) / (1 + r ^ 2)‖ ≤ 2 + 2 * E₀ ^ 2 := by
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (E₀ - r), sq_nonneg (E₀ * r)]
  have h := (hw.comp_add_left E₀).mul_bdd
    (show Continuous (fun r : ℝ => (1 + (E₀ + r) ^ 2) / (1 + r ^ 2)) by
      fun_prop (disch := intro x; positivity)).aestronglyMeasurable (ae_of_all _ hb)
  refine h.congr (ae_of_all _ fun r => ?_)
  dsimp only
  field_simp

private lemma weighted_meanWeight (hw : Integrable (fun E => W E / (1 + E ^ 2))) (E₀ : ℝ) :
    Integrable (fun r => meanWeight E₀ W r / (1 + r ^ 2)) := by
  have h := weighted_shift hw E₀
  refine ((h.add h.comp_neg).div_const 2).congr (ae_of_all _ fun r => ?_)
  simp only [meanWeight, sub_eq_add_neg, neg_sq, Pi.add_apply]
  ring

private lemma weighted_const (A : ℝ) : Integrable (fun r : ℝ => A / (1 + r ^ 2)) := by
  simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul A

private lemma weighted_of_bounded (hm : Measurable W) (hb : ∀ E, |W E| ≤ C) :
    Integrable (fun E => W E / (1 + E ^ 2)) := by
  simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.bdd_mul hm.aestronglyMeasurable
    (ae_of_all _ fun E => show ‖W E‖ ≤ C by rw [Real.norm_eq_abs]; exact hb E)

private def kernel (ħ t r : ℝ) := (t / ħ) ^ 2 * sinc (r * t / (2 * ħ)) ^ 2

private lemma kernel_nonneg (ħ t r : ℝ) : 0 ≤ kernel ħ t r := by
  unfold kernel
  positivity

private lemma kernel_neg (ħ t r : ℝ) : kernel ħ t (-r) = kernel ħ t r := by
  simp [kernel, neg_div]

private lemma kernel_detuning (ħ t r : ℝ) : r ^ 2 * kernel ħ t r ≤ 4 := by
  let u := r * t / (2 * ħ)
  have hu : u * sinc u = sin u := by
    rcases eq_or_ne u 0 with h | h
    · simp [h]
    rw [sinc_of_ne_zero h, mul_div_cancel₀ _ h]
  calc
    _ = 4 * (u * sinc u) ^ 2 := by unfold kernel u; ring
    _ ≤ 4 := by rw [hu]; linarith [sin_sq_le_one u]

private lemma integrable_kernel_mul (ħ t : ℝ) (hw : Integrable (fun r => W r / (1 + r ^ 2))) :
    Integrable (fun r => W r * kernel ħ t r) := by
  have hc : Continuous (fun r => (1 + r ^ 2) * kernel ħ t r) := by
    unfold kernel
    fun_prop
  have hb (r : ℝ) : ‖(1 + r ^ 2) * kernel ħ t r‖ ≤ (t / ħ) ^ 2 + 4 := by
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (kernel_nonneg ..)), add_mul, one_mul]
    exact add_le_add (mul_le_of_le_one_right (sq_nonneg _)
      ((sq_le_one_iff_abs_le_one _).mpr (abs_sinc_le_one _))) (kernel_detuning ..)
  refine (hw.mul_bdd hc.aestronglyMeasurable (ae_of_all _ hb)).congr (ae_of_all _ fun r => ?_)
  dsimp only
  field_simp

/-- The integrated leading probability exists for a weight integrable after division
by 1 + E². The estimate also covers zero duration. -/
theorem integrable_firstProbability_of_weighted (ħ t E₀ : ℝ)
    (hw : Integrable (fun E => W E / (1 + E ^ 2))) :
    Integrable (fun E => firstProbability ħ t (E - E₀) (W E)) := by
  have h := (integrable_kernel_mul ħ t (weighted_shift hw E₀)).comp_sub_right E₀
  simpa only [firstProbability, kernel, mul_assoc, add_sub_cancel] using h

private lemma firstRate_mean (ħ t : ℝ)
    (hw : Integrable (fun E => W E / (1 + E ^ 2))) (E₀ : ℝ) :
    firstRate ħ E₀ W t = (∫ r, meanWeight E₀ W r * kernel ħ t r) / t := by
  let f (r : ℝ) := W (E₀ + r) * kernel ħ t r
  have hi : Integrable f := integrable_kernel_mul ħ t (weighted_shift hw E₀)
  have he (r : ℝ) : meanWeight E₀ W r * kernel ħ t r = (f r + f (-r)) / 2 := by
    simp only [meanWeight, f, kernel_neg, sub_eq_add_neg]
    ring
  simp_rw [he]
  rw [integral_div, integral_add hi hi.comp_neg, integral_neg_eq_self,
    show ((∫ r, f r) + ∫ r, f r) / 2 = ∫ r, f r by ring, firstRate,
    ← integral_add_left_eq_self (fun E => firstProbability ħ t (E - E₀) (W E)) E₀]
  simp only [firstProbability, f, kernel, add_sub_cancel_left, mul_assoc]

private lemma kernel_integrable (ħ t : ℝ) : Integrable (kernel ħ t) := by
  simpa only [one_mul] using integrable_kernel_mul ħ t (weighted_const 1)

private lemma kernel_mass (hħ : 0 < ħ) (ht : 0 < t) :
    (∫ r, kernel ħ t r) / t = 2 * π / ħ := by
  simpa only [firstRate, firstProbability, kernel, sub_zero, one_mul, mul_one] using
    rate_flat hħ ht 0 1

private lemma rate_sub_eq (hħ : 0 < ħ) (ht : 0 < t)
    (hw : Integrable (fun E => W E / (1 + E ^ 2))) (E₀ A : ℝ) :
    firstRate ħ E₀ W t - 2 * π / ħ * A =
      (∫ r, (meanWeight E₀ W r - A) * kernel ħ t r) / t := by
  simp_rw [sub_mul (meanWeight E₀ W _) A]
  rw [firstRate_mean ħ t hw, integral_sub (integrable_kernel_mul ħ t (weighted_meanWeight hw E₀))
    ((kernel_integrable ħ t).const_mul A), integral_const_mul, ← kernel_mass hħ ht]
  ring

/-- The tail integral of the difference from the target weight A, with the
inverse square of the detuning as weight. The central interval has radius δ. -/
def rateTail (E₀ A δ : ℝ) (W : ℝ → ℝ) : ℝ :=
  ∫ r in {r : ℝ | δ ≤ |r|}, |meanWeight E₀ W r - A| / r ^ 2

private lemma measurable_tail (δ : ℝ) : MeasurableSet {r : ℝ | δ ≤ |r|} :=
  measurableSet_le measurable_const continuous_abs.measurable

private lemma integrable_tail (hm : Measurable W)
    (hw : Integrable (fun E => W E / (1 + E ^ 2))) (hδ : 0 < δ) (E₀ A : ℝ) :
    IntegrableOn (fun r => |meanWeight E₀ W r - A| / r ^ 2) {r : ℝ | δ ≤ |r|} := by
  have hi := ((weighted_meanWeight hw E₀).sub (weighted_const A)).norm
  have hm' : Measurable fun r => |meanWeight E₀ W r - A| / r ^ 2 :=
    (continuous_abs.measurable.comp ((measurable_meanWeight hm E₀).sub measurable_const)).div
      (measurable_id.pow_const 2)
  refine Integrable.mono' (hi.const_mul (1 + 1 / δ ^ 2)).integrableOn hm'.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurable_tail δ)] with r hr
  have h : δ ≤ |r| := hr
  have hn := abs_pos.mp (hδ.trans_le h)
  have hsq : δ ^ 2 ≤ r ^ 2 := by simpa using pow_le_pow_left₀ hδ.le h 2
  simp only [Pi.sub_apply, Real.norm_eq_abs, ← sub_div, abs_div, abs_abs,
    abs_of_nonneg (sq_nonneg r), abs_of_pos (by positivity : 0 < 1 + r ^ 2)]
  rw [div_le_iff₀ (sq_pos_of_ne_zero hn)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hsq (abs_nonneg (meanWeight E₀ W r - A))]

/-- **Golden-rule error for a general spectral weight.** Within a distance δ
of resonance the mean of the two weights differs from A by at most η. Outside,
the effect of the spectral tails falls at least as fast as 1/t. -/
theorem firstRate_error_le (hħ : 0 < ħ) (ht : 0 < t) (hm : Measurable W)
    (hw : Integrable (fun E => W E / (1 + E ^ 2))) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hloc : ∀ r, 0 < r → r < δ → |meanWeight E₀ W r - A| ≤ η) :
    |firstRate ħ E₀ W t - 2 * π / ħ * A| ≤ 2 * π / ħ * η + 4 * rateTail E₀ A δ W / t := by
  let f := {r : ℝ | δ ≤ |r|}.indicator (fun r => |meanWeight E₀ W r - A| / r ^ 2)
  have hi : Integrable f :=
    (integrable_tail hm hw hδ E₀ A).integrable_indicator (measurable_tail δ)
  have hf : (∫ r, f r) = rateTail E₀ A δ W := integral_indicator (measurable_tail δ)
  have hk := (kernel_integrable ħ t).const_mul η
  have hb : ‖∫ r, (meanWeight E₀ W r - A) * kernel ħ t r‖ ≤
      ∫ r, η * kernel ħ t r + 4 * f r := by
    refine norm_integral_le_of_norm_le (hk.add (hi.const_mul 4)) ?_
    filter_upwards [volume.ae_ne (0 : ℝ)] with r hr
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (kernel_nonneg ..)]
    by_cases h : δ ≤ |r|
    · refine le_add_of_nonneg_of_le (mul_nonneg hη (kernel_nonneg ..)) ?_
      rw [show f r = _ from indicator_of_mem (show r ∈ {r : ℝ | δ ≤ |r|} from h) _]
      have h' : kernel ħ t r ≤ 4 / r ^ 2 := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact kernel_detuning ..
      exact (mul_le_mul_of_nonneg_left h' (abs_nonneg _)).trans_eq (by ring)
    · have hh := hloc |r| (abs_pos.mpr hr) (lt_of_not_ge h)
      rw [meanWeight_abs] at hh
      simpa [f, h] using mul_le_mul_of_nonneg_right hh (kernel_nonneg ħ t r)
  rw [integral_add hk (hi.const_mul 4), integral_const_mul, integral_const_mul, hf,
    Real.norm_eq_abs] at hb
  rw [rate_sub_eq hħ ht hw, abs_div, abs_of_pos ht]
  refine (div_le_div_of_nonneg_right hb ht.le).trans_eq ?_
  rw [← kernel_mass hħ ht]
  ring

private lemma rateTail_eq (hδ : 0 < δ) (E₀ A : ℝ) (W : ℝ → ℝ) :
    rateTail E₀ A δ W = 2 * ∫ r in Ioi δ, |meanWeight E₀ W r - A| / r ^ 2 := by
  let f (r : ℝ) := |meanWeight E₀ W r - A| / r ^ 2
  have he : {r : ℝ | δ ≤ |r|}.indicator f = fun r => (Ici δ).indicator f |r| := by
    funext r
    by_cases h : δ ≤ |r| <;> simp [f, h, meanWeight_abs]
  have hs : Ioi 0 ∩ Ici δ = Ici δ :=
    inter_eq_self_of_subset_right (fun _ hr => hδ.trans_le hr)
  change ∫ r in {r : ℝ | δ ≤ |r|}, f r = _
  rw [← integral_indicator (measurable_tail δ), he, integral_comp_abs,
    setIntegral_indicator measurableSet_Ici, hs, integral_Ici_eq_integral_Ioi]

/-- If the mean weight differs from A by at most C past the cutoff, integrating
the inverse-square tail on both sides costs at most 2C/δ. -/
theorem rateTail_le (hm : Measurable W) (hw : Integrable (fun E => W E / (1 + E ^ 2)))
    (hδ : 0 < δ) (hb : ∀ r, δ < r → |meanWeight E₀ W r - A| ≤ C) :
    rateTail E₀ A δ W ≤ 2 * C / δ := by
  have hi := (integrable_tail hm hw hδ E₀ A).mono_set (show Ioi δ ⊆ {r : ℝ | δ ≤ |r|}
    from fun r hr => (mem_Ioi.mp hr).le.trans (le_abs_self r))
  have hj := (integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hδ).const_mul C
  rw [rateTail_eq hδ, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ((setIntegral_mono_on hi hj measurableSet_Ioi ?_).trans_eq ?_)
    zero_le_two
  · intro r hr
    rw [Real.rpow_neg (hδ.trans (mem_Ioi.mp hr)).le, Real.rpow_two, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hb r hr) (sq_nonneg _)
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hδ,
      show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    ring

/-- **Explicit error for a bounded nonnegative weight.** If the mean weight is
within η of A out to detuning δ and the density lies in [0,C], the rate differs
from 2πA/ħ by at most 2πη/ħ + 8C/(δt). -/
theorem firstRate_error_le_of_bounded (hħ : 0 < ħ) (ht : 0 < t) (hm : Measurable W)
    (hb : ∀ E, W E ∈ Icc 0 C) (hA : A ∈ Icc 0 C) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hloc : ∀ r, 0 < r → r < δ → |meanWeight E₀ W r - A| ≤ η) :
    |firstRate ħ E₀ W t - 2 * π / ħ * A| ≤ 2 * π / ħ * η + 8 * C / (δ * t) := by
  have hw := weighted_of_bounded hm (fun E => (abs_of_nonneg (hb E).1).trans_le (hb E).2)
  have htail : rateTail E₀ A δ W ≤ 2 * C / δ := by
    refine rateTail_le hm hw hδ (fun r _ => ?_)
    unfold meanWeight
    rw [abs_le]
    constructor <;> linarith [(hb (E₀ + r)).1, (hb (E₀ - r)).1, (hb (E₀ + r)).2,
      (hb (E₀ - r)).2, hA.1, hA.2]
  refine (firstRate_error_le hħ ht hm hw hδ hη hloc).trans ?_
  apply add_le_add_right
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htail (show (0 : ℝ) ≤ 4 by norm_num))
    ht.le).trans_eq (by ring)

/-- **Limit for a symmetric mean.** Only the limit of the mean at positive
detuning matters, even if the individual one-sided limits do not exist. -/
theorem tendsto_firstRate_of_mean (hħ : 0 < ħ) (hm : Measurable W)
    (hw : Integrable (fun E => W E / (1 + E ^ 2)))
    (hc : Tendsto (meanWeight E₀ W) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (firstRate ħ E₀ W) atTop (𝓝 (2 * π / ħ * A)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let η := (ε / 2) / (2 * π / ħ)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ, hδ, hh⟩ := Metric.tendsto_nhdsWithin_nhds.1 hc η hη
  have he : 2 * π / ħ * η = ε / 2 := mul_div_cancel₀ _ (by positivity)
  have hl (r : ℝ) (hr : 0 < r) (hd : r < δ) : |meanWeight E₀ W r - A| ≤ η := by
    rw [← Real.dist_eq]
    exact (hh (mem_Ioi.mpr hr) (by simpa [Real.dist_eq, abs_of_pos hr] using hd)).le
  have ht := (tendsto_const_nhds (x := 4 * rateTail E₀ A δ W)).div_atTop
    (tendsto_id (α := ℝ))
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds (half_pos hε))]
    with t ht htail
  rw [Real.dist_eq]
  refine (firstRate_error_le hħ ht hm hw hδ hη.le hl).trans_lt ?_
  rw [he]
  exact (add_lt_add_right htail _).trans_eq (add_halves ε)

/-- **Golden rule at a jump.** The one-sided limits L and R enter with equal
weight. This gives half the usual rate at a step from zero. -/
theorem tendsto_firstRate_of_sides (hħ : 0 < ħ) (hm : Measurable W)
    (hw : Integrable (fun E => W E / (1 + E ^ 2))) {L R : ℝ}
    (hl : Tendsto W (𝓝[<] E₀) (𝓝 L)) (hr : Tendsto W (𝓝[>] E₀) (𝓝 R)) :
    Tendsto (firstRate ħ E₀ W) atTop (𝓝 (π / ħ * (L + R))) := by
  rw [show π / ħ * (L + R) = 2 * π / ħ * ((R + L) / 2) by ring]
  refine tendsto_firstRate_of_mean hħ hm hw ?_
  have h0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun r : ℝ => E₀ + r) (𝓝[>] 0) (𝓝[>] E₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := E₀)).add h0
    · filter_upwards [self_mem_nhdsWithin] with r hr using
        mem_Ioi.mpr (lt_add_of_pos_right E₀ (mem_Ioi.mp hr))
  have hn : Tendsto (fun r : ℝ => E₀ - r) (𝓝[>] 0) (𝓝[<] E₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := E₀)).sub h0
    · filter_upwards [self_mem_nhdsWithin] with r hr using
        mem_Iio.mpr (sub_lt_self E₀ (mem_Ioi.mp hr))
  exact ((hr.comp hp).add (hl.comp hn)).div_const 2

/-- **Weighted golden rule.** The density may grow at infinity. Integrability
after division by 1 + E² suffices, together with continuity at E₀. -/
theorem tendsto_firstRate_of_weighted (hħ : 0 < ħ) (hm : Measurable W)
    (hw : Integrable (fun E => W E / (1 + E ^ 2))) (hc : ContinuousAt W E₀) :
    Tendsto (firstRate ħ E₀ W) atTop (𝓝 (2 * π / ħ * W E₀)) := by
  rw [show 2 * π / ħ * W E₀ = π / ħ * (W E₀ + W E₀) by ring]
  exact tendsto_firstRate_of_sides hħ hm hw hc.continuousWithinAt hc.continuousWithinAt

/-! ## A growing density -/

/-- The square-root weight vanishes at negative energies and grows without bound
at positive energies. Its weighted tail is integrable by comparison with E^(-3/2). -/
theorem integrable_sqrt_div_one_add_sq :
    Integrable (fun E : ℝ => √E / (1 + E ^ 2)) := by
  have hi := integrableOn_Ioi_rpow_of_lt (show (1 / 2 - 2 : ℝ) < -1 by norm_num) zero_lt_one
  have hc : Continuous (fun E : ℝ => √E / (1 + E ^ 2)) := by
    fun_prop (disch := intro E; positivity)
  refine (integrable_inv_one_add_sq.add (hi.integrable_indicator measurableSet_Ioi)).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun E => ?_)
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
  rcases le_or_gt E 1 with h | h
  · rw [indicator_of_notMem (show E ∉ Ioi 1 from not_lt.mpr h), add_zero, ← one_div]
    exact div_le_div_of_nonneg_right (Real.sqrt_le_one.mpr h) (by positivity)
  · have he := zero_lt_one.trans h
    rw [indicator_of_mem (mem_Ioi.mpr h), Real.rpow_sub he, Real.rpow_two, ← sqrt_eq_rpow]
    exact le_add_of_nonneg_of_le (by positivity)
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))

/-- For a density proportional to √E, with unit coefficient and the band starting
at zero, the rate tends to 2π√E₀/ħ. This includes the threshold E₀ = 0. -/
theorem tendsto_firstRate_sqrt (hħ : 0 < ħ) (E₀ : ℝ) :
    Tendsto (firstRate ħ E₀ Real.sqrt) atTop (𝓝 (2 * π / ħ * √E₀)) :=
  tendsto_firstRate_of_weighted hħ continuous_sqrt.measurable
    integrable_sqrt_div_one_add_sq continuous_sqrt.continuousAt

/-! ## A sharp band edge -/

/-- A band of height C and width δ with its lower edge at E₀. -/
def rectangularBand (E₀ δ C : ℝ) : ℝ → ℝ := (Icc E₀ (E₀ + δ)).indicator fun _ => C

private lemma meanWeight_band (E₀ δ C : ℝ) {r : ℝ} (hr : 0 < r) :
    meanWeight E₀ (rectangularBand E₀ δ C) r = if r ≤ δ then C / 2 else 0 := by
  have hn : E₀ - r ∉ Icc E₀ (E₀ + δ) := fun h => (sub_lt_self E₀ hr).not_ge h.1
  have hp : E₀ + r ∈ Icc E₀ (E₀ + δ) ↔ r ≤ δ := by simp [hr.le]
  by_cases h : r ≤ δ <;> simp [meanWeight, rectangularBand, hn, hp, h]

/-- **Half the interior rate at a band edge.** A rectangular band of height C
and width δ gives a leading rate within 4C/(δt) of πC/ħ at its lower edge. -/
theorem bandEdge_error_le (hħ : 0 < ħ) (ht : 0 < t) (E₀ : ℝ) (hδ : 0 < δ) (hC : 0 ≤ C) :
    |firstRate ħ E₀ (rectangularBand E₀ δ C) t - π / ħ * C| ≤ 4 * C / (δ * t) := by
  have hm : Measurable (rectangularBand E₀ δ C) := measurable_const.indicator measurableSet_Icc
  have hw := weighted_of_bounded hm (C := C) (fun E => by
    by_cases h : E ∈ Icc E₀ (E₀ + δ) <;> simp [rectangularBand, h, abs_of_nonneg hC, hC])
  have hl (r : ℝ) (hr : 0 < r) (hd : r < δ) :
      |meanWeight E₀ (rectangularBand E₀ δ C) r - C / 2| ≤ 0 := by
    simp [meanWeight_band _ _ _ hr, hd.le]
  have hb : rateTail E₀ (C / 2) δ (rectangularBand E₀ δ C) ≤ 2 * (C / 2) / δ := by
    refine rateTail_le hm hw hδ (fun r hr => ?_)
    simp [meanWeight_band _ _ _ (hδ.trans hr), hr.not_ge,
      abs_of_nonneg (by positivity : 0 ≤ C / 2)]
  have he := firstRate_error_le hħ ht hm hw hδ le_rfl hl
  rw [mul_zero, zero_add, show 2 * π / ħ * (C / 2) = π / ħ * C by ring] at he
  refine he.trans ?_
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 4))
    ht.le).trans_eq (by ring)

/-- The long-time leading rate at a rectangular band's lower edge is πC/ħ,
although the weight at the edge itself is C. -/
theorem tendsto_firstRate_bandEdge (hħ : 0 < ħ) (E₀ : ℝ) (hδ : 0 < δ) (hC : 0 ≤ C) :
    Tendsto (firstRate ħ E₀ (rectangularBand E₀ δ C)) atTop (𝓝 (π / ħ * C)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    ((tendsto_const_nhds (x := 4 * C / δ)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Real.dist_eq, div_div]
  exact bandEdge_error_le hħ ht E₀ hδ hC

end
end PhyslibQuantumMechanics.Dynamics.Transitions
