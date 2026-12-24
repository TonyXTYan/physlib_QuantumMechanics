/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.OneDimension.InfiniteSquareWellMatrixElements
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Every state of the infinite square well is a sum of its levels

## Overview

The levels `ψₙ(x) = √(2/L) sin(nπx/L)` are complete on `[0, L]`. A square-integrable `f` is
extended to `[-L, L]` as an odd function, and Mathlib's Parseval theorem for Fourier series on a
circle of length `2L` is applied to the extension; its coefficients are the sine coefficients.

## Key results

* `hasSum_norm_sq_coeff` : `∑ₙ |⟨ψₙ, f⟩|² = ∫₀ᴸ |f|²` for every square-integrable `f`.
* `tendsto_integral_sub_partialSum` : `∫₀ᴸ |f - ∑_{n<N} ⟨ψₙ, f⟩ ψₙ|² → 0`.
* `coeff_eq_zero_of_symmetric` : a state even about the centre has no even levels.
* `hasSum_sq_positionElement` : `∑ₖ ⟨k|x|n⟩² = ⟨n|x²|n⟩`.
* `hasSum_sq_momentumElement` : `∑ₖ |⟨k|p|n⟩|² = ⟨n|p²|n⟩ = (nπħ/L)²`.
* `hasSum_cosCoeff` : Parseval for the cosines, for a function with mean zero.
* `hasSum_mean_energy` : `∑ₙ Eₙ |⟨ψₙ, f⟩|² = (ħ²/2m) ∫₀ᴸ |f'|²` for a wave that vanishes at both
  walls; `f` may have corners.

Sums run over all natural numbers; the term `n = 0` is zero because `ψ₀ = 0`.

## Hypotheses

`L > 0` and `f` square integrable on `(0, L]`. No boundary condition on `f` is needed.
-/

namespace PhyslibQuantumMechanics.InfiniteSquareWell

open Real Set intervalIntegral MeasureTheory Filter
open scoped ComplexConjugate Topology ENNReal

variable {L : ℝ} {f : ℝ → ℂ}

/-- The amplitude `⟨ψₙ, f⟩ = ∫₀ᴸ ψₙ f`. -/
noncomputable def coeff (L : ℝ) (f : ℝ → ℂ) (n : ℕ) : ℂ :=
  ∫ x in (0 : ℝ)..L, (eigenfunction L n x : ℂ) * f x

@[simp] lemma coeff_zero (L : ℝ) (f : ℝ → ℂ) : coeff L f 0 = 0 := by
  simp [coeff, eigenfunction, wavenumber]

/-! ## A. The odd extension -/

/-- `f` on `(0, L]`, continued to `[-L, 0)` as an odd function. -/
private noncomputable def oddExt (L : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (Ioc 0 L).indicator f x - (Ioc 0 L).indicator f (-x)

private lemma oddExt_of_mem {x : ℝ} (hx : x ∈ Ioc 0 L) : oddExt L f x = f x := by
  have h : -x ∉ Ioc 0 L := fun h => by linarith [h.1, hx.1]
  simp [oddExt, hx, h]

private lemma oddExt_neg (x : ℝ) : oddExt L f (-x) = -oddExt L f x := by
  simp [oddExt]

private lemma memLp_oddExt (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) :
    MemLp (oddExt L f) 2 volume := by
  have h := (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr hf
  exact h.sub (h.comp_measurePreserving (Measure.measurePreserving_neg volume))

/-- Folding an integral over `[-L, L]` onto `[0, L]`. -/
private lemma integral_fold (hL : 0 < L) {h : ℝ → ℂ}
    (hi : IntervalIntegrable h volume (-L) L) :
    ∫ x in (-L)..L, h x = ∫ x in (0 : ℝ)..L, (h x + h (-x)) := by
  have h0 : (0 : ℝ) ∈ uIcc (-L) L := by rw [uIcc_of_le (by linarith)]; constructor <;> linarith
  have h1 : IntervalIntegrable h volume (-L) 0 := hi.mono_set (uIcc_subset_uIcc_left h0)
  have h2 : IntervalIntegrable h volume 0 L := hi.mono_set (uIcc_subset_uIcc_right h0)
  have h3 : IntervalIntegrable (fun x => h (-x)) volume 0 L := by
    have h4 := ((IntervalIntegrable.iff_comp_neg).mp h1).symm
    simpa using h4
  rw [intervalIntegral.integral_add h2 h3, integral_comp_neg, neg_zero,
    ← integral_add_adjacent_intervals h1 h2, add_comm]

private lemma norm_sq_fourierCoeffOn_oddExt (hL : 0 < L)
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) (n : ℕ) :
    ‖fourierCoeffOn (show -L < L by linarith) (oddExt L f) n‖ ^ 2 =
      1 / (2 * L) * ‖coeff L f n‖ ^ 2 ∧
    ‖fourierCoeffOn (show -L < L by linarith) (oddExt L f) (-n : ℤ)‖ ^ 2 =
      1 / (2 * L) * ‖coeff L f n‖ ^ 2 := by
  have key : ∀ k : ℤ, fourierCoeffOn (show -L < L by linarith) (oddExt L f) k =
      (1 / (2 * L) : ℝ) * (-(2 * Complex.I) *
        ∫ x in (0 : ℝ)..L, ((sin (k * π / L * x) : ℝ) : ℂ) * f x) := by
    intro k
    have hw : ∀ x : ℝ, (fourier (-k) (x : AddCircle (L - -L)) : ℂ) =
        Complex.exp ((-(k * π / L * x) : ℝ) * Complex.I) := fun x => by
      rw [fourier_coe_apply]; congr 1; push_cast
      have : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      field_simp; ring
    have hint : IntervalIntegrable (fun x : ℝ =>
        Complex.exp ((-(k * π / L * x) : ℝ) * Complex.I) * oddExt L f x) volume (-L) L := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      have h1 : Integrable (oddExt L f) (volume.restrict (Ioc (-L) L)) :=
        ((memLp_oddExt hf).restrict _).integrable one_le_two
      refine h1.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      exact Eventually.of_forall fun x => (Complex.norm_exp_ofReal_mul_I _).le
    rw [fourierCoeffOn_eq_integral]
    simp only [hw, smul_eq_mul]
    rw [integral_fold hL hint, Complex.real_smul, show 1 / (L - -L) = 1 / (2 * L) by ring]
    congr 1
    · rw [← intervalIntegral.integral_const_mul]
      refine integral_congr_uIoo ?_
      intro x hx
      rw [uIoo_of_le hL.le] at hx
      have hx' : x ∈ Ioc 0 L := ⟨hx.1, hx.2.le⟩
      simp only [oddExt_neg, oddExt_of_mem hx']
      rw [show (-(k * π / L * -x) : ℝ) = k * π / L * x by ring, Complex.exp_mul_I,
        Complex.exp_mul_I]
      push_cast
      rw [Complex.cos_neg, Complex.sin_neg]
      ring
  have hs : (0 : ℝ) < √(2 / L) := sqrt_pos.mpr (by positivity)
  have hc : ∀ k : ℕ, coeff L f k = (√(2 / L) : ℂ) *
      ∫ x in (0 : ℝ)..L, ((sin ((k : ℤ) * π / L * x) : ℝ) : ℂ) * f x := fun k => by
    rw [coeff, ← intervalIntegral.integral_const_mul]
    congr 1; funext x; simp only [eigenfunction, wavenumber, Int.cast_natCast]; push_cast; ring
  have hneg : (∫ x in (0 : ℝ)..L, ((sin ((-(n : ℤ) : ℤ) * π / L * x) : ℝ) : ℂ) * f x) =
      -∫ x in (0 : ℝ)..L, ((sin ((n : ℤ) * π / L * x) : ℝ) : ℂ) * f x := by
    rw [← intervalIntegral.integral_neg]
    congr 1; funext x
    rw [show (((-(n : ℤ) : ℤ) : ℝ) * π / L * x) = -(((n : ℤ) : ℝ) * π / L * x) by push_cast; ring,
      sin_neg]
    push_cast; ring
  have hsq : √(2 / L) ^ 2 = 2 / L := sq_sqrt (by positivity)
  have hfin : ∀ J : ℂ, ‖((1 / (2 * L) : ℝ) : ℂ) * (-(2 * Complex.I) * J)‖ ^ 2 =
      1 / (2 * L) * ‖(√(2 / L) : ℂ) * J‖ ^ 2 := fun J => by
    simp only [norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, mul_pow, Real.norm_eq_abs,
      sq_abs, hsq, Complex.norm_ofNat]
    field_simp
  constructor
  · rw [key, hc]; exact hfin _
  · rw [key, hc, hneg, mul_neg, mul_neg, norm_neg]; exact hfin _

/-! ## B. Parseval and convergence -/

/-- **Completeness of the levels.** For every square-integrable `f` on the well the squared
amplitudes add up to the whole norm: `∑ₙ |⟨ψₙ, f⟩|² = ∫₀ᴸ |f|²`. -/
theorem hasSum_norm_sq_coeff (hL : 0 < L) (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) :
    HasSum (fun n => ‖coeff L f n‖ ^ 2) (∫ x in (0 : ℝ)..L, ‖f x‖ ^ 2) := by
  have hLL : -L < L := by linarith
  have hP := hasSum_sq_fourierCoeffOn hLL ((memLp_oddExt hf).restrict (Ioc (-L) L))
  have hN := hP.nat_add_neg
  have h0 : ‖fourierCoeffOn hLL (oddExt L f) 0‖ ^ 2 = 0 := by
    have := (norm_sq_fourierCoeffOn_oddExt hL hf 0).1
    simpa using this
  have hterm : ∀ n : ℕ, ‖fourierCoeffOn hLL (oddExt L f) n‖ ^ 2 +
      ‖fourierCoeffOn hLL (oddExt L f) (-n : ℤ)‖ ^ 2 = 1 / L * ‖coeff L f n‖ ^ 2 := fun n => by
    rw [(norm_sq_fourierCoeffOn_oddExt hL hf n).1, (norm_sq_fourierCoeffOn_oddExt hL hf n).2]
    field_simp; ring
  simp only [hterm] at hN
  rw [h0, add_zero] at hN
  have hI : ∫ x in (-L)..L, ‖oddExt L f x‖ ^ 2 = 2 * ∫ x in (0 : ℝ)..L, ‖f x‖ ^ 2 := by
    have hi : IntervalIntegrable (fun x => ((‖oddExt L f x‖ ^ 2 : ℝ) : ℂ)) volume (-L) L := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hLL.le]
      have h1 := (memLp_oddExt hf).restrict (Ioc (-L) L)
      exact ((memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).mp h1).ofReal
    have h2 := integral_fold hL hi
    rw [intervalIntegral.integral_ofReal] at h2
    have h3 : (∫ x in (0 : ℝ)..L, (((‖oddExt L f x‖ ^ 2 : ℝ) : ℂ) +
        ((‖oddExt L f (-x)‖ ^ 2 : ℝ) : ℂ))) = ∫ x in (0 : ℝ)..L, ((2 * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
      refine integral_congr_uIoo ?_
      intro x hx
      rw [uIoo_of_le hL.le] at hx
      have hx' : x ∈ Ioc 0 L := ⟨hx.1, hx.2.le⟩
      simp only [oddExt_neg, oddExt_of_mem hx', norm_neg]
      push_cast; ring
    rw [h3, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul] at h2
    exact_mod_cast h2
  rw [hI] at hN
  have hM := hN.mul_left L
  convert hM using 1
  · funext n; field_simp
  · rw [smul_eq_mul]; field_simp; ring

lemma memLp_ofReal_continuous {g : ℝ → ℝ} (hg : Continuous g) (L : ℝ) :
    MemLp (fun x => (g x : ℂ)) 2 (volume.restrict (Ioc 0 L)) := by
  have hc : Continuous fun x => (g x : ℂ) := Complex.continuous_ofReal.comp hg
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
    hc.continuousOn
  refine MemLp.of_bound hc.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hC x (Ioc_subset_Icc_self hx)

/-- `∑_{n<N} ⟨ψₙ, f⟩ ψₙ(x)`. -/
noncomputable def partialSum (L : ℝ) (f : ℝ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N, coeff L f n * (eigenfunction L n x : ℂ)

lemma intervalIntegrable_eigenfunction_mul (hL : 0 < L)
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) (n : ℕ) :
    IntervalIntegrable (fun x => (eigenfunction L n x : ℂ) * f x) volume 0 L := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
  exact MemLp.integrable_mul (p := 2) (q := 2)
    (memLp_ofReal_continuous (continuous_eigenfunction n) L) hf

lemma memLp_partialSum (N : ℕ) :
    MemLp (partialSum L f N) 2 (volume.restrict (Ioc 0 L)) := by
  unfold partialSum
  exact memLp_finsetSum _ fun n _ =>
    (memLp_ofReal_continuous (continuous_eigenfunction n) L).const_mul _

/-- The partial sum has the first `N` amplitudes of `f` and no others. -/
lemma coeff_partialSum (hL : 0 < L) (N n : ℕ) :
    coeff L (partialSum L f N) n = if n < N then coeff L f n else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hi : ∀ k ∈ Finset.range N, IntervalIntegrable (fun x => coeff L f k *
      ((eigenfunction L n x * eigenfunction L k x : ℝ) : ℂ)) volume 0 L := fun k _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h1 : coeff L (partialSum L f N) n = ∑ k ∈ Finset.range N, coeff L f k *
      ((∫ x in (0 : ℝ)..L, eigenfunction L n x * eigenfunction L k x : ℝ) : ℂ) := by
    simp only [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum hi, coeff]
    congr 1; funext x
    simp only [partialSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  have h2 : ∀ k ∈ Finset.range N, coeff L f k *
      ((∫ x in (0 : ℝ)..L, eigenfunction L n x * eigenfunction L k x : ℝ) : ℂ) =
      if n = k then coeff L f k else 0 := fun k _ => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [integral_eigenfunction_mul hL hn hk]; split_ifs <;> simp
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_ite_eq]
  simp

/-- What the first `N` levels miss: `∫ |f - S_N|² = ∫ |f|² - ∑_{n<N} |⟨ψₙ, f⟩|²`. -/
theorem integral_sub_partialSum (hL : 0 < L) (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) (N : ℕ) :
    ∫ x in (0 : ℝ)..L, ‖f x - partialSum L f N x‖ ^ 2 =
      (∫ x in (0 : ℝ)..L, ‖f x‖ ^ 2) - ∑ n ∈ Finset.range N, ‖coeff L f n‖ ^ 2 := by
  have h1 := hasSum_norm_sq_coeff hL (hf.sub (memLp_partialSum (f := f) N))
  have hco : ∀ n, coeff L (f - partialSum L f N) n = if n < N then 0 else coeff L f n := fun n => by
    have : coeff L (f - partialSum L f N) n = coeff L f n - coeff L (partialSum L f N) n := by
      unfold coeff
      rw [← intervalIntegral.integral_sub (intervalIntegrable_eigenfunction_mul hL hf n)
        (intervalIntegrable_eigenfunction_mul hL (memLp_partialSum N) n)]
      congr 1; funext x; simp only [Pi.sub_apply]; ring
    rw [this, coeff_partialSum hL]
    split_ifs <;> simp
  have h2 := hasSum_norm_sq_coeff hL hf
  have h3 : HasSum (fun n => if n < N then ‖coeff L f n‖ ^ 2 else 0)
      (∑ n ∈ Finset.range N, ‖coeff L f n‖ ^ 2) := by
    have : HasSum (fun n => if n < N then ‖coeff L f n‖ ^ 2 else 0)
        (∑ n ∈ Finset.range N, if n < N then ‖coeff L f n‖ ^ 2 else 0) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => by rw [ite_eq_right (by simpa using hn)])
    convert this using 1
    exact Finset.sum_congr rfl fun n hn => by rw [ite_eq_left (Finset.mem_range.mp hn)]
  have h4 := h2.sub h3
  refine h1.unique ?_
  convert h4 using 1
  funext n; rw [hco]; split_ifs <;> simp

/-- **Every state is the sum of its levels**, in mean square:
`∫₀ᴸ |f - ∑_{n<N} ⟨ψₙ, f⟩ ψₙ|² → 0`. -/
theorem tendsto_integral_sub_partialSum (hL : 0 < L)
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) :
    Tendsto (fun N => ∫ x in (0 : ℝ)..L, ‖f x - partialSum L f N x‖ ^ 2) atTop (𝓝 0) := by
  simp_rw [integral_sub_partialSum hL hf]
  have h := (hasSum_norm_sq_coeff hL hf).tendsto_sum_nat.const_sub (∫ x in (0 : ℝ)..L, ‖f x‖ ^ 2)
  rw [sub_self] at h
  exact h

/-! ## C. Symmetric states -/

/-- **A state even about the centre has no even levels.** -/
theorem coeff_eq_zero_of_symmetric (hL : L ≠ 0) (hs : ∀ x, f (L - x) = f x) {n : ℕ}
    (hn : Even n) : coeff L f n = 0 := by
  have h1 : coeff L f n = -coeff L f n := by
    conv_lhs => rw [coeff]
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := L)
      (fun x => (eigenfunction L n x : ℂ) * f x) L
    rw [sub_self, sub_zero] at this
    rw [← this, coeff, ← intervalIntegral.integral_neg]
    congr 1; funext x
    rw [eigenfunction_reflect hL, hs, (Even.add_one hn).neg_one_pow]
    push_cast; ring
  exact self_eq_neg.mp h1

/-- A state odd about the centre has no odd levels. -/
theorem coeff_eq_zero_of_antisymmetric (hL : L ≠ 0) (hs : ∀ x, f (L - x) = -f x) {n : ℕ}
    (hn : Odd n) : coeff L f n = 0 := by
  have h1 : coeff L f n = -coeff L f n := by
    conv_lhs => rw [coeff]
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := L)
      (fun x => (eigenfunction L n x : ℂ) * f x) L
    rw [sub_self, sub_zero] at this
    rw [← this, coeff, ← intervalIntegral.integral_neg]
    congr 1; funext x
    rw [eigenfunction_reflect hL, hs, (Odd.add_one hn).neg_one_pow]
    push_cast; ring
  exact self_eq_neg.mp h1

/-! ## D. Sum rules -/

lemma coeff_ofReal (L : ℝ) (g : ℝ → ℝ) (n : ℕ) :
    coeff L (fun x => (g x : ℂ)) n = ((∫ x in (0 : ℝ)..L, eigenfunction L n x * g x : ℝ) : ℂ) := by
  rw [coeff, ← intervalIntegral.integral_ofReal]; congr 1; funext x; push_cast; ring

/-- **Position sum rule.** `∑ₖ ⟨k|x|n⟩² = ⟨n|x²|n⟩ = L²(1/3 - 1/(2n²π²))`. -/
theorem hasSum_sq_positionElement (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun k => positionElement L k n ^ 2) (L ^ 2 * (1 / 3 - 1 / (2 * n ^ 2 * π ^ 2))) := by
  have hc : Continuous fun x => x * eigenfunction L n x := by fun_prop
  have h := hasSum_norm_sq_coeff hL (memLp_ofReal_continuous hc L)
  rw [← integral_x_sq_eigenfunction hL hn]
  convert h using 1
  · funext k
    rw [coeff_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]; rfl
  · congr 1; funext x
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring

/-- **Momentum sum rule.** `∑ₖ |⟨k|p|n⟩|² = ⟨n|p²|n⟩ = (nπħ/L)²`. -/
theorem hasSum_sq_momentumElement (hL : 0 < L) (ħ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun k => ‖momentumElement ħ L k n‖ ^ 2) ((n * π * ħ / L) ^ 2) := by
  have h := hasSum_norm_sq_coeff hL
    (memLp_ofReal_continuous (continuous_eigenfunctionDeriv (L := L) n) L)
  have h2 := h.mul_left (ħ ^ 2)
  convert h2 using 1
  · funext k
    rw [coeff_ofReal, momentumElement_eq, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul,
      mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; rfl
  · have : ∀ x, ‖((eigenfunctionDeriv L n x : ℝ) : ℂ)‖ ^ 2 = eigenfunctionDeriv L n x ^ 2 :=
      fun x => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [this]
    rw [integral_deriv_sq hL hn]; unfold wavenumber; ring

/-! ## E. Cosines, and the mean energy -/

/-- `f` on `(0, L]`, continued to `[-L, 0)` as an even function. -/
private noncomputable def evenExt (L : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (Ioc 0 L).indicator f x + (Ioc 0 L).indicator f (-x)

private lemma evenExt_of_mem {x : ℝ} (hx : x ∈ Ioc 0 L) : evenExt L f x = f x := by
  have h : -x ∉ Ioc 0 L := fun h => by linarith [h.1, hx.1]
  simp [evenExt, hx, h]

private lemma evenExt_neg (x : ℝ) : evenExt L f (-x) = evenExt L f x := by
  simp [evenExt, add_comm]

private lemma memLp_evenExt (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) :
    MemLp (evenExt L f) 2 volume := by
  have h := (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr hf
  exact h.add (h.comp_measurePreserving (Measure.measurePreserving_neg volume))

/-- The cosine amplitude `∫₀ᴸ √(2/L) cos(nπx/L) f`. -/
noncomputable def cosCoeff (L : ℝ) (f : ℝ → ℂ) (n : ℕ) : ℂ :=
  ∫ x in (0 : ℝ)..L, ((√(2 / L) * cos (wavenumber L n * x) : ℝ) : ℂ) * f x

private lemma norm_sq_fourierCoeffOn_evenExt (hL : 0 < L)
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) (n : ℕ) :
    ‖fourierCoeffOn (show -L < L by linarith) (evenExt L f) n‖ ^ 2 =
      1 / (2 * L) * ‖cosCoeff L f n‖ ^ 2 ∧
    ‖fourierCoeffOn (show -L < L by linarith) (evenExt L f) (-n : ℤ)‖ ^ 2 =
      1 / (2 * L) * ‖cosCoeff L f n‖ ^ 2 := by
  have key : ∀ k : ℤ, fourierCoeffOn (show -L < L by linarith) (evenExt L f) k =
      (1 / (2 * L) : ℝ) * (2 *
        ∫ x in (0 : ℝ)..L, ((cos (k * π / L * x) : ℝ) : ℂ) * f x) := by
    intro k
    have hw : ∀ x : ℝ, (fourier (-k) (x : AddCircle (L - -L)) : ℂ) =
        Complex.exp ((-(k * π / L * x) : ℝ) * Complex.I) := fun x => by
      rw [fourier_coe_apply]; congr 1; push_cast
      have : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      field_simp; ring
    have hint : IntervalIntegrable (fun x : ℝ =>
        Complex.exp ((-(k * π / L * x) : ℝ) * Complex.I) * evenExt L f x) volume (-L) L := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      have h1 : Integrable (evenExt L f) (volume.restrict (Ioc (-L) L)) :=
        ((memLp_evenExt hf).restrict _).integrable one_le_two
      refine h1.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      exact Eventually.of_forall fun x => (Complex.norm_exp_ofReal_mul_I _).le
    rw [fourierCoeffOn_eq_integral]
    simp only [hw, smul_eq_mul]
    rw [integral_fold hL hint, Complex.real_smul, show 1 / (L - -L) = 1 / (2 * L) by ring]
    congr 1
    · rw [← intervalIntegral.integral_const_mul]
      refine integral_congr_uIoo ?_
      intro x hx
      rw [uIoo_of_le hL.le] at hx
      have hx' : x ∈ Ioc 0 L := ⟨hx.1, hx.2.le⟩
      simp only [evenExt_neg, evenExt_of_mem hx']
      rw [show (-(k * π / L * -x) : ℝ) = k * π / L * x by ring, Complex.exp_mul_I,
        Complex.exp_mul_I]
      push_cast
      rw [Complex.cos_neg, Complex.sin_neg]
      ring
  have hc : ∀ k : ℕ, cosCoeff L f k = (√(2 / L) : ℂ) *
      ∫ x in (0 : ℝ)..L, ((cos ((k : ℤ) * π / L * x) : ℝ) : ℂ) * f x := fun k => by
    rw [cosCoeff, ← intervalIntegral.integral_const_mul]
    congr 1; funext x; simp only [wavenumber, Int.cast_natCast]; push_cast; ring
  have hneg : (∫ x in (0 : ℝ)..L, ((cos ((-(n : ℤ) : ℤ) * π / L * x) : ℝ) : ℂ) * f x) =
      ∫ x in (0 : ℝ)..L, ((cos ((n : ℤ) * π / L * x) : ℝ) : ℂ) * f x := by
    have h : ∀ x : ℝ, cos ((-(n : ℤ) : ℤ) * π / L * x) = cos ((n : ℤ) * π / L * x) := fun x => by
      rw [show (((-(n : ℤ) : ℤ) : ℝ) * π / L * x) = -(((n : ℤ) : ℝ) * π / L * x) by
        push_cast; ring, cos_neg]
    simp_rw [h]
  have hsq : √(2 / L) ^ 2 = 2 / L := sq_sqrt (by positivity)
  have hfin : ∀ J : ℂ, ‖((1 / (2 * L) : ℝ) : ℂ) * (2 * J)‖ ^ 2 =
      1 / (2 * L) * ‖(√(2 / L) : ℂ) * J‖ ^ 2 := fun J => by
    simp only [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, hsq,
      Complex.norm_ofNat]
    field_simp
  constructor
  · rw [key, hc]; exact hfin _
  · rw [key, hc, hneg]; exact hfin _

/-- **Parseval for the cosines.** If `∫₀ᴸ f = 0`, then `∑ₙ |∫ √(2/L) cos(nπx/L) f|² = ∫₀ᴸ |f|²`. -/
theorem hasSum_cosCoeff (hL : 0 < L) (hf : MemLp f 2 (volume.restrict (Ioc 0 L)))
    (h0 : ∫ x in (0 : ℝ)..L, f x = 0) :
    HasSum (fun n => ‖cosCoeff L f n‖ ^ 2) (∫ x in (0 : ℝ)..L, ‖f x‖ ^ 2) := by
  have hLL : -L < L := by linarith
  have hP := hasSum_sq_fourierCoeffOn hLL ((memLp_evenExt hf).restrict (Ioc (-L) L))
  have hN := hP.nat_add_neg
  have hc0 : cosCoeff L f 0 = 0 := by
    have : ∀ x, ((√(2 / L) * cos (wavenumber L 0 * x) : ℝ) : ℂ) * f x =
        ((√(2 / L) : ℝ) : ℂ) * f x := fun x => by simp [wavenumber]
    rw [cosCoeff]; simp_rw [this]
    rw [intervalIntegral.integral_const_mul, h0, mul_zero]
  have hz : ‖fourierCoeffOn hLL (evenExt L f) 0‖ ^ 2 = 0 := by
    have := (norm_sq_fourierCoeffOn_evenExt hL hf 0).1
    rw [hc0] at this
    simpa using this
  have hterm : ∀ n : ℕ, ‖fourierCoeffOn hLL (evenExt L f) n‖ ^ 2 +
      ‖fourierCoeffOn hLL (evenExt L f) (-n : ℤ)‖ ^ 2 = 1 / L * ‖cosCoeff L f n‖ ^ 2 := fun n => by
    rw [(norm_sq_fourierCoeffOn_evenExt hL hf n).1, (norm_sq_fourierCoeffOn_evenExt hL hf n).2]
    field_simp; ring
  simp only [hterm] at hN
  rw [hz, add_zero] at hN
  have hI : ∫ x in (-L)..L, ‖evenExt L f x‖ ^ 2 = 2 * ∫ x in (0 : ℝ)..L, ‖f x‖ ^ 2 := by
    have hi : IntervalIntegrable (fun x => ((‖evenExt L f x‖ ^ 2 : ℝ) : ℂ)) volume (-L) L := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hLL.le]
      have h1 := (memLp_evenExt hf).restrict (Ioc (-L) L)
      exact ((memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).mp h1).ofReal
    have h2 := integral_fold hL hi
    rw [intervalIntegral.integral_ofReal] at h2
    have h3 : (∫ x in (0 : ℝ)..L, (((‖evenExt L f x‖ ^ 2 : ℝ) : ℂ) +
        ((‖evenExt L f (-x)‖ ^ 2 : ℝ) : ℂ))) = ∫ x in (0 : ℝ)..L, ((2 * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
      refine integral_congr_uIoo ?_
      intro x hx
      rw [uIoo_of_le hL.le] at hx
      have hx' : x ∈ Ioc 0 L := ⟨hx.1, hx.2.le⟩
      simp only [evenExt_neg, evenExt_of_mem hx']
      push_cast; ring
    rw [h3, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul] at h2
    exact_mod_cast h2
  rw [hI] at hN
  have hM := hN.mul_left L
  convert hM using 1
  · funext n; field_simp
  · rw [smul_eq_mul]; field_simp; ring

/-- Integration by parts for one level: `kₙ ⟨ψₙ, f⟩` is the cosine amplitude of the slope. -/
lemma wavenumber_mul_coeff (hL : 0 < L) {g : ℝ → ℂ} (cf : ContinuousOn f (Icc 0 L))
    (df : ∀ x ∈ Ioo 0 L, HasDerivWithinAt f (g x) (Ioi x) x)
    (hg : IntervalIntegrable g volume 0 L) (h0 : f 0 = 0) (h1 : f L = 0) (n : ℕ) :
    (wavenumber L n : ℂ) * coeff L f n = cosCoeff L g n := by
  set u : ℝ → ℂ := fun x => ((√(2 / L) * cos (wavenumber L n * x) : ℝ) : ℂ) with hu
  set u' : ℝ → ℂ := fun x => ((-(wavenumber L n) * eigenfunction L n x : ℝ) : ℂ) with hu'
  have du : ∀ x, HasDerivAt u (u' x) x := fun x => by
    have h2 := ((hasDerivAt_const_mul' (wavenumber L n) x).cos.const_mul √(2 / L)).ofReal_comp
    refine h2.congr_deriv ?_
    simp only [hu', eigenfunction]; push_cast; ring
  have cu : Continuous u := by fun_prop
  have cu' : Continuous u' := by fun_prop
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    (a := 0) (b := L) (u := u) (v := f) (u' := u') (v' := g) cu.continuousOn
    (by rwa [uIcc_of_le hL.le]) (fun x _ => (du x).hasDerivWithinAt)
    (fun x hx => df x (by rwa [min_eq_left hL.le, max_eq_right hL.le] at hx))
    (cu'.intervalIntegrable _ _) hg
  rw [h0, h1, mul_zero, mul_zero, sub_self, zero_sub] at h
  rw [cosCoeff]
  change _ = ∫ x in (0 : ℝ)..L, u x * g x
  rw [h, coeff, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
  congr 1; funext x; simp only [hu']; push_cast; ring

/-- **Mean energy from the levels and from the slope.** Let `f` be continuous on `[0, L]`, vanish at
both walls, and have the slope `g`, square integrable, to the right of each inner point. Then
`∑ₙ Eₙ |⟨ψₙ, f⟩|² = (ħ²/2m) ∫₀ᴸ |g|²`. -/
theorem hasSum_mean_energy (hL : 0 < L) (ħ m : ℝ) {g : ℝ → ℂ} (cf : ContinuousOn f (Icc 0 L))
    (df : ∀ x ∈ Ioo 0 L, HasDerivWithinAt f (g x) (Ioi x) x)
    (hg : MemLp g 2 (volume.restrict (Ioc 0 L))) (h0 : f 0 = 0) (h1 : f L = 0) :
    HasSum (fun n => energy ħ m L n * ‖coeff L f n‖ ^ 2)
      (ħ ^ 2 / (2 * m) * ∫ x in (0 : ℝ)..L, ‖g x‖ ^ 2) := by
  have ig : IntervalIntegrable g volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
    exact hg.integrable one_le_two
  have hz : ∫ x in (0 : ℝ)..L, g x = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hL.le cf df ig, h0, h1, sub_self]
  have h := (hasSum_cosCoeff hL hg hz).mul_left (ħ ^ 2 / (2 * m))
  refine h.congr_fun fun n => ?_
  rw [← wavenumber_mul_coeff hL cf df ig h0 h1 n, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, energy]
  ring

end PhyslibQuantumMechanics.InfiniteSquareWell
