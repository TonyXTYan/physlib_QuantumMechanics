/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.BraggFringe

/-!
# Contrast bounds for fixed Bragg phase scans

## Overview

The signed observable of a calibrated splitter nearly exchanges the
two input modes up to phases. The real part of the overlap with the ideal
column loses at most half the squared column error. The diagonal biases are small and
their sum is nonnegative because a normalised port has at most
unit weight on the two inputs. These facts constrain the exact fringe.

## Key results

* `contrast_lower` gives at least 99.96 per cent of the ideal harmonic
  magnitude for a single pair. `background_bound` controls the offset.
* `fixed_scan_bounds` bounds the background, singles and the real part
  of the complex coefficient. This form survives integration at fixed
  settings, including inputs with vanishing weight.
* `balanced_scan` gives signed CHSH above `2.826` for equal nonzero
  magnitudes at an optimised phase. `nominal_scan` gives a concrete example.

## Hypotheses

The two calibrated reference pulses have intended phase zero. On each
arm only the phase changes during a scan, with constant calibration
offset. The initial amplitudes refer to `|00⟩` and `|11⟩`, and the
measurement scores all rungs before detector losses.
-/

namespace PhyslibQuantumMechanics.Bragg.BraggPair

open Complex CertifiedPulse PhyslibQuantumMechanics.Bell
open scoped ComplexConjugate InnerProductSpace

noncomputable section

variable (p q : CertifiedPulse 0) (u w : ℂ)

private def bias (j : Fin 2) : ℝ := 1 - 2 * ‖p.negative j‖ ^ 2

private lemma bias_bound (j : Fin 2) : |bias p j| ≤ 0.02 := by
  have hd : ⟪ket j, ideal 0 j⟫_ℂ = 0 := by
    fin_cases j <;> simp [ideal, inner_smul_right, lp.inner_single_left, RCLike.inner_apply]
  have he : ⟪ket j, p.observe (ket j) - ideal 0 j⟫_ℂ = (bias p j : ℂ) := by
    rw [inner_sub_right, hd, sub_zero, observe_matrix, inner_self_eq_norm_sq_to_K, norm_ket,
      RCLike.ofReal_one, one_pow, mul_assoc, Complex.mul_conj', bias]
    push_cast
    rfl
  have h := norm_inner_le_norm (𝕜 := ℂ) (ket j) (p.observe (ket j) - ideal 0 j)
  rw [he, Complex.norm_real, Real.norm_eq_abs, norm_ket, one_mul] at h
  exact h.trans ((p.observe_close j).trans (by norm_num))

private lemma bias_sum : 0 ≤ bias p 0 + bias p 1 := by
  have h := (summable_norm_sq p.port).sum_le_tsum ({0, 1} : Finset ℤ) (fun i _ => sq_nonneg _)
  rw [(hasSum_norm_sq _).tsum_eq, norm_port, one_pow] at h
  have e (j : Fin 2) : ‖p.negative j‖ = ‖p.port (j.val : ℤ)‖ := by
    rw [← inner_ket, ← inner_conj_symm, Complex.norm_conj, ← p.path_zero j,
      p.port_inner (p.path_spec j).1]
    rfl
  simp only [Finset.sum_insert (show (0 : ℤ) ∉ ({1} : Finset ℤ) by decide),
    Finset.sum_singleton] at h
  simp only [bias, e, Fin.val_zero, Fin.val_one, Int.natCast_zero, Int.natCast_one]
  linarith only [h]

private def alignment : ℂ := ⟪ideal 0 0, p.observe (ket 0)⟫_ℂ

private lemma alignment_eq :
    alignment p = 2 * I * p.negative 0 * conj (p.negative 1) := by
  have h : ⟪ket 1, ket 0⟫_ℂ = 0 := by rw [inner_ket]; simp [ket_eq]
  rw [alignment, ideal, ite_eq_left rfl, ph_zero, mul_one, inner_smul_left, conj_I,
    observe_matrix, h]
  ring

private lemma alignment_bounds :
    0.9998 ≤ (alignment p).re ∧ ‖alignment p‖ ≤ 1 ∧ ‖alignment p - 1‖ ≤ 0.02 := by
  have h : ‖ideal 0 0 - p.observe (ket 0)‖ ≤ 0.02 := by
    rw [norm_sub_rev]
    exact (p.observe_close 0).trans (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, norm_ideal,
      LinearIsometryEquiv.norm_map, norm_ket] at hs
    unfold alignment
    linarith only [hs]
  · exact (norm_inner_le_norm _ _).trans_eq (by
      rw [norm_ideal, LinearIsometryEquiv.norm_map, norm_ket, one_mul])
  · have hs := norm_inner_le_norm (𝕜 := ℂ) (ideal 0 0) (ideal 0 0 - p.observe (ket 0))
    rw [inner_sub_right, inner_self_eq_norm_sq_to_K, norm_ideal, RCLike.ofReal_one, one_pow,
      one_mul, norm_sub_rev] at hs
    exact hs.trans h

private lemma coefficient_eq :
    scoreCoefficient p q u w = -2 * (conj u * w) * conj (alignment p * alignment q) := by
  simp only [scoreCoefficient, alignment_eq, map_mul, map_ofNat,
    Complex.conj_I, starRingEnd_self_apply]
  ring_nf
  simp [Complex.I_sq]

/-- The unnormalised harmonic keeps at least 99.96 per cent of the
ideal magnitude for a single pair. Averaging over pairs can introduce
cancellation between different complex coefficients. -/
theorem contrast_lower :
    0.9996 * (2 * ‖u‖ * ‖w‖) ≤ ‖scoreCoefficient p q u w‖ := by
  have hp := (alignment_bounds p).1.trans (Complex.re_le_norm _)
  have hq := (alignment_bounds q).1.trans (Complex.re_le_norm _)
  have h : 0.9996 ≤ ‖alignment p‖ * ‖alignment q‖ :=
    le_trans (by norm_num : (0.9996 : ℝ) ≤ 0.9998 * 0.9998)
      (mul_le_mul hp hq (by norm_num) (norm_nonneg _))
  rw [coefficient_eq, norm_mul, norm_mul, norm_neg, Complex.norm_two,
    Complex.norm_conj, norm_mul, Complex.norm_conj, norm_mul]
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * ‖u‖ * ‖w‖)]

private lemma alignment_pair :
    0.9992 ≤ (alignment p * alignment q).re ∧
    (alignment p * alignment q).re ≤ 1 ∧ |(alignment p * alignment q).im| ≤ 0.04 := by
  obtain ⟨hra, hna, hea⟩ := alignment_bounds p
  obtain ⟨hrb, hnb, heb⟩ := alignment_bounds q
  have hc : ‖(alignment p - 1) * (alignment q - 1)‖ ≤ 0.02 * 0.02 := by
    rw [norm_mul]
    exact mul_le_mul hea heb (norm_nonneg _) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans hc)).1
    rw [show (alignment p - 1) * (alignment q - 1) =
      alignment p * alignment q - alignment p - alignment q + 1 by ring,
      Complex.add_re, Complex.sub_re, Complex.sub_re, Complex.one_re] at h
    linarith only [h, hra, hrb]
  · refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    exact (mul_le_mul hna hnb (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · have h : ‖alignment p * alignment q - 1‖ ≤ 0.04 := by
      rw [show alignment p * alignment q - 1 =
        alignment p * (alignment q - 1) + (alignment p - 1) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      linarith only [mul_le_mul hna heb (norm_nonneg _) zero_le_one, hea]
    simpa only [Complex.sub_im, Complex.one_im, sub_zero] using
      (Complex.abs_im_le_norm _).trans h

/-- The constant part of the joint score is small because both local
diagonal biases enter as a product. -/
theorem background_bound :
    |scoreBackground p q u w| ≤ 0.0004 * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
  have h (j : Fin 2) (z : ℂ) : |‖z‖ ^ 2 * (bias p j * bias q j)| ≤ ‖z‖ ^ 2 * 0.0004 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul (bias_bound p j) (bias_bound q j) (abs_nonneg _) (by norm_num)).trans
        (by norm_num)) (sq_nonneg _)
  have he : scoreBackground p q u w =
      ‖u‖ ^ 2 * (bias p 0 * bias q 0) + ‖w‖ ^ 2 * (bias p 1 * bias q 1) := by
    simp only [scoreBackground, singleScore, bias, norm_mul]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  linarith only [h 0 u, h 1 w]

-- The same squared discrepancy controls imbalance and the quadrature
-- that can couple to an imaginary calibration error.
private lemma mismatch :
    (‖u‖ ^ 2 - ‖w‖ ^ 2) ^ 2 + (2 * (conj u * w).im) ^ 2 + (‖u - w‖ ^ 2) ^ 2 =
      2 * (‖u‖ ^ 2 + ‖w‖ ^ 2) * ‖u - w‖ ^ 2 := by
  have h := Complex.sq_norm_sub_sq_re (conj u * w)
  rw [norm_mul, Complex.norm_conj] at h
  rw [norm_sub_sq (𝕜 := ℂ), RCLike.inner_apply, RCLike.re_to_complex, mul_comm w]
  linear_combination -4 * h

private lemma mismatch_linear {T D x τ : ℝ} (hT : 0 ≤ T) (hD : 0 ≤ D) (hτ : 0 < τ)
    (hx : x ^ 2 ≤ 2 * T * D) : |x| ≤ τ * T + D / (2 * τ) := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  have h : 2 * T * D = 4 * (τ * T) * (D / (2 * τ)) := by field_simp; ring
  rw [h] at hx
  nlinarith only [hx, sq_nonneg (τ * T - D / (2 * τ))]

private lemma single_lower {L : ℝ} (h : |‖u‖ ^ 2 - ‖w‖ ^ 2| ≤ L) :
    -0.02 * L ≤ singleScore p u w := by
  have he : 2 * singleScore p u w =
      (‖u‖ ^ 2 + ‖w‖ ^ 2) * (bias p 0 + bias p 1) +
      (‖u‖ ^ 2 - ‖w‖ ^ 2) * (bias p 0 - bias p 1) := by
    simp only [singleScore, bias, norm_mul]
    ring
  have hd : |bias p 0 - bias p 1| ≤ 0.04 := by
    refine (abs_sub _ _).trans ?_
    linarith only [bias_bound p 0, bias_bound p 1]
  have hm := mul_le_mul h hd (abs_nonneg _) ((abs_nonneg _).trans h)
  rw [← abs_mul] at hm
  linarith only [he, (abs_le.mp hm).1, mul_nonneg
    (show 0 ≤ ‖u‖ ^ 2 + ‖w‖ ^ 2 by positivity) (bias_sum p)]

private lemma coefficient_lower {L : ℝ} (h : |2 * (conj u * w).im| ≤ L) :
    0.9992 * (‖u‖ ^ 2 + ‖w‖ ^ 2) - ‖u - w‖ ^ 2 - 0.04 * L ≤
      -(scoreCoefficient p q u w).re := by
  let A := alignment p * alignment q
  obtain ⟨hl, hu, hi⟩ := alignment_pair p q
  have hm : |2 * (conj u * w).im * A.im| ≤ L * 0.04 := by
    rw [abs_mul]
    exact mul_le_mul h hi (abs_nonneg _) ((abs_nonneg _).trans h)
  have he : -(scoreCoefficient p q u w).re =
      (‖u‖ ^ 2 + ‖w‖ ^ 2 - ‖u - w‖ ^ 2) * A.re + 2 * (conj u * w).im * A.im := by
    rw [coefficient_eq, mul_assoc, ← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_neg,
      Complex.re_ofReal_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      norm_sub_sq (𝕜 := ℂ), RCLike.inner_apply, RCLike.re_to_complex, mul_comm w]
    unfold A
    ring
  rw [he]
  unfold A at *
  linarith only [(abs_le.mp hm).1,
    mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ ‖u‖ ^ 2 + ‖w‖ ^ 2),
    mul_le_mul_of_nonneg_left hu (sq_nonneg ‖u - w‖)]

/-- Lower bounds at a fixed phase convention. The parameter `τ` trades
the cost of total weight against the cost of squared mismatch. These
linear estimates can be integrated before any normalisation. -/
theorem fixed_scan_bounds {τ : ℝ} (hτ : 0 < τ) :
    let T := ‖u‖ ^ 2 + ‖w‖ ^ 2
    let D := ‖u - w‖ ^ 2
    let L := τ * T + D / (2 * τ)
    (-0.0004) * T ≤ scoreBackground p q u w ∧
    -0.02 * L ≤ singleScore p u w ∧ -0.02 * L ≤ singleScore q u w ∧
    0.9992 * T - D - 0.04 * L ≤ -(scoreCoefficient p q u w).re := by
  have h {x : ℝ} (hx : x ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖w‖ ^ 2) * ‖u - w‖ ^ 2) :
      |x| ≤ τ * (‖u‖ ^ 2 + ‖w‖ ^ 2) + ‖u - w‖ ^ 2 / (2 * τ) :=
    mismatch_linear (by positivity) (sq_nonneg _) hτ hx
  have hd := h (x := ‖u‖ ^ 2 - ‖w‖ ^ 2)
    (by linarith only [mismatch u w, sq_nonneg (2 * (conj u * w).im), sq_nonneg (‖u - w‖ ^ 2)])
  have hi := h (x := 2 * (conj u * w).im)
    (by linarith only [mismatch u w, sq_nonneg (‖u‖ ^ 2 - ‖w‖ ^ 2), sq_nonneg (‖u - w‖ ^ 2)])
  exact ⟨by linarith only [(abs_le.mp (background_bound p q u w)).1],
    single_lower p u w hd, single_lower q u w hd, coefficient_lower p q u w hi⟩

/-- Equal input magnitudes suffice for signed CHSH above `2.826` after
optimising Bob's common phase shift. The relative input phase is free.
This is a single pair of ladders before detector inefficiency. -/
theorem balanced_scan (hT : 0 < ‖u‖ ^ 2 + ‖w‖ ^ 2) (heq : ‖u‖ = ‖w‖) (a b : ℝ) :
    ∃ h, 2.826 < bellS (scanCorr p q u w) a (a + Real.pi / 2)
      (b + h) (b + h + Real.pi / 2) := by
  let T := ‖u‖ ^ 2 + ‖w‖ ^ 2
  have hb : -0.0004 ≤ scoreBackground p q u w / T := by
    rw [le_div_iff₀ hT]
    linarith only [(abs_le.mp (background_bound p q u w)).1]
  have hk : 0.9996 ≤ ‖scoreCoefficient p q u w / (T : ℂ)‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hT.le, le_div_iff₀ hT]
    rw [show ‖u‖ ^ 2 + ‖w‖ ^ 2 = 2 * ‖u‖ * ‖w‖ by rw [heq]; ring]
    exact contrast_lower p q u w
  have hs : 1.414 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  obtain ⟨h, hh⟩ := (scan_max p q u w hT a b).1
  refine ⟨h, ?_⟩
  dsimp only at hh
  rw [hh]
  unfold T at hb hk
  linarith only [hb, mul_le_mul hs hk (by norm_num) (by positivity)]

/-- Both reference arms can use the resonant lattice at the nominal drive.
The equal superposition is an explicit nonzero input. -/
theorem nominal_scan :
    let p : CertifiedPulse 0 := CertifiedPulse.lattice (κ := 0) (Ω := 1/50) (φ := 0)
      (by norm_num) (by norm_num)
    ∃ h, 2.826 < bellS (scanCorr p p 1 1) 0 (Real.pi / 2) h (h + Real.pi / 2) := by
  let p : CertifiedPulse 0 := CertifiedPulse.lattice (κ := 0) (Ω := 1/50) (φ := 0)
    (by norm_num) (by norm_num)
  simpa only [zero_add] using balanced_scan p p 1 1 (by norm_num) rfl 0 0

end
end PhyslibQuantumMechanics.Bragg.BraggPair
