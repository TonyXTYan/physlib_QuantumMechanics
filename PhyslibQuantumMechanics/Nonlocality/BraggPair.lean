/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.BraggObservation
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# Two Bragg observations on an entangled pair

## Overview

A local pulse and a score for every momentum rung give a binary measurement.
Acting on the first or second atom gives a vector in a common complex inner
product space for all phase choices. The real inner product of these vectors
is the unnormalised correlation. Each vector has the norm of the input. No
atom is discarded for leaving the two central rungs.

## Key results

* `norm_left_sub_idealLeft_le` and `norm_right_sub_idealRight_le` bound the
  change of each vector by `0.0199` times the input norm.
* `inner_input_left`, `inner_input_right` and `inner_left_right` give the
  actual single and joint scores from the transition amplitudes to rung one.
* `inner_idealLeft_idealRight` gives the ideal joint score for arbitrary
  complex weights. The ideal single scores vanish.
* `outcome_nonneg` and `outcome_scores` show that the four joint weights
  are nonnegative, sum to the initial weight and reproduce the scores.

## Hypotheses

The distinguishable atoms start in `u|00⟩ + w|11⟩`. All formulas retain
the factor `T = |u|² + |w|²`. Divide by `T` for probabilities when `T > 0`.
Each setting uses its own `CertifiedPulse` on one atom. There is no
interaction during the pulses. A detected atom scores `-1` on rung one and
`+1` everywhere else. The result concerns the pulse and readout before
detector losses. Preparing and assigning the paired modes to the two local
momentum ladders are assumptions.
-/

namespace PhyslibQuantumMechanics.Bragg.BraggPair

open Complex CertifiedPulse
open scoped ComplexConjugate InnerProductSpace TensorProduct

noncomputable section

/-- Both local momentum ladders in one complex inner product space. -/
abbrev Space := Ladder ⊗[ℂ] Ladder

variable {α β : ℝ}

private def columns (f : Fin 2 → Ladder) (u w : ℂ) : Space :=
  (u • f 0) ⊗ₜ[ℂ] ket 0 + (w • f 1) ⊗ₜ[ℂ] ket 1

/-- The incident pair `u|00⟩ + w|11⟩`, without a normalisation factor. -/
def input (u w : ℂ) : Space := columns ket u w

/-- Apply the signed observable to the first atom alone. -/
def left (p : CertifiedPulse α) (u w : ℂ) : Space :=
  columns (fun j => p.observe (ket j)) u w

/-- Apply the signed observable to the second atom alone. -/
def right (q : CertifiedPulse β) (u w : ℂ) : Space :=
  TensorProduct.comm ℂ Ladder Ladder (left q u w)

/-- The first atom with an ideal splitter. -/
def idealLeft (α : ℝ) (u w : ℂ) : Space := columns (ideal α) u w

/-- The second atom with an ideal splitter. -/
def idealRight (β : ℝ) (u w : ℂ) : Space :=
  TensorProduct.comm ℂ Ladder Ladder (idealLeft β u w)

/-- Weight times the mean local score. The negative port is rung one. -/
def singleScore (p : CertifiedPulse α) (u w : ℂ) : ℝ :=
  ‖u‖ ^ 2 + ‖w‖ ^ 2 - 2 * (‖u * p.negative 0‖ ^ 2 + ‖w * p.negative 1‖ ^ 2)

/-- Weight times the mean product of scores, obtained by expanding the product
of `1 - 2·indicator(negative port)` for the two atoms. -/
def jointScore (p : CertifiedPulse α) (q : CertifiedPulse β) (u w : ℂ) : ℝ :=
  singleScore p u w + singleScore q u w - (‖u‖ ^ 2 + ‖w‖ ^ 2) +
    4 * ‖u * p.negative 0 * q.negative 0 + w * p.negative 1 * q.negative 1‖ ^ 2

variable (p : CertifiedPulse α) (q : CertifiedPulse β) (u w : ℂ)

private lemma ket01 : ⟪ket 0, ket 1⟫_ℂ = 0 := by
  rw [inner_ket]
  simp [ket_eq]

private lemma ket10 : ⟪ket 1, ket 0⟫_ℂ = 0 := by
  rw [← inner_conj_symm, ket01]
  simp

private lemma ket_self (j : Fin 2) : ⟪ket j, ket j⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, norm_ket, RCLike.ofReal_one, one_pow]

private lemma norm_columns_sq (f : Fin 2 → Ladder) :
    ‖columns f u w‖ ^ 2 = ‖u‖ ^ 2 * ‖f 0‖ ^ 2 + ‖w‖ ^ 2 * ‖f 1‖ ^ 2 := by
  rw [columns, norm_add_sq (𝕜 := ℂ), TensorProduct.inner_tmul, ket01]
  simp +instances only [norm_smul, TensorProduct.norm_tmul, norm_ket, mul_one, mul_zero,
    RCLike.zero_re, add_zero, mul_pow]

private lemma norm_columns (f : Fin 2 → Ladder) (h : ∀ j, ‖f j‖ = 1) :
    ‖columns f u w‖ = Real.sqrt (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (columns f u w)), norm_columns_sq, h, h]
  simp

/-- The squared norm of the pair is the sum of the two incident weights. -/
theorem norm_input : ‖input u w‖ = Real.sqrt (‖u‖ ^ 2 + ‖w‖ ^ 2) :=
  norm_columns u w ket norm_ket

/-- The first local observation preserves the norm of the full pair. -/
theorem norm_left : ‖left p u w‖ = Real.sqrt (‖u‖ ^ 2 + ‖w‖ ^ 2) :=
  norm_columns u w _ (fun j => (p.observe.norm_map _).trans (norm_ket j))

/-- The second local observation preserves the norm of the full pair. -/
theorem norm_right : ‖right q u w‖ = Real.sqrt (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
  rw [right, TensorProduct.norm_comm, norm_left]

/-- The ideal first observable preserves the pair norm. -/
theorem norm_idealLeft (a : ℝ) (u w : ℂ) :
    ‖idealLeft a u w‖ = Real.sqrt (‖u‖ ^ 2 + ‖w‖ ^ 2) :=
  norm_columns u w _ (norm_ideal a)

/-- The ideal second observable preserves the pair norm. -/
theorem norm_idealRight (b : ℝ) (u w : ℂ) :
    ‖idealRight b u w‖ = Real.sqrt (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
  rw [idealRight, TensorProduct.norm_comm, norm_idealLeft]

/-- Applying the signed first observable costs at most twice the pulse error
times the norm of the entire pair. -/
theorem norm_left_sub_idealLeft_le :
    ‖left p u w - idealLeft α u w‖ ≤ 0.0199 * Real.sqrt (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
  have e : left p u w - idealLeft α u w =
      columns (fun j => p.observe (ket j) - ideal α j) u w := by
    simp only [left, idealLeft, columns, TensorProduct.sub_tmul, smul_sub]
    abel
  rw [e, ← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_columns_sq,
    mul_pow (0.0199 : ℝ), Real.sq_sqrt (by positivity)]
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (p.observe_close 0) 2)
      (sq_nonneg ‖u‖))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (p.observe_close 1) 2)
      (sq_nonneg ‖w‖))).trans_eq (by ring)

/-- The same change bound for the second atom. -/
theorem norm_right_sub_idealRight_le :
    ‖right q u w - idealRight β u w‖ ≤ 0.0199 * Real.sqrt (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
  rw [right, idealRight, ← map_sub, TensorProduct.norm_comm]
  exact norm_left_sub_idealLeft_le q u w

/-- Matrix entries of the signed observable between the two input modes.
The negative-port amplitudes come from the entire ladder. -/
lemma observe_matrix (i j : Fin 2) :
    ⟪ket i, p.observe (ket j)⟫_ℂ = ⟪ket i, ket j⟫_ℂ - 2 * p.negative j * conj (p.negative i) := by
  have h : ⟪ket i, p.port⟫_ℂ = conj (p.negative i) := by
    rw [← inner_conj_symm, ← p.path_zero i, p.port_inner (p.path_spec i).1]
    rfl
  rw [observe_ket, inner_sub_right, inner_smul_right, h]

private lemma observe_matrix' (i j : Fin 2) :
    ⟪p.observe (ket i), ket j⟫_ℂ = ⟪ket i, ket j⟫_ℂ - 2 * conj (p.negative i) * p.negative j := by
  rw [← inner_conj_symm, observe_matrix, map_sub, map_mul, map_mul, map_ofNat,
    starRingEnd_self_apply, inner_conj_symm]

private lemma inner_input_columns (f : Fin 2 → Ladder) :
    ⟪input u w, columns f u w⟫_ℂ = conj u * (u * ⟪ket 0, f 0⟫_ℂ) +
      conj w * (w * ⟪ket 1, f 1⟫_ℂ) := by
  simp +instances only [input, columns, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, TensorProduct.inner_tmul, ket01, ket10, ket_self, mul_one,
    mul_zero, zero_add, add_zero]
  ring

private lemma swap_input (x : Space) :
    ⟪input u w, TensorProduct.comm ℂ Ladder Ladder x⟫_ℂ = ⟪input u w, x⟫_ℂ := by
  have h : TensorProduct.comm ℂ Ladder Ladder (input u w) = input u w := by
    simp only [input, columns, map_add, TensorProduct.comm_tmul, TensorProduct.smul_tmul]
  conv => lhs; lhs; rw [← h]
  rw [TensorProduct.inner_comm_comm]

/-- The inner product with the input gives the first local score. -/
theorem inner_input_left : (⟪input u w, left p u w⟫_ℂ).re = singleScore p u w := by
  suffices ⟪input u w, left p u w⟫_ℂ = (singleScore p u w : ℂ) by rw [this, Complex.ofReal_re]
  rw [left, inner_input_columns, observe_matrix, observe_matrix, ket_self, ket_self, singleScore]
  push_cast
  simp only [← Complex.conj_mul', map_mul]
  ring

/-- The inner product with the input gives the second local score. -/
theorem inner_input_right : (⟪input u w, right q u w⟫_ℂ).re = singleScore q u w := by
  rw [right, swap_input, inner_input_left]

/-- The ideal first measurement is unbiased for any incident amplitudes. -/
theorem inner_input_idealLeft (a : ℝ) (u w : ℂ) :
    (⟪input u w, idealLeft a u w⟫_ℂ).re = 0 := by
  rw [idealLeft, inner_input_columns]
  simp only [ideal, ite_true, one_ne_zero, ite_false, inner_smul_right, ket01, ket10,
    mul_zero, zero_add, Complex.zero_re]

/-- The ideal second measurement is unbiased for any incident amplitudes. -/
theorem inner_input_idealRight (b : ℝ) (u w : ℂ) :
    (⟪input u w, idealRight b u w⟫_ℂ).re = 0 := by
  rw [idealRight, swap_input, inner_input_idealLeft]

private lemma inner_columns_flip (f g : Fin 2 → Ladder) :
    ⟪columns f u w, TensorProduct.comm ℂ Ladder Ladder (columns g u w)⟫_ℂ =
      conj u * ⟪f 0, ket 0⟫_ℂ * (u * ⟪ket 0, g 0⟫_ℂ) +
      conj w * ⟪f 1, ket 0⟫_ℂ * (u * ⟪ket 1, g 0⟫_ℂ) +
      (conj u * ⟪f 0, ket 1⟫_ℂ * (w * ⟪ket 0, g 1⟫_ℂ) +
      conj w * ⟪f 1, ket 1⟫_ℂ * (w * ⟪ket 1, g 1⟫_ℂ)) := by
  simp only [columns, map_add, TensorProduct.comm_tmul, inner_add_left, inner_add_right,
    TensorProduct.inner_tmul, inner_smul_left, inner_smul_right]

/-- The measured correlation comes from the two negative-port amplitudes on each
side. Every other rung contributes with positive sign. -/
theorem inner_left_right : (⟪left p u w, right q u w⟫_ℂ).re = jointScore p q u w := by
  suffices ⟪left p u w, right q u w⟫_ℂ = (jointScore p q u w : ℂ) by rw [this, Complex.ofReal_re]
  rw [right, left, left, inner_columns_flip]
  simp only [observe_matrix', observe_matrix, ket01, ket10, ket_self, jointScore, singleScore]
  push_cast
  simp only [← Complex.conj_mul', map_add, map_mul]
  ring

/-- The ideal correlation retains the phase of the incoming pair. -/
theorem inner_idealLeft_idealRight (a b : ℝ) (u w : ℂ) :
    (⟪idealLeft a u w, idealRight b u w⟫_ℂ).re = -(conj u * w * ph (-(a + b))).re * 2 := by
  let z := conj u * w * ph (-(a + b))
  have h : ⟪idealLeft a u w, idealRight b u w⟫_ℂ = -(z + conj z) := by
    rw [idealRight, idealLeft, idealLeft, inner_columns_flip]
    simp only [ideal, ite_true, one_ne_zero, ite_false, inner_smul_right, inner_smul_left,
      ket01, ket10, ket_self, mul_zero, mul_one, zero_add, add_zero, z,
      neg_add, ph_add, map_neg, map_mul, starRingEnd_self_apply, conj_ph, conj_I, neg_neg]
    ring_nf
    simp [I_sq, sub_eq_add_neg]
  rw [h, Complex.neg_re, Complex.add_re, Complex.conj_re]
  unfold z
  ring

/-- The signed observable on the first factor of the full two-atom space. -/
def alice (p : CertifiedPulse α) : Space →ₗᵢ[ℂ] Space :=
  p.observe.toLinearIsometry.rTensor Ladder

/-- The signed observable on the second factor of the full two-atom space. -/
def bob (q : CertifiedPulse β) : Space →ₗᵢ[ℂ] Space :=
  q.observe.toLinearIsometry.lTensor Ladder

/-- The first observation leaves the second factor unchanged. -/
lemma alice_tmul (x y : Ladder) :
    alice p (x ⊗ₜ[ℂ] y) = p.observe x ⊗ₜ[ℂ] y := by
  simp [alice]

/-- The second observation leaves the first factor unchanged. -/
lemma bob_tmul (x y : Ladder) :
    bob q (x ⊗ₜ[ℂ] y) = x ⊗ₜ[ℂ] q.observe y := by
  simp [bob]

/-- The first tensor factor gives the first observation vector for the incident pair. -/
lemma alice_input : alice p (input u w) = left p u w := by
  simp only [input, left, columns, map_add, alice_tmul, map_smul]

/-- The second tensor factor gives the second observation vector for the incident pair. -/
lemma bob_input : bob q (input u w) = right q u w := by
  simp only [input, right, left, columns, map_add, bob_tmul, map_smul, TensorProduct.comm_tmul,
    TensorProduct.smul_tmul]

/-- Applying the first sign operator twice gives the original state. -/
lemma alice_involutive (x : Space) : alice p (alice p x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul x y => simp only [alice_tmul, observe, Submodule.reflection_reflection]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The two sign operators commute because they act on different atoms. -/
lemma alice_bob_commute (x : Space) : alice p (bob q x) = bob q (alice p x) := by
  induction x using TensorProduct.inductionOn with
  | tmul x y => rw [alice_tmul, bob_tmul, alice_tmul, bob_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

private lemma inner_bound (x : Space) : |(⟪x, bob q x⟫_ℂ).re| ≤ ‖x‖ ^ 2 := by
  refine ((Complex.abs_re_le_norm ⟪x, bob q x⟫_ℂ).trans (norm_inner_le_norm x (bob q x))).trans_eq ?_
  rw [LinearIsometry.norm_map, sq]

/-- Both rows of the two-outcome table are nonnegative. For the first row,
the two weights are `(T + A ± (B + C))/4`, where `A, B` are the single scores
and `C` is the joint score. The second row uses `T - A` and `B - C`. -/
theorem score_rows :
    |singleScore q u w + jointScore p q u w| ≤ ‖u‖ ^ 2 + ‖w‖ ^ 2 + singleScore p u w ∧
    |singleScore q u w - jointScore p q u w| ≤ ‖u‖ ^ 2 + ‖w‖ ^ 2 - singleScore p u w := by
  let x := input u w
  let y := left p u w
  have h : bob q y = alice p (bob q x) := by
    rw [alice_bob_commute, alice_input]
  have hxy : ⟪x, bob q y⟫_ℂ = ⟪y, bob q x⟫_ℂ := by
    rw [h, ← (alice p).inner_map_map x (alice p (bob q x)), alice_involutive]
    rw [show alice p x = y from alice_input p u w]
  have hyy : ⟪y, bob q y⟫_ℂ = ⟪x, bob q x⟫_ℂ := by
    rw [h, show y = alice p x from (alice_input p u w).symm, LinearIsometry.inner_map_map]
  have plus := inner_bound q (x + y)
  have minus := inner_bound q (x - y)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hxy, hyy,
    norm_add_sq (𝕜 := ℂ)] at plus
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hxy, hyy,
    norm_sub_sq (𝕜 := ℂ)] at minus
  have hs : RCLike.re ⟪x, y⟫_ℂ = singleScore p u w := inner_input_left p u w
  simp only [hs, x, y, bob_input, Complex.add_re, Complex.sub_re, inner_input_right,
    inner_left_right, norm_input, norm_left, Real.sq_sqrt (show 0 ≤ ‖u‖ ^ 2 + ‖w‖ ^ 2 by positivity), abs_le] at plus minus
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- Weights for the two local scores. Index zero represents `+1` and index one
represents `-1`. The table sums to the initial pair weight. -/
def outcome (p : CertifiedPulse α) (q : CertifiedPulse β) (u w : ℂ) (i j : Fin 2) : ℝ :=
  let T := ‖u‖ ^ 2 + ‖w‖ ^ 2
  let A := singleScore p u w
  let B := singleScore q u w
  let C := jointScore p q u w
  if i = 0 then
    if j = 0 then (T + A + (B + C)) / 4 else (T + A - (B + C)) / 4
  else
    if j = 0 then (T - A + (B - C)) / 4 else (T - A - (B - C)) / 4

/-- Every joint weight is nonnegative, including the cases with a single
negative outcome. -/
theorem outcome_nonneg (i j : Fin 2) : 0 ≤ outcome p q u w i j := by
  obtain ⟨hp, hm⟩ := score_rows p q u w
  rw [abs_le] at hp hm
  unfold outcome
  split_ifs <;> linarith

/-- The joint weights reproduce the two single scores and their correlation
without conditioning on the output ports. -/
theorem outcome_scores :
    let r := outcome p q u w
    r 0 0 + r 0 1 + r 1 0 + r 1 1 = ‖u‖ ^ 2 + ‖w‖ ^ 2 ∧
    r 0 0 + r 0 1 - r 1 0 - r 1 1 = singleScore p u w ∧
    r 0 0 - r 0 1 + r 1 0 - r 1 1 = singleScore q u w ∧
    r 0 0 - r 0 1 - r 1 0 + r 1 1 = jointScore p q u w := by
  simp only [outcome, ite_true, one_ne_zero, ite_false]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- The weight at `(-1,-1)` is the squared modulus of the coherent transition
amplitude to rung one on both sides. -/
theorem outcome_both_negative :
    outcome p q u w 1 1 =
      ‖u * p.negative 0 * q.negative 0 + w * p.negative 1 * q.negative 1‖ ^ 2 := by
  simp only [outcome, jointScore, one_ne_zero, ite_false]
  ring

end
end PhyslibQuantumMechanics.Bragg.BraggPair
