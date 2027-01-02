/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.Circuit
import PhyslibQuantumMechanics.Nonlocality.SpinTensor

/-!
# CHSH with a partially coherent pair and deterministic trials

A fraction w of trials gives fair singles and a correlation tensor
diag(v, −v, 1). On all other trials both stations return +1. The
weight and the signed coherence are common to all settings. Every
trial enters the probabilities, marginals and scores.

The pair correlations agree with those of a suitable pure state.
This lets us use the exact pure-state bound even though the singles
of the two states generally differ. Opposite tilts through arctan v
attain the bound after the deterministic trials are included.
-/

namespace PhyslibQuantumMechanics.Activation

open Real Matrix InnerProductSpace
open TwoQubit

noncomputable section

/-- Correlation in the sector carrying the two logical qubits. -/
def fringe (v θ φ η ψ : ℝ) : ℝ :=
  cos θ * cos η + v * sin θ * sin η * cos (φ + ψ)

/-- A conditional distribution within the logical sector. -/
def middle (v θ φ η ψ : ℝ) (a b : Bool) : ℝ :=
  (1 + Circuit.sign a * Circuit.sign b * fringe v θ φ η ψ) / 4

/-- Deterministic record (+1,+1). -/
def fixed (a b : Bool) : ℝ := if a = false ∧ b = false then 1 else 0

/-- Alice and Bob choose polar and azimuthal angles independently.
The two terms are unnormalised probabilities on disjoint sectors. -/
def table (w v : ℝ) (θ φ η ψ : Bool → ℝ) : Fine.Table := fun x y a b =>
  (1 - w) * fixed a b + w * middle v (θ x) (φ x) (η y) (ψ y) a b

/-- The logical sector gives every circuit probability at full coherence. -/
theorem middle_ideal (x y a b : Bool) :
    middle 1 (Circuit.alice x) 0 (Circuit.bob y) 0 a b = Circuit.ideal x y a b := by
  rw [Circuit.ideal, Circuit.probability]
  simp only [middle, fringe, one_mul]

private theorem middle_nonneg {v : ℝ} (hv : |v| ≤ 1) (θ φ η ψ : ℝ) (a b : Bool) :
    0 ≤ middle v θ φ η ψ a b := by
  have pos (t : ℝ) :
      0 ≤ Bell.outProb (Circuit.analyser t φ) (Circuit.analyser η ψ) Circuit.prepared
        (Circuit.index a) (Circuit.index b) := Complex.normSq_nonneg _
  obtain ⟨hl,hu⟩ := abs_le.mp hv
  have h := add_nonneg (mul_nonneg (show 0 ≤ (1 + v) / 2 by linarith) (pos θ))
    (mul_nonneg (show 0 ≤ (1 - v) / 2 by linarith) (pos (-θ)))
  rw [Circuit.probability, Circuit.probability, cos_neg, sin_neg] at h
  unfold middle fringe
  linarith only [h]

theorem valid {w v : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1) (hv : |v| ≤ 1) (θ φ η ψ : Bool → ℝ) :
    Fine.Valid (table w v θ φ η ψ) := by
  constructor
  · intro x y a b
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hw.2) (by unfold fixed; split <;> norm_num))
      (mul_nonneg hw.1 (middle_nonneg hv ..))
  · intro x y
    simp [table, fixed, middle, Circuit.sign]
    ring

/-- The deterministic trials bias each output in exactly the same way. -/
theorem marginals (w v : ℝ) (θ φ η ψ : Bool → ℝ) (x y a : Bool) :
    (∑ b, table w v θ φ η ψ x y a b) = (if a then w / 2 else 1 - w / 2) ∧
    (∑ b, table w v θ φ η ψ x y b a) = (if a then w / 2 else 1 - w / 2) := by
  cases a <;> simp [table, fixed, middle, Circuit.sign] <;>
    ring

theorem noSignalling (w v : ℝ) (θ φ η ψ : Bool → ℝ) :
    Fine.NoSignalling (table w v θ φ η ψ) := by
  constructor
  · intro x y z a
    rw [(marginals ..).1, (marginals ..).1]
  · intro x z y b
    rw [(marginals ..).2, (marginals ..).2]

theorem corr (w v : ℝ) (θ φ η ψ : Bool → ℝ) (x y : Bool) :
    Fine.corr (table w v θ φ η ψ) x y =
      1 - w + w * fringe v (θ x) (φ x) (η y) (ψ y) := by
  simp [Fine.corr, table, fixed, middle, Circuit.sign]
  ring

private def auxiliary (t : ℝ) : Ket where
  C := !![↑(cos t), 0; 0, ↑(sin t)]
  unit := by
    simp only [trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
    apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    nlinarith [cos_sq_add_sin_sq t]

private theorem tangle (t : ℝ) : (auxiliary t).tangle = sin (2 * t) ^ 2 := by
  simp [Ket.tangle, auxiliary, det_fin_two, Complex.normSq_mul, Complex.normSq_ofReal,
    -Complex.ofReal_cos, -Complex.ofReal_sin, sin_two_mul]
  ring

private theorem auxiliary_tensor (t : ℝ) (b : Axis) :
    tensor (auxiliary t).state b = !₂[sin (2*t) * b 0, -sin (2*t) * b 1, b 2] := by
  rw [Ket.tensor_apply]
  ext i
  fin_cases i <;> simp only [arrow, Ket.steer, Matrix.mul_apply, Fin.sum_univ_two,
    transpose_apply, conjTranspose_apply] <;> simp [auxiliary, pauli_apply, SpinHalf.axisMatrix, sin_two_mul, -Complex.ofReal_cos,
    -Complex.ofReal_sin] <;> try ring1
  linear_combination b 2 * cos_sq_add_sin_sq t

private theorem fringe_eq (t θ φ η ψ : ℝ) :
    fringe (sin (2*t)) θ φ η ψ =
      ⟪SpinBell.axis θ φ, tensor (auxiliary t).state (SpinBell.axis η ψ)⟫_ℝ := by
  rw [auxiliary_tensor, EuclideanSpace.inner_eq_star_dotProduct]
  simp [fringe, SpinBell.axis, dotProduct, Fin.sum_univ_three, cos_add]
  ring

/-- Sharp upper bound for every facet, with arbitrary polar angles and azimuths. -/
theorem score_le {w v : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1) (hv : |v| ≤ 1)
    (θ φ η ψ : Bool → ℝ) (x y : Bool) :
    |Fine.score (table w v θ φ η ψ) x y| ≤ 2 * (1 - w) + 2 * w * √(1 + v ^ 2) := by
  let t := arcsin v / 2
  have ht : sin (2 * t) = v := by
    rw [show 2 * t = arcsin v by unfold t; ring]
    exact sin_arcsin (abs_le.mp hv).1 (abs_le.mp hv).2
  let T := tensor (auxiliary t).state
  let S := score T (SpinBell.axis (θ x) (φ x)) (SpinBell.axis (θ (!x)) (φ (!x)))
    (SpinBell.axis (η y) (ψ y)) (SpinBell.axis (η (!y)) (ψ (!y)))
  have hs : |S| ∈ scores T :=
    ⟨_, _, _, _, SpinBell.axis_unit .., SpinBell.axis_unit ..,
      SpinBell.axis_unit .., SpinBell.axis_unit .., rfl⟩
  have h := (auxiliary t).maximum.2 hs
  rw [tangle, ht] at h
  have e : Fine.score (table w v θ φ η ψ) x y = 2 * (1 - w) + w * S := by
    simp only [Fine.score, corr, ← ht, fringe_eq, S, T, score]
    ring
  rw [e]
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr hw.2)),
    abs_mul, abs_of_nonneg hw.1]
  linarith only [mul_le_mul_of_nonneg_left h hw.1]

/-- The two polar angles on Bob's side. -/
def tilt (v : ℝ) (y : Bool) : ℝ := if y then -arctan v else arctan v

/-- A concrete choice of angles attains the bound, even at zero coherence. -/
theorem tuned_score (w v : ℝ) :
    Fine.score (table w v Circuit.alice 0 (tilt v) 0) false false =
      2 * (1 - w) + 2 * w * √(1 + v ^ 2) := by
  have h : cos (arctan v) + v * sin (arctan v) = √(1 + v ^ 2) := by
    rw [cos_arctan, sin_arctan]
    field_simp
    nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ 1 + v ^ 2)]
  rw [← h]
  simp [Fine.score, corr, Circuit.alice, tilt, fringe]
  ring

/-- If either the weight or the coherence vanishes, every choice of
the four axes admits a common local model for the sixteen probabilities. -/
theorem local_of_zero {w v : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1) (hv : |v| ≤ 1)
    (h : w * v = 0) (θ φ η ψ : Bool → ℝ) : table w v θ φ η ψ ∈ Fine.localPolytope := by
  refine Fine.mem_localPolytope_iff.mpr
    ⟨valid hw hv .., noSignalling .., fun x y => (score_le hw hv θ φ η ψ x y).trans ?_⟩
  rcases mul_eq_zero.mp h with rfl | rfl <;> norm_num; linarith

/-- Conversely, nonzero weighted coherence gives a strict violation. -/
theorem tuned_violation_iff {w v : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1) :
    2 < Fine.score (table w v Circuit.alice 0 (tilt v) 0) false false ↔ w * v ≠ 0 := by
  rw [tuned_score]
  constructor
  · intro h hz
    rcases mul_eq_zero.mp hz with rfl | rfl <;> norm_num at h; linarith
  · intro h
    have hp := hw.1.lt_of_ne (left_ne_zero_of_mul h).symm
    have hs : 1 < √(1 + v ^ 2) := (Real.lt_sqrt (by norm_num)).mpr
      (by nlinarith [sq_pos_of_ne_zero (right_ne_zero_of_mul h)])
    nlinarith only [mul_pos hp (sub_pos.mpr hs)]

end
end PhyslibQuantumMechanics.Activation
