/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.IonSideband

/-!
# Spin measurements with the motional mode unobserved

Each carrier rotation acts identically on both motional components of
the state from the sideband sequence. Both ions are measured in the
computational basis. The two vacuum amplitudes interfere. The residual
one-phonon branch enters as a probability because the mode states are
orthogonal. No trial is discarded on account of the phonon.

`probability` gives all four probabilities for arbitrary local axes.
For equatorial analysers both marginals are fair even when the phonon
transfer is incomplete. The contrast then determines the entire table.
-/

namespace PhyslibQuantumMechanics.IonBell

open Circuit Real Matrix Bragg
open scoped Kronecker ComplexConjugate

noncomputable section

/-- Sum the joint spin and motion probabilities over the two phonon numbers. -/
def traceMode (U V : Gate) (p : Packet) (a b : Bool) : ℝ :=
  ∑ n, Bell.outProb U V (p n) (index a) (index b)

/-- The three populations contribute separately, but only amplitudes in
the same motional state contribute to the cross term. -/
theorem trace_packet (U V : Gate) (u v w : ℝ) (a b : Bool) :
    traceMode U V (packet u v w) a b =
      u ^ 2 * (row U a).d₀ * (row V b).d₀ +
      v ^ 2 * (row U a).d₁ * (row V b).d₁ +
      w ^ 2 * (row U a).d₁ * (row V b).d₀ +
      2 * u * v * ((row U a).cross * (row V b).cross).re := by
  let i := index a
  let j := index b
  have h : traceMode U V (packet u v w) a b =
      Complex.normSq ((u : ℂ) * (U i 0 * V j 0) + v * (U i 1 * V j 1)) +
      Complex.normSq ((w : ℂ) * (U i 1 * V j 0)) := by
    simp [traceMode, Bell.outProb, packet, mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, kroneckerMap_apply, i, j, mul_comm]
  have e : (u : ℂ) * (U i 0 * V j 0) * conj ((v : ℂ) * (U i 1 * V j 1)) =
      (↑(u * v) : ℂ) * ((row U a).cross * (row V b).cross) := by
    simp [Circuit.row, i, j]
    ring
  rw [h, Complex.normSq_add, e, Complex.re_ofReal_mul]
  simp only [Circuit.row, Complex.normSq_mul, Complex.normSq_ofReal, i, j]
  ring

/-- Interference visibility with its sign, set by the two pulse areas. -/
def contrast (θ φ : ℝ) : ℝ := sin (2 * θ) * sin φ

/-- Longitudinal correlation. A residual phonon marks opposite spin bits. -/
def longitudinal (θ φ : ℝ) : ℝ := 1 - 2 * (sin θ * cos φ) ^ 2

/-- Alice's axis has polar angle α and azimuth p, Bob's angles are β and q. -/
def prob (θ φ α p β q : ℝ) (a b : Bool) : ℝ :=
  traceMode (analyser α p) (analyser β q) (state θ φ) a b

/-- The reduced spin law includes biased marginals along Z, and the
transverse correlations have opposite signs along X and Y. -/
theorem probability (θ φ α p β q : ℝ) (a b : Bool) :
    prob θ φ α p β q a b =
      (1 + sign a * cos α * (2 * cos θ ^ 2 - 1) +
        sign b * cos β * (1 - 2 * (sin θ * sin φ) ^ 2) +
        sign a * sign b * (longitudinal θ φ * cos α * cos β +
          contrast θ φ * sin α * sin β * cos (p + q))) / 4 := by
  rw [prob, state, trace_packet, row_analyser, row_analyser]
  dsimp only
  rw [mul_mul_mul_comm _ (ph p), ← ph_add, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul, ph_re, contrast, longitudinal, sin_two_mul]
  linear_combination (
    (1 - sign a * cos α + sign b * cos β + sign a * sign b * cos α * cos β) / 4) * weights θ φ

/-- Equatorial measurements retain exactly the transverse fringe. -/
theorem equator (θ φ p q : ℝ) (a b : Bool) :
    prob θ φ (π / 2) p (π / 2) q a b =
      (1 + sign a * sign b * (contrast θ φ * cos (p + q))) / 4 := by
  simp [probability]

theorem contrast_bound (θ φ : ℝ) : |contrast θ φ| ≤ 1 := by
  rw [contrast, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans (abs_sin_le_one _)

end
end PhyslibQuantumMechanics.IonBell
