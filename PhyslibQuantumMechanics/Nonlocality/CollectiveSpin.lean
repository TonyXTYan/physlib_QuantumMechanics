/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.Collective

/-!
# A collective-spin witness from two-body correlations

Use the same two axes cX ± sZ at each site. In units of Pauli signs
the second moment of the Z sum includes one self term per particle.
The Bell expression cancels the XX and mixed terms exactly.

For fixed particle count and a common ordered-pair marginal,
`pair_score` gives the reduction directly from the two-qubit Born tables.
Normalisation of the axes is required to interpret the tables as
probabilities. The algebraic identities also hold off the unit circle.
-/

namespace PhyslibQuantumMechanics.Collective

open TwoQubit

noncomputable section

/-- Collective form of the score. X and Z are the means of the sums of
Pauli signs, ZZ the second moment of the Z sum, including the diagonal. -/
def witness (N X Z ZZ c s : ℝ) : ℝ :=
  2 * (N - c * X - s * Z + s ^ 2 * (ZZ - N))

/-- The two signs in a pair can be measured along different axes.
Here u and v are their signed Z coefficients. The final four arguments
are sums over ordered distinct pairs. -/
def tilted (c u v XX XZ ZX ZZ : ℝ) : ℝ :=
  c ^ 2 * XX + c * v * XZ + u * c * ZX + u * v * ZZ

/-- Cancellation of the transverse and mixed correlations. Equality
of the two mixed *sums* suffices, even for inequivalent particles. -/
theorem reduction (N X Z XX XZ ZX ZZ c s : ℝ) (h : XZ = ZX) :
    score N (c * X + s * Z) (tilted c s s XX XZ ZX ZZ)
      (tilted c s (-s) XX XZ ZX ZZ) (tilted c (-s) (-s) XX XZ ZX ZZ) =
      witness N X Z (N + ZZ) c s := by
  rw [h]
  unfold score tilted witness
  ring

/-! ## Common ordered-pair marginal at fixed N -/

/-- Pauli X in the computational basis. -/
def σX : Q := !![0, 1; 1, 0]

/-- Pauli Z in the computational basis. -/
def σZ : Q := !![1, 0; 0, -1]

/-- Setting zero tilts towards +Z and setting one towards −Z. -/
def axis (c s : ℝ) (x : Bool) : Axis := !₂[c, 0, if x then -s else s]

theorem axis_unit {c s : ℝ} (hc : c ^ 2 + s ^ 2 = 1) (x : Bool) :
    ‖axis c s x‖ = 1 := by
  have h : ‖axis c s x‖ ^ 2 = 1 := by
    rw [length_sq]
    cases x <;> simp [axis, hc]
  nlinarith [norm_nonneg (axis c s x)]

theorem pauli_axis (c s : ℝ) (x : Bool) :
    pauli (axis c s x) = c • σX + (if x then -s else s) • σZ := by
  ext i j
  cases x <;> fin_cases i <;> fin_cases j <;> simp [axis, pauli_apply, SpinHalf.axisMatrix, σX, σZ,
    Complex.real_smul]

/-- Two-particle Born law at the two calibrated settings. -/
def pairTable (D : State) (c s : ℝ) : Fine.Table := table D (axis c s) (axis c s)

theorem pair_valid (D : State) {c s : ℝ} (hc : c ^ 2 + s ^ 2 = 1) :
    Fine.Valid (pairTable D c s) := valid D (axis_unit hc) (axis_unit hc)

theorem pair_noSignalling (D : State) (c s : ℝ) : Fine.NoSignalling (pairTable D c s) :=
  noSignalling D _ _

/-- Mean first sign at setting zero, with the second setting fixed at zero. -/
def firstMean (p : Fine.Table) : ℝ :=
  (∑ b, p false false false b) - ∑ b, p false false true b

/-- Score for identical ordered-pair marginals. There are N(N−1)
ordered distinct pairs at fixed N. -/
def tableScore (N : ℝ) (p : Fine.Table) : ℝ :=
  score N (N * firstMean p) (N * (N - 1) * Fine.corr p false false)
    (N * (N - 1) * Fine.corr p false true) (N * (N - 1) * Fine.corr p true true)

/-- Particle-local reproducibility of these aggregated moments of a
common pair table. This only asks for the moments used in the score. -/
def TableLocal (N : ℝ) (p : Fine.Table) : Prop :=
  ParticleLocal N (N * firstMean p) (N * (N - 1) * Fine.corr p false false)
    (N * (N - 1) * Fine.corr p false true) (N * (N - 1) * Fine.corr p true true)

theorem table_local_bound {N : ℝ} {p : Fine.Table} (h : TableLocal N p) :
    0 ≤ tableScore N p := local_bound h

theorem firstMean_pair (D : State) (c s : ℝ) :
    firstMean (pairTable D c s) = c * expect D σX 1 + s * expect D σZ 1 := by
  simp only [firstMean, pairTable, table, marginal_left, alice, dot_weighted, pauli_axis,
    sign, Bool.false_eq_true, ↓reduceIte, expect_add_left, expect_smul_left]
  ring

theorem corr_pair (D : State) (c s : ℝ) (x y : Bool) :
    Fine.corr (pairTable D c s) x y =
      tilted c (if x then -s else s) (if y then -s else s)
        (expect D σX σX) (expect D σX σZ) (expect D σZ σX) (expect D σZ σZ) := by
  simp only [pairTable, corr, dot_tensor, pauli_axis, expect_add_left, expect_smul_left,
    expect_add_right, expect_smul_right, tilted]
  ring

/-- For a common ordered-pair marginal the mixed terms cancel by exchange
symmetry. To apply this to N particles one must establish the common
marginal of their state independently. -/
theorem pair_score (N : ℝ) (D : State) (c s : ℝ) (h : expect D σX σZ = expect D σZ σX) :
    tableScore N (pairTable D c s) = witness N (N * expect D σX 1) (N * expect D σZ 1)
      (N + N * (N - 1) * expect D σZ σZ) c s := by
  simp only [tableScore, firstMean_pair, corr_pair, tilted, score, witness, h,
    Bool.false_eq_true, ↓reduceIte]
  ring

end
end PhyslibQuantumMechanics.Collective
