/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.CircuitEvidence
import PhyslibAlpha.QuantumMechanics.QubitGates

/-!
# CHSH on a pair of circuit qubits

Apply Hadamard to the first qubit in |00⟩ and then controlled NOT.
Each wire receives Rz(−φ) followed by Ry(−θ). Record the computational
bit, assigning +1 to zero. The input setting order is Alice then Bob.

* `prepare` identifies the two-qubit vector with the equal Bell pair.
* `probability` gives the full bitstring law for arbitrary polar and
  azimuthal angles. For this Bell state the azimuths add.
* `ideal_eq` identifies every cell at the four CHSH settings with the
  optimal isotropic table. The uniform win rate is cos²(π/8).

A pair of wires on a common processor implements the statistics. Spatial
separation and causal independence require independent justification.
-/

namespace PhyslibQuantumMechanics.Circuit

open Bragg Matrix Real
open scoped Kronecker ComplexConjugate

noncomputable section

/-- One qubit in the computational basis. -/
abbrev Gate := Matrix (Fin 2) (Fin 2) ℂ

/-- Initialise both qubits to zero. -/
def zeroPair : Bell.PairState := fun ij => if ij = (0,0) then 1 else 0

/-- Alice controls the second wire after creating an equal superposition. -/
def prepared : Bell.PairState :=
  Qubit.CNOT.val *ᵥ ((Qubit.H.val ⊗ₖ (1 : Gate)) *ᵥ zeroPair)

/-- The circuit gives the same amplitudes as the momentum pair at phase zero. -/
theorem prepare : prepared = Bell.momentumPair 0 := by
  have hs : ((√2 : ℝ) : ℂ)⁻¹ = ((√2 : ℝ) : ℂ) / 2 := by
    have hs : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
    field_simp
    exact hs.symm
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [prepared, Qubit.CNOT, Qubit.controllize, Qubit.X, Qubit.H, hs,
      zeroPair, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.one_apply, kroneckerMap_apply, Bell.momentumPair]

/-- Rotation through angle θ about y, with the spinor half-angle. -/
def ry (θ : ℝ) : 𝐔[Qubit] :=
  PhyslibAlpha.Qubit.ry (cos (θ / 2)) (sin (θ / 2)) (cos_sq_add_sin_sq _)

/-- Rotation through angle φ about z. -/
def rz (φ : ℝ) : 𝐔[Qubit] :=
  ⟨!![ph (-(φ / 2)), 0; 0, ph (φ / 2)], by
    rw [mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, conj_ph, ph_mul_neg, ph_neg_mul]⟩

/-- Analyser for the axis with polar angle θ and azimuth φ. -/
def analyser (θ φ : ℝ) : Gate := ((ry (-θ)) * (rz (-φ))).val

/-- Computational basis index of a recorded bit. -/
def index (a : Bool) : Fin 2 := if a then 1 else 0

/-- Recorded signs are +1 for zero and −1 for one. -/
def sign (a : Bool) : ℝ := if a then -1 else 1

/-- Coefficients of a two-by-two effect. The complex entry represents
the product of the amplitude from zero and the conjugate from one. -/
structure Effect where
  /-- Probability on input zero. -/
  d₀ : ℝ
  /-- Probability on input one. -/
  d₁ : ℝ
  /-- Interference coefficient. -/
  cross : ℂ

/-- A single output row of a gate or Kraus branch. -/
def row (U : Gate) (a : Bool) : Effect :=
  ⟨Complex.normSq (U (index a) 0), Complex.normSq (U (index a) 1),
    U (index a) 0 * conj (U (index a) 1)⟩

/-- Joint weight on the equal Bell pair. -/
def pair (A B : Effect) : ℝ :=
  (A.d₀ * B.d₀ + A.d₁ * B.d₁ + 2 * (A.cross * B.cross).re) / 2

/-- Born weights after arbitrary local matrices, including single
branches of non-unitary operations. -/
theorem born (U V : Gate) (a b : Bool) :
    Bell.outProb U V prepared (index a) (index b) = pair (row U a) (row V b) := by
  have he : ((U ⊗ₖ V) *ᵥ Bell.momentumPair 0) (index a, index b) =
      ((√2 / 2 : ℝ) : ℂ) * (U (index a) 0 * V (index b) 0 +
        U (index a) 1 * V (index b) 1) := by
    simp [Bell.momentumPair, Matrix.mulVec, dotProduct, kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  rw [Bell.outProb, prepare, he, Complex.normSq_mul, Complex.normSq_ofReal,
    Bell.half_sq, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul, map_mul,
    mul_mul_mul_comm (U _ 0) (V _ 0)]
  unfold pair row
  dsimp
  ring

private theorem halfAngle (θ : ℝ) :
    cos (θ / 2) * cos (θ / 2) = (1 + cos θ) / 2 ∧
    sin (θ / 2) * sin (θ / 2) = (1 - cos θ) / 2 ∧
    sin (θ / 2) * cos (θ / 2) = sin θ / 2 := by
  have hc := cos_two_mul (θ / 2)
  have hs := sin_two_mul (θ / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hc hs
  refine ⟨?_, ?_, ?_⟩ <;> linarith [sin_sq_add_cos_sq (θ / 2)]

private lemma analyser_apply (θ φ : ℝ) :
    analyser θ φ =
      !![(cos (θ / 2) : ℂ) * ph (φ / 2), (sin (θ / 2) : ℂ) * ph (-(φ / 2));
        -(sin (θ / 2) : ℂ) * ph (φ / 2), (cos (θ / 2) : ℂ) * ph (-(φ / 2))] := by
  change (ry (-θ)).val * (rz (-φ)).val = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ry, PhyslibAlpha.Qubit.ry, rz, neg_div]

/-- Coefficients of a basis measurement after both rotation gates. -/
theorem row_analyser (θ φ : ℝ) (a : Bool) :
    row (analyser θ φ) a =
    ⟨(1 + sign a * cos θ) / 2, (1 - sign a * cos θ) / 2,
      ((sign a * sin θ / 2 : ℝ) : ℂ) * ph φ⟩ := by
  obtain ⟨hc,hs,hsc⟩ := halfAngle θ
  have hp : ph (φ / 2) * ph (φ / 2) = ph φ := by rw [← ph_add, add_halves]
  have he : (sin θ : ℂ) = 2 * (sin (θ / 2) : ℂ) * (cos (θ / 2) : ℂ) := by
    exact_mod_cast (show sin θ = 2 * sin (θ / 2) * cos (θ / 2) by linarith)
  cases a <;>
    simp [row, analyser_apply, index, sign,
      conj_ph, Complex.normSq_mul, normSq_ph, Complex.normSq_ofReal,
      -Complex.ofReal_cos, -Complex.ofReal_sin, hc, hs, sub_eq_add_neg] <;>
    rw [he, ← hp] <;> ring

/-- Full bitstring law for arbitrary local axes. -/
theorem probability (θ φ η ψ : ℝ) (a b : Bool) :
    Bell.outProb (analyser θ φ) (analyser η ψ) prepared (index a) (index b) =
      (1 + sign a * sign b * (cos θ * cos η + sin θ * sin η * cos (φ + ψ))) / 4 := by
  rw [born, row_analyser, row_analyser]
  unfold pair
  dsimp only
  rw [mul_mul_mul_comm _ (ph φ), ← ph_add, ← Complex.ofReal_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, ph_re]
  ring

/-- Alice measures Z then X in setting order. -/
def alice (x : Bool) : ℝ := if x then π / 2 else 0

/-- Bob measures (Z + X)/√2 then (Z − X)/√2. -/
def bob (y : Bool) : ℝ := if y then -(π / 4) else π / 4

/-- All 16 conditional probabilities generated by the four circuits. -/
def ideal : Fine.Table := fun x y a b =>
  Bell.outProb (analyser (alice x) 0) (analyser (bob y) 0) prepared (index a) (index b)

/-- The complete ideal output distribution matches the Bragg experiment. -/
theorem ideal_eq : ideal = Fine.isotropic (√2 / 2) := by
  funext x y a b
  rw [ideal, probability]
  cases x <;> cases y <;> cases a <;> cases b <;>
    norm_num [alice, bob, sign, Fine.isotropic, CHSH.win,
      Real.cos_pi_div_four, Real.sin_pi_div_four] <;> ring

/-- The probabilities are nonnegative and each setting pair has total mass one. -/
theorem valid : Fine.Valid ideal := by
  rw [ideal_eq, Fine.isotropic_valid_iff, abs_of_nonneg (by positivity)]
  have h : √2 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  linarith

/-- The ideal gates attain the positive signed Tsirelson value. -/
theorem ideal_score : Fine.score ideal false false = 2 * √2 := by
  rw [ideal_eq, Fine.score_isotropic]
  norm_num
  ring

/-- Exact uniform success probability of the circuit in the CHSH game. -/
theorem ideal_game : CHSH.Settings.uniform.game ideal = cos (π / 8) ^ 2 := by
  rw [CHSH.Settings.uniform_game valid, ideal_score, cos_sq,
    show 2 * (π / 8) = π / 4 by ring, cos_pi_div_four]
  ring

end
end PhyslibQuantumMechanics.Circuit
