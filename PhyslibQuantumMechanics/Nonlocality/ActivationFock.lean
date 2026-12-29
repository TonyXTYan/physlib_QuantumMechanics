/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.ManyParticles.FockSpace
import PhyslibQuantumMechanics.Nonlocality.Circuit
import PhyslibQuantumMechanics.Nonlocality.NumberSSR

/-!
# Two delocalised excitations in four modes

The mode order is A₀,A₁,B₀,B₁. Each pair Aᵢ,Bᵢ receives one excitation,
with the same splitting probability p and respective phases α and β.
These are four orthogonal modes of one species. Occupation numbers,
rather than particle identities, index the local measurements.

* `expansion` computes the amplitudes from two creation operators.
  Moving B₀ past A₁ changes the fermion sign.
* `test` implements a unitary on the local one-particle space and
  preserves every other local occupation. Its two effects commute
  with the number operator. In the boson case a double occupation of
  one mode is never reached and can also be left unchanged.
* `born` relates the effect trace to the probabilities of the recorded
  bits, including both extremal number sectors.
-/

namespace PhyslibQuantumMechanics.Activation

open ManyParticles Matrix Real Bragg
open scoped Kronecker ComplexConjugate ComplexOrder

noncomputable section

/-- The same statistics apply to every occupied mode. -/
inductive Statistics
  | bose | fermi

/-- Exchange phase in the ordered Fock basis. -/
def Statistics.sign : Statistics → ℂ
  | .bose => 1
  | .fermi => -1

/-- Fock space with just one family of modes used in each experiment. -/
abbrev Space := Fock (Fin 4) (Fin 4)

/-- Add an excitation of the chosen species. -/
def create : Statistics → Fin 4 → Module.End ℂ Space
  | .bose => Fock.raise
  | .fermi => Fock.fill

/-- Each listed mode is singly occupied. -/
def label (s : Statistics) (J : Finset (Fin 4)) : Label (Fin 4) (Fin 4) :=
  match s with
  | .bose => (∅, ∑ j ∈ J, Finsupp.single j 1)
  | .fermi => (J, 0)

/-- Empty input at all four modes. -/
def vacuum : Space := Fock.ket (∅, 0)

private theorem ordered (s : Statistics) {i j : Fin 4} (h : i < j) :
    create s i (create s j vacuum) = Fock.ket (label s {i,j}) := by
  cases s
  · simp [create, Fock.raise, vacuum, label, h.ne, add_comm]
  · simp [create, Fock.fill, vacuum, label, h.ne, Fock.sgn, Finset.filter_singleton, h.not_gt]

private theorem reverse (s : Statistics) {i j : Fin 4} (h : i < j) :
    create s j (create s i vacuum) = s.sign • Fock.ket (label s {i,j}) := by
  rw [← ordered s h]
  let M : MixedModes (Fin 4) (Fin 4) Space := Fock.modes
  cases s
  · rw [Statistics.sign, one_smul]
    exact M.bose.cre_cre_apply j i vacuum
  · rw [Statistics.sign, neg_one_smul]
    exact M.fermi.cre_cre_apply j i vacuum

/-- In the one-particle block, Alice orders her modes A₀,A₁ and Bob
orders his B₁,B₀. The other cases denote the vacuum and a full pair. -/
abbrev Side := Bool ⊕ Fin 2

/-- Local number in this basis. -/
def count : Side → ℕ
  | .inl b => if b then 2 else 0
  | .inr _ => 1

private def occupied (i j : Fin 4) : Side → Finset (Fin 4)
  | .inl false => ∅
  | .inl true => {i,j}
  | .inr k => if k = 0 then {i} else {j}

/-- The set of filled modes in an occupation record. -/
def modes (u : Side × Side) : Finset (Fin 4) :=
  occupied 0 1 u.1 ∪ occupied 3 2 u.2

private def decode (x y : Bool) : Side :=
  if x then (if y then .inl true else .inr 0) else (if y then .inr 1 else .inl false)

private theorem modes_injective : Function.Injective modes := by
  let f := fun J : Finset (Fin 4) =>
    (decode (decide (0 ∈ J)) (decide (1 ∈ J)), decode (decide (3 ∈ J)) (decide (2 ∈ J)))
  suffices Function.LeftInverse f modes from this.injective
  rintro ⟨i,j⟩
  rcases i with x|x <;> rcases j with y|y <;> fin_cases x <;> fin_cases y <;> rfl

private theorem label_injective (s : Statistics) : Function.Injective (label s) := by
  intro J K h
  cases s with
  | fermi => exact congrArg Prod.fst h
  | bose =>
    ext i
    have hi := congrArg (fun u : Label (Fin 4) (Fin 4) => u.2 i) h
    simp [label, Finsupp.single_apply] at hi
    split_ifs at hi <;> simp_all

/-- The local occupation records give orthonormal Fock kets. -/
theorem orthonormal (s : Statistics) (u v : Side × Side) :
    inner ℂ (Fock.ket (label s (modes u))) (Fock.ket (label s (modes v))) =
      if u = v then 1 else 0 := by
  simp only [Fock.inner_ket, (label_injective s).eq_iff, modes_injective.eq_iff]

/-- One delocalised creation operator on a pair of modes. -/
def split (s : Statistics) (p α : ℝ) (i j : Fin 4) : Module.End ℂ Space :=
  (√p : ℂ) • create s i + ((√(1-p) : ℂ) * ph α) • create s j

/-- Occupation amplitudes, before applying any local gates. -/
def input (s : Statistics) (p α β : ℝ) : Side × Side → ℂ
  | (.inl true, .inl false) => (√p : ℂ) * (√p : ℂ)
  | (.inl false, .inl true) => ((√(1-p) : ℂ) * ph α) * ((√(1-p) : ℂ) * ph β)
  | (.inr i, .inr j) => if i = j then
      (if i = 0 then (√p : ℂ) * ((√(1-p) : ℂ) * ph β)
        else ((√(1-p) : ℂ) * ph α) * (√p : ℂ) * s.sign) else 0
  | _ => 0

/-- In both statistics the product of two split excitations has exactly
the four indicated occupation amplitudes, some possibly zero. -/
theorem expansion (s : Statistics) (p α β : ℝ) :
    split s p α 0 2 (split s p β 1 3 vacuum) =
      ∑ u, input s p α β u • Fock.ket (label s (modes u)) := by
  simp only [split, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    ordered s (show (0:Fin 4) < 1 by decide), ordered s (show (0:Fin 4) < 3 by decide),
    reverse s (show (1:Fin 4) < 2 by decide), ordered s (show (2:Fin 4) < 3 by decide),
    Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_bool, Fin.sum_univ_two]
  simp [input, modes, occupied, smul_add, smul_smul, Finset.pair_comm (3:Fin 4) 2]
  module

/-- A state on the supported local occupation spaces. -/
abbrev Vector := Side × Side → ℂ

/-- One-particle analyser and local phase compensation. Alice uses
`.bose` (the identity correction) and Bob uses the actual statistics. -/
def gate (s : Statistics) (θ φ : ℝ) : Matrix Side Side ℂ :=
  fromBlocks 1 0 0 (Circuit.analyser θ φ * diagonal ![1, s.sign])

theorem unitary (s : Statistics) (θ φ : ℝ) :
    (gate s θ φ)ᴴ * gate s θ φ = 1 := by
  have h : (Circuit.analyser θ φ)ᴴ * Circuit.analyser θ φ = 1 :=
    UnitaryGroup.star_mul_self (Circuit.ry (-θ) * Circuit.rz (-φ))
  have d : (diagonal ![1, s.sign])ᴴ * diagonal ![1, s.sign] = 1 := by
    ext i j
    cases s <;> fin_cases i <;> fin_cases j <;>
      simp [mul_diagonal, Statistics.sign]
  have u : (Circuit.analyser θ φ * diagonal ![1, s.sign])ᴴ *
      (Circuit.analyser θ φ * diagonal ![1, s.sign]) = 1 := by
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ (Circuit.analyser θ φ)ᴴ,
      h, Matrix.mul_one, d]
  rw [gate, fromBlocks_conjTranspose, fromBlocks_multiply, u]
  simp

theorem preserves_number (s : Statistics) (θ φ : ℝ) :
    Commute (NumberSSR.number count) (gate s θ φ) := by
  rw [NumberSSR.commute_iff]
  rintro (i|i) (j|j) h <;> simp [gate, count, Matrix.one_apply] at h ⊢
  rintro rfl
  simp at h

/-- Local assignment of +1 to both the vacuum and the two-particle record. -/
def bit : Side → Bool
  | .inl _ => false
  | .inr i => decide (i = 1)

private def mask (a : Bool) : Side → ℂ := fun i => if bit i = a then 1 else 0

/-- The actual local effects, including the deterministic records. -/
def test (s : Statistics) (θ φ : Bool → ℝ) : NumberSSR.Test count where
  effect x a := (gate s (θ x) (φ x))ᴴ * diagonal (mask a) * gate s (θ x) (φ x)
  positive _ a := (PosSemidef.diagonal
    (show 0 ≤ mask a from fun i => by simp [mask]; split <;> simp)).conjTranspose_mul_mul_same _
  complete x := by
    have h : diagonal (mask true) + diagonal (mask false) = 1 := by
      rw [diagonal_add]
      ext i j
      cases e : bit i <;> simp [diagonal_apply, Matrix.one_apply, mask, e]
    rw [Fintype.sum_bool, ← add_mul, ← mul_add, h, Matrix.mul_one, unitary]
  conserves x a := by
    have h : Commute (NumberSSR.number count) (gate s (θ x) (φ x))ᴴ := by
      apply NumberSSR.commute_iff.mpr
      intro i j hij
      rw [conjTranspose_apply, NumberSSR.commute_iff.mp (preserves_number ..) j i hij.symm,
        star_zero]
    have hd : Commute (NumberSSR.number count) (diagonal (mask a)) :=
      NumberSSR.commute_iff.mpr fun i j hij => diagonal_apply_ne _ (ne_of_apply_ne _ hij)
    exact (h.mul_right hd).mul_right (preserves_number ..)

/-- Rotation of the full occupation vector before reading out local bits. -/
def output (s : Statistics) (p α β θ φ η ψ : ℝ) : Vector :=
  (gate .bose θ φ ⊗ₖ gate s η ψ) *ᵥ input s p α β

/-- Probability of a recorded bit pair, with every occupation included. -/
def record (v : Vector) (a b : Bool) : ℝ :=
  ∑ u, if bit u.1 = a ∧ bit u.2 = b then Complex.normSq (v u) else 0

/-- Summing the squared occupation amplitudes gives the Born trace of
the two local, number-conserving tests. -/
theorem born (s : Statistics) (p α β : ℝ) (θ φ η ψ : Bool → ℝ) (x y a b : Bool) :
    NumberSSR.table (vecMulVec (input s p α β) (star (input s p α β)))
      (test .bose θ φ) (test s η ψ) x y a b =
        record (output s p α β (θ x) (φ x) (η y) (ψ y)) a b := by
  simp only [NumberSSR.table, test, mul_kronecker_mul, ← conjTranspose_kronecker,
    diagonal_kronecker_diagonal]
  rw [← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc, mul_vecMulVec,
    vecMulVec_mul, ← star_mulVec, vecMulVec_mul, trace_vecMulVec, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vecMul_diagonal, Pi.star_apply, Complex.star_def, ← mul_assoc, Complex.mul_conj]
  simp only [output, mask]
  split_ifs <;> simp_all

end
end PhyslibQuantumMechanics.Activation
