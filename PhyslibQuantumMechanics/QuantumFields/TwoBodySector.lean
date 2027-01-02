/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.ManyParticles.FockSpace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# One boson and one fermion in a field theory

## Overview

A field theory of a boson species and a fermion species has the Hamiltonian

  `H = ∑ S_pq b†_p b_q + ∑ T_kl c†_k c_l + ∑ V_(p,k)(q,l) b†_p c†_k c_l b_q`,

with the two fields written in modes. It acts on states with any number of particles. Here it acts
on a state with one particle of each kind, `∑ φ(p,k) b†_p c†_k |0⟩`. The result is that the field
theory gives back ordinary two-body quantum mechanics, with nothing added and nothing left out.

## Key results

* `hamiltonian_pairState` : `H` on the state of `φ` is the state of `h φ`, where `h = S + T + V` is
  the two-body matrix `twoBody`.
* `inner_pairState` : the map from two-body wave functions to states keeps inner products, so
  probabilities are the same.
* `hamiltonian_vacuum` : the vacuum stays empty. No pair is ever created from it.
* `hasDerivAt_pairState` : a solution of the two-body Schrödinger equation gives a solution of the
  field equation.

## Hypotheses

There are finitely many modes. The matrices are inputs and may be dense and complex. The vacuum is
any state that every annihilation operator sends to zero; `isVacuum_ket` shows that the Fock space
has one. A non-relativistic Hamiltonian is assumed: every term has as many annihilation as creation
operators of each species.
-/

namespace PhyslibQuantumMechanics.QuantumFields

open PhyslibQuantumMechanics.ManyParticles
open scoped InnerProductSpace ComplexConjugate Matrix

noncomputable section

variable {B F E : Type*} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E]

/-- The vacuum: no annihilation operator finds a particle in it. -/
structure IsVacuum (M : MixedModes B F E) (Ω : E) : Prop where
  /-- no boson in any mode -/
  bose : ∀ p, M.bose.ann p Ω = 0
  /-- no fermion in any mode -/
  fermi : ∀ k, M.fermi.ann k Ω = 0
  /-- it is normalised -/
  norm : ‖Ω‖ = 1

variable (M : MixedModes B F E) {Ω : E}

lemma bose_ann_fermi_cre (p : B) (k : F) (x : E) :
    M.bose.ann p (M.fermi.cre k x) = M.fermi.cre k (M.bose.ann p x) := by
  simpa using congrArg (fun T : Module.End ℂ E => T x) (M.ann_cre p k)

lemma bose_cre_fermi_ann (p : B) (k : F) (x : E) :
    M.bose.cre p (M.fermi.ann k x) = M.fermi.ann k (M.bose.cre p x) := by
  simpa using congrArg (fun T : Module.End ℂ E => T x) (M.cre_ann p k)

variable [Fintype B] [Fintype F]

/-- The state `∑ φ(p,k) b†_p c†_k |0⟩` with one boson and one fermion. -/
def pairState (Ω : E) (φ : B × F → ℂ) : E :=
  ∑ a : B × F, φ a • M.bose.cre a.1 (M.fermi.cre a.2 Ω)

/-- One-body motion of both species and the collision of a boson with a fermion. -/
def hamiltonian (S : Matrix B B ℂ) (T : Matrix F F ℂ) (V : Matrix (B × F) (B × F) ℂ) :
    Module.End ℂ E :=
  (∑ p, ∑ q, S p q • (M.bose.cre p * M.bose.ann q)) +
  (∑ k, ∑ l, T k l • (M.fermi.cre k * M.fermi.ann l)) +
  ∑ a : B × F, ∑ b : B × F,
    V a b • (M.bose.cre a.1 * M.fermi.cre a.2 * M.fermi.ann b.2 * M.bose.ann b.1)

/-- The Hamiltonian of two distinguishable particles, `S ⊗ 1 + 1 ⊗ T + V`. -/
def twoBody (S : Matrix B B ℂ) (T : Matrix F F ℂ) (V : Matrix (B × F) (B × F) ℂ) :
    Matrix (B × F) (B × F) ℂ :=
  Matrix.of (fun a b => (if a.2 = b.2 then S a.1 b.1 else 0) +
    (if a.1 = b.1 then T a.2 b.2 else 0)) + V

variable {M}

/-- **The vacuum is stable**: nothing is created out of it. -/
theorem hamiltonian_vacuum (h : IsVacuum M Ω) (S : Matrix B B ℂ) (T : Matrix F F ℂ)
    (V : Matrix (B × F) (B × F) ℂ) : hamiltonian M S T V Ω = 0 := by
  simp [hamiltonian, LinearMap.sum_apply, h.bose, h.fermi]

omit [Fintype B] [Fintype F] in
/-- Taking the boson out of a state with one particle of each kind. -/
lemma bose_ann_pair (h : IsVacuum M Ω) (q p : B) (k : F) :
    M.bose.ann q (M.bose.cre p (M.fermi.cre k Ω)) = if q = p then M.fermi.cre k Ω else 0 := by
  rw [M.bose.ann_cre_apply, bose_ann_fermi_cre, h.bose]
  simp

omit [Fintype B] [Fintype F] in
/-- Taking the fermion out of a state with one particle of each kind. -/
lemma fermi_ann_pair (h : IsVacuum M Ω) (l : F) (p : B) (k : F) :
    M.fermi.ann l (M.bose.cre p (M.fermi.cre k Ω)) = if l = k then M.bose.cre p Ω else 0 := by
  rw [← bose_cre_fermi_ann, M.fermi.ann_cre_apply, h.fermi]
  split_ifs <;> simp

omit [Fintype B] [Fintype F] in
/-- Taking out both. -/
lemma ann_ann_pair (h : IsVacuum M Ω) (b a : B × F) :
    M.fermi.ann b.2 (M.bose.ann b.1 (M.bose.cre a.1 (M.fermi.cre a.2 Ω))) =
      if b = a then Ω else 0 := by
  rw [bose_ann_pair h]
  by_cases h1 : b.1 = a.1
  · by_cases h2 : b.2 = a.2
    · have e : b = a := Prod.ext h1 h2
      simp [e, M.fermi.ann_cre_apply, h.fermi]
    · have e : b ≠ a := fun e => h2 (by rw [e])
      simp [h1, h2, e, M.fermi.ann_cre_apply, h.fermi]
  · have e : b ≠ a := fun e => h1 (by rw [e])
    simp [h1, e]

/-- **The field theory gives back two-body quantum mechanics.** On a state with one boson and one
fermion the Hamiltonian of the fields acts as the two-body Hamiltonian on the wave function. -/
theorem hamiltonian_pairState (h : IsVacuum M Ω) (S : Matrix B B ℂ) (T : Matrix F F ℂ)
    (V : Matrix (B × F) (B × F) ℂ) (φ : B × F → ℂ) :
    hamiltonian M S T V (pairState M Ω φ) = pairState M Ω (twoBody S T V *ᵥ φ) := by
  have key : ∀ b : B × F, hamiltonian M S T V (M.bose.cre b.1 (M.fermi.cre b.2 Ω)) =
      ∑ a : B × F, twoBody S T V a b • M.bose.cre a.1 (M.fermi.cre a.2 Ω) := by
    intro b
    have h1 : (∑ p, ∑ q, S p q • (M.bose.cre p * M.bose.ann q))
        (M.bose.cre b.1 (M.fermi.cre b.2 Ω)) =
        ∑ a : B × F, (if a.2 = b.2 then S a.1 b.1 else 0) •
          M.bose.cre a.1 (M.fermi.cre a.2 Ω) := by
      rw [Fintype.sum_prod_type]
      simp [LinearMap.sum_apply, bose_ann_pair h, apply_ite, ite_smul]
    have h2 : (∑ k, ∑ l, T k l • (M.fermi.cre k * M.fermi.ann l))
        (M.bose.cre b.1 (M.fermi.cre b.2 Ω)) =
        ∑ a : B × F, (if a.1 = b.1 then T a.2 b.2 else 0) •
          M.bose.cre a.1 (M.fermi.cre a.2 Ω) := by
      have hc : ∀ k, M.fermi.cre k (M.bose.cre b.1 Ω) = M.bose.cre b.1 (M.fermi.cre k Ω) := by
        intro k
        simpa using (congrArg (fun U : Module.End ℂ E => U Ω) (M.cre_cre b.1 k)).symm
      rw [Fintype.sum_prod_type]
      simp [LinearMap.sum_apply, fermi_ann_pair h, apply_ite, ite_smul, hc]
    have h3 : (∑ a : B × F, ∑ c : B × F,
        V a c • (M.bose.cre a.1 * M.fermi.cre a.2 * M.fermi.ann c.2 * M.bose.ann c.1))
        (M.bose.cre b.1 (M.fermi.cre b.2 Ω)) =
        ∑ a : B × F, V a b • M.bose.cre a.1 (M.fermi.cre a.2 Ω) := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp, ann_ann_pair h]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hc; simp [hc]
      · simp
    rw [hamiltonian, LinearMap.add_apply, LinearMap.add_apply, h1, h2, h3,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [twoBody, add_smul]
  simp only [pairState, map_sum, map_smul, key, Matrix.mulVec, dotProduct, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm]

/-- **The same probabilities**: inner products of states are those of the wave functions. -/
theorem inner_pairState (h : IsVacuum M Ω) (φ χ : B × F → ℂ) :
    ⟪pairState M Ω φ, pairState M Ω χ⟫_ℂ = ∑ a, conj (φ a) * χ a := by
  have key : ∀ a b : B × F, ⟪M.bose.cre a.1 (M.fermi.cre a.2 Ω),
      M.bose.cre b.1 (M.fermi.cre b.2 Ω)⟫_ℂ = if a = b then 1 else 0 := by
    intro a b
    rw [M.bose.inner_cre, M.fermi.inner_cre, ann_ann_pair h]
    split_ifs
    · rw [inner_self_eq_norm_sq_to_K, h.norm]; simp
    · simp
  simp [pairState, sum_inner, inner_sum, inner_smul_left, inner_smul_right, key, mul_comm]

/-- The normalisation of the wave function is that of the state. -/
theorem normSq_pairState (h : IsVacuum M Ω) (φ : B × F → ℂ) :
    ‖pairState M Ω φ‖ ^ 2 = ∑ a, ‖φ a‖ ^ 2 := by
  have e := inner_pairState h φ φ
  rw [inner_self_eq_norm_sq_to_K] at e
  have : ((‖pairState M Ω φ‖ ^ 2 : ℝ) : ℂ) = ((∑ a, ‖φ a‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [show ((‖pairState M Ω φ‖ : ℂ)) ^ 2 = _ from e]
    exact Finset.sum_congr rfl fun a _ => by rw [Complex.conj_mul']
  exact_mod_cast this

/-- **Time evolution.** If the two-body wave function solves `iħ φ' = h φ`, the state it stands for
solves `iħ Ψ' = H Ψ` in the field theory. -/
theorem hasDerivAt_pairState (h : IsVacuum M Ω) (S : Matrix B B ℂ) (T : Matrix F F ℂ)
    (V : Matrix (B × F) (B × F) ℂ) (ħ : ℝ) {φ : ℝ → B × F → ℂ} {t : ℝ}
    (hφ : ∀ a, HasDerivAt (fun s => φ s a) (-(Complex.I / ħ) * (twoBody S T V *ᵥ φ t) a) t) :
    HasDerivAt (fun s => pairState M Ω (φ s))
      (-(Complex.I / ħ) • hamiltonian M S T V (pairState M Ω (φ t))) t := by
  rw [hamiltonian_pairState h]
  have hs : HasDerivAt (fun s => ∑ a : B × F, φ s a • M.bose.cre a.1 (M.fermi.cre a.2 Ω))
      (∑ a : B × F, (-(Complex.I / ħ) * (twoBody S T V *ᵥ φ t) a) •
        M.bose.cre a.1 (M.fermi.cre a.2 Ω)) t :=
    HasDerivAt.fun_sum fun a _ => (hφ a).smul_const _
  simpa [pairState, Finset.smul_sum, smul_smul] using hs

omit [Fintype B] [Fintype F] in
/-- The two-body matrix is Hermitian when its three parts are. -/
theorem twoBody_isHermitian {S : Matrix B B ℂ} {T : Matrix F F ℂ} {V : Matrix (B × F) (B × F) ℂ}
    (hS : S.IsHermitian) (hT : T.IsHermitian) (hV : V.IsHermitian) :
    (twoBody S T V).IsHermitian := by
  refine Matrix.IsHermitian.add (Matrix.IsHermitian.ext fun a b => ?_) hV
  simp only [Matrix.of_apply, star_add, apply_ite star, star_zero, hS.apply, hT.apply]
  simp [eq_comm]

end

/-- The Fock space has a vacuum, so the results above are not empty. -/
theorem isVacuum_ket {B F : Type*} [DecidableEq B] [LinearOrder F] :
    IsVacuum (Fock.modes (B := B) (F := F)) (Fock.ket (∅, 0)) where
  bose p := (Fock.hasNumbers_ket (B := B) (F := F) (∅, 0)).ann_eq_zero (by simp)
  fermi k := (Fock.isFilled_ket (B := B) (F := F) (∅, 0)).ann_eq_zero k (by simp)
  norm := Fock.norm_ket _

end PhyslibQuantumMechanics.QuantumFields
