/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.QuantumFields.RelativisticField
import Mathlib.Analysis.Matrix.Spectrum

/-!
# A free relativistic field of spin ½ on a lattice, and why it needs antiparticles

## Overview

The relativistic equation for one particle of spin ½ has solutions of positive and of negative
energy. The field `ψ(x) = ∑ f_n(x) b_n + ∑ f_n(x) d_n†` removes a particle from each mode of
positive energy and adds an antiparticle to each mode of negative energy. A point of `X` holds a
place and a spin index.

This file shows what that choice does. No energy is negative any more. Fields at different places
anticommute, and measurements at different places commute. With the particles alone this fails.

## Key results

* `anticomm_adj`, `anticomm` : `{ψ(x), ψ†(y)} = ∑ f_n(x) f̄_n(y)` and `{ψ(x), ψ(y)} = 0`, whichever
  modes are called antiparticles.
* `observable_commute` : an observable made of two fields at one place commutes with one at another
  place, if that sum over modes vanishes between the two places.
* `energy_eq` : `∑ λ_n f†f = ∑ |λ_n| N_n + ∑_{λ_n < 0} λ_n`. Adding a particle or an antiparticle to
  the mode `n` costs `|λ_n|`.
* `lattice_local` : **for every one-particle Hamiltonian on a finite lattice, measurements at
  different places at the same time don't disturb each other.**
* `particles_not_local` : on two places, the modes of positive energy alone give a field whose
  anticommutator doesn't vanish between them.

## Hypotheses

The lattice is finite, and the one-particle Hamiltonian `h` is any Hermitian matrix on it, such as a
lattice form of the Dirac operator. That operator is not written down here. The results hold at
equal times. Other spacelike separations are not covered: on a lattice signals have small tails
outside the light cone.
-/

namespace PhyslibQuantumMechanics.QuantumFields.Relativistic

open PhyslibQuantumMechanics.ManyParticles
open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {F E X : Type*} [DecidableEq F] [Fintype F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : FermionModes F E) (P : F → Prop) [DecidablePred P]

/-- What the field does to the mode `n`: it removes a particle if `P n` holds and adds an
antiparticle otherwise. -/
def lower (n : F) : Module.End ℂ E := if P n then M.ann n else M.cre n

/-- The adjoint of `lower`. -/
def raise (n : F) : Module.End ℂ E := if P n then M.cre n else M.ann n

omit [Fintype F] in
lemma lower_raise (n k : F) :
    lower M P n * raise M P k + raise M P k * lower M P n = if n = k then 1 else 0 := by
  by_cases h : n = k
  · subst h
    by_cases hn : P n <;> simp [lower, raise, hn, M.ann_cre]
  · by_cases hn : P n <;> by_cases hk : P k <;>
      simp [lower, raise, hn, hk, h, Ne.symm h, M.ann_cre, M.ann_ann n k, M.cre_cre n k]

omit [Fintype F] in
lemma lower_lower (n k : F) : lower M P n * lower M P k + lower M P k * lower M P n = 0 := by
  by_cases hn : P n <;> by_cases hk : P k
  · simp [lower, hn, hk, M.ann_ann n k]
  · have h : n ≠ k := fun h => hk (h ▸ hn)
    simp [lower, hn, hk, M.ann_cre, h]
  · have h : k ≠ n := fun h => hn (h ▸ hk)
    simp [lower, hn, hk, M.ann_cre, h]
  · simp [lower, hn, hk, M.cre_cre n k]

omit [Fintype F] in
lemma inner_raise (n : F) (a b : E) : ⟪raise M P n a, b⟫_ℂ = ⟪a, lower M P n b⟫_ℂ := by
  by_cases hn : P n <;> simp [lower, raise, hn, M.inner_cre, M.inner_ann]

/-- The field of spin ½. -/
def spinor (f : F → X → ℂ) (x : X) : Module.End ℂ E := ∑ n, f n x • lower M P n

/-- Its adjoint. -/
def spinorAdj (f : F → X → ℂ) (x : X) : Module.End ℂ E := ∑ n, conj (f n x) • raise M P n

theorem inner_spinorAdj (f : F → X → ℂ) (x : X) (a b : E) :
    ⟪spinorAdj M P f x a, b⟫_ℂ = ⟪a, spinor M P f x b⟫_ℂ := by
  simp [spinor, spinorAdj, LinearMap.sum_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, inner_raise]

/-- **The anticommutator sums over particles and antiparticles alike.** -/
theorem anticomm_adj (f : F → X → ℂ) (x y : X) :
    spinor M P f x * spinorAdj M P f y + spinorAdj M P f y * spinor M P f x =
      twoPoint f x y • (1 : Module.End ℂ E) := by
  simp only [spinor, spinorAdj, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm (f := fun k n => (f n x * conj (f k y)) • (lower M P n * raise M P k)),
    ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, mul_comm (conj (f _ y)), ← smul_add, lower_raise]
  simp [twoPoint, Finset.sum_smul]

theorem anticomm (f : F → X → ℂ) (x y : X) :
    spinor M P f x * spinor M P f y + spinor M P f y * spinor M P f x = 0 := by
  simp only [spinor, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm (f := fun k n => (f n x * f k y) • (lower M P n * lower M P k)),
    ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, mul_comm (f _ y), ← smul_add, lower_lower]
  simp

theorem anticomm_adj_adj (f : F → X → ℂ) (x y : X) :
    spinorAdj M P f x * spinorAdj M P f y + spinorAdj M P f y * spinorAdj M P f x = 0 := by
  ext v
  refine ext_inner_right ℂ fun w => ?_
  have h := congrArg (fun T : Module.End ℂ E => T w) (anticomm M P f y x)
  simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.zero_apply] at h ⊢
  rw [inner_add_left, inner_spinorAdj, inner_spinorAdj, inner_spinorAdj, inner_spinorAdj,
    ← inner_add_right, h, inner_zero_right, inner_zero_left]

/-- Pairs of fields commute when the fields in them anticommute. -/
lemma pair_commute {R : Type*} [Ring R] {a b c d : R} (h1 : b * c + c * b = 0)
    (h2 : a * c + c * a = 0) (h3 : b * d + d * b = 0) (h4 : a * d + d * a = 0) :
    Commute (a * b) (c * d) := by
  have e1 := eq_neg_of_add_eq_zero_left h1
  have e2 := eq_neg_of_add_eq_zero_left h2
  have e3 := eq_neg_of_add_eq_zero_left h3
  have e4 := eq_neg_of_add_eq_zero_left h4
  calc a * b * (c * d) = a * (b * c) * d := by noncomm_ring
    _ = -(a * c * (b * d)) := by rw [e1]; noncomm_ring
    _ = -(c * a) * (d * b) := by rw [e2, e3]; noncomm_ring
    _ = -(c * (a * d) * b) := by noncomm_ring
    _ = c * d * (a * b) := by rw [e4]; noncomm_ring

/-- An observable made of two fields at the place `x`, such as the charge or the spin there. `A`
acts on the spin index. -/
def observable {L S : Type*} [Fintype S] (f : F → L × S → ℂ) (A : S → S → ℂ) (x : L) :
    Module.End ℂ E :=
  ∑ a, ∑ b, A a b • (spinorAdj M P f (x, a) * spinor M P f (x, b))

/-- **Measurements at two places commute** if the sum over modes vanishes between them. -/
theorem observable_commute {L S : Type*} [Fintype S] (f : F → L × S → ℂ) (A B : S → S → ℂ) {x y : L}
    (h : ∀ a b, twoPoint f (x, a) (y, b) = 0) :
    Commute (observable M P f A x) (observable M P f B y) := by
  have h' : ∀ a b, twoPoint f (y, a) (x, b) = 0 := fun a b => by
    have := congrArg conj (h b a)
    simpa [twoPoint, mul_comm] using this
  refine Commute.sum_left _ _ _ fun a _ => Commute.sum_left _ _ _ fun b _ =>
    Commute.sum_right _ _ _ fun c _ => Commute.sum_right _ _ _ fun d _ =>
      ((pair_commute ?_ ?_ ?_ ?_).smul_left _).smul_right _
  · rw [anticomm_adj, h, zero_smul]
  · exact anticomm_adj_adj M P f _ _
  · exact anticomm M P f _ _
  · rw [add_comm, anticomm_adj, h', zero_smul]

/-- **No particle or antiparticle has a negative energy.** What is left is a number, the
energy of the filled modes of negative energy. -/
theorem energy_eq (l : F → ℝ) :
    ∑ n, (l n : ℂ) • (raise M (fun n => 0 < l n) n * lower M (fun n => 0 < l n) n) =
      ∑ n, ((|l n| : ℝ) : ℂ) • (M.cre n * M.ann n) +
        (∑ n with ¬ 0 < l n, (l n : ℂ)) • (1 : Module.End ℂ E) := by
  rw [Finset.sum_filter, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : 0 < l n
  · simp [raise, lower, hn, abs_of_pos hn]
  · have h1 : ((|l n| : ℝ) : ℂ) = -(l n : ℂ) := by rw [abs_of_nonpos (not_lt.1 hn)]; push_cast; ring
    simp only [raise, lower, hn, ite_false, not_false_eq_true, ite_true, h1, M.ann_cre, smul_sub,
      neg_smul]
    abel

/-! ### Any one-particle Hamiltonian on a lattice -/

section Lattice

variable {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]

/-- The modes of a one-particle Hamiltonian: its eigenvectors. -/
def latticeModes {h : Matrix (L × S) (L × S) ℂ} (hh : h.IsHermitian) (n x : L × S) : ℂ :=
  (hh.eigenvectorUnitary : Matrix (L × S) (L × S) ℂ) x n

/-- All modes together resolve every point of the lattice. -/
theorem twoPoint_latticeModes {h : Matrix (L × S) (L × S) ℂ} (hh : h.IsHermitian) (x y : L × S) :
    twoPoint (latticeModes hh) x y = if x = y then 1 else 0 := by
  have h1 := congrFun (congrFun (Unitary.coe_mul_star_self hh.eigenvectorUnitary) x) y
  rw [Matrix.mul_apply, Matrix.one_apply] at h1
  rw [← h1]
  rfl

/-- **Measurements at different places at the same time don't disturb each other**, for every
one-particle Hamiltonian on the lattice. The modes of positive energy are the particles. -/
theorem lattice_local {h : Matrix (L × S) (L × S) ℂ} (hh : h.IsHermitian)
    (M : FermionModes (L × S) E) (A B : S → S → ℂ) {x y : L} (hxy : x ≠ y) :
    Commute (observable M (fun n => 0 < hh.eigenvalues n) (latticeModes hh) A x)
      (observable M (fun n => 0 < hh.eigenvalues n) (latticeModes hh) B y) :=
  observable_commute M _ _ A B fun a b => by
    rw [twoPoint_latticeModes, ite_eq_right (by simp [hxy])]

end Lattice

/-- **Particles alone are not local.** Take two places and the two modes `(1, 1)/√2` and
`(1, -1)/√2`. Both together have no anticommutator between the places. The first alone has `1/2`. -/
theorem particles_not_local :
    let f : Bool → Bool → ℂ := fun n x => ((√2)⁻¹ : ℝ) * if n && x then -1 else 1
    twoPoint f false true = 0 ∧ twoPoint (fun _ : Unit => f false) false true = 1 / 2 := by
  have h : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]; norm_num
  intro f
  constructor
  · simp [twoPoint, f]
  · simpa [twoPoint, f] using h

end

end PhyslibQuantumMechanics.QuantumFields.Relativistic
