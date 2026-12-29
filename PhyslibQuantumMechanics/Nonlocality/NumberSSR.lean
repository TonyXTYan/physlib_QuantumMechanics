/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.FineHidden
import Mathlib.Analysis.Matrix.Order

/-!
# Local particle-number superselection

A finite occupation basis may carry several labels with the same particle
number. Each binary POVM has two settings and respects the number operator
at its own station. The stations have no external phase reference.

* `commute_iff` permits arbitrary matrix elements within a number sector.
* `table_dephase` removes coherences between distinct *pairs* of local
  numbers without changing a single joint probability.
* `local_of_injective` (in `NumberLocal`) gives a local hidden variable when Alice has just
  one basis vector per occupied number, as for a single mode. Bob may
  have degeneracies. This covers mixed states and arbitrary superpositions
  of occupations with fixed total number.

The tensor factors are local modes. There is no particle labelling,
fixed-particle postselection or assumption of projective readout.
-/

namespace PhyslibQuantumMechanics.NumberSSR

open Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder Kronecker

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {n : ι → ℕ} {m : κ → ℕ}

/-- Number operator in an occupation basis, allowing degenerate eigenvalues. -/
def number (n : ι → ℕ) : Matrix ι ι ℂ := diagonal (fun i => ↑(n i))

/-- Superselection forbids exactly the matrix elements across different
local particle numbers. -/
theorem commute_iff {X : Matrix ι ι ℂ} :
    Commute (number n) X ↔ ∀ i j, n i ≠ n j → X i j = 0 := by
  constructor
  · intro h i j hij
    have e := congrArg (fun M : Matrix ι ι ℂ => M i j) h.eq
    simp only [number, diagonal_mul, mul_diagonal] at e
    rw [mul_comm (X i j), mul_eq_mul_right_iff] at e
    exact e.resolve_left (fun he => hij (Nat.cast_injective he))
  · intro h
    change number n * X = X * number n
    ext i j
    rw [number, diagonal_mul, mul_diagonal]
    by_cases hij : n i = n j
    · rw [hij, mul_comm]
    · rw [h i j hij, mul_zero, zero_mul]

/-- Two binary POVMs with a common local number operator. -/
structure Test (n : ι → ℕ) where
  /-- Effect at setting x for answer a. -/
  effect : Bool → Bool → Matrix ι ι ℂ
  positive : ∀ x a, (effect x a).PosSemidef
  complete : ∀ x, ∑ a, effect x a = 1
  conserves : ∀ x a, Commute (number n) (effect x a)

/-- A legal deterministic readout, useful for checking sharpness. -/
def Test.constant (n : ι → ℕ) : Test n where
  effect _ a := if a then 0 else 1
  positive _ a := by cases a; exact .one; exact .zero
  complete _ := by simp
  conserves _ a := by cases a; exact .one_right _; exact .zero_right _

theorem Test.off_block (A : Test n) (x a : Bool) {i j : ι} (h : n i ≠ n j) :
    A.effect x a i j = 0 := commute_iff.mp (A.conserves x a) i j h

/-- Joint probabilities of local readouts on a bipartite density matrix,
in Alice then Bob order. -/
def table (ρ : Matrix (ι × κ) (ι × κ) ℂ) (A : Test n) (B : Test m) : Fine.Table :=
  fun x y a b => (ρ * (A.effect x a ⊗ₖ B.effect y b)).trace.re

/-- Discard coherence between distinct local occupation sectors.
Equal total particle number by itself does not preserve a matrix element. -/
def dephase (n : ι → ℕ) (m : κ → ℕ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    Matrix (ι × κ) (ι × κ) ℂ :=
  of fun i j => if n i.1 = n j.1 ∧ m i.2 = m j.2 then ρ i j else 0

variable {ρ : Matrix (ι × κ) (ι × κ) ℂ}

section
omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
theorem dephase_idempotent (n : ι → ℕ) (m : κ → ℕ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    dephase n m (dephase n m ρ) = dephase n m ρ := by
  ext i j
  by_cases h : n i.1 = n j.1 ∧ m i.2 = m j.2 <;>
    simp only [dephase, of_apply, h, and_self, ↓reduceIte]

end

omit [DecidableEq ι] [DecidableEq κ] in
theorem dephase_trace (n : ι → ℕ) (m : κ → ℕ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    (dephase n m ρ).trace = ρ.trace := by
  simp [trace, dephase]

section
omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]

/-- Dephasing preserves positivity by the Schur product theorem. -/
theorem dephase_positive (n : ι → ℕ) (m : κ → ℕ) (hρ : ρ.PosSemidef) :
    (dephase n m ρ).PosSemidef := by
  have h := hρ.hadamard ((PosSemidef.one (n := ℕ × ℕ) (R := ℂ)).submatrix (Prod.map n m))
  convert h using 1
  ext i j
  simp only [dephase, of_apply, hadamard_apply, submatrix_apply, Matrix.one_apply,
    Prod.ext_iff, Prod.map_fst, Prod.map_snd, mul_ite, mul_one, mul_zero]

end

/-- Equality of every cell, including biased marginals, for all pairs of
number-conserving local tests. -/
theorem table_dephase (ρ : Matrix (ι × κ) (ι × κ) ℂ) (A : Test n) (B : Test m) :
    table (dephase n m ρ) A B = table ρ A B := by
  funext x y a b
  simp only [table, trace, diag_apply, Matrix.mul_apply]
  apply congrArg Complex.re
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : n i.1 = n j.1 ∧ m i.2 = m j.2
  · simp [dephase, h]
  · simp only [dephase, of_apply, ite_eq_right h, kroneckerMap_apply, zero_mul]
    by_cases hn : n j.1 = n i.1
    · rw [B.off_block y b (fun hm => h ⟨hn.symm, hm.symm⟩), mul_zero, mul_zero]
    · rw [A.off_block x a hn, zero_mul, mul_zero]

/-- The local bound is attained even on an arbitrary state by returning
the same bit at both stations and all settings. -/
theorem constant_score (n : ι → ℕ) (m : κ → ℕ) (ht : ρ.trace = 1) :
    Fine.score (table ρ (.constant n) (.constant m)) false false = 2 := by
  norm_num [Fine.score, Fine.corr, table, Test.constant, ht]

/-- Nonnegative Born weights, also for subnormalised states. -/
theorem trace_mul_nonneg {X Y : Matrix ι ι ℂ} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    0 ≤ (X * Y).trace.re := by
  obtain ⟨T, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hy.nonneg
  rw [star_eq_conjTranspose, ← mul_assoc, trace_mul_cycle]
  exact (Complex.nonneg_iff.mp (hx.mul_mul_conjTranspose_same T).trace_nonneg).1

end
end PhyslibQuantumMechanics.NumberSSR
