/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.NumberSSR
import PhyslibQuantumMechanics.Nonlocality.Gisin

/-!
# Analysing two Schmidt modes without discarding the others

In a pair of orthogonal local modes with the same particle number we can
realise a qubit measurement. The orthogonal complement always reports +1.
Both outcomes are effects on the *full* space and commute with local number.
-/

namespace PhyslibQuantumMechanics.NumberSSR.Schmidt

open Matrix TwoQubit
open scoped ComplexOrder

noncomputable section

variable {ι : Type*} [DecidableEq ι] {i j : ι}

/-- Extend a two-dimensional matrix by scalar multiplication on the complement. -/
def lift (i j : ι) (M : Q) (c : ℂ) : Matrix ι ι ℂ :=
  of fun r s =>
    if r = i then (if s = i then M 0 0 else 0) + (if s = j then M 0 1 else 0)
    else if r = j then (if s = i then M 1 0 else 0) + (if s = j then M 1 1 else 0)
    else if r = s then c else 0

theorem lift_star (h : i ≠ j) (M : Q) (c : ℂ) :
    (lift i j M c)ᴴ = lift i j Mᴴ (star c) := by
  ext r s
  by_cases hr : r = i
  · subst r
    by_cases hs : s = i <;> by_cases ht : s = j <;>
      simp_all [lift, Ne.symm]
  by_cases ht : r = j
  · subst r
    by_cases hs : s = i <;> by_cases hu : s = j <;>
      simp_all [lift, Ne.symm]
  by_cases hs : s = i
  · subst s; simp [lift, hr, ht]
  by_cases hu : s = j
  · subst s; simp [lift, hr, ht, h.symm]
  by_cases e : r = s <;> simp [lift, hr, ht, hs, hu, e, Ne.symm]

variable [Fintype ι]

theorem row (h : i ≠ j) (M : Q) (c : ℂ) (r : ι) (f : ι → ℂ) :
    ∑ s, lift i j M c r s * f s =
      if r = i then M 0 0 * f i + M 0 1 * f j
      else if r = j then M 1 0 * f i + M 1 1 * f j
      else c * f r := by
  by_cases hr : r = i
  · subst r; simp [lift, add_mul, ite_mul, Finset.sum_add_distrib]
  by_cases ht : r = j
  · subst r; simp [lift, h.symm, add_mul, ite_mul, Finset.sum_add_distrib]
  simp [lift, hr, ht, ite_mul]

theorem lift_mul (h : i ≠ j) (M N : Q) (c d : ℂ) :
    lift i j M c * lift i j N d = lift i j (M * N) (c * d) := by
  ext r s
  rw [Matrix.mul_apply, row h]
  simp only [lift, of_apply, Matrix.mul_apply, Fin.sum_univ_two, h.symm, ↓reduceIte]
  split_ifs <;> ring

/-- The complement's deterministic answer has sign +1. -/
def outside (a : Bool) : ℂ := if a then 0 else 1

/-- Use arbitrary unit Bloch directions on a pair in one number sector. -/
def test {n : ι → ℕ} (h : i ≠ j) (hn : n i = n j)
    (A : Bool → Axis) (ha : ∀ x, ‖A x‖ = 1) : Test n where
  effect x a := lift i j (projector (A x) a) (outside a)
  positive x a := by
    have he := posSemidef_conjTranspose_mul_self (lift i j (projector (A x) a) (outside a))
    rw [lift_star h, projector_star, lift_mul h, projector_square (ha x)] at he
    cases a <;> simpa [outside] using he
  complete x := by
    rw [Fintype.sum_bool]
    have e : projector (A x) true + projector (A x) false = 1 := by
      simp only [projector, TwoQubit.sign, Bool.false_eq_true, ↓reduceIte]
      module
    ext r s
    have entry (u v : Fin 2) := congrArg (fun M : Q => M u v) e
    simp only [Matrix.add_apply, Matrix.one_apply] at entry
    simp only [Matrix.add_apply, lift, of_apply, Matrix.one_apply, outside]
    split_ifs <;> first | contradiction | grind
  conserves x a := by
    apply commute_iff.mpr
    intro r s hrs
    simp only [lift, of_apply]
    split_ifs <;> grind

end
end PhyslibQuantumMechanics.NumberSSR.Schmidt
