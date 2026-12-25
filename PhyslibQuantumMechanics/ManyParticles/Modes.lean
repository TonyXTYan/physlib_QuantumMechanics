/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Boson and fermion modes

## Overview

In second quantisation a mode `p` has an operator `ann p` that takes one particle out and its
adjoint `cre p` that puts one in. All statistics follow from two sets of rules:

* bosons: `[a_p, a_q†] = δ_pq`, `[a_p, a_q] = 0` (`BosonModes`);
* fermions: `{c_k, c_l†} = δ_kl`, `{c_k, c_l} = 0` (`FermionModes`).

`MixedModes` is a system with both kinds, whose operators commute with each other. This file derives
the usual consequences on any inner product space, for any set of mode labels.

## Key results

* `BosonModes.HasNumbers.normSq_ann`, `normSq_cre` : `‖a v‖² = n ‖v‖²`, `‖a† v‖² = (n + 1) ‖v‖²`.
* `BosonModes.HasNumbers.normSq_ann_pow` : `‖aᵐ v‖² = n(n-1)⋯(n-m+1) ‖v‖²`, the `m`-th factorial
  moment of a number state; `g2_number` : its `g⁽²⁾ = 1 - 1/n`.
* `BosonModes.HasNumbers.normSq_cre_pow` : `‖(a†)ᵐ v‖² = (n+1)⋯(n+m) ‖v‖²`, which is `m!` on the
  vacuum.
* `FermionModes.ann_self`, `cre_self` : Pauli's principle, `c² = 0` and `(c†)² = 0`.
* `inner_eq_zero_of_ne`, `inner_eq_zero_of_mem` : states with different numbers are orthogonal.

## Hypotheses

The rules are the fields of the structures. `PhyslibQuantumMechanics.ManyParticles.FockSpace` builds
a space where all of them hold. The operators are defined everywhere on the space, so for bosons it
can't be complete: think of the finite combinations of number states.
-/

namespace PhyslibQuantumMechanics.ManyParticles

open scoped InnerProductSpace

variable {B F E : Type*} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E]

/-- Real squared norms from complex inner products. -/
lemma normSq_eq_of_inner_eq {x y : E} {r : ℝ} (h : ⟪x, x⟫_ℂ = r * ⟪y, y⟫_ℂ) :
    ‖x‖ ^ 2 = r * ‖y‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ((‖x‖ ^ 2 : ℝ) : ℂ) = ((r * ‖y‖ ^ 2 : ℝ) : ℂ) := by push_cast; exact h
  exact_mod_cast h2

lemma pow_succ_apply (T : Module.End ℂ E) (m : ℕ) (x : E) : (T ^ (m + 1)) x = T ((T ^ m) x) := by
  rw [pow_succ', mul_apply_eq_comp]

/-! ## A. Bosons -/

/-- Boson modes labelled by `B` on an inner product space `E`: `ann p` removes a particle from mode
`p`, its adjoint `cre p` adds one. -/
structure BosonModes (B E : Type*) [DecidableEq B] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] where
  /-- the annihilation operator `a_p` -/
  ann : B → Module.End ℂ E
  /-- the creation operator `a_p†` -/
  cre : B → Module.End ℂ E
  /-- `cre p` is the adjoint of `ann p` -/
  inner_cre : ∀ p x y, ⟪cre p x, y⟫_ℂ = ⟪x, ann p y⟫_ℂ
  /-- `[a_p, a_q†] = δ_pq` -/
  ann_cre : ∀ p q, ann p * cre q = cre q * ann p + if p = q then 1 else 0
  /-- `[a_p, a_q] = 0` -/
  ann_ann : ∀ p q, ann p * ann q = ann q * ann p

namespace BosonModes

variable (M : BosonModes B E)

lemma inner_ann (p : B) (x y : E) : ⟪M.ann p x, y⟫_ℂ = ⟪x, M.cre p y⟫_ℂ := by
  rw [← inner_conj_symm, ← M.inner_cre, inner_conj_symm]

/-- `[a_p†, a_q†] = 0`. -/
lemma cre_cre (p q : B) : M.cre p * M.cre q = M.cre q * M.cre p := by
  ext x
  refine ext_inner_right ℂ fun y => ?_
  have h := congrArg (fun T : Module.End ℂ E => T y) (M.ann_ann q p)
  simp only [mul_apply_eq_comp] at h ⊢
  rw [M.inner_cre, M.inner_cre, M.inner_cre, M.inner_cre, h]

lemma ann_cre_apply (p q : B) (x : E) :
    M.ann p (M.cre q x) = M.cre q (M.ann p x) + if p = q then x else 0 := by
  have h := congrArg (fun T : Module.End ℂ E => T x) (M.ann_cre p q)
  split_ifs at h ⊢ <;> simpa using h

lemma ann_ann_apply (p q : B) (x : E) : M.ann p (M.ann q x) = M.ann q (M.ann p x) := by
  simpa using congrArg (fun T : Module.End ℂ E => T x) (M.ann_ann p q)

lemma cre_cre_apply (p q : B) (x : E) : M.cre p (M.cre q x) = M.cre q (M.cre p x) := by
  simpa using congrArg (fun T : Module.End ℂ E => T x) (M.cre_cre p q)

/-- The mean particle number of a mode is `⟨a†a⟩ = ‖a x‖²`. -/
lemma inner_number (p : B) (x : E) : ⟪x, M.cre p (M.ann p x)⟫_ℂ = ((‖M.ann p x‖ ^ 2 : ℝ) : ℂ) := by
  rw [← M.inner_ann, inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-- In the state `v`, mode `p` holds exactly `n p` particles: `a_p† a_p v = n_p v` for every
mode. -/
def HasNumbers (v : E) (n : B → ℕ) : Prop := ∀ p, M.cre p (M.ann p v) = (n p : ℂ) • v

variable {M} {v w : E} {n m : B → ℕ}

namespace HasNumbers

lemma smul (h : M.HasNumbers v n) (c : ℂ) : M.HasNumbers (c • v) n := fun p => by
  rw [map_smul, map_smul, h p, smul_comm]

/-- Taking one particle out lowers the squared norm by the factor `n`. -/
theorem normSq_ann (h : M.HasNumbers v n) (p : B) : ‖M.ann p v‖ ^ 2 = n p * ‖v‖ ^ 2 :=
  normSq_eq_of_inner_eq (by rw [M.inner_ann, h p, inner_smul_right]; push_cast; rfl)

/-- Adding one particle gives the factor `n + 1` (bosonic enhancement). -/
theorem normSq_cre (h : M.HasNumbers v n) (p : B) : ‖M.cre p v‖ ^ 2 = (n p + 1) * ‖v‖ ^ 2 :=
  normSq_eq_of_inner_eq (by
    rw [M.inner_cre, M.ann_cre_apply, h p]; simp [inner_add_right, inner_smul_right, add_mul])

lemma ann_eq_zero (h : M.HasNumbers v n) {p : B} (hp : n p = 0) : M.ann p v = 0 := by
  have := h.normSq_ann p
  rw [hp] at this
  simpa using this

/-- One particle fewer in mode `p`. -/
lemma ann (h : M.HasNumbers v n) (p : B) : M.HasNumbers (M.ann p v) (n - Pi.single p 1) := by
  intro q
  by_cases hq : q = p
  · subst hq
    rcases Nat.eq_zero_or_pos (n q) with h0 | h0
    · rw [h.ann_eq_zero h0]; simp
    · have e := M.ann_cre_apply q q (M.ann q v)
      rw [h q, map_smul, ite_eq_left rfl] at e
      have hn : (((n - Pi.single q 1 : B → ℕ) q : ℕ) : ℂ) = (n q : ℂ) - 1 := by
        simp [Nat.cast_sub h0]
      rw [hn, sub_smul, one_smul, e, add_sub_cancel_right]
  · have e := M.ann_cre_apply p q (M.ann q v)
    rw [ite_eq_right (Ne.symm hq), add_zero, h q, map_smul] at e
    rw [M.ann_ann_apply q p, ← e]
    simp [hq]

/-- One particle more in mode `p`. -/
lemma cre (h : M.HasNumbers v n) (p : B) : M.HasNumbers (M.cre p v) (n + Pi.single p 1) := by
  intro q
  rw [M.ann_cre_apply, map_add, M.cre_cre_apply, h q, map_smul]
  by_cases hq : q = p
  · subst hq; simp [add_smul]
  · simp [hq]

lemma ann_pow (h : M.HasNumbers v n) (p : B) (m : ℕ) :
    M.HasNumbers ((M.ann p ^ m) v) (n - Pi.single p m) := by
  induction m with
  | zero =>
    have e : n - Pi.single p 0 = n := by funext q; simp
    rw [e]; exact h
  | succ m ih =>
    have e : n - Pi.single p (m + 1) = n - Pi.single p m - Pi.single p 1 := by
      funext q
      by_cases hq : q = p
      · subst hq; simp [Nat.sub_sub]
      · simp [hq]
    rw [pow_succ_apply, e]
    exact ih.ann p

lemma cre_pow (h : M.HasNumbers v n) (p : B) (m : ℕ) :
    M.HasNumbers ((M.cre p ^ m) v) (n + Pi.single p m) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ_apply, Pi.single_add, ← add_assoc]
    exact ih.cre p

/-- **Factorial moments of a number state**: `⟨(a†)ᵐ aᵐ⟩ = n(n-1)⋯(n-m+1)`. -/
theorem normSq_ann_pow (h : M.HasNumbers v n) (p : B) (m : ℕ) :
    ‖(M.ann p ^ m) v‖ ^ 2 = (n p).descFactorial m * ‖v‖ ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ_apply, (h.ann_pow p m).normSq_ann, ih, Nat.descFactorial_succ]
    simp [mul_assoc]

/-- `‖(a†)ᵐ v‖² = (n+1)(n+2)⋯(n+m) ‖v‖²`. On the vacuum this is `m!`, the normalisation of the
number state `(a†)ᵐ|0⟩/√m!`. -/
theorem normSq_cre_pow (h : M.HasNumbers v n) (p : B) (m : ℕ) :
    ‖(M.cre p ^ m) v‖ ^ 2 = (n p + 1).ascFactorial m * ‖v‖ ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ_apply, (h.cre_pow p m).normSq_cre, ih, Nat.ascFactorial_succ]
    simp only [Pi.add_apply, Pi.single_eq_same]
    push_cast; ring

/-- **A number state is antibunched**: `g⁽²⁾ = ⟨a†a†aa⟩/⟨a†a⟩² = 1 - 1/n`. -/
theorem g2_number (h : M.HasNumbers v n) (hv : ‖v‖ = 1) {p : B} (hp : n p ≠ 0) :
    ‖(M.ann p ^ 2) v‖ ^ 2 / (‖M.ann p v‖ ^ 2) ^ 2 = 1 - 1 / n p := by
  have h1 : (n p : ℝ) ≠ 0 := by exact_mod_cast hp
  have h2 : ((n p).descFactorial 2 : ℝ) = n p * (n p - 1) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one]
    push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hp)]; ring
  rw [h.normSq_ann_pow, h.normSq_ann, hv, h2]
  field_simp

/-- States with different particle numbers are orthogonal. -/
theorem inner_eq_zero_of_ne (h : M.HasNumbers v n) (h' : M.HasNumbers w m) {p : B}
    (hp : n p ≠ m p) : ⟪v, w⟫_ℂ = 0 := by
  have e : ⟪M.cre p (M.ann p v), w⟫_ℂ = ⟪v, M.cre p (M.ann p w)⟫_ℂ := by
    rw [M.inner_cre, M.inner_ann]
  rw [h p, h' p, inner_smul_left, inner_smul_right] at e
  have h2 : ((n p : ℂ) - m p) * ⟪v, w⟫_ℂ = 0 := by
    rw [sub_mul, sub_eq_zero]; simpa using e
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd (by exact_mod_cast sub_eq_zero.1 h3) hp
  · exact h3

end HasNumbers

end BosonModes

/-! ## B. Fermions -/

/-- Fermion modes labelled by `F` on an inner product space `E`: `ann k` empties mode `k`, its
adjoint `cre k` fills it. -/
structure FermionModes (F E : Type*) [DecidableEq F] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] where
  /-- the annihilation operator `c_k` -/
  ann : F → Module.End ℂ E
  /-- the creation operator `c_k†` -/
  cre : F → Module.End ℂ E
  /-- `cre k` is the adjoint of `ann k` -/
  inner_cre : ∀ k x y, ⟪cre k x, y⟫_ℂ = ⟪x, ann k y⟫_ℂ
  /-- `{c_k, c_l†} = δ_kl` -/
  ann_cre : ∀ k l, ann k * cre l = (if k = l then 1 else 0) - cre l * ann k
  /-- `{c_k, c_l} = 0` -/
  ann_ann : ∀ k l, ann k * ann l = -(ann l * ann k)

namespace FermionModes

variable (M : FermionModes F E)

lemma inner_ann (k : F) (x y : E) : ⟪M.ann k x, y⟫_ℂ = ⟪x, M.cre k y⟫_ℂ := by
  rw [← inner_conj_symm, ← M.inner_cre, inner_conj_symm]

/-- `{c_k†, c_l†} = 0`. -/
lemma cre_cre (k l : F) : M.cre k * M.cre l = -(M.cre l * M.cre k) := by
  ext x
  refine ext_inner_right ℂ fun y => ?_
  have h := congrArg (fun T : Module.End ℂ E => T y) (M.ann_ann l k)
  simp only [mul_apply_eq_comp, LinearMap.neg_apply, inner_neg_left] at h ⊢
  rw [M.inner_cre, M.inner_cre, M.inner_cre, M.inner_cre, h, inner_neg_right]

lemma cre_ann (k l : F) : M.cre k * M.ann l = (if k = l then 1 else 0) - M.ann l * M.cre k := by
  rw [M.ann_cre]; simp [eq_comm]

/-- **Pauli's principle**: a fermion mode can't be emptied twice. -/
theorem ann_self (k : F) : M.ann k * M.ann k = 0 := by
  have h := M.ann_ann k k
  have h2 : (2 : ℂ) • (M.ann k * M.ann k) = 0 := by
    rw [two_smul]; nth_rewrite 1 [h]; simp
  simpa using h2

/-- **Pauli's principle**: a fermion mode can't be filled twice. -/
theorem cre_self (k : F) : M.cre k * M.cre k = 0 := by
  have h := M.cre_cre k k
  have h2 : (2 : ℂ) • (M.cre k * M.cre k) = 0 := by
    rw [two_smul]; nth_rewrite 1 [h]; simp
  simpa using h2

lemma ann_cre_apply (k l : F) (x : E) :
    M.ann k (M.cre l x) = (if k = l then x else 0) - M.cre l (M.ann k x) := by
  have h := congrArg (fun T : Module.End ℂ E => T x) (M.ann_cre k l)
  split_ifs at h ⊢ <;> simpa using h

lemma cre_ann_apply (k l : F) (x : E) :
    M.cre k (M.ann l x) = (if k = l then x else 0) - M.ann l (M.cre k x) := by
  have h := congrArg (fun T : Module.End ℂ E => T x) (M.cre_ann k l)
  split_ifs at h ⊢ <;> simpa using h

lemma ann_ann_apply (k l : F) (x : E) : M.ann k (M.ann l x) = -M.ann l (M.ann k x) := by
  simpa using congrArg (fun T : Module.End ℂ E => T x) (M.ann_ann k l)

lemma cre_cre_apply (k l : F) (x : E) : M.cre k (M.cre l x) = -M.cre l (M.cre k x) := by
  simpa using congrArg (fun T : Module.End ℂ E => T x) (M.cre_cre k l)

lemma ann_self_apply (k : F) (x : E) : M.ann k (M.ann k x) = 0 := by
  simpa using congrArg (fun T : Module.End ℂ E => T x) (M.ann_self k)

lemma cre_self_apply (k : F) (x : E) : M.cre k (M.cre k x) = 0 := by
  simpa using congrArg (fun T : Module.End ℂ E => T x) (M.cre_self k)

/-- In the state `v` the modes in `s` are filled and all others are empty. -/
structure IsFilled (v : E) (s : Finset F) : Prop where
  /-- an empty mode can't be emptied -/
  ann_eq_zero : ∀ k ∉ s, M.ann k v = 0
  /-- a filled mode can't be filled -/
  cre_eq_zero : ∀ k ∈ s, M.cre k v = 0

variable {M} {v w : E} {s t : Finset F}

namespace IsFilled

lemma smul (h : M.IsFilled v s) (c : ℂ) : M.IsFilled (c • v) s where
  ann_eq_zero k hk := by rw [map_smul, h.ann_eq_zero k hk, smul_zero]
  cre_eq_zero k hk := by rw [map_smul, h.cre_eq_zero k hk, smul_zero]

/-- The number operator `c_k† c_k` is `1` on a filled mode. -/
lemma number_of_mem (h : M.IsFilled v s) {k : F} (hk : k ∈ s) : M.cre k (M.ann k v) = v := by
  rw [M.cre_ann_apply, h.cre_eq_zero k hk]; simp

/-- Filling an empty mode. -/
lemma cre (h : M.IsFilled v s) {k : F} (hk : k ∉ s) : M.IsFilled (M.cre k v) (insert k s) where
  ann_eq_zero l hl := by
    rw [Finset.mem_insert, not_or] at hl
    rw [M.ann_cre_apply, ite_eq_right hl.1, h.ann_eq_zero l hl.2]; simp
  cre_eq_zero l hl := by
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact M.cre_self_apply _ _
    · rw [M.cre_cre_apply, h.cre_eq_zero l hl]; simp

/-- Emptying a mode. -/
lemma ann (h : M.IsFilled v s) (k : F) : M.IsFilled (M.ann k v) (s.erase k) where
  ann_eq_zero l hl := by
    rw [Finset.mem_erase, not_and_or, not_not] at hl
    rcases hl with rfl | hl
    · exact M.ann_self_apply _ _
    · rw [M.ann_ann_apply, h.ann_eq_zero l hl]; simp
  cre_eq_zero l hl := by
    rw [Finset.mem_erase] at hl
    rw [M.cre_ann_apply, ite_eq_right hl.1, h.cre_eq_zero l hl.2]; simp

/-- Filling an empty mode keeps the norm. -/
theorem normSq_cre (h : M.IsFilled v s) {k : F} (hk : k ∉ s) : ‖M.cre k v‖ ^ 2 = ‖v‖ ^ 2 := by
  have : ‖M.cre k v‖ ^ 2 = (1 : ℝ) * ‖v‖ ^ 2 := normSq_eq_of_inner_eq (by
    rw [M.inner_cre, M.ann_cre_apply, h.ann_eq_zero k hk]; simp)
  rwa [one_mul] at this

/-- Emptying a filled mode keeps the norm. -/
theorem normSq_ann (h : M.IsFilled v s) {k : F} (hk : k ∈ s) : ‖M.ann k v‖ ^ 2 = ‖v‖ ^ 2 := by
  have : ‖M.ann k v‖ ^ 2 = (1 : ℝ) * ‖v‖ ^ 2 := normSq_eq_of_inner_eq (by
    rw [M.inner_ann, h.number_of_mem hk]; simp)
  rwa [one_mul] at this

/-- States that differ in a filled mode are orthogonal. -/
theorem inner_eq_zero_of_mem (h : M.IsFilled v s) (h' : M.IsFilled w t) {k : F} (hk : k ∈ s)
    (hk' : k ∉ t) : ⟪v, w⟫_ℂ = 0 := by
  rw [← h.number_of_mem hk, M.inner_cre, h'.ann_eq_zero k hk', inner_zero_right]

end IsFilled

end FermionModes

/-! ## C. Both kinds together -/

/-- Boson modes and fermion modes of one system. Operators of different kinds commute. -/
structure MixedModes (B F E : Type*) [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] where
  /-- the boson modes -/
  bose : BosonModes B E
  /-- the fermion modes -/
  fermi : FermionModes F E
  /-- `[a_p, c_k] = 0` -/
  ann_ann : ∀ p k, bose.ann p * fermi.ann k = fermi.ann k * bose.ann p
  /-- `[a_p, c_k†] = 0` -/
  ann_cre : ∀ p k, bose.ann p * fermi.cre k = fermi.cre k * bose.ann p

namespace MixedModes

variable (M : MixedModes B F E)

/-- `[a_p†, c_k] = 0`. -/
lemma cre_ann (p : B) (k : F) :
    M.bose.cre p * M.fermi.ann k = M.fermi.ann k * M.bose.cre p := by
  ext x
  refine ext_inner_right ℂ fun y => ?_
  have h := congrArg (fun T : Module.End ℂ E => T y) (M.ann_cre p k)
  simp only [mul_apply_eq_comp] at h ⊢
  rw [M.bose.inner_cre, M.fermi.inner_ann, M.fermi.inner_ann, M.bose.inner_cre, h]

/-- `[a_p†, c_k†] = 0`. -/
lemma cre_cre (p : B) (k : F) :
    M.bose.cre p * M.fermi.cre k = M.fermi.cre k * M.bose.cre p := by
  ext x
  refine ext_inner_right ℂ fun y => ?_
  have h := congrArg (fun T : Module.End ℂ E => T y) (M.ann_ann p k)
  simp only [mul_apply_eq_comp] at h ⊢
  rw [M.bose.inner_cre, M.fermi.inner_cre, M.fermi.inner_cre, M.bose.inner_cre, h]

variable {M} {v : E} {n : B → ℕ} {s : Finset F}

/-- Removing a fermion leaves the boson numbers alone. -/
lemma hasNumbers_ann (h : M.bose.HasNumbers v n) (k : F) :
    M.bose.HasNumbers (M.fermi.ann k v) n := fun p => by
  have h1 := congrArg (fun T : Module.End ℂ E => T v) (M.ann_ann p k)
  have h2 := congrArg (fun T : Module.End ℂ E => T (M.bose.ann p v)) (M.cre_ann p k)
  simp only [mul_apply_eq_comp] at h1 h2
  rw [h1, h2, h p, map_smul]

/-- Adding a fermion leaves the boson numbers alone. -/
lemma hasNumbers_cre (h : M.bose.HasNumbers v n) (k : F) :
    M.bose.HasNumbers (M.fermi.cre k v) n := fun p => by
  have h1 := congrArg (fun T : Module.End ℂ E => T v) (M.ann_cre p k)
  have h2 := congrArg (fun T : Module.End ℂ E => T (M.bose.ann p v)) (M.cre_cre p k)
  simp only [mul_apply_eq_comp] at h1 h2
  rw [h1, h2, h p, map_smul]

/-- Removing a boson leaves the filled fermion modes alone. -/
lemma isFilled_ann (h : M.fermi.IsFilled v s) (p : B) : M.fermi.IsFilled (M.bose.ann p v) s where
  ann_eq_zero k hk := by
    have h1 := congrArg (fun T : Module.End ℂ E => T v) (M.ann_ann p k)
    simp only [mul_apply_eq_comp] at h1
    rw [← h1, h.ann_eq_zero k hk, map_zero]
  cre_eq_zero k hk := by
    have h1 := congrArg (fun T : Module.End ℂ E => T v) (M.ann_cre p k)
    simp only [mul_apply_eq_comp] at h1
    rw [← h1, h.cre_eq_zero k hk, map_zero]

/-- Adding a boson leaves the filled fermion modes alone. -/
lemma isFilled_cre (h : M.fermi.IsFilled v s) (p : B) : M.fermi.IsFilled (M.bose.cre p v) s where
  ann_eq_zero k hk := by
    have h1 := congrArg (fun T : Module.End ℂ E => T v) (M.cre_ann p k)
    simp only [mul_apply_eq_comp] at h1
    rw [← h1, h.ann_eq_zero k hk, map_zero]
  cre_eq_zero k hk := by
    have h1 := congrArg (fun T : Module.End ℂ E => T v) (M.cre_cre p k)
    simp only [mul_apply_eq_comp] at h1
    rw [← h1, h.cre_eq_zero k hk, map_zero]

end MixedModes

end PhyslibQuantumMechanics.ManyParticles
