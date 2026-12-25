/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.ManyParticles.Modes
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Fock space for bosons and fermions

## Overview

A concrete space on which the rules of `PhyslibQuantumMechanics.ManyParticles.Modes` hold. A basis
state `ket (s, n)` has the fermion modes in the finite set `s` filled and `n p` bosons in mode `p`.
A state is a finite combination of these, and the basis states are orthonormal. The boson operators
carry the factors `√n` and `√(n+1)`. A fermion operator carries the usual sign, one factor `-1` for
every filled mode below it in a chosen order of the modes.

## Key results

* `modes` : the boson and fermion operators satisfy all commutation and anticommutation rules, so
  the structures in `Modes` are not empty.
* `inner_ket` : the basis states are orthonormal.
* `hasNumbers_ket`, `isFilled_ket`, `norm_ket` : `ket (s, n)` is a normalised state with exactly
  these numbers.

## Scope

The space is not completed: it holds finite combinations only, where the unbounded boson operators
are defined everywhere. For bosons alone take `F = Empty`, for fermions alone `B = Empty`.
-/

namespace PhyslibQuantumMechanics.ManyParticles

open scoped InnerProductSpace ComplexConjugate

variable {B F : Type*}

/-- Labels of basis states: the set of filled fermion modes, and the number of bosons in
every mode. -/
abbrev Label (B F : Type*) := Finset F × (B →₀ ℕ)

/-- Finite combinations of basis states. -/
def Fock (B F : Type*) := Label B F →₀ ℂ

namespace Fock

noncomputable instance : AddCommGroup (Fock B F) := inferInstanceAs (AddCommGroup (Label B F →₀ ℂ))
noncomputable instance : Module ℂ (Fock B F) := inferInstanceAs (Module ℂ (Label B F →₀ ℂ))

/-- The basis state with label `i`. -/
noncomputable def ket (i : Label B F) : Fock B F := Finsupp.single i (1 : ℂ)

lemma ext_ket {V : Type*} [AddCommMonoid V] [Module ℂ V] {S T : Fock B F →ₗ[ℂ] V}
    (h : ∀ i, S (ket i) = T (ket i)) : S = T := by
  refine Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_
  exact h i

/-- The coefficient of a basis state. -/
def coef (x : Fock B F) (i : Label B F) : ℂ := (show Label B F →₀ ℂ from x) i

/-- The basis states that occur in `x`. -/
def supp (x : Fock B F) : Finset (Label B F) := (show Label B F →₀ ℂ from x).support

lemma coef_add (x y : Fock B F) (i : Label B F) : coef (x + y) i = coef x i + coef y i := rfl

lemma coef_smul (c : ℂ) (x : Fock B F) (i : Label B F) : coef (c • x) i = c * coef x i := rfl

lemma coef_eq_zero {x : Fock B F} {i : Label B F} (h : i ∉ supp x) : coef x i = 0 :=
  Finsupp.notMem_support_iff.1 h

/-- The inner product. -/
noncomputable def ip (x y : Fock B F) : ℂ := ∑ i ∈ supp x, conj (coef x i) * coef y i

lemma ip_eq (x y : Fock B F) {s : Finset (Label B F)} (hs : supp x ⊆ s) :
    ip x y = ∑ i ∈ s, conj (coef x i) * coef y i :=
  Finset.sum_subset hs fun i _ hi => by rw [coef_eq_zero hi]; simp

lemma ip_conj (x y : Fock B F) : conj (ip y x) = ip x y := by
  classical
  rw [ip_eq y x (s := supp x ∪ supp y) Finset.subset_union_right,
    ip_eq x y (s := supp x ∪ supp y) Finset.subset_union_left, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, Complex.conj_conj, mul_comm]

lemma ip_add_left (x y z : Fock B F) : ip (x + y) z = ip x z + ip y z := by
  classical
  rw [ip_eq (x + y) z (s := supp x ∪ supp y) Finsupp.support_add,
    ip_eq x z (s := supp x ∪ supp y) Finset.subset_union_left,
    ip_eq y z (s := supp x ∪ supp y) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [coef_add, map_add, add_mul]

lemma ip_smul_left (c : ℂ) (x y : Fock B F) : ip (c • x) y = conj c * ip x y := by
  rw [ip_eq (c • x) y (s := supp x) Finsupp.support_smul, ip, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [coef_smul, map_mul, mul_assoc]

lemma ip_self (x : Fock B F) : ip x x = ((∑ i ∈ supp x, ‖coef x i‖ ^ 2 : ℝ) : ℂ) := by
  rw [ip, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

noncomputable instance core : InnerProductSpace.Core ℂ (Fock B F) where
  inner := ip
  conj_inner_symm x y := ip_conj x y
  re_inner_nonneg x := by
    rw [ip_self]
    exact Finset.sum_nonneg fun _ _ => by positivity
  add_left := ip_add_left
  smul_left x y c := ip_smul_left c x y
  definite x h := by
    change ip x x = 0 at h
    rw [ip_self] at h
    have h' : (∑ i ∈ supp x, ‖coef x i‖ ^ 2 : ℝ) = 0 := by exact_mod_cast h
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at h'
    have : supp x = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
      (Finsupp.mem_support_iff.1 hi) (by
        have h1 : coef x i = 0 := by simpa using h' i hi
        exact h1)
    exact Finsupp.support_eq_empty.1 this

noncomputable instance : NormedAddCommGroup (Fock B F) := core.toNormedAddCommGroup
noncomputable instance : InnerProductSpace ℂ (Fock B F) := InnerProductSpace.ofCore core.toCore

lemma inner_def (x y : Fock B F) : ⟪x, y⟫_ℂ = ip x y := rfl

lemma inner_ket [DecidableEq B] [DecidableEq F] (i j : Label B F) :
    ⟪ket i, ket j⟫_ℂ = if i = j then 1 else 0 := by
  classical
  have h : supp (ket i) ⊆ {i} := Finsupp.support_single_subset
  rw [inner_def, ip_eq _ _ h, Finset.sum_singleton]
  change conj ((Finsupp.single i (1 : ℂ) : Label B F →₀ ℂ) i) *
    (Finsupp.single j (1 : ℂ) : Label B F →₀ ℂ) i = _
  simp [Finsupp.single_apply, eq_comm]

/-- Two operators are adjoint when they are adjoint on basis states. -/
lemma adjoint_of_ket {S T : Module.End ℂ (Fock B F)}
    (h : ∀ i j, ⟪S (ket i), ket j⟫_ℂ = ⟪ket i, T (ket j)⟫_ℂ) (x y : Fock B F) :
    ⟪S x, y⟫_ℂ = ⟪x, T y⟫_ℂ := by
  have h1 : ∀ i, ∀ y, ⟪S (ket i), y⟫_ℂ = ⟪ket i, T y⟫_ℂ := by
    intro i
    have : innerₛₗ ℂ (S (ket i)) = innerₛₗ ℂ (ket i) ∘ₗ T :=
      ext_ket fun j => by simpa using h i j
    intro y
    simpa using congrArg (fun L : Fock B F →ₗ[ℂ] ℂ => L y) this
  have : innerₛₗ ℂ y ∘ₗ S = innerₛₗ ℂ (T y) :=
    ext_ket fun i => by
      have := congrArg conj (h1 i y)
      simpa using this
  have h2 := congrArg conj (congrArg (fun L : Fock B F →ₗ[ℂ] ℂ => L x) this)
  simpa using h2

/-! ### The operators -/

variable [DecidableEq B] [LinearOrder F]

/-- The sign of a fermion operator: `-1` for every filled mode below `k`. -/
def sgn (k : F) (s : Finset F) : ℂ := (-1) ^ (s.filter (· < k)).card

lemma sgn_mul_self (k : F) (s : Finset F) : sgn k s * sgn k s = 1 := by
  rw [sgn, ← mul_pow]; simp

lemma conj_sgn (k : F) (s : Finset F) : conj (sgn k s) = sgn k s := by simp [sgn]

lemma sgn_insert {k l : F} {s : Finset F} (hl : l ∉ s) :
    sgn k (insert l s) = if l < k then -sgn k s else sgn k s := by
  rw [sgn, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hl]), pow_succ, sgn]; ring
  · rfl

lemma sgn_erase {k l : F} {s : Finset F} (hl : l ∈ s) :
    sgn k (s.erase l) = if l < k then -sgn k s else sgn k s := by
  have h := sgn_insert (k := k) (Finset.notMem_erase l s)
  rw [Finset.insert_erase hl] at h
  split_ifs at h ⊢ with h1
  · rw [h, neg_neg]
  · exact h.symm

/-- An operator given by its action on basis states. -/
noncomputable def op (g : Label B F → Fock B F) : Module.End ℂ (Fock B F) :=
  Finsupp.linearCombination ℂ g

omit [DecidableEq B] [LinearOrder F] in
@[simp] lemma op_ket (g : Label B F → Fock B F) (i : Label B F) : op g (ket i) = g i := by
  change Finsupp.linearCombination ℂ g (Finsupp.single i 1) = g i
  simp

/-- Removes a boson. -/
noncomputable def lower (q : B) : Module.End ℂ (Fock B F) :=
  op fun i => ((√(i.2 q) : ℝ) : ℂ) • ket (i.1, i.2 - Finsupp.single q 1)

/-- Adds a boson. -/
noncomputable def raise (q : B) : Module.End ℂ (Fock B F) :=
  op fun i => ((√(i.2 q + 1) : ℝ) : ℂ) • ket (i.1, i.2 + Finsupp.single q 1)

/-- Removes a fermion. -/
noncomputable def empty (k : F) : Module.End ℂ (Fock B F) :=
  op fun i => if k ∈ i.1 then sgn k i.1 • ket (i.1.erase k, i.2) else 0

/-- Adds a fermion. -/
noncomputable def fill (k : F) : Module.End ℂ (Fock B F) :=
  op fun i => if k ∈ i.1 then 0 else sgn k i.1 • ket (insert k i.1, i.2)

lemma inner_raise (q : B) (x y : Fock B F) : ⟪raise q x, y⟫_ℂ = ⟪x, lower q y⟫_ℂ := by
  refine adjoint_of_ket (fun i j => ?_) x y
  simp only [raise, lower, op_ket, inner_smul_left, inner_smul_right, inner_ket]
  by_cases h : (i.1, i.2 + Finsupp.single q 1) = j
  · subst h
    simp
  · rw [ite_eq_right h]
    by_cases h' : i = (j.1, j.2 - Finsupp.single q 1)
    · have hq : j.2 q = 0 := by
        by_contra hq
        refine h ?_
        rw [h']
        refine Prod.ext rfl (Finsupp.ext fun r => ?_)
        by_cases hr : q = r
        · subst hr; simp; omega
        · simp [hr]
      simp [hq]
    · rw [ite_eq_right h']; simp

lemma inner_fill (k : F) (x y : Fock B F) : ⟪fill k x, y⟫_ℂ = ⟪x, empty k y⟫_ℂ := by
  refine adjoint_of_ket (fun i j => ?_) x y
  simp only [fill, empty, op_ket]
  by_cases hi : k ∈ i.1
  · rw [ite_eq_left hi, inner_zero_left]
    split_ifs with hj
    · rw [inner_smul_right, inner_ket, ite_eq_right, mul_zero]
      rintro rfl
      simp at hi
    · simp
  · rw [ite_eq_right hi, inner_smul_left, inner_ket, conj_sgn]
    split_ifs with h hj hj
    · subst h
      rw [inner_smul_right, inner_ket]
      simp only [Finset.erase_insert hi, sgn_insert hi, lt_irrefl, ite_false]
      simp
    · subst h; simp at hj
    · rw [inner_smul_right, inner_ket, ite_eq_right, mul_zero, mul_zero]
      intro h'
      refine h ?_
      rw [h']
      simp [Finset.insert_erase hj]
    · simp

omit [LinearOrder F] in
lemma ccr (p q : B) : (lower p * raise q : Module.End ℂ (Fock B F)) =
    raise q * lower p + if p = q then 1 else 0 := by
  refine ext_ket fun i => ?_
  by_cases h : p = q
  · subst h
    simp only [mul_apply_eq_comp, LinearMap.add_apply, raise, lower, op_ket, map_smul,
      ite_true, one_apply_eq_self, smul_smul]
    have e1 : i.2 + Finsupp.single p 1 - Finsupp.single p 1 = i.2 := by
      ext r; simp
    rw [e1]
    by_cases hz : i.2 p = 0
    · simp [hz]
    · have e2 : i.2 - Finsupp.single p 1 + Finsupp.single p 1 = i.2 := by
        ext r
        by_cases hr : p = r
        · subst hr; simp; omega
        · simp [hr]
      have e3 : (((i.2 - Finsupp.single p 1 : B →₀ ℕ) p : ℕ) : ℝ) + 1 = i.2 p := by
        have : (i.2 - Finsupp.single p 1 : B →₀ ℕ) p = i.2 p - 1 := by simp
        rw [this, Nat.cast_sub (by omega)]; simp
      rw [e2, e3]
      have e4 : (((i.2 + Finsupp.single p 1 : B →₀ ℕ) p : ℕ) : ℝ) = i.2 p + 1 := by simp
      rw [e4, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
        Real.mul_self_sqrt (by positivity)]
      change _ = _ + ket i
      rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
  · simp only [mul_apply_eq_comp, raise, lower, op_ket, map_smul, ite_eq_right h, add_zero,
      smul_smul]
    have e1 : (i.2 + Finsupp.single q 1 : B →₀ ℕ) p = i.2 p := by
      simp [Ne.symm h]
    have e2 : (i.2 - Finsupp.single p 1 : B →₀ ℕ) q = i.2 q := by
      simp [h]
    rw [e1, e2, mul_comm]
    congr 3
    ext r
    by_cases hr : p = r
    · subst hr; simp [Ne.symm h]
    · simp [Finsupp.single_apply, hr]

omit [LinearOrder F] in
lemma lower_lower (p q : B) :
    (lower p * lower q : Module.End ℂ (Fock B F)) = lower q * lower p := by
  refine ext_ket fun i => ?_
  by_cases h : p = q
  · rw [h]
  simp only [mul_apply_eq_comp, lower, op_ket, map_smul, smul_smul]
  have e1 : (i.2 - Finsupp.single q 1 : B →₀ ℕ) p = i.2 p := by simp [Ne.symm h]
  have e2 : (i.2 - Finsupp.single p 1 : B →₀ ℕ) q = i.2 q := by simp [h]
  rw [e1, e2, mul_comm, tsub_right_comm]

omit [DecidableEq B] in
lemma car (k l : F) : (empty k * fill l : Module.End ℂ (Fock B F)) =
    (if k = l then 1 else 0) - fill l * empty k := by
  refine ext_ket fun i => ?_
  by_cases h : k = l
  · subst h
    by_cases hk : k ∈ i.1
    · simp [mul_apply_eq_comp, empty, fill, hk, smul_smul, sgn_erase hk, sgn_mul_self,
        Finset.insert_erase hk]
    · simp [mul_apply_eq_comp, empty, fill, hk, smul_smul, sgn_insert hk, sgn_mul_self,
        Finset.erase_insert hk]
  · by_cases hl : l ∈ i.1
    · have : l ∈ i.1.erase k := Finset.mem_erase.2 ⟨Ne.symm h, hl⟩
      by_cases hk : k ∈ i.1 <;>
        simp [mul_apply_eq_comp, empty, fill, hl, hk, h, this]
    · by_cases hk : k ∈ i.1
      · have e : (insert l i.1).erase k = insert l (i.1.erase k) := by
          rw [Finset.erase_insert_of_ne (Ne.symm h)]
        have hl' : l ∉ i.1.erase k := fun h' => hl (Finset.mem_of_mem_erase h')
        have a1 : empty k (fill l (ket i)) =
            (sgn l i.1 * sgn k (insert l i.1)) • ket (insert l (i.1.erase k), i.2) := by
          simp [empty, fill, hl, hk, smul_smul, e]
        have a2 : fill l (empty k (ket i)) =
            (sgn k i.1 * sgn l (i.1.erase k)) • ket (insert l (i.1.erase k), i.2) := by
          simp [empty, fill, hl', hk, smul_smul]
        rw [mul_apply_eq_comp, LinearMap.sub_apply, mul_apply_eq_comp, a1, a2, ite_eq_right h,
          LinearMap.zero_apply, zero_sub, ← neg_smul, sgn_insert hl, sgn_erase hk]
        congr 1
        rcases lt_trichotomy k l with hkl | hkl | hkl
        · rw [ite_eq_right (not_lt.2 hkl.le), ite_eq_left hkl]; ring
        · exact absurd hkl h
        · rw [ite_eq_left hkl, ite_eq_right (not_lt.2 hkl.le)]; ring
      · simp [mul_apply_eq_comp, empty, fill, hl, hk, h]

omit [DecidableEq B] in
lemma empty_empty (k l : F) : (empty k * empty l : Module.End ℂ (Fock B F)) =
    -(empty l * empty k) := by
  refine ext_ket fun i => ?_
  by_cases h : k = l
  · subst h
    by_cases hk : k ∈ i.1 <;> simp [mul_apply_eq_comp, empty, hk]
  · by_cases hl : l ∈ i.1 <;> by_cases hk : k ∈ i.1
    · simp only [mul_apply_eq_comp, LinearMap.neg_apply, empty, op_ket, map_smul,
        Finset.mem_erase, ne_eq, h, Ne.symm h, not_false_eq_true, hl, hk, and_self, ite_true,
        smul_smul, sgn_erase hl, sgn_erase hk, ← neg_smul]
      rw [Finset.erase_right_comm]
      congr 1
      rcases lt_trichotomy k l with hkl | hkl | hkl
      · simp [hkl, not_lt.2 hkl.le]; ring
      · exact absurd hkl h
      · simp [hkl, not_lt.2 hkl.le]; ring
    · simp [mul_apply_eq_comp, empty, hl, hk]
    · simp [mul_apply_eq_comp, empty, hl, hk]
    · simp [mul_apply_eq_comp, empty, hl, hk]

omit [DecidableEq B] in
lemma lower_empty (p : B) (k : F) :
    (lower p * empty k : Module.End ℂ (Fock B F)) = empty k * lower p := by
  refine ext_ket fun i => ?_
  by_cases hk : k ∈ i.1
  · simp only [mul_apply_eq_comp, empty, lower, op_ket, ite_eq_left hk, map_smul]
    rw [smul_comm]
  · simp [empty, lower, hk]

omit [DecidableEq B] in
lemma lower_fill (p : B) (k : F) :
    (lower p * fill k : Module.End ℂ (Fock B F)) = fill k * lower p := by
  refine ext_ket fun i => ?_
  by_cases hk : k ∈ i.1
  · simp [fill, lower, hk]
  · simp only [mul_apply_eq_comp, fill, lower, op_ket, ite_eq_right hk, map_smul]
    rw [smul_comm]

/-- **The rules hold**: the operators of this space are boson and fermion modes that commute with
each other. -/
noncomputable def modes : MixedModes B F (Fock B F) where
  bose :=
    { ann := lower
      cre := raise
      inner_cre := inner_raise
      ann_cre := ccr
      ann_ann := lower_lower }
  fermi :=
    { ann := empty
      cre := fill
      inner_cre := inner_fill
      ann_cre := car
      ann_ann := empty_empty }
  ann_ann := lower_empty
  ann_cre := lower_fill

/-- A basis state has a definite number of bosons in every mode. -/
theorem hasNumbers_ket (i : Label B F) : (modes : MixedModes B F (Fock B F)).bose.HasNumbers
    (ket i) i.2 := fun q => by
  have h := congrArg (fun T : Module.End ℂ (Fock B F) => T (ket i)) (ccr (B := B) (F := F) q q)
  simp only [mul_apply_eq_comp, LinearMap.add_apply, ite_true, one_apply_eq_self] at h
  change raise q (lower q (ket i)) = _
  rw [← add_left_inj (ket i), ← h]
  have e1 : i.2 + Finsupp.single q 1 - Finsupp.single q 1 = i.2 := by ext r; simp
  have e2 : (((i.2 + Finsupp.single q 1 : B →₀ ℕ) q : ℕ) : ℝ) = i.2 q + 1 := by simp
  simp only [raise, lower, op_ket, map_smul, smul_smul]
  rw [e1, e2, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  change (((i.2 q : ℝ) + 1 : ℝ) : ℂ) • ket i = _
  push_cast
  rw [add_smul, one_smul]

/-- In a basis state exactly the fermion modes of its label are filled. -/
theorem isFilled_ket (i : Label B F) : (modes : MixedModes B F (Fock B F)).fermi.IsFilled
    (ket i) i.1 where
  ann_eq_zero k hk := by simp [modes, empty, hk]
  cre_eq_zero k hk := by simp [modes, fill, hk]

theorem norm_ket (i : Label B F) : ‖(ket i : Fock B F)‖ = 1 := by
  have h : ⟪(ket i : Fock B F), ket i⟫_ℂ = 1 := by rw [inner_ket, ite_eq_left rfl]
  rw [inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖(ket i : Fock B F)‖ ^ 2 = 1 := Complex.ofReal_injective (by
    rw [Complex.ofReal_one, ← h]; push_cast; rfl)
  nlinarith [norm_nonneg (ket i : Fock B F)]

end Fock

end PhyslibQuantumMechanics.ManyParticles
