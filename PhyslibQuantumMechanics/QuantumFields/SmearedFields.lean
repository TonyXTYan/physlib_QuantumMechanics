/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.ManyParticles.FockSpace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Fields with infinitely many modes

## Overview

A particle in space has infinitely many modes. A field with a weight `f`, any vector of the space of
one-particle states, is then an infinite sum over them. This file shows that the sum converges and
that the fields follow the usual rules for every `f` and `g`, without a cut-off.

Fermion fields are bounded operators on the completed Fock space. Boson fields aren't, so their
domain has to be stated. It is the space `E` of the states that fill finitely many modes, such as
the finite combinations of number states. Removing a boson stays in `E`. Adding one leads into the
completion, and the rule is stated between any two states of `E`.

## Key results

* `ModeRules` : the rules for the modes, for bosons (`η = 1`) and fermions (`η = -1`) at once.
* `ModeRules.hasSum_create` : the sum that adds a particle in the state `f` converges.
* `ModeRules.inner_create` : adding and removing a particle are adjoint to each other.
* `ModeRules.inner_create_create` : `⟨a†(f)v | a†(g)w⟩ = ⟨f|g⟩⟨v|w⟩ + η ⟨a(g)v | a(f)w⟩`.
* `FermionField.anticommutator` : **`χ(f)χ†(g) + χ†(g)χ(f) = ⟨f|g⟩` on the whole space.**
* `bosonRules`, `fermionRules`, `finite_fock` : the modes of the Fock space satisfy the hypotheses.

## Hypotheses

The modes are a Hilbert basis of the space of one-particle states, for instance of the
square-integrable functions on space. Every state of `E` fills finitely many modes. The boson rule
is the commutator between states of `E`, not an equation between operators on a larger domain.
-/

namespace PhyslibQuantumMechanics.QuantumFields

open PhyslibQuantumMechanics.ManyParticles UniformSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology

noncomputable section

variable {B E H : Type*} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The rules for the operators of the modes, with `η = 1` for bosons and `η = -1` for fermions.
Every state fills finitely many modes, out of infinitely many. -/
structure ModeRules (η : ℝ) (ann cre : B → Module.End ℂ E) : Prop where
  /-- `cre n` is the adjoint of `ann n` -/
  inner_cre : ∀ n x y, ⟪cre n x, y⟫_ℂ = ⟪x, ann n y⟫_ℂ
  /-- `a_n a†_k = δ_nk + η a†_k a_n` -/
  ann_cre : ∀ n k x, ann n (cre k x) = (if n = k then x else 0) + (η : ℂ) • cre k (ann n x)
  /-- finitely many modes are filled -/
  finite : ∀ x, {n | ann n x ≠ 0}.Finite

namespace ModeRules

variable {η : ℝ} {ann cre : B → Module.End ℂ E} (R : ModeRules η ann cre) (b : HilbertBasis B ℂ H)

/-- The modes that a state fills. -/
def filled (v : E) : Finset B := (R.finite v).toFinset

lemma ann_eq_zero {v : E} {n : B} (h : n ∉ R.filled v) : ann n v = 0 := by
  simpa [filled] using h

/-- The field operator that removes a particle in the state `f`. -/
def annihilate (f : H) (v : E) : E := ∑ n ∈ R.filled v, ⟪f, b n⟫_ℂ • ann n v

/-- The field operator that adds a particle in the state `f`. It leads out of the space of finite
combinations, into its completion. -/
def create (_ : ModeRules η ann cre) (f : H) (v : E) : Completion E :=
  ∑' n, ⟪b n, f⟫_ℂ • (cre n v : Completion E)

lemma annihilate_eq (f : H) {v : E} {s : Finset B} (hs : R.filled v ⊆ s) :
    R.annihilate b f v = ∑ n ∈ s, ⟪f, b n⟫_ℂ • ann n v :=
  Finset.sum_subset hs fun n _ hn => by rw [R.ann_eq_zero hn, smul_zero]

include R in
lemma inner_cre_cre (n k : B) (v w : E) : ⟪cre n v, cre k w⟫_ℂ =
    (if n = k then ⟪v, w⟫_ℂ else 0) + η * ⟪ann k v, ann n w⟫_ℂ := by
  rw [R.inner_cre, R.ann_cre, inner_add_right, inner_smul_right, ← inner_conj_symm v (cre k _),
    R.inner_cre, inner_conj_symm]
  split_ifs <;> simp

/-- A bound for finite sums, the same for all of them. -/
lemma norm_sum_sq_le (hη : |η| ≤ 1) (c : B → ℂ) (v : E) (t : Finset B) :
    ‖∑ n ∈ t, c n • cre n v‖ ^ 2 ≤
      (∑ n ∈ t, ‖c n‖ ^ 2) * (‖v‖ ^ 2 + ∑ n ∈ R.filled v, ‖ann n v‖ ^ 2) := by
  have h1 : ⟪∑ n ∈ t, c n • cre n v, ∑ n ∈ t, c n • cre n v⟫_ℂ =
      (∑ n ∈ t, ‖c n‖ ^ 2 : ℝ) * (‖v‖ ^ 2 : ℝ) +
      η * (‖∑ n ∈ t, conj (c n) • ann n v‖ ^ 2 : ℝ) := by
    have e1 : ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have e2 : ((‖∑ n ∈ t, conj (c n) • ann n v‖ ^ 2 : ℝ) : ℂ) =
        ⟪∑ n ∈ t, conj (c n) • ann n v, ∑ n ∈ t, conj (c n) • ann n v⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [e1, e2]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, R.inner_cre_cre,
      Complex.conj_conj, Finset.mul_sum]
    have h3 : ∀ k n, c k * (conj (c n) * ((if n = k then ⟪v, v⟫_ℂ else 0) +
        η * ⟪ann k v, ann n v⟫_ℂ)) = (if n = k then ((‖c k‖ ^ 2 : ℝ) : ℂ) * ⟪v, v⟫_ℂ else 0) +
        η * (conj (c n) * (c k * ⟪ann k v, ann n v⟫_ℂ)) := fun k n => by
      by_cases h : n = k
      · subst h
        rw [ite_eq_left rfl, ite_eq_left rfl, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        ring
      · rw [ite_eq_right h, ite_eq_right h]; ring
    simp only [h3, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.sum_ite_eq', ite_eq_left hk]
    · rw [Finset.sum_comm]
      simp only [← Finset.mul_sum]
  have h2 : ‖∑ n ∈ t, c n • cre n v‖ ^ 2 = (∑ n ∈ t, ‖c n‖ ^ 2) * ‖v‖ ^ 2 +
      η * ‖∑ n ∈ t, conj (c n) • ann n v‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K] at h1
    apply Complex.ofReal_injective
    push_cast at h1 ⊢
    exact h1
  have h3 : ‖∑ n ∈ t, conj (c n) • ann n v‖ ^ 2 ≤
      (∑ n ∈ t, ‖c n‖ ^ 2) * ∑ n ∈ R.filled v, ‖ann n v‖ ^ 2 := by
    have h4 : ‖∑ n ∈ t, conj (c n) • ann n v‖ ≤ ∑ n ∈ t, ‖c n‖ * ‖ann n v‖ :=
      (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun n _ => by
        rw [norm_smul, RCLike.norm_conj]))
    have h5 : ∑ n ∈ t, ‖ann n v‖ ^ 2 ≤ ∑ n ∈ R.filled v, ‖ann n v‖ ^ 2 := by
      rw [← Finset.sum_inter_add_sum_sdiff t (R.filled v), Finset.sum_eq_zero (s := t \ _),
        add_zero]
      · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          fun _ _ _ => by positivity
      · intro n hn
        rw [R.ann_eq_zero (Finset.mem_sdiff.1 hn).2]; simp
    calc _ ≤ (∑ n ∈ t, ‖c n‖ * ‖ann n v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      _ ≤ (∑ n ∈ t, ‖c n‖ ^ 2) * ∑ n ∈ t, ‖ann n v‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h5
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h6 : η * ‖∑ n ∈ t, conj (c n) • ann n v‖ ^ 2 ≤ ‖∑ n ∈ t, conj (c n) • ann n v‖ ^ 2 :=
    mul_le_of_le_one_left (by positivity) ((le_abs_self η).trans hη)
  rw [h2, mul_add]
  linarith

omit [DecidableEq B] in
lemma summable_sq (f : H) : Summable fun n => ‖⟪b n, f⟫_ℂ‖ ^ 2 := 
  b.orthonormal.inner_products_summable f

/-- The sum over all modes converges. -/
lemma hasSum_create (hη : |η| ≤ 1) (f : H) (v : E) :
    HasSum (fun n => ⟪b n, f⟫_ℂ • (cre n v : Completion E)) (R.create b f v) := by
  refine Summable.hasSum (summable_iff_vanishing_norm.2 fun ε hε => ?_)
  set K := ‖v‖ ^ 2 + ∑ n ∈ R.filled v, ‖ann n v‖ ^ 2
  have hK : 0 ≤ K := add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 (summable_sq b f) (ε ^ 2 / (K + 1))
    (by positivity)
  refine ⟨s, fun t ht => ?_⟩
  have h1 := hs t ht
  have h0 : 0 ≤ ∑ n ∈ t, ‖⟪b n, f⟫_ℂ‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_of_nonneg h0, lt_div_iff₀ (by positivity)] at h1
  have h2 := R.norm_sum_sq_le hη (fun n => ⟪b n, f⟫_ℂ) v t
  have h3 : ∑ n ∈ t, ⟪b n, f⟫_ℂ • (cre n v : Completion E) =
      ((∑ n ∈ t, ⟪b n, f⟫_ℂ • cre n v : E) : Completion E) := by
    refine (Eq.trans (map_sum (Completion.toComplₗᵢ (𝕜 := ℂ) (E := E))
      (fun n => ⟪b n, f⟫_ℂ • cre n v) t) (Finset.sum_congr rfl fun n _ => ?_)).symm
    exact Completion.coe_smul _ _
  rw [h3, Completion.norm_coe]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le (h2.trans_lt ?_)
  nlinarith

/-- **The two operators are adjoint.** -/
theorem inner_create (hη : |η| ≤ 1) (f : H) (v w : E) :
    ⟪R.create b f v, (w : Completion E)⟫_ℂ = ⟪v, R.annihilate b f w⟫_ℂ := by
  have h1 := (R.hasSum_create b hη f v).mapL ((innerSL ℂ).flip (w : Completion E))
  have h2 : HasSum (fun n => ⟪⟪b n, f⟫_ℂ • (cre n v : Completion E), (w : Completion E)⟫_ℂ)
      ⟪R.create b f v, (w : Completion E)⟫_ℂ := h1
  refine h2.unique ?_
  have h3 : ∀ n, ⟪⟪b n, f⟫_ℂ • (cre n v : Completion E), (w : Completion E)⟫_ℂ =
      ⟪v, ⟪f, b n⟫_ℂ • ann n w⟫_ℂ := fun n => by
    rw [inner_smul_left, inner_conj_symm, Completion.inner_coe, R.inner_cre, inner_smul_right]
  simp only [h3]
  rw [annihilate, inner_sum]
  exact hasSum_sum_of_ne_finset_zero fun n hn => by rw [R.ann_eq_zero hn]; simp

/-- **The rule for two smeared fields**, between any two finite combinations of states. -/
theorem inner_create_create (hη : |η| ≤ 1) (f g : H) (v w : E) :
    ⟪R.create b f v, R.create b g w⟫_ℂ =
      ⟪f, g⟫_ℂ * ⟪v, w⟫_ℂ + η * ⟪R.annihilate b g v, R.annihilate b f w⟫_ℂ := by
  have inner1 : ∀ n, ⟪(cre n v : Completion E), R.create b g w⟫_ℂ =
      ⟪b n, g⟫_ℂ * ⟪v, w⟫_ℂ + η * ⟪R.annihilate b g v, ann n w⟫_ℂ := fun n => by
    have h1 := (R.hasSum_create b hη g w).mapL (innerSL ℂ (cre n v : Completion E))
    have h2 : HasSum (fun k => ⟪(cre n v : Completion E), ⟪b k, g⟫_ℂ • (cre k w : Completion E)⟫_ℂ)
      ⟪(cre n v : Completion E), R.create b g w⟫_ℂ := h1
    refine h2.unique ?_
    have h3 : ∀ k, ⟪(cre n v : Completion E), ⟪b k, g⟫_ℂ • (cre k w : Completion E)⟫_ℂ =
        (if k = n then ⟪b n, g⟫_ℂ * ⟪v, w⟫_ℂ else 0) +
          η * ⟪⟪g, b k⟫_ℂ • ann k v, ann n w⟫_ℂ := fun k => by
      rw [inner_smul_right, Completion.inner_coe, R.inner_cre_cre, inner_smul_left, inner_conj_symm]
      by_cases h : k = n
      · subst h; simp; ring
      · simp [h, Ne.symm h]; ring
    simp only [h3]
    refine (hasSum_ite_eq n _).add (HasSum.mul_left _ ?_)
    rw [annihilate, sum_inner]
    exact hasSum_sum_of_ne_finset_zero fun k hk => by rw [R.ann_eq_zero hk]; simp
  have h1 := (R.hasSum_create b hη f v).mapL ((innerSL ℂ).flip (R.create b g w))
  have h2 : HasSum (fun n => ⟪⟪b n, f⟫_ℂ • (cre n v : Completion E), R.create b g w⟫_ℂ)
      ⟪R.create b f v, R.create b g w⟫_ℂ := h1
  refine h2.unique ?_
  have h3 : ∀ n, ⟪⟪b n, f⟫_ℂ • (cre n v : Completion E), R.create b g w⟫_ℂ =
      ⟪f, b n⟫_ℂ * ⟪b n, g⟫_ℂ * ⟪v, w⟫_ℂ +
        η * ⟪R.annihilate b g v, ⟪f, b n⟫_ℂ • ann n w⟫_ℂ := fun n => by
    rw [inner_smul_left, inner_conj_symm, inner1, inner_smul_right]; ring
  simp only [h3]
  refine ((b.hasSum_inner_mul_inner f g).mul_right _).add (HasSum.mul_left _ ?_)
  rw [R.annihilate_eq b f (v := w) (Finset.Subset.refl _), inner_sum]
  exact hasSum_sum_of_ne_finset_zero fun n hn => by rw [R.ann_eq_zero hn]; simp

/-- `create f` is linear. -/
def createMap (hη : |η| ≤ 1) (f : H) : E →ₗ[ℂ] Completion E where
  toFun := R.create b f
  map_add' v w := by
    refine (R.hasSum_create b hη f (v + w)).unique ?_
    have := (R.hasSum_create b hη f v).add (R.hasSum_create b hη f w)
    simpa only [map_add, Completion.coe_add, smul_add] using this
  map_smul' c v := by
    rw [RingHom.id_apply]
    refine (R.hasSum_create b hη f (c • v)).unique ?_
    have := (R.hasSum_create b hη f v).const_smul c
    simpa only [map_smul, Completion.coe_smul, smul_comm c] using this

end ModeRules

/-! ### Bosons -/

/-- Boson modes give the rules with `η = 1`. -/
theorem bosonRules (M : BosonModes B E) (h : ∀ x, {n | M.ann n x ≠ 0}.Finite) :
    ModeRules 1 M.ann M.cre where
  inner_cre := M.inner_cre
  ann_cre n k x := by
    have := congrArg (fun T : Module.End ℂ E => T x) (M.ann_cre n k)
    by_cases hnk : n = k <;> simpa [hnk, add_comm] using this
  finite := h

/-- Fermion modes give the rules with `η = -1`. -/
theorem fermionRules (M : FermionModes B E) (h : ∀ x, {n | M.ann n x ≠ 0}.Finite) :
    ModeRules (-1) M.ann M.cre where
  inner_cre := M.inner_cre
  ann_cre n k x := by
    have := congrArg (fun T : Module.End ℂ E => T x) (M.ann_cre n k)
    by_cases hnk : n = k <;> simpa [hnk, sub_eq_add_neg] using this
  finite := h

/-- On the Fock space of finite combinations every state fills finitely many modes. -/
theorem finite_fock {B F : Type*} [DecidableEq B] [LinearOrder F] (x : Fock B F) :
    {n | (Fock.modes (B := B) (F := F)).bose.ann n x ≠ 0}.Finite ∧
      {n | (Fock.modes (B := B) (F := F)).fermi.ann n x ≠ 0}.Finite := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨Set.finite_empty.subset fun n hn => hn (map_zero _),
      Set.finite_empty.subset fun n hn => hn (map_zero _)⟩
  | add x y hx hy =>
    constructor
    · refine (hx.1.union hy.1).subset fun n hn => ?_
      by_contra h
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
      exact hn ((map_add _ _ _).trans (by rw [h.1, h.2, add_zero]))
    · refine (hx.2.union hy.2).subset fun n hn => ?_
      by_contra h
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
      exact hn ((map_add _ _ _).trans (by rw [h.1, h.2, add_zero]))
  | single i c =>
    have e : (Finsupp.single i c : Label B F →₀ ℂ) = c • (Fock.ket i : Fock B F) := by
      change _ = c • Finsupp.single i (1 : ℂ)
      simp
    constructor
    · refine i.2.support.finite_toSet.subset fun n hn => ?_
      by_contra h
      refine hn ?_
      rw [e]
      refine (map_smul _ _ _).trans ?_
      rw [(Fock.hasNumbers_ket i).ann_eq_zero (Finsupp.notMem_support_iff.1 h), smul_zero]
    · refine i.1.finite_toSet.subset fun n hn => ?_
      by_contra h
      refine hn ?_
      rw [e]
      refine (map_smul _ _ _).trans ?_
      rw [(Fock.isFilled_ket i).ann_eq_zero n h, smul_zero]

/-! ### Fermions: bounded operators on the completed space -/

namespace FermionField

variable (M : FermionModes B E) (h : ∀ x, {n | M.ann n x ≠ 0}.Finite) (b : HilbertBasis B ℂ H)

lemma norm_create_le (f : H) (v : E) :
    ‖(fermionRules M h).create b f v‖ ≤ ‖f‖ * ‖v‖ := by
  have e := (fermionRules M h).inner_create_create b (by norm_num) f f v v
  simp only [inner_self_eq_norm_sq_to_K] at e
  have e' : ‖(fermionRules M h).create b f v‖ ^ 2 =
      ‖f‖ ^ 2 * ‖v‖ ^ 2 - ‖(fermionRules M h).annihilate b f v‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast at e ⊢
    linear_combination e
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [sq_nonneg ‖(fermionRules M h).annihilate b f v‖]

/-- The operator `χ†(f)` on the completed Fock space. -/
def cre (f : H) : Completion E →L[ℂ] Completion E :=
  (((fermionRules M h).createMap b (by norm_num) f).mkContinuous ‖f‖
    (norm_create_le M h b f)).extend
      (Completion.toComplₗᵢ (𝕜 := ℂ) (E := E)).toContinuousLinearMap

lemma cre_coe (f : H) (v : E) :
    cre M h b f (v : Completion E) = (fermionRules M h).create b f v :=
  ContinuousLinearMap.extend_eq
    (e := (Completion.toComplₗᵢ (𝕜 := ℂ) (E := E)).toContinuousLinearMap)
    _ Completion.denseRange_coe (Completion.isUniformInducing_coe E) v

/-- The operator `χ(f)`, its adjoint. -/
def ann (f : H) : Completion E →L[ℂ] Completion E := ContinuousLinearMap.adjoint (cre M h b f)

lemma ann_coe (f : H) (v : E) :
    ann M h b f (v : Completion E) = ((fermionRules M h).annihilate b f v : E) := by
  refine ext_inner_left ℂ fun y => ?_
  induction y using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih w =>
    rw [ann, ContinuousLinearMap.adjoint_inner_right, cre_coe,
      ModeRules.inner_create _ _ (by norm_num), Completion.inner_coe]

/-- **`χ(f) χ†(g) + χ†(g) χ(f) = ⟨f|g⟩`** as bounded operators on the completed Fock space, for all
`f` and `g` in the one-particle space. -/
theorem anticommutator (f g : H) :
    ann M h b f * cre M h b g + cre M h b g * ann M h b f =
      ⟪f, g⟫_ℂ • (1 : Completion E →L[ℂ] Completion E) := by
  ext x
  refine ext_inner_left ℂ fun y => ?_
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih w =>
    induction y using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih v =>
      change ⟪(v : Completion E), ann M h b f (cre M h b g w) + cre M h b g (ann M h b f w)⟫_ℂ =
        ⟪(v : Completion E), ⟪f, g⟫_ℂ • (w : Completion E)⟫_ℂ
      have e1 : ⟪(v : Completion E), cre M h b g (ann M h b f w)⟫_ℂ =
          ⟪ann M h b g v, ann M h b f w⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      rw [inner_add_right, e1, ann, ContinuousLinearMap.adjoint_inner_right, ← ann, cre_coe,
        cre_coe, ModeRules.inner_create_create _ _ (by norm_num), ann_coe, ann_coe,
        Completion.inner_coe, inner_smul_right, Completion.inner_coe]
      push_cast
      ring

end FermionField

end

end PhyslibQuantumMechanics.QuantumFields
