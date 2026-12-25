/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.ManyParticles.Modes
import PhyslibQuantumMechanics.ManyParticles.ThermalState
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Paired states of bosons and fermions

## Overview

A collision, a down-converting crystal or a pairing interaction fills the modes `a_k` and `b_k` in
pairs. The state is killed by `a_k - t_k b_k†` and `b_k - ε t_k a_k†`. This file shows that Wick's
theorem holds in every such state and builds the states.

For bosons the state is an infinite combination of number states, so the Fock space of finite
combinations in `FockSpace` does not hold it. `SmoothFock` does: its states are the amplitudes `c(n)`
for which `∑ |c(n)|² (N + 1)^k` is finite for every power `k` of the particle number `N`. Every
product of ladder operators is defined on them.

## Key results

* `SmoothFock.modes` : the boson rules hold on `SmoothFock`.
* `isPaired_bose`, `isPaired_fermi` : a normalised vector with `a_k Ω = t_k b_k† Ω` and
  `b_k Ω = ε t_k a_k† Ω` gives a state that satisfies `IsPaired`, hence Wick's theorem.
* `SmoothFock.exists_paired` : **such a boson state exists** for any number of pairs of modes, also
  infinitely many, when `|t_k| < 1` and `∑ |t_k|²` is finite: `Ω ∝ ∑ ∏ t_k^{n_k} |n, n⟩`.
* `exists_paired_fermi` : **such a fermion state exists** for finitely many pairs of modes and any
  `t_k`: `Ω ∝ ∏ (1 + t_k a_k† b_k†)|0⟩`.

## Scope

Each `a_k` is paired with one `b_k`. A general pair state takes this form in its Schmidt modes.
-/

namespace PhyslibQuantumMechanics.ManyParticles

open scoped InnerProductSpace ComplexConjugate

/-! ## A. The mean in a pure state -/

section vector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The mean `⟨Ω|X|Ω⟩` as a linear functional of the operator `X`. -/
noncomputable def vectorMean (Ω : E) : Module.End ℂ E →ₗ[ℂ] ℂ where
  toFun X := ⟪Ω, X Ω⟫_ℂ
  map_add' X Y := by rw [LinearMap.add_apply, inner_add_right]
  map_smul' c X := by rw [LinearMap.smul_apply, inner_smul_right]; rfl

lemma vectorMean_apply (Ω : E) (X : Module.End ℂ E) : vectorMean Ω X = ⟪Ω, X Ω⟫_ℂ := rfl

variable {K : Type*} [DecidableEq K]

lemma BosonModes.isLadder {B : Type*} [DecidableEq B] (M : BosonModes B E) :
    IsLadder 1 M.ann M.cre where
  sq := one_mul 1
  ann_cre p q := by rw [one_smul, M.ann_cre]
  ann_ann p q := by rw [one_smul, M.ann_ann]
  cre_cre p q := by rw [one_smul, M.cre_cre]

lemma FermionModes.isLadder {F : Type*} [DecidableEq F] (M : FermionModes F E) :
    IsLadder (-1) M.ann M.cre where
  sq := by norm_num
  ann_cre p q := by rw [M.ann_cre, neg_one_smul, sub_eq_add_neg, add_comm]
  ann_ann p q := by rw [neg_one_smul, M.ann_ann]
  cre_cre p q := by rw [neg_one_smul, M.cre_cre]

private lemma sum_elim_eta {α β γ : Type*} (f : α ⊕ β → γ) :
    Sum.elim (fun k => f (Sum.inl k)) (fun k => f (Sum.inr k)) = f := by
  funext k; cases k <;> rfl

/-- **A pure state of bosons filled in pairs** satisfies the rules of `IsPaired`. -/
theorem isPaired_bose (M : BosonModes (K ⊕ K) E) {t : K → ℂ} {Ω : E} (hΩ : ‖Ω‖ = 1)
    (ha : ∀ k, M.ann (Sum.inl k) Ω = t k • M.cre (Sum.inr k) Ω)
    (hb : ∀ k, M.ann (Sum.inr k) Ω = t k • M.cre (Sum.inl k) Ω) (ht : ∀ k, ‖t k‖ < 1) :
    IsPaired 1 (fun k => M.ann (Sum.inl k)) (fun k => M.cre (Sum.inl k))
      (fun k => M.ann (Sum.inr k)) (fun k => M.cre (Sum.inr k)) t (vectorMean Ω) where
  ladder := by rw [sum_elim_eta, sum_elim_eta]; exact M.isLadder
  one := by
    rw [vectorMean_apply, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hΩ]; simp
  annA k X := by
    rw [vectorMean_apply, mul_apply_eq_comp, ha, map_smul, inner_smul_right]; rfl
  annB k X := by
    rw [vectorMean_apply, mul_apply_eq_comp, hb, map_smul, inner_smul_right, one_mul]; rfl
  creA k X := by
    rw [vectorMean_apply, vectorMean_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      ← M.inner_ann, ha, inner_smul_left, M.inner_cre]
  creB k X := by
    rw [vectorMean_apply, vectorMean_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      ← M.inner_ann, hb, inner_smul_left, M.inner_cre, one_mul]
  ne k h := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
    have h1 : ‖t k‖ ^ 2 = 1 := by exact_mod_cast h
    nlinarith [ht k, norm_nonneg (t k)]

/-- **A pure state of fermions filled in pairs** satisfies the rules of `IsPaired`. -/
theorem isPaired_fermi (M : FermionModes (K ⊕ K) E) {t : K → ℂ} {Ω : E} (hΩ : ‖Ω‖ = 1)
    (ha : ∀ k, M.ann (Sum.inl k) Ω = t k • M.cre (Sum.inr k) Ω)
    (hb : ∀ k, M.ann (Sum.inr k) Ω = -(t k • M.cre (Sum.inl k) Ω)) :
    IsPaired (-1) (fun k => M.ann (Sum.inl k)) (fun k => M.cre (Sum.inl k))
      (fun k => M.ann (Sum.inr k)) (fun k => M.cre (Sum.inr k)) t (vectorMean Ω) where
  ladder := by rw [sum_elim_eta, sum_elim_eta]; exact M.isLadder
  one := by
    rw [vectorMean_apply, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hΩ]; simp
  annA k X := by
    rw [vectorMean_apply, mul_apply_eq_comp, ha, map_smul, inner_smul_right]; rfl
  annB k X := by
    rw [vectorMean_apply, mul_apply_eq_comp, hb, map_neg, map_smul, inner_neg_right,
      inner_smul_right, neg_one_mul, neg_mul]; rfl
  creA k X := by
    rw [vectorMean_apply, vectorMean_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      ← M.inner_ann, ha, inner_smul_left, M.inner_cre]
  creB k X := by
    rw [vectorMean_apply, vectorMean_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      ← M.inner_ann, hb, inner_neg_left, inner_smul_left, M.inner_cre, neg_one_mul, neg_mul]
  ne k h := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
    have h1 : ‖t k‖ ^ 2 = -1 := by exact_mod_cast h
    nlinarith [sq_nonneg ‖t k‖]

/-! ## B. The paired state of fermions -/

/-- `∏ (1 + t_k a_k† b_k†)` over the pairs in a list, applied to `v`. -/
noncomputable def pairUp (M : FermionModes (K ⊕ K) E) (t : K → ℂ) (v : E) : List K → E
  | [] => v
  | k :: l => pairUp M t v l +
      t k • M.cre (Sum.inl k) (M.cre (Sum.inr k) (pairUp M t v l))

variable (M : FermionModes (K ⊕ K) E) (t : K → ℂ) {v : E}

/-- Two sign changes cancel: an operator of another mode passes a pair. -/
lemma FermionModes.ann_pair {i j k : K ⊕ K} (h1 : i ≠ j) (h2 : i ≠ k) (u : E) :
    M.ann i (M.cre j (M.cre k u)) = M.cre j (M.cre k (M.ann i u)) := by
  rw [M.ann_cre_apply, ite_eq_right h1, M.ann_cre_apply, ite_eq_right h2]; simp

lemma FermionModes.cre_pair (i j k : K ⊕ K) (u : E) :
    M.cre i (M.cre j (M.cre k u)) = M.cre j (M.cre k (M.cre i u)) := by
  rw [M.cre_cre_apply i j, M.cre_cre_apply i k]; simp

lemma pairUp_of_notMem (hv : ∀ i, M.ann i v = 0) : ∀ (l : List K) (j : K ⊕ K),
    (∀ k ∈ l, j ≠ Sum.inl k ∧ j ≠ Sum.inr k) → M.ann j (pairUp M t v l) = 0
  | [], j, _ => hv j
  | k :: l, j, h => by
    have h1 := h k List.mem_cons_self
    rw [pairUp, map_add, map_smul, M.ann_pair h1.1 h1.2,
      pairUp_of_notMem hv l j fun k' hk' => h k' (List.mem_cons_of_mem _ hk')]
    simp

lemma pairUp_ann (hv : ∀ i, M.ann i v = 0) : ∀ l : List K, l.Nodup → ∀ j ∈ l,
    M.ann (Sum.inl j) (pairUp M t v l) = t j • M.cre (Sum.inr j) (pairUp M t v l) ∧
    M.ann (Sum.inr j) (pairUp M t v l) = -(t j • M.cre (Sum.inl j) (pairUp M t v l))
  | [], _, j, hj => by simp at hj
  | k :: l, hl, j, hj => by
    rw [List.nodup_cons] at hl
    by_cases hjk : j = k
    · subst hjk
      have h1 : M.ann (Sum.inl j) (pairUp M t v l) = 0 := pairUp_of_notMem M t hv l _
        fun k hk => ⟨fun h => hl.1 (Sum.inl.inj h ▸ hk), by simp⟩
      have h2 : M.ann (Sum.inr j) (pairUp M t v l) = 0 := pairUp_of_notMem M t hv l _
        fun k hk => ⟨by simp, fun h => hl.1 (Sum.inr.inj h ▸ hk)⟩
      constructor
      · rw [pairUp, map_add, map_smul, h1, M.ann_cre_apply, ite_eq_left rfl, M.ann_cre_apply, h1,
          map_add, map_smul, M.cre_cre_apply (Sum.inr j), M.cre_self_apply]
        simp
      · rw [pairUp, map_add, map_smul, h2, M.ann_cre_apply, M.ann_cre_apply, ite_eq_left rfl, h2,
          map_add, map_smul, M.cre_self_apply]
        simp
    · have hj' : j ∈ l := (List.mem_cons.1 hj).resolve_left hjk
      obtain ⟨h1, h2⟩ := pairUp_ann hv l hl.2 j hj'
      constructor
      · rw [pairUp, map_add, map_smul, M.ann_pair (by simpa using hjk) (by simp), h1, map_add,
          map_smul (M.cre (Sum.inr j)), M.cre_pair (Sum.inr j), map_smul, map_smul, smul_add,
          smul_comm (t k)]
      · rw [pairUp, map_add, map_smul, M.ann_pair (by simp) (by simpa using hjk), h2, map_add,
          map_smul (M.cre (Sum.inl j)), M.cre_pair (Sum.inl j), map_neg, map_neg, map_smul, map_smul,
          smul_add, smul_neg, smul_comm (t k), neg_add]

lemma norm_le_pairUp (hv : ∀ i, M.ann i v = 0) : ∀ l : List K, l.Nodup → ‖v‖ ≤ ‖pairUp M t v l‖
  | [], _ => le_rfl
  | k :: l, hl => by
    rw [List.nodup_cons] at hl
    refine (norm_le_pairUp hv l hl.2).trans ?_
    have h1 : M.ann (Sum.inl k) (pairUp M t v l) = 0 := pairUp_of_notMem M t hv l _
      fun j hj => ⟨fun h => hl.1 (Sum.inl.inj h ▸ hj), by simp⟩
    have h2 : ⟪pairUp M t v l, t k • M.cre (Sum.inl k) (M.cre (Sum.inr k) (pairUp M t v l))⟫_ℂ = 0 := by
      rw [inner_smul_right, ← M.inner_ann, h1, inner_zero_left, mul_zero]
    have h3 := norm_add_sq (𝕜 := ℂ) (pairUp M t v l)
      (t k • M.cre (Sum.inl k) (M.cre (Sum.inr k) (pairUp M t v l)))
    rw [h2] at h3
    rw [pairUp]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [h3]
    simp only [map_zero, mul_zero, add_zero]
    nlinarith [sq_nonneg ‖t k • M.cre (Sum.inl k) (M.cre (Sum.inr k) (pairUp M t v l))‖]

/-- **The paired state of fermions exists**, for finitely many pairs of modes and any pair
amplitudes, on every space that has a vacuum. -/
theorem exists_paired_fermi [Fintype K] (hv : ∀ i, M.ann i v = 0) (hv0 : v ≠ 0) :
    ∃ Ω : E, ‖Ω‖ = 1 ∧ (∀ k, M.ann (Sum.inl k) Ω = t k • M.cre (Sum.inr k) Ω) ∧
      ∀ k, M.ann (Sum.inr k) Ω = -(t k • M.cre (Sum.inl k) Ω) := by
  set u := pairUp M t v (Finset.univ : Finset K).toList with hu
  have h1 : u ≠ 0 := by
    have := norm_le_pairUp M t hv _ (Finset.univ : Finset K).nodup_toList
    exact norm_pos_iff.1 ((norm_pos_iff.2 hv0).trans_le this)
  have h2 := pairUp_ann M t hv _ (Finset.univ : Finset K).nodup_toList
  refine ⟨((‖u‖⁻¹ : ℝ) : ℂ) • u, ?_, fun k => ?_, fun k => ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h1)]
  · rw [map_smul, map_smul, (h2 k (by simp)).1, smul_comm]
  · rw [map_smul, map_smul, (h2 k (by simp)).2, smul_neg, smul_comm]

end vector

/-! ## C. A Fock space on which every product of ladder operators is defined -/

section smooth

variable {B : Type*}

/-- The number of particles. -/
def size (n : B →₀ ℕ) : ℕ := n.sum fun _ k => k

lemma le_size (n : B →₀ ℕ) (p : B) : n p ≤ size n := by
  by_cases hp : p ∈ n.support
  · exact Finset.single_le_sum (f := fun p => n p) (fun _ _ => Nat.zero_le _) hp
  · rw [Finsupp.notMem_support_iff.1 hp]; exact Nat.zero_le _

lemma size_add_single (n : B →₀ ℕ) (p : B) : size (n + Finsupp.single p 1) = size n + 1 := by
  classical
  rw [size, size, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  simp

/-- The amplitudes for which every power of the particle number has a finite mean. -/
def IsSmooth (c : (B →₀ ℕ) → ℂ) : Prop :=
  ∀ k : ℕ, Summable fun n => ‖c n‖ ^ 2 * ((size n : ℝ) + 1) ^ k

lemma IsSmooth.memℓp {c : (B →₀ ℕ) → ℂ} (h : IsSmooth c) : Memℓp c 2 := by
  refine memℓp_gen ?_
  simpa using h 0

lemma IsSmooth.add {c d : (B →₀ ℕ) → ℂ} (hc : IsSmooth c) (hd : IsSmooth d) :
    IsSmooth (c + d) := fun k => by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (((hc k).mul_left 2).add ((hd k).mul_left 2))
  have h1 : ‖(c + d) n‖ ^ 2 ≤ 2 * ‖c n‖ ^ 2 + 2 * ‖d n‖ ^ 2 := by
    have := norm_add_le (c n) (d n)
    rw [Pi.add_apply]
    nlinarith [sq_nonneg (‖c n‖ - ‖d n‖), norm_nonneg (c n + d n), norm_nonneg (c n),
      norm_nonneg (d n)]
  calc _ ≤ (2 * ‖c n‖ ^ 2 + 2 * ‖d n‖ ^ 2) * ((size n : ℝ) + 1) ^ k :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

lemma IsSmooth.smul {c : (B →₀ ℕ) → ℂ} (hc : IsSmooth c) (r : ℂ) : IsSmooth (r • c) := fun k => by
  refine ((hc k).mul_left (‖r‖ ^ 2)).congr fun n => ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul]; ring

/-- **The smooth Fock space**: square-summable amplitudes of the number states with finite means of
all powers of the particle number. -/
def SmoothFock (B : Type*) : Submodule ℂ (lp (fun _ : B →₀ ℕ => ℂ) 2) where
  carrier := {c | IsSmooth (c : (B →₀ ℕ) → ℂ)}
  add_mem' hc hd := by
    simp only [Set.mem_ofPred_eq, lp.coeFn_add] at *
    exact hc.add hd
  zero_mem' := fun k => by simp
  smul_mem' r c hc := by
    simp only [Set.mem_ofPred_eq, lp.coeFn_smul] at *
    exact hc.smul r

namespace SmoothFock

/-- The amplitude of the number state `n`. -/
def amp (c : SmoothFock B) (n : B →₀ ℕ) : ℂ := (c : lp (fun _ : B →₀ ℕ => ℂ) 2) n

lemma amp_smooth (c : SmoothFock B) : IsSmooth (amp c) := c.2

/-- The state with given smooth amplitudes. -/
def mk (f : (B →₀ ℕ) → ℂ) (hf : IsSmooth f) : SmoothFock B := ⟨⟨f, hf.memℓp⟩, hf⟩

@[simp] lemma amp_mk (f : (B →₀ ℕ) → ℂ) (hf : IsSmooth f) : amp (mk f hf) = f := rfl

lemma ext_amp {c d : SmoothFock B} (h : ∀ n, amp c n = amp d n) : c = d :=
  Subtype.ext (lp.ext (funext h))

lemma amp_add (c d : SmoothFock B) (n : B →₀ ℕ) : amp (c + d) n = amp c n + amp d n := rfl

lemma amp_smul (r : ℂ) (c : SmoothFock B) (n : B →₀ ℕ) : amp (r • c) n = r * amp c n := rfl

lemma amp_zero (n : B →₀ ℕ) : amp (0 : SmoothFock B) n = 0 := rfl

lemma inner_eq (c d : SmoothFock B) : ⟪c, d⟫_ℂ = ∑' n, amp d n * conj (amp c n) := by
  rw [Submodule.coe_inner, lp.inner_eq_tsum]
  rfl

variable [DecidableEq B]

omit [DecidableEq B] in
lemma add_single_injective (p : B) :
    Function.Injective fun n : B →₀ ℕ => n + Finsupp.single p 1 := add_left_injective _

omit [DecidableEq B] in
lemma mem_range_add_single {p : B} {n : B →₀ ℕ} (h : n p ≠ 0) :
    n - Finsupp.single p 1 + Finsupp.single p 1 = n := by
  classical
  ext q; by_cases hq : p = q
  · subst hq; simp; omega
  · simp [hq]

omit [DecidableEq B] in
lemma smooth_lower {c : (B →₀ ℕ) → ℂ} (hc : IsSmooth c) (p : B) :
    IsSmooth fun n => ((√(n p + 1) : ℝ) : ℂ) * c (n + Finsupp.single p 1) := fun k => by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((hc (k + 1)).comp_injective (add_single_injective p))
  have h1 : (n p : ℝ) ≤ size n := by exact_mod_cast le_size n p
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity), Function.comp_apply, size_add_single, pow_succ' _ k]
  push_cast
  have h2 : ((size n : ℝ) + 1) ^ k ≤ ((size n : ℝ) + 1 + 1) ^ k :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  calc ((n p : ℝ) + 1) * ‖c (n + Finsupp.single p 1)‖ ^ 2 * ((size n : ℝ) + 1) ^ k
      ≤ ((size n : ℝ) + 1 + 1) * ‖c (n + Finsupp.single p 1)‖ ^ 2 * ((size n : ℝ) + 1 + 1) ^ k := by
        gcongr; linarith
    _ = _ := by ring

omit [DecidableEq B] in
lemma smooth_raise {c : (B →₀ ℕ) → ℂ} (hc : IsSmooth c) (p : B) :
    IsSmooth fun n => ((√(n p) : ℝ) : ℂ) * c (n - Finsupp.single p 1) := fun k => by
  rw [← (add_single_injective p).summable_iff]
  · refine Summable.of_nonneg_of_le (fun n => by simp only [Function.comp_apply]; positivity)
      (fun n => ?_) ((hc (k + 1)).mul_left (2 ^ k))
    have h1 : (n p : ℝ) ≤ size n := by exact_mod_cast le_size n p
    have e1 : n + Finsupp.single p 1 - Finsupp.single p 1 = n := by ext q; simp
    have e2 : (((n + Finsupp.single p 1 : B →₀ ℕ) p : ℕ) : ℝ) = n p + 1 := by simp
    simp only [Function.comp_apply]
    rw [e1, e2, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity), size_add_single, pow_succ' _ k]
    push_cast
    have h2 : ((size n : ℝ) + 1 + 1) ^ k ≤ (2 * ((size n : ℝ) + 1)) ^ k :=
      pow_le_pow_left₀ (by positivity) (by nlinarith [(Nat.cast_nonneg (size n) : (0 : ℝ) ≤ _)]) _
    calc ((n p : ℝ) + 1) * ‖c n‖ ^ 2 * ((size n : ℝ) + 1 + 1) ^ k
        ≤ ((size n : ℝ) + 1) * ‖c n‖ ^ 2 * (2 * ((size n : ℝ) + 1)) ^ k := by gcongr
      _ = 2 ^ k * (‖c n‖ ^ 2 * (((size n : ℝ) + 1) * ((size n : ℝ) + 1) ^ k)) := by
          rw [mul_pow]; ring
  · intro n hn
    have : n p = 0 := by
      by_contra h
      exact hn ⟨_, mem_range_add_single h⟩
    simp [this]

/-- `a_p`: `(a_p c)(n) = √(n_p + 1) c(n + 1_p)`. -/
noncomputable def lower (p : B) : Module.End ℂ (SmoothFock B) where
  toFun c := mk _ (smooth_lower (amp_smooth c) p)
  map_add' c d := ext_amp fun n => by simp only [amp_mk, amp_add]; ring
  map_smul' r c := ext_amp fun n => by simp only [amp_mk, amp_smul, RingHom.id_apply]; ring

/-- `a_p†`: `(a_p† c)(n) = √n_p c(n - 1_p)`. -/
noncomputable def raise (p : B) : Module.End ℂ (SmoothFock B) where
  toFun c := mk _ (smooth_raise (amp_smooth c) p)
  map_add' c d := ext_amp fun n => by simp only [amp_mk, amp_add]; ring
  map_smul' r c := ext_amp fun n => by simp only [amp_mk, amp_smul, RingHom.id_apply]; ring

omit [DecidableEq B] in
lemma amp_lower (p : B) (c : SmoothFock B) (n : B →₀ ℕ) :
    amp (lower p c) n = ((√(n p + 1) : ℝ) : ℂ) * amp c (n + Finsupp.single p 1) := rfl

omit [DecidableEq B] in
lemma amp_raise (p : B) (c : SmoothFock B) (n : B →₀ ℕ) :
    amp (raise p c) n = ((√(n p) : ℝ) : ℂ) * amp c (n - Finsupp.single p 1) := rfl

omit [DecidableEq B] in
lemma inner_raise (p : B) (c d : SmoothFock B) : ⟪raise p c, d⟫_ℂ = ⟪c, lower p d⟫_ℂ := by
  rw [inner_eq, inner_eq, ← (add_single_injective p).tsum_eq]
  · refine tsum_congr fun n => ?_
    have e1 : n + Finsupp.single p 1 - Finsupp.single p 1 = n := by ext q; simp
    have e2 : (((n + Finsupp.single p 1 : B →₀ ℕ) p : ℕ) : ℝ) = n p + 1 := by simp
    rw [amp_raise, amp_lower, e1, e2, map_mul, Complex.conj_ofReal]; ring
  · intro n hn
    refine ⟨n - Finsupp.single p 1, mem_range_add_single fun h => hn ?_⟩
    simp only [amp_raise, h]; simp

/-- **The boson rules hold on the smooth Fock space.** -/
noncomputable def modes : BosonModes B (SmoothFock B) where
  ann := lower
  cre := raise
  inner_cre := inner_raise
  ann_cre p q := by
    refine LinearMap.ext fun c => ext_amp fun n => ?_
    rw [LinearMap.add_apply, amp_add, mul_apply_eq_comp, mul_apply_eq_comp, amp_lower,
      amp_raise, amp_raise, amp_lower]
    by_cases h : p = q
    · subst h
      have e1 : n + Finsupp.single p 1 - Finsupp.single p 1 = n := by ext q; simp
      have e2 : (((n + Finsupp.single p 1 : B →₀ ℕ) p : ℕ) : ℝ) = n p + 1 := by simp
      rw [ite_eq_left rfl, one_apply_eq_self, e1, e2, ← mul_assoc, ← mul_assoc,
        ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      by_cases h0 : n p = 0
      · simp [h0]
      · have e3 : (((n - Finsupp.single p 1 : B →₀ ℕ) p : ℕ) : ℝ) + 1 = n p := by
          have : (n - Finsupp.single p 1 : B →₀ ℕ) p = n p - 1 := by simp
          rw [this, Nat.cast_sub (by omega)]; simp
        rw [e3, mem_range_add_single h0, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
        push_cast; ring
    · rw [ite_eq_right h, LinearMap.zero_apply, amp_zero, add_zero]
      have e1 : (n + Finsupp.single p 1 : B →₀ ℕ) q = n q := by simp [h]
      have e2 : (n - Finsupp.single q 1 : B →₀ ℕ) p = n p := by simp [Ne.symm h]
      rw [e1, e2]
      by_cases h0 : n q = 0
      · simp [h0]
      · have e3 : n + Finsupp.single p 1 - Finsupp.single q 1 =
            n - Finsupp.single q 1 + Finsupp.single p 1 := by
          ext r
          by_cases hr : q = r
          · subst hr; simp [h]
          · simp [hr]
        rw [e3]; ring
  ann_ann p q := by
    refine LinearMap.ext fun c => ext_amp fun n => ?_
    simp only [mul_apply_eq_comp, amp_lower]
    by_cases h : p = q
    · rw [h]
    · have e1 : (n + Finsupp.single p 1 : B →₀ ℕ) q = n q := by simp [h]
      have e2 : (n + Finsupp.single q 1 : B →₀ ℕ) p = n p := by simp [Ne.symm h]
      rw [e1, e2, add_right_comm]; ring

/-! ## D. The paired state of bosons -/

variable {K : Type*} [DecidableEq K]

/-- The occupations `n_k` of the pairs, put into both modes of each pair. -/
noncomputable def both (m : K →₀ ℕ) : K ⊕ K →₀ ℕ := Finsupp.sumElim m m

omit [DecidableEq K] in
@[simp] lemma both_inl (m : K →₀ ℕ) (k : K) : both m (Sum.inl k) = m k := rfl

omit [DecidableEq K] in
@[simp] lemma both_inr (m : K →₀ ℕ) (k : K) : both m (Sum.inr k) = m k := rfl

omit [DecidableEq K] in
lemma both_injective : Function.Injective (both : (K →₀ ℕ) → _) := fun m m' h => by
  ext k; simpa using DFunLike.congr_fun h (Sum.inl k)

omit [DecidableEq K] in
lemma size_both (m : K →₀ ℕ) : size (both m) = 2 * size m := by
  classical
  have e : both m = m.embDomain Function.Embedding.inl + m.embDomain Function.Embedding.inr := by
    ext k
    cases k with
    | inl k =>
      have h1 : (m.embDomain Function.Embedding.inl : K ⊕ K →₀ ℕ) (Sum.inl k) = m k :=
        Finsupp.embDomain_apply_self Function.Embedding.inl m k
      have h2 : (m.embDomain Function.Embedding.inr : K ⊕ K →₀ ℕ) (Sum.inl k) = 0 :=
        Finsupp.embDomain_of_notMem_range _ _ _ (by simp)
      rw [Finsupp.add_apply, h1, h2, both_inl, add_zero]
    | inr k =>
      have h1 : (m.embDomain Function.Embedding.inr : K ⊕ K →₀ ℕ) (Sum.inr k) = m k :=
        Finsupp.embDomain_apply_self Function.Embedding.inr m k
      have h2 : (m.embDomain Function.Embedding.inl : K ⊕ K →₀ ℕ) (Sum.inr k) = 0 :=
        Finsupp.embDomain_of_notMem_range _ _ _ (by simp)
      rw [Finsupp.add_apply, h1, h2, both_inr, zero_add]
  rw [e, size, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_embDomain,
    Finsupp.sum_embDomain, two_mul]
  rfl

open Classical in
/-- The amplitudes `∏ t_k^{n_k}` of the states with equal numbers in both modes of every pair. -/
noncomputable def pairAmpl (t : K → ℂ) (n : K ⊕ K →₀ ℕ) : ℂ :=
  if h : ∃ m, both m = n then h.choose.prod fun k j => t k ^ j else 0

omit [DecidableEq K] in
lemma pairAmpl_both (t : K → ℂ) (m : K →₀ ℕ) :
    pairAmpl t (both m) = m.prod fun k j => t k ^ j := by
  have h : ∃ m', both m' = both m := ⟨m, rfl⟩
  rw [pairAmpl, dite_eq_left h, both_injective h.choose_spec]

omit [DecidableEq K] in
lemma pairAmpl_of_notMem (t : K → ℂ) {n : K ⊕ K →₀ ℕ} (h : ¬ ∃ m, both m = n) :
    pairAmpl t n = 0 := dite_eq_right h

omit [DecidableEq K] in
lemma smooth_pairAmpl {t : K → ℂ} (h1 : ∀ k, ‖t k‖ < 1) (h2 : Summable fun k => ‖t k‖ ^ 2) :
    IsSmooth (pairAmpl t) := fun k => by
  rw [← both_injective.summable_iff]
  · have h0 : ∀ j, 0 ≤ ‖t j‖ ^ 2 := fun j => sq_nonneg _
    have h1' : ∀ j, ‖t j‖ ^ 2 < 1 := fun j => pow_lt_one₀ (norm_nonneg _) (h1 j) two_ne_zero
    obtain ⟨r, hr, hr1⟩ := exists_factor h1' h2
    obtain ⟨C, hC, hCm⟩ := exists_pow_le hr k
    refine Summable.of_nonneg_of_le (fun n => by simp only [Function.comp_apply]; positivity)
      (fun m => ?_) ((summable_prod_pow (fun j => mul_nonneg (by linarith) (h0 j)) hr1
        (h2.mul_left r)).mul_left (2 ^ k * C))
    simp only [Function.comp_apply]
    rw [pairAmpl_both, size_both]
    have e1 : ‖m.prod fun k j => t k ^ j‖ ^ 2 * r ^ size m =
        m.prod fun p j => (r * ‖t p‖ ^ 2) ^ j := by
      simp only [Finsupp.prod, norm_prod, norm_pow, mul_pow, Finset.prod_mul_distrib, size,
        Finsupp.sum, Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow]
      rw [mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun p _ => by ring
    rw [← e1]
    have h3 : (((2 * size m : ℕ) : ℝ) + 1) ^ k ≤ 2 ^ k * (C * r ^ size m) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hCm (size m)) (by positivity))
      rw [← mul_pow]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
    calc _ ≤ ‖m.prod fun k j => t k ^ j‖ ^ 2 * (2 ^ k * (C * r ^ size m)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  · intro n hn
    rw [pairAmpl_of_notMem t hn]; simp

omit [DecidableEq K] in
lemma prod_add_single (t : K → ℂ) (m : K →₀ ℕ) (k : K) :
    ((m + Finsupp.single k 1).prod fun k j => t k ^ j) = t k * m.prod fun k j => t k ^ j := by
  classical
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp [mul_comm]

/-- Taking a particle out of one mode of a pair is the same as putting one into the other. -/
lemma pairAmpl_ladder (t : K → ℂ) (k : K) (n : K ⊕ K →₀ ℕ) :
    ((√(n (Sum.inl k) + 1) : ℝ) : ℂ) * pairAmpl t (n + Finsupp.single (Sum.inl k) 1) =
      t k * (((√(n (Sum.inr k)) : ℝ) : ℂ) * pairAmpl t (n - Finsupp.single (Sum.inr k) 1)) ∧
    ((√(n (Sum.inr k) + 1) : ℝ) : ℂ) * pairAmpl t (n + Finsupp.single (Sum.inr k) 1) =
      t k * (((√(n (Sum.inl k)) : ℝ) : ℂ) * pairAmpl t (n - Finsupp.single (Sum.inl k) 1)) := by
  have key : ∀ m : K →₀ ℕ, both (m + Finsupp.single k 1) =
      both m + Finsupp.single (Sum.inl k) 1 + Finsupp.single (Sum.inr k) 1 := fun m => by
    ext j
    cases j with
    | inl j => simp [both, Finsupp.single_apply]
    | inr j => simp [both, Finsupp.single_apply]
  constructor
  · by_cases h : ∃ m, both m = n - Finsupp.single (Sum.inr k) 1 ∧ n (Sum.inr k) ≠ 0
    · obtain ⟨m, hm, h0⟩ := h
      have e1 : n = both m + Finsupp.single (Sum.inr k) 1 := by rw [hm, mem_range_add_single h0]
      have e2 : n + Finsupp.single (Sum.inl k) 1 = both (m + Finsupp.single k 1) := by
        rw [key, e1, add_right_comm]
      rw [e2, ← hm, pairAmpl_both, pairAmpl_both, prod_add_single, e1]
      simp; ring
    · have h1 : pairAmpl t (n + Finsupp.single (Sum.inl k) 1) = 0 := by
        refine pairAmpl_of_notMem t ?_
        rintro ⟨m, hm⟩
        have h2 : m k = n (Sum.inl k) + 1 := by simpa using DFunLike.congr_fun hm (Sum.inl k)
        have h3 : m k = n (Sum.inr k) := by simpa using DFunLike.congr_fun hm (Sum.inr k)
        refine h ⟨m - Finsupp.single k 1, ?_, by omega⟩
        have h4 := key (m - Finsupp.single k 1)
        rw [mem_range_add_single (by omega), hm, add_right_comm] at h4
        rw [add_right_cancel h4]
        ext q; simp
      rw [h1, mul_zero]
      by_cases h0 : n (Sum.inr k) = 0
      · simp [h0]
      · rw [pairAmpl_of_notMem t fun ⟨m, hm⟩ => h ⟨m, hm, h0⟩]; simp
  · by_cases h : ∃ m, both m = n - Finsupp.single (Sum.inl k) 1 ∧ n (Sum.inl k) ≠ 0
    · obtain ⟨m, hm, h0⟩ := h
      have e1 : n = both m + Finsupp.single (Sum.inl k) 1 := by rw [hm, mem_range_add_single h0]
      have e2 : n + Finsupp.single (Sum.inr k) 1 = both (m + Finsupp.single k 1) := by
        rw [key, e1]
      rw [e2, ← hm, pairAmpl_both, pairAmpl_both, prod_add_single, e1]
      simp; ring
    · have h1 : pairAmpl t (n + Finsupp.single (Sum.inr k) 1) = 0 := by
        refine pairAmpl_of_notMem t ?_
        rintro ⟨m, hm⟩
        have h2 : m k = n (Sum.inr k) + 1 := by simpa using DFunLike.congr_fun hm (Sum.inr k)
        have h3 : m k = n (Sum.inl k) := by simpa using DFunLike.congr_fun hm (Sum.inl k)
        refine h ⟨m - Finsupp.single k 1, ?_, by omega⟩
        have h4 := key (m - Finsupp.single k 1)
        rw [mem_range_add_single (by omega), hm] at h4
        rw [add_right_cancel h4]
        ext q; simp
      rw [h1, mul_zero]
      by_cases h0 : n (Sum.inl k) = 0
      · simp [h0]
      · rw [pairAmpl_of_notMem t fun ⟨m, hm⟩ => h ⟨m, hm, h0⟩]; simp

/-- **The paired state of bosons exists**: for `|t_k| < 1` and `∑ |t_k|²` finite, also with infinitely
many pairs of modes. -/
theorem exists_paired {t : K → ℂ} (h1 : ∀ k, ‖t k‖ < 1) (h2 : Summable fun k => ‖t k‖ ^ 2) :
    ∃ Ω : SmoothFock (K ⊕ K), ‖Ω‖ = 1 ∧
      (∀ k, modes.ann (Sum.inl k) Ω = t k • modes.cre (Sum.inr k) Ω) ∧
      ∀ k, modes.ann (Sum.inr k) Ω = t k • modes.cre (Sum.inl k) Ω := by
  set u : SmoothFock (K ⊕ K) := mk _ (smooth_pairAmpl h1 h2) with hu
  have h3 : u ≠ 0 := fun h => by
    have h4 : amp u 0 = 0 := by rw [h]; rfl
    have h5 : both (0 : K →₀ ℕ) = 0 := by ext k; cases k <;> rfl
    rw [hu, amp_mk, ← h5, pairAmpl_both] at h4
    simp at h4
  refine ⟨((‖u‖⁻¹ : ℝ) : ℂ) • u, ?_, fun k => ?_, fun k => ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h3)]
  · rw [map_smul, map_smul, smul_comm (t k)]
    congr 1
    exact ext_amp fun n => (pairAmpl_ladder t k n).1
  · rw [map_smul, map_smul, smul_comm (t k)]
    congr 1
    exact ext_amp fun n => (pairAmpl_ladder t k n).2

end SmoothFock

end smooth

end PhyslibQuantumMechanics.ManyParticles
