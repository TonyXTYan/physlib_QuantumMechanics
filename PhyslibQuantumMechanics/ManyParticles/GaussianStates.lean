/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.ManyParticles.Wick

/-!
# Thermal and paired states of many modes

## Overview

`Wick` proves that means of products are sums over pairings. This file says which states it applies to
and works out the mean of each pair, for bosons (`ε = 1`) and fermions (`ε = -1`) at once.

* **Thermal state** (`IsThermal`): mode `p` has the Boltzmann factor `x_p = e^{-β(E_p - μ)}` and
  `⟨a_p† X⟩ = x_p ⟨X a_p†⟩`.
* **Paired state** (`IsPaired`): modes `a_k` and `b_k` are filled in pairs, with
  `a_k Ω = t_k b_k† Ω` and `b_k Ω = ε t_k a_k† Ω`. For bosons this is the two-mode squeezed vacuum
  `∝ exp(∑ t_k a_k† b_k†)|0⟩`, for fermions the paired state `∝ ∏ (1 + t_k a_k† b_k†)|0⟩`.

## Key results

* `IsThermal.isWickState`, `IsPaired.isWickState` : both satisfy the hypotheses of Wick's theorem.
* `IsThermal.cre_ann` : `⟨a_p† a_q⟩ = δ_pq x_p/(1 - ε x_p)`, the Bose-Einstein or Fermi-Dirac
  occupation; `IsThermal.ann_ann`, `cre_cre` : `⟨a a⟩ = ⟨a† a†⟩ = 0`.
* `IsPaired.creA_annA`, `creB_annB` : `⟨a_k† a_l⟩ = δ_kl |t_k|²/(1 - ε|t_k|²)`: each side alone looks
  thermal; `IsPaired.annA_annB` : `⟨a_k b_l⟩ = δ_kl ε t_k/(1 - ε|t_k|²)`: the two sides are correlated;
  `creA_annB`, `annA_annA`, ... : all other pairs have mean zero.
* `normSq_pair_mean` : `|⟨a b⟩|² = n(1 + ε n)` for a pair of modes with `n` particles each. For bosons
  this is more than `n²`, the most that classical waves allow.

## Hypotheses

The turning rules are the fields of the structures. `ThermalState` and `PairedState` build the states
on a Fock space.
-/

namespace PhyslibQuantumMechanics.ManyParticles

open scoped ComplexConjugate

variable {A : Type*} [Ring A] [Algebra ℂ A] {B : Type*} [DecidableEq B]

/-! ## A. Ladder operators -/

/-- Annihilation operators `a p` and creation operators `ad p` of boson (`ε = 1`) or fermion
(`ε = -1`) modes in an algebra. -/
structure IsLadder (ε : ℂ) (a ad : B → A) : Prop where
  /-- `ε` is a sign -/
  sq : ε * ε = 1
  /-- `a_p a_q† - ε a_q† a_p = δ_pq` -/
  ann_cre : ∀ p q, a p * ad q = ε • (ad q * a p) + if p = q then 1 else 0
  /-- `a_p a_q = ε a_q a_p` -/
  ann_ann : ∀ p q, a p * a q = ε • (a q * a p)
  /-- `a_p† a_q† = ε a_q† a_p†` -/
  cre_cre : ∀ p q, ad p * ad q = ε • (ad q * ad p)

lemma one_add_div {ε s : ℂ} (h : 1 - ε * s ≠ 0) : 1 + ε * (s / (1 - ε * s)) = 1 / (1 - ε * s) := by
  rw [eq_div_iff h, add_mul, mul_assoc, div_mul_cancel₀ _ h]; ring

/-- If the (anti)commutators of the operators in `G` are numbers, so are those of their
combinations. -/
lemma exists_comm_span {ε : ℂ} {G : Set A}
    (hG : ∀ x ∈ G, ∀ y ∈ G, ∃ c : ℂ, x * y = ε • (y * x) + c • (1 : A)) {x y : A}
    (hx : x ∈ Submodule.span ℂ G) (hy : y ∈ Submodule.span ℂ G) :
    ∃ c : ℂ, x * y = ε • (y * x) + c • (1 : A) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact IsWickState.exists_comm hG hx hy
  | zero => exact ⟨0, by simp⟩
  | add u v _ _ h1 h2 =>
    obtain ⟨c, hc⟩ := h1
    obtain ⟨d, hd⟩ := h2
    exact ⟨c + d, by rw [add_mul, hc, hd, mul_add, smul_add, add_smul]; abel⟩
  | smul r u _ h1 =>
    obtain ⟨c, hc⟩ := h1
    exact ⟨r * c, by rw [smul_mul_assoc, hc, smul_add, mul_smul_comm, smul_comm r ε, smul_smul r c]⟩

namespace IsLadder

variable {ε : ℂ} {a ad : B → A}

lemma smul_smul_self (h : IsLadder ε a ad) (x : A) : ε • ε • x = x := by
  rw [smul_smul, h.sq, one_smul]

lemma cre_ann (h : IsLadder ε a ad) (p q : B) :
    ad p * a q = ε • (a q * ad p) - if p = q then ε • 1 else 0 := by
  rw [h.ann_cre q p, smul_add, h.smul_smul_self]
  by_cases hpq : p = q
  · simp [hpq]
  · simp [hpq, Ne.symm hpq]

/-- The (anti)commutators of all the ladder operators are numbers. -/
lemma comm (h : IsLadder ε a ad) : ∀ x ∈ Set.range a ∪ Set.range ad,
    ∀ y ∈ Set.range a ∪ Set.range ad, ∃ c : ℂ, x * y = ε • (y * x) + c • (1 : A) := by
  rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩) _ (⟨q, rfl⟩ | ⟨q, rfl⟩)
  · exact ⟨0, by rw [h.ann_ann p q, zero_smul, add_zero]⟩
  · exact ⟨if p = q then 1 else 0, by rw [h.ann_cre p q]; split_ifs <;> simp⟩
  · refine ⟨if p = q then -ε else 0, ?_⟩
    rw [h.cre_ann p q]
    split_ifs <;> simp [sub_eq_add_neg]
  · exact ⟨0, by rw [h.cre_cre p q, zero_smul, add_zero]⟩

end IsLadder

/-! ## B. The thermal state -/

/-- The thermal state of free modes with Boltzmann factors `x p = e^{-β(E_p - μ)}`: a ladder operator
is carried round the mean at the cost of the factor `x p`. -/
structure IsThermal (ε : ℂ) (a ad : B → A) (x : B → ℂ) (ω : A →ₗ[ℂ] ℂ) : Prop where
  /-- the operators are ladder operators -/
  ladder : IsLadder ε a ad
  /-- the state is normalised -/
  one : ω 1 = 1
  /-- `⟨a_p† X⟩ = x_p ⟨X a_p†⟩` -/
  cre_turn : ∀ p X, ω (ad p * X) = x p * ω (X * ad p)
  /-- `x_p ⟨a_p X⟩ = ⟨X a_p⟩` -/
  ann_turn : ∀ p X, x p * ω (a p * X) = ω (X * a p)
  /-- for bosons `x_p ≠ 1`: no mode is condensed -/
  ne : ∀ p, x p ≠ ε
  /-- an odd number of ladder operators has mean zero -/
  odd : ∀ l : List A, (∀ y ∈ l, y ∈ Set.range a ∪ Set.range ad) → Odd l.length → ω l.prod = 0

namespace IsThermal

variable {ε : ℂ} {a ad : B → A} {x : B → ℂ} {ω : A →ₗ[ℂ] ℂ}

lemma eps_ne_zero (h : IsLadder ε a ad) : ε ≠ 0 := by
  intro h0
  have := h.sq
  simp [h0] at this

lemma one_sub_ne (h : IsThermal ε a ad x ω) (p : B) : 1 - ε * x p ≠ 0 := by
  intro h0
  refine h.ne p ?_
  linear_combination -(x p) * h.ladder.sq - ε * h0

/-- **Wick's theorem holds in a thermal state.** -/
theorem isWickState (h : IsThermal ε a ad x ω) :
    IsWickState ε (Set.range a ∪ Set.range ad) ω where
  sq := h.ladder.sq
  one := h.one
  comm := h.ladder.comm
  odd := h.odd
  turn := by
    rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · refine ⟨x p, 1, ?_, fun X => by rw [one_mul, h.ann_turn]⟩
      intro h1
      exact h.one_sub_ne p (by rw [← h1, sub_self])
    · exact ⟨1, x p, by rw [mul_one]; exact h.ne p, fun X => by rw [one_mul, h.cre_turn]⟩

/-- For bosons the mean of an odd product need not be assumed to vanish. -/
theorem of_bosons (ladder : IsLadder 1 a ad) (one : ω 1 = 1)
    (cre_turn : ∀ p X, ω (ad p * X) = x p * ω (X * ad p))
    (ann_turn : ∀ p X, x p * ω (a p * X) = ω (X * a p)) (ne : ∀ p, x p ≠ 1) :
    IsThermal 1 a ad x ω where
  ladder := ladder
  one := one
  cre_turn := cre_turn
  ann_turn := ann_turn
  ne := ne
  odd := by
    refine (IsWickState.of_bosons (G := Set.range a ∪ Set.range ad) one
      (fun u hu v hv => by simpa using ladder.comm u hu v hv) ?_).odd
    rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · exact ⟨x p, 1, (ne p).symm, fun X => by rw [one_mul, ann_turn]⟩
    · exact ⟨1, x p, ne p, fun X => by rw [one_mul, cre_turn]⟩

/-- **The occupations**: `⟨a_p† a_q⟩ = δ_pq x_p/(1 - ε x_p)`, that is `1/(e^{β(E-μ)} - 1)` for bosons
and `1/(e^{β(E-μ)} + 1)` for fermions. -/
theorem cre_ann (h : IsThermal ε a ad x ω) (p q : B) :
    ω (ad p * a q) = if p = q then x p / (1 - ε * x p) else 0 := by
  have h1 := h.cre_turn p (a q)
  rw [h.ladder.ann_cre q p, map_add, map_smul, smul_eq_mul] at h1
  have h2 := h.one_sub_ne p
  split_ifs with hpq
  · subst hpq
    rw [ite_eq_left rfl, h.one] at h1
    rw [eq_div_iff h2]
    linear_combination h1
  · rw [ite_eq_right (Ne.symm hpq), map_zero, add_zero] at h1
    exact (mul_eq_zero.1 (by linear_combination h1 :
      (1 - ε * x p) * ω (ad p * a q) = 0)).resolve_left h2

theorem ann_ann (h : IsThermal ε a ad x ω) (p q : B) : ω (a p * a q) = 0 := by
  have h1 := h.ann_turn p (a q)
  have h2 := congrArg ω (h.ladder.ann_ann q p)
  rw [map_smul, smul_eq_mul] at h2
  refine (mul_eq_zero.1 (?_ : (x p - ε) * ω (a p * a q) = 0)).resolve_left (sub_ne_zero.2 (h.ne p))
  linear_combination h1 + h2

theorem cre_cre (h : IsThermal ε a ad x ω) (p q : B) : ω (ad p * ad q) = 0 := by
  have h1 := h.cre_turn p (ad q)
  have h2 := congrArg ω (h.ladder.cre_cre q p)
  rw [map_smul, smul_eq_mul] at h2
  refine (mul_eq_zero.1 (?_ : (1 - ε * x p) * ω (ad p * ad q) = 0)).resolve_left (h.one_sub_ne p)
  linear_combination h1 + x p * h2

end IsThermal

/-! ## C. Paired states -/

variable {K : Type*} [DecidableEq K]

/-- The paired state of modes `a k` and `b k` with pair amplitude `t k`: in the state,
`a_k` acts like `t_k b_k†` and `b_k` like `ε t_k a_k†`. -/
structure IsPaired (ε : ℂ) (a ad b bd : K → A) (t : K → ℂ) (ω : A →ₗ[ℂ] ℂ) : Prop where
  /-- all the modes together: `inl k` is `a_k`, `inr k` is `b_k` -/
  ladder : IsLadder ε (Sum.elim a b) (Sum.elim ad bd)
  /-- the state is normalised -/
  one : ω 1 = 1
  annA : ∀ k X, ω (X * a k) = t k * ω (X * bd k)
  annB : ∀ k X, ω (X * b k) = ε * t k * ω (X * ad k)
  creA : ∀ k X, ω (ad k * X) = conj (t k) * ω (b k * X)
  creB : ∀ k X, ω (bd k * X) = ε * conj (t k) * ω (a k * X)
  /-- for bosons `|t_k| ≠ 1` -/
  ne : ∀ k, t k * conj (t k) ≠ ε

namespace IsPaired

variable {ε : ℂ} {a ad b bd : K → A} {t : K → ℂ} {ω : A →ₗ[ℂ] ℂ}

/-- The operators that kill a paired state, and their adjoints. -/
def quasi (ε : ℂ) (a ad b bd : K → A) (t : K → ℂ) : Set A :=
  (Set.range (fun k => a k - t k • bd k) ∪ Set.range (fun k => b k - (ε * t k) • ad k)) ∪
    (Set.range (fun k => ad k - conj (t k) • b k) ∪
      Set.range (fun k => bd k - (ε * conj (t k)) • a k))

omit [DecidableEq K] in
lemma quasi_subset : quasi ε a ad b bd t ⊆
    Submodule.span ℂ (Set.range (Sum.elim a b) ∪ Set.range (Sum.elim ad bd)) := by
  have ha : ∀ k, a k ∈ Submodule.span ℂ (Set.range (Sum.elim a b) ∪ Set.range (Sum.elim ad bd)) :=
    fun k => Submodule.subset_span (Or.inl ⟨Sum.inl k, rfl⟩)
  have hb : ∀ k, b k ∈ Submodule.span ℂ (Set.range (Sum.elim a b) ∪ Set.range (Sum.elim ad bd)) :=
    fun k => Submodule.subset_span (Or.inl ⟨Sum.inr k, rfl⟩)
  have hc : ∀ k, ad k ∈ Submodule.span ℂ (Set.range (Sum.elim a b) ∪ Set.range (Sum.elim ad bd)) :=
    fun k => Submodule.subset_span (Or.inr ⟨Sum.inl k, rfl⟩)
  have hd : ∀ k, bd k ∈ Submodule.span ℂ (Set.range (Sum.elim a b) ∪ Set.range (Sum.elim ad bd)) :=
    fun k => Submodule.subset_span (Or.inr ⟨Sum.inr k, rfl⟩)
  rintro _ ((⟨k, rfl⟩ | ⟨k, rfl⟩) | (⟨k, rfl⟩ | ⟨k, rfl⟩))
  · exact sub_mem (ha k) (Submodule.smul_mem _ _ (hd k))
  · exact sub_mem (hb k) (Submodule.smul_mem _ _ (hc k))
  · exact sub_mem (hc k) (Submodule.smul_mem _ _ (hb k))
  · exact sub_mem (hd k) (Submodule.smul_mem _ _ (ha k))

lemma one_sub_ne (h : IsPaired ε a ad b bd t ω) (k : K) : 1 - ε * (t k * conj (t k)) ≠ 0 := by
  intro h0
  refine h.ne k ?_
  linear_combination -(t k * conj (t k)) * h.ladder.sq - ε * h0

/-- If `u = α + s v` and `v = β + s' u`, then `u` is a combination of `α` and `β`. -/
lemma mem_of_two {S : Submodule ℂ A} {u v : A} {s s' : ℂ} (h1 : u - s • v ∈ S) (h2 : v - s' • u ∈ S)
    (hs : 1 - s * s' ≠ 0) : u ∈ S := by
  have e : u = (1 - s * s')⁻¹ • ((u - s • v) + s • (v - s' • u)) := by
    rw [eq_inv_smul_iff₀ hs, smul_sub, smul_smul, sub_smul, one_smul]; abel
  rw [e]
  exact S.smul_mem _ (S.add_mem h1 (S.smul_mem _ h2))

/-- The ladder operators are combinations of the operators that kill the state and their adjoints. -/
lemma subset_span_quasi (h : IsPaired ε a ad b bd t ω) :
    Set.range (Sum.elim a b) ∪ Set.range (Sum.elim ad bd) ⊆
      Submodule.span ℂ (quasi ε a ad b bd t) := by
  have h1 : ∀ k, a k - t k • bd k ∈ Submodule.span ℂ (quasi ε a ad b bd t) := fun k =>
    Submodule.subset_span (Or.inl (Or.inl ⟨k, rfl⟩))
  have h2 : ∀ k, b k - (ε * t k) • ad k ∈ Submodule.span ℂ (quasi ε a ad b bd t) := fun k =>
    Submodule.subset_span (Or.inl (Or.inr ⟨k, rfl⟩))
  have h3 : ∀ k, ad k - conj (t k) • b k ∈ Submodule.span ℂ (quasi ε a ad b bd t) := fun k =>
    Submodule.subset_span (Or.inr (Or.inl ⟨k, rfl⟩))
  have h4 : ∀ k, bd k - (ε * conj (t k)) • a k ∈ Submodule.span ℂ (quasi ε a ad b bd t) := fun k =>
    Submodule.subset_span (Or.inr (Or.inr ⟨k, rfl⟩))
  have hn := h.one_sub_ne
  rintro _ (⟨k | k, rfl⟩ | ⟨k | k, rfl⟩)
  · exact mem_of_two (h1 k) (h4 k) (by convert hn k using 2; ring)
  · exact mem_of_two (h2 k) (h3 k) (by convert hn k using 2; ring)
  · exact mem_of_two (h3 k) (h2 k) (by convert hn k using 2; ring)
  · exact mem_of_two (h4 k) (h1 k) (by convert hn k using 2; ring)

/-- The fields of a paired state: combinations of all the ladder operators. -/
lemma span_quasi (h : IsPaired ε a ad b bd t ω) : Submodule.span ℂ (quasi ε a ad b bd t) =
    Submodule.span ℂ (Set.range (Sum.elim a b) ∪ Set.range (Sum.elim ad bd)) :=
  le_antisymm (Submodule.span_le.2 quasi_subset) (Submodule.span_le.2 h.subset_span_quasi)

private lemma turn_quasi (h : IsPaired ε a ad b bd t ω) (hε : ε ≠ 0) : ∀ x ∈ quasi ε a ad b bd t,
    ∃ p q : ℂ, q ≠ ε * p ∧ q ≠ p ∧ ∀ X, p * ω (x * X) = q * ω (X * x) := by
  rintro _ ((⟨k, rfl⟩ | ⟨k, rfl⟩) | (⟨k, rfl⟩ | ⟨k, rfl⟩))
  · exact ⟨0, 1, by simp, by simp, fun X => by
      simp only [mul_sub, map_sub, mul_smul_comm, map_smul, smul_eq_mul, h.annA]; ring⟩
  · exact ⟨0, 1, by simp, by simp, fun X => by
      simp only [mul_sub, map_sub, mul_smul_comm, map_smul, smul_eq_mul, h.annB]; ring⟩
  · exact ⟨1, 0, by simpa using hε.symm, by simp, fun X => by
      simp only [sub_mul, map_sub, smul_mul_assoc, map_smul, smul_eq_mul, h.creA]; ring⟩
  · exact ⟨1, 0, by simpa using hε.symm, by simp, fun X => by
      simp only [sub_mul, map_sub, smul_mul_assoc, map_smul, smul_eq_mul, h.creB]; ring⟩

/-- **Wick's theorem holds in a paired state.** Its fields are all combinations of the ladder
operators, see `span_quasi`. -/
theorem isWickState (h : IsPaired ε a ad b bd t ω) : IsWickState ε (quasi ε a ad b bd t) ω where
  sq := h.ladder.sq
  one := h.one
  comm x hx y hy := exists_comm_span h.ladder.comm (quasi_subset hx) (quasi_subset hy)
  turn x hx := by
    obtain ⟨p, q, h1, -, h2⟩ := h.turn_quasi (IsThermal.eps_ne_zero h.ladder) x hx
    exact ⟨p, q, h1, h2⟩
  odd := IsWickState.odd_of_turn h.ladder.sq
    (fun x hx y hy => exists_comm_span h.ladder.comm (quasi_subset hx) (quasi_subset hy))
    fun x hx => by
      obtain ⟨p, q, -, h1, h2⟩ := h.turn_quasi (IsThermal.eps_ne_zero h.ladder) x hx
      exact ⟨p, q, h1, h2⟩

/-- **Each side alone looks thermal**: `⟨a_k† a_l⟩ = δ_kl |t_k|²/(1 - ε|t_k|²)`. -/
theorem creA_annA (h : IsPaired ε a ad b bd t ω) (k l : K) : ω (ad k * a l) =
    if k = l then t k * conj (t k) / (1 - ε * (t k * conj (t k))) else 0 := by
  have h1 := h.creA k (a l)
  have h2 := congrArg ω (h.ladder.ann_ann (Sum.inr k) (Sum.inl l))
  have h3 := h.annB k (a l)
  have h4 := congrArg ω (h.ladder.ann_cre (Sum.inl l) (Sum.inl k))
  simp only [Sum.elim_inl, Sum.elim_inr, map_smul, smul_eq_mul, map_add, Sum.inl.injEq] at h2 h4
  have h5 := h.one_sub_ne k
  have hs := h.ladder.sq
  split_ifs with hkl
  · subst hkl
    rw [ite_eq_left rfl, h.one] at h4
    rw [eq_div_iff h5]
    linear_combination h1 + conj (t k) * h2 + conj (t k) * ε * h3 + conj (t k) * t k * ε * ε * h4 +
      (t k * conj (t k) * (1 + ε * ω (ad k * a k))) * hs
  · rw [ite_eq_right (Ne.symm hkl), map_zero, add_zero] at h4
    refine (mul_eq_zero.1 (?_ : (1 - ε * (t k * conj (t k))) * ω (ad k * a l) = 0)).resolve_left h5
    linear_combination h1 + conj (t k) * h2 + conj (t k) * ε * h3 + conj (t k) * t k * ε * ε * h4 +
      (t k * conj (t k) * (ε * ω (ad k * a l))) * hs

/-- `⟨b_k† b_l⟩ = δ_kl |t_k|²/(1 - ε|t_k|²)`. -/
theorem creB_annB (h : IsPaired ε a ad b bd t ω) (k l : K) : ω (bd k * b l) =
    if k = l then t k * conj (t k) / (1 - ε * (t k * conj (t k))) else 0 := by
  have h1 := h.creB k (b l)
  have h2 := congrArg ω (h.ladder.ann_ann (Sum.inl k) (Sum.inr l))
  have h3 := h.annA k (b l)
  have h4 := congrArg ω (h.ladder.ann_cre (Sum.inr l) (Sum.inr k))
  simp only [Sum.elim_inl, Sum.elim_inr, map_smul, smul_eq_mul, map_add, Sum.inr.injEq] at h2 h4
  have h5 := h.one_sub_ne k
  have hs := h.ladder.sq
  split_ifs with hkl
  · subst hkl
    rw [ite_eq_left rfl, h.one] at h4
    rw [eq_div_iff h5]
    linear_combination h1 + ε * conj (t k) * h2 + ε * ε * conj (t k) * h3 +
      ε * ε * conj (t k) * t k * h4 + (t k * conj (t k) * (1 + ε * ω (bd k * b k))) * hs
  · rw [ite_eq_right (Ne.symm hkl), map_zero, add_zero] at h4
    refine (mul_eq_zero.1 (?_ : (1 - ε * (t k * conj (t k))) * ω (bd k * b l) = 0)).resolve_left h5
    linear_combination h1 + ε * conj (t k) * h2 + ε * ε * conj (t k) * h3 +
      ε * ε * conj (t k) * t k * h4 + (t k * conj (t k) * (ε * ω (bd k * b l))) * hs

/-- **The two sides are correlated**: `⟨a_k b_l⟩ = δ_kl ε t_k/(1 - ε|t_k|²)`. -/
theorem annA_annB (h : IsPaired ε a ad b bd t ω) (k l : K) : ω (a k * b l) =
    if k = l then ε * t k / (1 - ε * (t k * conj (t k))) else 0 := by
  have h3 := h.annB l (a k)
  have h4 := congrArg ω (h.ladder.ann_cre (Sum.inl k) (Sum.inl l))
  simp only [Sum.elim_inl, map_smul, smul_eq_mul, map_add, Sum.inl.injEq] at h4
  rw [h.creA_annA l k] at h4
  have h5 := h.one_sub_ne l
  rw [h3, h4]
  split_ifs with hkl hkl'
  · subst hkl
    rw [h.one, add_comm, one_add_div h5]; ring
  · exact absurd hkl.symm hkl'
  · rename_i h6; exact absurd h6.symm hkl
  · simp

/-- `⟨b_k a_l⟩ = δ_kl t_k/(1 - ε|t_k|²)`. -/
theorem annB_annA (h : IsPaired ε a ad b bd t ω) (k l : K) : ω (b k * a l) =
    if k = l then t k / (1 - ε * (t k * conj (t k))) else 0 := by
  have h2 := congrArg ω (h.ladder.ann_ann (Sum.inr k) (Sum.inl l))
  simp only [Sum.elim_inl, Sum.elim_inr, map_smul, smul_eq_mul] at h2
  rw [h2, h.annA_annB l k]
  by_cases hkl : k = l
  · subst hkl
    rw [ite_eq_left rfl, ite_eq_left rfl]
    linear_combination t k / (1 - ε * (t k * conj (t k))) * h.ladder.sq
  · rw [ite_eq_right hkl, ite_eq_right (Ne.symm hkl), mul_zero]

theorem annA_annA (h : IsPaired ε a ad b bd t ω) (k l : K) : ω (a k * a l) = 0 := by
  have key : ∀ k l, ω (a k * a l) = t l * ε * ω (bd l * a k) := fun k l => by
    have h1 := h.annA l (a k)
    have h2 := congrArg ω (h.ladder.ann_cre (Sum.inl k) (Sum.inr l))
    simp only [Sum.elim_inl, Sum.elim_inr, map_smul, smul_eq_mul, reduceCtorEq,
      ite_false, add_zero] at h2
    rw [h1, h2]; ring
  have h1 := key k l
  have h2 := h.creB l (a k)
  have h3 := congrArg ω (h.ladder.ann_ann (Sum.inl l) (Sum.inl k))
  simp only [Sum.elim_inl, map_smul, smul_eq_mul] at h3
  refine (mul_eq_zero.1 (?_ : (1 - ε * (t l * conj (t l))) * ω (a k * a l) = 0)).resolve_left
    (h.one_sub_ne l)
  linear_combination h1 + t l * ε * h2 + t l * ε * ε * conj (t l) * h3 +
    t l * conj (t l) * ε * ω (a k * a l) * h.ladder.sq

theorem annB_annB (h : IsPaired ε a ad b bd t ω) (k l : K) : ω (b k * b l) = 0 := by
  have h1 := h.annB l (b k)
  have h2 := congrArg ω (h.ladder.ann_cre (Sum.inr k) (Sum.inl l))
  have h3 := h.creA l (b k)
  have h4 := congrArg ω (h.ladder.ann_ann (Sum.inr l) (Sum.inr k))
  simp only [Sum.elim_inl, Sum.elim_inr, map_smul, smul_eq_mul, reduceCtorEq,
    ite_false, add_zero] at h2 h4
  refine (mul_eq_zero.1 (?_ : (1 - ε * (t l * conj (t l))) * ω (b k * b l) = 0)).resolve_left
    (h.one_sub_ne l)
  linear_combination h1 + ε * t l * h2 + ε * t l * ε * h3 + ε * t l * ε * conj (t l) * h4 +
    t l * conj (t l) * ε * ω (b k * b l) * h.ladder.sq

theorem creA_annB (h : IsPaired ε a ad b bd t ω) (k l : K) : ω (ad k * b l) = 0 := by
  rw [h.creA, h.annB_annB, mul_zero]

theorem creB_annA (h : IsPaired ε a ad b bd t ω) (k l : K) : ω (bd k * a l) = 0 := by
  rw [h.creB, h.annA_annA, mul_zero]

theorem creA_creA (h : IsPaired ε a ad b bd t ω) (k l : K) : ω (ad k * ad l) = 0 := by
  have h2 := congrArg ω (h.ladder.cre_ann (Sum.inl l) (Sum.inr k))
  have h3 := h.creA_annB l k
  simp only [Sum.elim_inl, Sum.elim_inr, map_smul, smul_eq_mul, reduceCtorEq,
    ite_false, sub_zero] at h2
  rw [h3] at h2
  rw [h.creA, (mul_eq_zero.1 h2.symm).resolve_left (IsThermal.eps_ne_zero h.ladder), mul_zero]

theorem creB_creB (h : IsPaired ε a ad b bd t ω) (k l : K) : ω (bd k * bd l) = 0 := by
  have h2 := congrArg ω (h.ladder.cre_ann (Sum.inr l) (Sum.inl k))
  have h3 := h.creB_annA l k
  simp only [Sum.elim_inl, Sum.elim_inr, map_smul, smul_eq_mul, reduceCtorEq,
    ite_false, sub_zero] at h2
  rw [h3] at h2
  rw [h.creB, (mul_eq_zero.1 h2.symm).resolve_left (IsThermal.eps_ne_zero h.ladder), mul_zero]

/-- `⟨a_k† b_l†⟩ = δ_kl t̄_k/(1 - ε|t_k|²)`. -/
theorem creA_creB (h : IsPaired ε a ad b bd t ω) (k l : K) : ω (ad k * bd l) =
    if k = l then conj (t k) / (1 - ε * (t k * conj (t k))) else 0 := by
  have h2 := congrArg ω (h.ladder.ann_cre (Sum.inr k) (Sum.inr l))
  simp only [Sum.elim_inr, map_smul, smul_eq_mul, map_add, Sum.inr.injEq] at h2
  rw [h.creB_annB l k] at h2
  have h5 := h.one_sub_ne k
  rw [h.creA, h2]
  by_cases hkl : k = l
  · subst hkl
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, h.one, add_comm, one_add_div h5]; ring
  · simp [hkl, Ne.symm hkl]

end IsPaired

/-- **The pair correlation is as strong as quantum mechanics allows**: with `n = |t|²/(1 - ε|t|²)`
particles in each mode, `|t/(1 - ε|t|²)|² = n (1 + ε n)`. For bosons this is `n² + n`, more than the
`n²` of classical waves. -/
theorem normSq_pair_mean {ε s : ℝ} (h : 1 - ε * s ≠ 0) :
    s / (1 - ε * s) ^ 2 = s / (1 - ε * s) * (1 + ε * (s / (1 - ε * s))) := by
  have e : 1 + ε * (s / (1 - ε * s)) = 1 / (1 - ε * s) := by
    rw [eq_div_iff h, add_mul, mul_assoc, div_mul_cancel₀ _ h]; ring
  rw [e, div_mul_div_comm, mul_one, pow_two]

end PhyslibQuantumMechanics.ManyParticles
