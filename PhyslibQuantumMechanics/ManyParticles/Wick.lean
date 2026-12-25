/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Tactic.LinearCombination

/-!
# Wick's theorem for thermal and paired states

## Overview

In a thermal state of free particles, and in the paired state that a squeezing or pairing
Hamiltonian makes, the mean of any product of field operators is a sum over all ways of pairing the
operators up, each pair giving its own mean. This file proves it for bosons (`ε = 1`) and fermions
(`ε = -1`) together, by the argument of Gaudin.

The operators live in any complex algebra `A` and the state is a linear functional `ω` with
`ω 1 = 1`. Two facts about a set `G` of operators (the ladder operators) are used:

* `x y - ε y x` is a number for `x`, `y` in `G`;
* each `x` in `G` can be carried round the mean: `p ω(x X) = q ω(X x)` for every `X`, with numbers
  `q ≠ ε p`.

A thermal state has `ω(a† X) = e^{-β(E-μ)} ω(X a†)`, because `ρ a† = e^{-β(E-μ)} a† ρ` and a trace is
cyclic. If an operator `b` kills the state, then `ω(X b) = 0` and `ω(b† X) = 0`, so the paired states,
which are killed by operators such as `u a - v b†`, are included with `p = 0` or `q = 0`.

## Key results

* `IsWickState.wick` : **Wick's theorem**, `ω(x₁ x₂ ⋯ xₙ) = ∑ over pairings`, for all `xᵢ` in the
  span of `G`, so for fields `ψ(r) = ∑ u_p(r) a_p` as well.
* `pairSum` : the sum over pairings, with the sign of the exchange for fermions.
  `pairSum_one_of_even` : there are `(2m - 1)!!` pairings of `2m` operators.
* `IsWickState.four` : `⟨x₁x₂x₃x₄⟩ = ⟨x₁x₂⟩⟨x₃x₄⟩ + ε⟨x₁x₃⟩⟨x₂x₄⟩ + ⟨x₁x₄⟩⟨x₂x₃⟩`.
* `IsWickState.normal_order_boson`, `normal_order_fermion` : if creation operators have no mean
  among themselves, then `⟨f₁ ⋯ f_m g_m ⋯ g₁⟩` is the permanent (bosons) or the determinant
  (fermions) of the matrix `⟨fᵢ gⱼ⟩`.
* `IsWickState.of_bosons` : for bosons the means of odd products are zero by themselves.

## Hypotheses

The two facts above, and for fermions that odd products have mean zero.
`PhyslibQuantumMechanics.ManyParticles.ThermalState` and `PairedState` show that they hold for
the thermal state and for the paired states, so `IsWickState` is not empty.

Physlib proves Wick's theorem for time-ordered products in the vacuum of a quantum field theory.
Thermal and paired states are not covered there, which is why the proof here starts again.
-/

namespace PhyslibQuantumMechanics.ManyParticles

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-! ## A. The sum over pairings -/

/-- **The sum over all pairings** of the operators in a list, each pair `x`, `y` (in the order of the
list) with weight `C x y`. The first operator is paired with the one at position `j` of the rest, and
`ε ^ j` is the sign of moving that one to the front. -/
noncomputable def pairSum {α : Type*} (ε : ℂ) (C : α → α → ℂ) : List α → ℂ
  | [] => 1
  | x :: l => ∑ j : Fin l.length, ε ^ (j : ℕ) * C x l[j] * pairSum ε C (l.eraseIdx j)
termination_by l => l.length
decreasing_by
  have := j.2
  simp only [List.length_eraseIdx, List.length_cons]
  split_ifs; omega

@[simp] lemma pairSum_nil {α : Type*} (ε : ℂ) (C : α → α → ℂ) : pairSum ε C [] = 1 := by rw [pairSum]

lemma pairSum_cons {α : Type*} (ε : ℂ) (C : α → α → ℂ) (x : α) (l : List α) : pairSum ε C (x :: l) =
    ∑ j : Fin l.length, ε ^ (j : ℕ) * C x l[j] * pairSum ε C (l.eraseIdx j) := by rw [pairSum]

lemma pairSum_map {α β : Type*} (ε : ℂ) (C : β → β → ℂ) (f : α → β) : ∀ l : List α,
    pairSum ε C (l.map f) = pairSum ε (fun x y => C (f x) (f y)) l := by
  have key : ∀ (n : ℕ) (l : List α), l.length = n →
      pairSum ε C (l.map f) = pairSum ε (fun x y => C (f x) (f y)) l := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro l hn
      match l, hn with
      | [], _ => simp
      | x :: l, hn =>
        rw [List.map_cons, pairSum_cons, pairSum_cons,
          ← (finCongr (List.length_map f (as := l))).symm.sum_comp]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj := j.2
        have h1 := ih _ (by
          simp only [List.length_cons] at hn
          have := List.length_eraseIdx (l := l) (i := (j : ℕ))
          rw [ite_eq_left hj] at this; omega) (l.eraseIdx j) rfl
        rw [← List.eraseIdx_map] at h1
        simp [← h1]
  exact fun l => key _ l rfl

lemma length_eraseIdx_fin {α : Type*} (l : List α) (j : Fin l.length) :
    (l.eraseIdx j).length + 1 = l.length := by
  have := j.2
  rw [List.length_eraseIdx, ite_eq_left this]; omega

lemma mem_of_mem_eraseIdx {α : Type*} {l : List α} {i : ℕ} {x : α} (h : x ∈ l.eraseIdx i) : x ∈ l :=
  (List.eraseIdx_sublist l i).subset h

/-- An odd number of operators can't be paired up. -/
lemma pairSum_of_odd {α : Type*} (ε : ℂ) (C : α → α → ℂ) : ∀ (n : ℕ) (l : List α), l.length = n → Odd n →
    pairSum ε C l = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hl hn
    match l, hl with
    | [], hl => simp at hl; subst hl; simp at hn
    | x :: l, hl =>
      rw [pairSum_cons]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h1 := length_eraseIdx_fin l j
      simp only [List.length_cons] at hl
      rw [ih _ (by omega) (l.eraseIdx j) rfl (by grind), mul_zero]

/-- **There are `(2m - 1)!! = 1·3·5⋯(2m-1)` pairings** of `2m` operators. -/
theorem pairSum_one_of_even {α : Type*} (m : ℕ) : ∀ l : List α, l.length = 2 * m →
    pairSum 1 (fun _ _ => 1) l = ((2 * m - 1).doubleFactorial : ℂ) := by
  induction m with
  | zero => intro l hl; obtain rfl := List.length_eq_zero_iff.1 (by simpa using hl); simp
  | succ m ih =>
    intro l hl
    match l, hl with
    | x :: l, hl =>
      simp only [List.length_cons] at hl
      rw [pairSum_cons, Finset.sum_congr rfl fun j _ => by
        rw [ih (l.eraseIdx j) (by have := length_eraseIdx_fin l j; omega)]]
      have e : 2 * (m + 1) - 1 = 2 * m - 1 + 2 ∨ m = 0 := by omega
      rcases e with e | rfl
      · have h3 : (2 * m - 1 + 2).doubleFactorial = (2 * m - 1 + 2) * (2 * m - 1).doubleFactorial :=
          Nat.doubleFactorial_add_two _
        rw [e, h3]
        simp only [one_pow, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        rw [show l.length = 2 * m - 1 + 2 by omega]
        push_cast; ring
      · simp [show l.length = 1 by omega]

/-! ## B. The states -/

/-- A state `ω` of free bosons (`ε = 1`) or fermions (`ε = -1`) with ladder operators `G`: the
(anti)commutators are numbers, and each ladder operator can be carried round the mean at the cost of a
factor. Thermal states and paired states are of this kind. -/
structure IsWickState (ε : ℂ) (G : Set A) (ω : A →ₗ[ℂ] ℂ) : Prop where
  /-- `ε` is a sign -/
  sq : ε * ε = 1
  /-- the state is normalised -/
  one : ω 1 = 1
  /-- `x y - ε y x` is a number -/
  comm : ∀ x ∈ G, ∀ y ∈ G, ∃ c : ℂ, x * y = ε • (y * x) + c • (1 : A)
  /-- `x` can be carried round the mean -/
  turn : ∀ x ∈ G, ∃ p q : ℂ, q ≠ ε * p ∧ ∀ X, p * ω (x * X) = q * ω (X * x)
  /-- a product of an odd number of ladder operators has mean zero -/
  odd : ∀ l : List A, (∀ x ∈ l, x ∈ G) → Odd l.length → ω l.prod = 0

section move

variable {ε : ℂ} {x : A} {c : A → ℂ}

/-- Moving `x` through a product leaves one term for each operator it passes. -/
lemma mul_prod_eq (S : Set A) (hc : ∀ y ∈ S, x * y = ε • (y * x) + c y • (1 : A)) :
    ∀ l : List A, (∀ y ∈ l, y ∈ S) → x * l.prod = ε ^ l.length • (l.prod * x) +
      ∑ j : Fin l.length, (ε ^ (j : ℕ) * c l[j]) • (l.eraseIdx j).prod
  | [], _ => by simp
  | y :: l, h => by
    have ih := mul_prod_eq S hc l fun z hz => h z (List.mem_cons_of_mem _ hz)
    have e1 : x * (y :: l).prod = ε • (y * (x * l.prod)) + c y • l.prod := by
      rw [List.prod_cons, ← mul_assoc, hc y (h y List.mem_cons_self), add_mul, smul_mul_assoc,
        smul_mul_assoc, one_mul, mul_assoc]
    rw [e1, ih]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, List.eraseIdx_cons_zero,
      List.eraseIdx_cons_succ, List.prod_cons, Fin.getElem_fin, List.getElem_cons_zero,
      List.getElem_cons_succ, mul_add, Finset.mul_sum, smul_add, Finset.smul_sum,
      mul_smul_comm, smul_smul, pow_succ', mul_assoc]
    abel

end move

namespace IsWickState

variable {ε : ℂ} {G : Set A} {ω : A →ₗ[ℂ] ℂ}

lemma pow_odd (hε : ε * ε = 1) {n : ℕ} (hn : Odd n) : ε ^ n = ε := by
  obtain ⟨k, rfl⟩ := hn
  rw [pow_succ, pow_mul, pow_two, hε, one_pow, one_mul]

lemma pow_even (hε : ε * ε = 1) {n : ℕ} (hn : Even n) : ε ^ n = 1 := by
  obtain ⟨k, rfl⟩ := hn
  rw [← mul_two, mul_comm, pow_mul, pow_two, hε, one_pow]

/-- The (anti)commutator of a ladder operator with any field is a number. -/
lemma exists_comm (hG : ∀ x ∈ G, ∀ y ∈ G, ∃ c : ℂ, x * y = ε • (y * x) + c • (1 : A)) {x : A}
    (hx : x ∈ G) {y : A} (hy : y ∈ Submodule.span ℂ G) :
    ∃ c : ℂ, x * y = ε • (y * x) + c • (1 : A) := by
  induction hy using Submodule.span_induction with
  | mem y hy => exact hG x hx y hy
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ h1 h2 =>
    obtain ⟨c, hc⟩ := h1
    obtain ⟨d, hd⟩ := h2
    exact ⟨c + d, by rw [mul_add, hc, hd, add_mul, smul_add, add_smul]; abel⟩
  | smul a y _ h1 =>
    obtain ⟨c, hc⟩ := h1
    exact ⟨a * c, by rw [mul_smul_comm, hc, smul_add, smul_mul_assoc, smul_comm a ε, smul_smul a c]⟩

/-- If each ladder operator can be carried round with `q ≠ p`, odd products have mean zero. For
bosons this is always so. -/
theorem odd_of_turn (hε : ε * ε = 1)
    (comm : ∀ x ∈ G, ∀ y ∈ G, ∃ c : ℂ, x * y = ε • (y * x) + c • (1 : A))
    (turn : ∀ x ∈ G, ∃ p q : ℂ, q ≠ p ∧ ∀ X, p * ω (x * X) = q * ω (X * x)) (l : List A)
    (hlG : ∀ x ∈ l, x ∈ G) (hl : Odd l.length) : ω l.prod = 0 := by
  have key : ∀ (n : ℕ) (l : List A), l.length = n → (∀ x ∈ l, x ∈ G) → Odd n → ω l.prod = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro l hl hlG hn
      match l, hl, hlG with
      | [], hl, _ => simp at hl; subst hl; simp at hn
      | x :: l, hl, hlG =>
        simp only [List.length_cons] at hl
        have hx := hlG x List.mem_cons_self
        obtain ⟨p, q, hpq, h1⟩ := turn x hx
        choose! c hc using comm x hx
        have h2 := mul_prod_eq G hc l fun z hz => hlG z (List.mem_cons_of_mem _ hz)
        have h3 := congrArg ω h2
        rw [map_add, map_sum, pow_even hε (by grind), one_smul, Finset.sum_eq_zero, add_zero] at h3
        · have h4 := h1 l.prod
          rw [← h3] at h4
          rw [List.prod_cons]
          exact (mul_eq_zero.1 (by rw [sub_mul, h4, sub_self] : (p - q) * ω (x * l.prod) = 0)
            ).resolve_left (sub_ne_zero.2 hpq.symm)
        · intro j _
          have h5 := length_eraseIdx_fin l j
          rw [map_smul, ih _ (by omega) (l.eraseIdx j) rfl
            (fun z hz => hlG z (List.mem_cons_of_mem _ (mem_of_mem_eraseIdx hz))) (by grind),
            smul_zero]
  exact key _ l rfl hlG hl

/-- For bosons the mean of an odd product of ladder operators is zero, so it need not be assumed. -/
theorem of_bosons (one : ω 1 = 1)
    (comm : ∀ x ∈ G, ∀ y ∈ G, ∃ c : ℂ, x * y = y * x + c • (1 : A))
    (turn : ∀ x ∈ G, ∃ p q : ℂ, q ≠ p ∧ ∀ X, p * ω (x * X) = q * ω (X * x)) :
    IsWickState 1 G ω where
  sq := one_mul 1
  one := one
  comm x hx y hy := by simpa using comm x hx y hy
  turn x hx := by simpa using turn x hx
  odd := odd_of_turn (one_mul 1) (fun x hx y hy => by simpa using comm x hx y hy) turn

/-- Odd products of fields have mean zero. -/
lemma odd_span (h : IsWickState ε G ω) : ∀ (l a : List A), (∀ x ∈ l, x ∈ Submodule.span ℂ G) →
    (∀ x ∈ a, x ∈ G) → Odd (a.length + l.length) → ω (a.prod * l.prod) = 0
  | [], a, _, ha, ho => by simpa using h.odd a ha (by simpa using ho)
  | x :: l, a, hl, ha, ho => by
    have hl' : ∀ z ∈ l, z ∈ Submodule.span ℂ G := fun z hz => hl z (List.mem_cons_of_mem _ hz)
    have hx := hl x List.mem_cons_self
    rw [List.length_cons] at ho
    rw [List.prod_cons]
    clear hl
    induction hx using Submodule.span_induction with
    | mem y hy =>
      have := odd_span h l (a ++ [y]) hl' (by
        intro z hz
        rcases List.mem_append.1 hz with hz | hz
        · exact ha z hz
        · rwa [List.mem_singleton.1 hz]) (by
        simp only [List.length_append, List.length_cons, List.length_nil]; grind)
      simpa [mul_assoc] using this
    | zero => simp
    | add y z _ _ h1 h2 => rw [add_mul, mul_add, map_add, h1, h2, add_zero]
    | smul c y _ h1 => rw [smul_mul_assoc, mul_smul_comm, map_smul, h1, smul_zero]

/-- **One step of Wick's theorem**: the first field is paired with each of the others in turn. -/
theorem step (h : IsWickState ε G ω) {x : A} (hx : x ∈ Submodule.span ℂ G) {l : List A}
    (hl : ∀ y ∈ l, y ∈ Submodule.span ℂ G) : ω (x * l.prod) =
      ∑ j : Fin l.length, ε ^ (j : ℕ) * ω (x * l[j]) * ω (l.eraseIdx j).prod := by
  rcases Nat.even_or_odd l.length with hn | hn
  · have h1 := h.odd_span (x :: l) [] (by
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hx
      · exact hl z hz) (by simp) (by simp only [List.length_nil, List.length_cons]; grind)
    rw [List.prod_nil, one_mul, List.prod_cons] at h1
    rw [h1, Finset.sum_eq_zero]
    intro j _
    have h2 := h.odd_span (l.eraseIdx j) [] (fun z hz => hl z (mem_of_mem_eraseIdx hz)) (by simp)
      (by have := length_eraseIdx_fin l j; simp only [List.length_nil]; grind)
    rw [List.prod_nil, one_mul] at h2
    rw [h2, mul_zero]
  · induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, q, hpq, h1⟩ := h.turn x hx
      have hc' : ∀ y ∈ Submodule.span ℂ G, ∃ c : ℂ, x * y = ε • (y * x) + c • (1 : A) :=
        fun y hy => exists_comm h.comm hx hy
      choose! c hc using hc'
      have h2 : ∀ y ∈ Submodule.span ℂ G, (q - ε * p) * ω (x * y) = q * c y := fun y hy => by
        have h3 := congrArg ω (hc y hy)
        rw [map_add, map_smul, map_smul, h.one, smul_eq_mul, smul_eq_mul, mul_one] at h3
        linear_combination q * h3 - ε * h1 y
      have h4 := congrArg ω (mul_prod_eq _ hc l hl)
      rw [map_add, map_smul, map_sum, pow_odd h.sq hn, smul_eq_mul] at h4
      refine mul_left_cancel₀ (sub_ne_zero.2 hpq) ?_
      have h5 : (q - ε * p) * ω (x * l.prod) =
          q * ∑ j : Fin l.length, ω ((ε ^ (j : ℕ) * c l[j]) • (l.eraseIdx j).prod) := by
        linear_combination q * h4 - ε * h1 l.prod
      rw [h5, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]
      linear_combination -(ε ^ (j : ℕ) * ω (l.eraseIdx j).prod) *
        h2 l[j] (hl _ (List.getElem_mem _))
    | zero => simp
    | add y z _ _ h1 h2 =>
      rw [add_mul, map_add, h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [add_mul, map_add]; ring
    | smul a y _ h1 =>
      rw [smul_mul_assoc, map_smul, h1, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc, map_smul, smul_eq_mul]; ring

/-- **Wick's theorem** for thermal and paired states: the mean of a product of fields is the sum over
all pairings of the means of the pairs. -/
theorem wick (h : IsWickState ε G ω) {l : List A} (hl : ∀ y ∈ l, y ∈ Submodule.span ℂ G) :
    ω l.prod = pairSum ε (fun x y => ω (x * y)) l := by
  have key : ∀ (n : ℕ) (l : List A), l.length = n → (∀ y ∈ l, y ∈ Submodule.span ℂ G) →
      ω l.prod = pairSum ε (fun x y => ω (x * y)) l := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro l hn hl
      match l, hn, hl with
      | [], _, _ => simp [h.one]
      | x :: l, hn, hl =>
        simp only [List.length_cons] at hn
        have hl' : ∀ z ∈ l, z ∈ Submodule.span ℂ G := fun z hz => hl z (List.mem_cons_of_mem _ hz)
        rw [List.prod_cons, h.step (hl x List.mem_cons_self) hl', pairSum_cons]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ih _ (by have := length_eraseIdx_fin l j; omega) (l.eraseIdx j) rfl
          fun z hz => hl' z (mem_of_mem_eraseIdx hz)]
  exact key _ l rfl hl

/-- **Wick's theorem for four fields.** -/
theorem four (h : IsWickState ε G ω) {x₁ x₂ x₃ x₄ : A} (h₁ : x₁ ∈ Submodule.span ℂ G)
    (h₂ : x₂ ∈ Submodule.span ℂ G) (h₃ : x₃ ∈ Submodule.span ℂ G) (h₄ : x₄ ∈ Submodule.span ℂ G) :
    ω (x₁ * x₂ * x₃ * x₄) = ω (x₁ * x₂) * ω (x₃ * x₄) + ε * ω (x₁ * x₃) * ω (x₂ * x₄) +
      ω (x₁ * x₄) * ω (x₂ * x₃) := by
  have h5 := h.step h₁ (l := [x₂, x₃, x₄]) (by simp [h₂, h₃, h₄])
  have hs : ε ^ 2 = 1 := by rw [pow_two, h.sq]
  simpa [Fin.sum_univ_succ, mul_assoc, hs, add_assoc] using h5

end IsWickState

/-! ## C. Normal order: permanents and determinants -/

/-- Expansion of a permanent along its first row. -/
theorem permanent_succ_row_zero {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    M.permanent = ∑ j, M 0 j * (M.submatrix Fin.succ j.succAbove).permanent := by
  classical
  have hinj : ∀ p : Fin (n + 1) × Equiv.Perm (Fin n), Function.Injective
      (Fin.cons p.1 (fun i => p.1.succAbove (p.2 i)) : Fin (n + 1) → Fin (n + 1)) := fun p =>
    Fin.cons_injective_iff.2 ⟨by rintro ⟨i, hi⟩; exact Fin.succAbove_ne _ _ hi,
      Fin.succAbove_right_injective.comp p.2.injective⟩
  let Φ : Fin (n + 1) × Equiv.Perm (Fin n) → Equiv.Perm (Fin (n + 1)) := fun p =>
    Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (hinj p))
  have h0 : ∀ p, Φ p 0 = p.1 := fun p => rfl
  have hs : ∀ p i, Φ p (Fin.succ i) = p.1.succAbove (p.2 i) := fun p i => rfl
  have hΦ : Function.Bijective Φ := by
    refine (Fintype.bijective_iff_injective_and_card Φ).2 ⟨fun p q h => ?_, ?_⟩
    · have h1 : p.1 = q.1 := by rw [← h0 p, ← h0 q, h]
      refine Prod.ext h1 (Equiv.ext fun i => ?_)
      have h2 : Φ p i.succ = Φ q i.succ := by rw [h]
      rw [hs, hs, h1] at h2
      exact Fin.succAbove_right_injective h2
    · simp [Fintype.card_perm, Nat.factorial_succ]
  rw [← Matrix.permanent_transpose, Matrix.permanent,
    ← hΦ.sum_comp (g := fun σ => ∏ i, M.transpose (σ i) i), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.permanent_transpose, Matrix.permanent, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, h0, hs]

section normal

variable {α : Type*}

lemma eraseIdx_reverse_ofFn {m : ℕ} (g : Fin (m + 1) → α) (i : Fin (m + 1)) :
    (List.ofFn g).reverse.eraseIdx (m - i) = (List.ofFn (g ∘ i.succAbove)).reverse := by
  have hi := i.2
  apply List.ext_getElem
  · simp only [List.length_eraseIdx, List.length_reverse, List.length_ofFn]
    split_ifs <;> omega
  · intro k h1 h2
    simp only [List.length_reverse, List.length_ofFn] at h2
    simp only [List.getElem_eraseIdx, List.getElem_reverse, List.getElem_ofFn, List.length_ofFn,
      Function.comp_apply]
    split_ifs with h3
    · congr 1
      ext
      simp only [Fin.succAbove, Fin.lt_def, Fin.castSucc_mk, Fin.succ_mk]
      split_ifs <;> simp <;> omega
    · congr 1
      ext
      simp only [Fin.succAbove, Fin.lt_def, Fin.castSucc_mk, Fin.succ_mk]
      split_ifs <;> simp <;> omega

/-- The sum over pairings of `f₁ ⋯ f_m g_m ⋯ g₁` when the `f`s have no pairs among themselves,
expanded in the partner of `f₁`. -/
lemma pairSum_normal_succ {ε : ℂ} (hε : ε * ε = 1) {C : α → α → ℂ} {m : ℕ}
    (f g : Fin (m + 1) → α) (hf : ∀ i j, C (f i) (f j) = 0) :
    pairSum ε C (List.ofFn f ++ (List.ofFn g).reverse) = ∑ j : Fin (m + 1), ε ^ (j : ℕ) *
      C (f 0) (g j) * pairSum ε C (List.ofFn (f ∘ Fin.succ) ++
        (List.ofFn (g ∘ j.succAbove)).reverse) := by
  have hlen : (List.ofFn (f ∘ Fin.succ) ++ (List.ofFn g).reverse).length = m + (m + 1) := by simp
  have hF : (List.ofFn fun i => f i.succ) = List.ofFn (f ∘ Fin.succ) := rfl
  rw [List.ofFn_succ, hF, List.cons_append, pairSum_cons]
  rw [← (finCongr hlen).symm.sum_comp, Fin.sum_univ_add, Finset.sum_eq_zero, zero_add,
    ← Equiv.sum_comp Fin.revPerm]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hj := j.2
    have e0 : ((finCongr hlen).symm (Fin.natAdd m (Fin.revPerm j)) : ℕ) = m + (m - j) := by
      simp [Fin.val_rev]
    have e1 : ε ^ (m + (m - j : ℕ)) = ε ^ (j : ℕ) := by
      have h1 : Even (m + (m - j) + j) := ⟨m, by omega⟩
      have h2 := IsWickState.pow_even hε h1
      have h3 := IsWickState.pow_even hε (⟨j, rfl⟩ : Even ((j : ℕ) + j))
      rw [pow_add] at h2 h3
      calc ε ^ (m + (m - j : ℕ)) = ε ^ (m + (m - j : ℕ)) * (ε ^ (j : ℕ) * ε ^ (j : ℕ)) := by
            rw [h3, mul_one]
        _ = _ := by rw [← mul_assoc, h2, one_mul]
    have e2 : (List.ofFn (f ∘ Fin.succ) ++ (List.ofFn g).reverse)[
        ((finCongr hlen).symm (Fin.natAdd m (Fin.revPerm j)) : ℕ)] = g j := by
      simp only [e0]
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_ofFn, Nat.add_sub_cancel_left, List.getElem_reverse,
        List.getElem_ofFn]
      congr 1
      ext; simp; omega
    have e3 : (List.ofFn (f ∘ Fin.succ) ++ (List.ofFn g).reverse).eraseIdx
        ((finCongr hlen).symm (Fin.natAdd m (Fin.revPerm j)) : ℕ) =
        List.ofFn (f ∘ Fin.succ) ++ (List.ofFn (g ∘ j.succAbove)).reverse := by
      rw [e0, List.eraseIdx_append_of_length_le (by simp)]
      simp only [List.length_ofFn, Nat.add_sub_cancel_left]
      rw [eraseIdx_reverse_ofFn]
    rw [Fin.getElem_fin, e2, e3, e0, e1]
  · intro j _
    have e2 : (List.ofFn (f ∘ Fin.succ) ++ (List.ofFn g).reverse)[
        ((finCongr hlen).symm (Fin.castAdd (m + 1) j) : ℕ)] = f j.succ := by
      simp
    rw [Fin.getElem_fin, e2, hf, mul_zero, zero_mul]

theorem pairSum_normal_boson {C : α → α → ℂ} : ∀ {m : ℕ} (f g : Fin m → α),
    (∀ i j, C (f i) (f j) = 0) → pairSum 1 C (List.ofFn f ++ (List.ofFn g).reverse) =
      (Matrix.of fun i j => C (f i) (g j)).permanent
  | 0, f, g, _ => by simp [Matrix.permanent_isEmpty]
  | m + 1, f, g, hf => by
    rw [pairSum_normal_succ (one_mul 1) f g hf, permanent_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pairSum_normal_boson (f ∘ Fin.succ) (g ∘ j.succAbove) fun i j => hf _ _]
    simp only [one_pow, one_mul, Matrix.of_apply]
    rfl

theorem pairSum_normal_fermion {C : α → α → ℂ} : ∀ {m : ℕ} (f g : Fin m → α),
    (∀ i j, C (f i) (f j) = 0) → pairSum (-1) C (List.ofFn f ++ (List.ofFn g).reverse) =
      (Matrix.of fun i j => C (f i) (g j)).det
  | 0, f, g, _ => by simp
  | m + 1, f, g, hf => by
    rw [pairSum_normal_succ (by norm_num) f g hf, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pairSum_normal_fermion (f ∘ Fin.succ) (g ∘ j.succAbove) fun i j => hf _ _]
    rfl

end normal

namespace IsWickState

variable {G : Set A} {ω : A →ₗ[ℂ] ℂ} {m : ℕ} {f g : Fin m → A}

private lemma mem_normal (hf : ∀ i, f i ∈ Submodule.span ℂ G)
    (hg : ∀ i, g i ∈ Submodule.span ℂ G) :
    ∀ y ∈ List.ofFn f ++ (List.ofFn g).reverse, y ∈ Submodule.span ℂ G := by
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy; exact hf i
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hy); exact hg i

/-- **Correlations of every order, bosons**: `⟨f₁ ⋯ f_m g_m ⋯ g₁⟩` is the permanent of the matrix
`⟨fᵢ gⱼ⟩`, when `⟨fᵢ fⱼ⟩ = 0`. -/
theorem normal_order_boson (h : IsWickState 1 G ω) (hf : ∀ i, f i ∈ Submodule.span ℂ G)
    (hg : ∀ i, g i ∈ Submodule.span ℂ G) (h0 : ∀ i j, ω (f i * f j) = 0) :
    ω ((List.ofFn f).prod * (List.ofFn g).reverse.prod) =
      (Matrix.of fun i j => ω (f i * g j)).permanent := by
  rw [← List.prod_append, h.wick (mem_normal hf hg), pairSum_normal_boson f g h0]

/-- **Correlations of every order, fermions**: `⟨f₁ ⋯ f_m g_m ⋯ g₁⟩` is the determinant of the matrix
`⟨fᵢ gⱼ⟩`, when `⟨fᵢ fⱼ⟩ = 0`. -/
theorem normal_order_fermion (h : IsWickState (-1) G ω) (hf : ∀ i, f i ∈ Submodule.span ℂ G)
    (hg : ∀ i, g i ∈ Submodule.span ℂ G) (h0 : ∀ i j, ω (f i * f j) = 0) :
    ω ((List.ofFn f).prod * (List.ofFn g).reverse.prod) =
      (Matrix.of fun i j => ω (f i * g j)).det := by
  rw [← List.prod_append, h.wick (mem_normal hf hg), pairSum_normal_fermion f g h0]

end IsWickState

end PhyslibQuantumMechanics.ManyParticles
