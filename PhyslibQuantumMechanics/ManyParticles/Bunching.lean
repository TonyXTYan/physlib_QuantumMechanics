/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.ManyParticles.Modes
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Boson bunching and fermion antibunching to every order

## Overview

A detector looks at one mode `A = ∑ᵢ uᵢ aᵢ`, a superposition of the modes `i ∈ s`: an output port of
an interferometer, or a point in the far field of several sources. How often are `m` particles found
there together? The answer is the `m`-th order correlation `⟨(A†)ᵐ Aᵐ⟩ = ‖Aᵐ v‖²`.

## Key results

* `normSq_superpose_pow` : for any number state, `‖Aᵐ v‖²` is the sum over all ways
  `k₁ + k₂ + ⋯ = m` to take the particles from the modes, each with weight
  `(m!/∏ kᵢ!)² ∏ |uᵢ|^{2kᵢ} nᵢ(nᵢ-1)⋯(nᵢ-kᵢ+1)`.
* `normSq_superpose_pow_single` : with one particle in every mode,
  `‖Aᵐ v‖² = (m!)² ∑_T ∏_{i ∈ T} |uᵢ|²` over the sets `T` of `m` modes. Distinguishable particles
  give `m! ∑_T ∏_{i ∈ T} |uᵢ|²`, so bosons are found together `m!` times as often.
* `correlation_single` : with `N` equal weights, `g⁽ᵐ⁾ = m! ∏_{j<m} (1 - j/N)`, for example
  `g⁽²⁾ = 2(1 - 1/N)`; `tendsto_correlation` : it tends to `m!`, the value of thermal light, for
  many sources.
* `normSq_superpose_pow_card` : all `N` bosons in one mode, `‖Aᴺ v‖² / N! = N! ∏ |uᵢ|²`. For `N = 2`
  and a 50:50 splitter this is `1/2` in each port, the Hong-Ou-Mandel effect.
* `FermionModes.superpose_sq` : for fermions `A² = 0`, so two are never found in one mode, whatever
  the state.

## Hypotheses

Every mode starts with a definite number of bosons, with no phase relation between the modes. The
detector resolves the single mode `A`.
-/

namespace PhyslibQuantumMechanics.ManyParticles

open scoped InnerProductSpace
open Finset

variable {B F E : Type*} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E]

/-- Pythagoras for a finite family of pairwise orthogonal vectors. -/
lemma normSq_sum_of_orthogonal {ι : Type*} (s : Finset ι) (x : ι → E)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪x i, x j⟫_ℂ = 0) :
    ‖∑ i ∈ s, x i‖ ^ 2 = ∑ i ∈ s, ‖x i‖ ^ 2 := by
  classical
  have e : (⟪∑ i ∈ s, x i, ∑ i ∈ s, x i⟫_ℂ) = ∑ i ∈ s, ⟪x i, x i⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum]
    exact Finset.sum_eq_single_of_mem i hi fun j hj hij => h i hi j hj (Ne.symm hij)
  simp only [inner_self_eq_norm_sq_to_K] at e
  exact_mod_cast e

namespace BosonModes

variable (M : BosonModes B E)

/-- The annihilation operator `A = ∑_{i ∈ s} uᵢ aᵢ` of a superposition of modes. -/
def superpose (s : Finset B) (u : B → ℂ) : Module.End ℂ E := ∑ i ∈ s, u i • M.ann i

/-- Its adjoint `A† = ∑_{i ∈ s} uᵢ* aᵢ†`. -/
def superposeCre (s : Finset B) (u : B → ℂ) : Module.End ℂ E :=
  ∑ i ∈ s, (starRingEnd ℂ) (u i) • M.cre i

lemma inner_superposeCre (s : Finset B) (u : B → ℂ) (x y : E) :
    ⟪M.superposeCre s u x, y⟫_ℂ = ⟪x, M.superpose s u y⟫_ℂ := by
  simp [superpose, superposeCre, LinearMap.sum_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, M.inner_cre]

/-- `[A, A†] = ∑ |uᵢ|²`: with normalised coefficients the superposition is again a boson mode. -/
theorem superpose_mul_superposeCre (s : Finset B) (u : B → ℂ) :
    M.superpose s u * M.superposeCre s u =
      M.superposeCre s u * M.superpose s u + ((∑ i ∈ s, ‖u i‖ ^ 2 : ℝ) : ℂ) • 1 := by
  have h : ∀ i ∈ s, ∀ j ∈ s, (u i • M.ann i) * ((starRingEnd ℂ) (u j) • M.cre j) =
      ((starRingEnd ℂ) (u j) • M.cre j) * (u i • M.ann i) +
        if i = j then ((‖u i‖ ^ 2 : ℝ) : ℂ) • 1 else 0 := by
    intro i _ j _
    rw [smul_mul_smul_comm, smul_mul_smul_comm, M.ann_cre, smul_add, mul_comm (u i)]
    congr 1
    split_ifs with hij
    · subst hij
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    · simp
  have e : ∑ i ∈ s, ∑ j ∈ s, (if i = j then ((‖u i‖ ^ 2 : ℝ) : ℂ) • (1 : Module.End ℂ E) else 0) =
      ((∑ i ∈ s, ‖u i‖ ^ 2 : ℝ) : ℂ) • 1 := by
    rw [Complex.ofReal_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i hi => by simp [hi]
  rw [superpose, superposeCre, Finset.sum_mul_sum, Finset.sum_mul_sum,
    Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl (h i hi)]
  simp only [Finset.sum_add_distrib]
  rw [e, Finset.sum_comm]

lemma commute_ann (p q : B) : Commute (M.ann p) (M.ann q) := M.ann_ann p q

/-- Take `k i` particles out of every mode `i ∈ s`. -/
noncomputable def takeOut (s : Finset B) (k : B → ℕ) : Module.End ℂ E :=
  s.noncommProd (fun i => M.ann i ^ k i) fun i _ j _ _ => (M.commute_ann i j).pow_pow _ _

lemma takeOut_empty (k : B → ℕ) : M.takeOut ∅ k = 1 :=
  Finset.noncommProd_empty _ _

lemma takeOut_insert {s : Finset B} {i : B} (hi : i ∉ s) (k : B → ℕ) :
    M.takeOut (insert i s) k = M.ann i ^ k i * M.takeOut s k :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ hi

/-- The power of a superposition, by the multinomial theorem. -/
lemma superpose_pow (s : Finset B) (u : B → ℂ) (m : ℕ) :
    M.superpose s u ^ m = ∑ k ∈ s.piAntidiag m,
      ((Nat.multinomial s k : ℂ) * ∏ i ∈ s, u i ^ k i) • M.takeOut s k := by
  have hc : (s : Set B).Pairwise (Function.onFun Commute fun i => u i • M.ann i) :=
    fun i _ j _ _ => ((M.commute_ann i j).smul_left _).smul_right _
  rw [superpose, Finset.sum_pow_eq_sum_piAntidiag_of_commute s _ hc]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : ∀ (t : Finset B) (h), t.noncommProd (fun i => (u i • M.ann i) ^ k i) h =
      (∏ i ∈ t, u i ^ k i) • M.takeOut t k := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro h; simp [takeOut_empty]
    | insert i t hi ih =>
      intro h
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi, ih, takeOut_insert M hi,
        Finset.prod_insert hi, smul_pow, smul_mul_smul_comm]
  rw [e, mul_smul, ← nsmul_eq_mul, Nat.cast_smul_eq_nsmul]

variable {M} {v : E} {n : B → ℕ}

namespace HasNumbers

lemma takeOut (h : M.HasNumbers v n) (s : Finset B) (k : B → ℕ) :
    M.HasNumbers (M.takeOut s k v) (fun i => if i ∈ s then n i - k i else n i) ∧
      ‖M.takeOut s k v‖ ^ 2 = (∏ i ∈ s, ((n i).descFactorial (k i) : ℝ)) * ‖v‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simpa [takeOut_empty] using h
  | insert i s hi ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [takeOut_insert M hi, mul_apply_eq_comp]
    constructor
    · convert h1.ann_pow i (k i) using 1
      funext j
      by_cases hj : j = i
      · subst hj; simp [hi]
      · simp [hj]
    · rw [h1.normSq_ann_pow, h2, Finset.prod_insert hi]
      simp [hi, mul_assoc]

/-- **Correlations of every order in a superposed mode**, for any number state. -/
theorem normSq_superpose_pow (h : M.HasNumbers v n) (s : Finset B) (u : B → ℂ) (m : ℕ) :
    ‖(M.superpose s u ^ m) v‖ ^ 2 = (∑ k ∈ s.piAntidiag m, (Nat.multinomial s k : ℝ) ^ 2 *
      ∏ i ∈ s, (‖u i‖ ^ 2) ^ k i * ((n i).descFactorial (k i) : ℝ)) * ‖v‖ ^ 2 := by
  rw [superpose_pow, LinearMap.sum_apply, normSq_sum_of_orthogonal, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.smul_apply, norm_smul, mul_pow, (h.takeOut s k).2, norm_mul, mul_pow, norm_prod,
      Complex.norm_natCast, Finset.prod_mul_distrib, ← Finset.prod_pow]
    simp only [norm_pow, ← pow_mul, mul_comm (k _) 2]
    ring
  · intro k hk k' hk' hne
    rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have his : i ∈ s := by
      by_contra hs
      have h1 : k i = 0 := by_contra fun h0 => hs ((Finset.mem_piAntidiag.1 hk).2 i h0)
      have h2 : k' i = 0 := by_contra fun h0 => hs ((Finset.mem_piAntidiag.1 hk').2 i h0)
      exact hi (h1.trans h2.symm)
    have hz : ∀ l : B → ℕ, n i < l i → M.takeOut s l v = 0 := fun l hl => by
      have := (h.takeOut s l).2
      rw [Finset.prod_eq_zero his (by rw [Nat.descFactorial_eq_zero_iff_lt.2 hl]; simp)] at this
      simpa using this
    by_cases h1 : n i < k i
    · rw [hz k h1]; simp
    by_cases h2 : n i < k' i
    · rw [hz k' h2]; simp
    rw [(h.takeOut s k).1.inner_eq_zero_of_ne (h.takeOut s k').1 (p := i)]
    · simp
    · simp only [his, ite_true]; omega

/-- **Bunching of `m` bosons from separate modes**: with one particle in every mode of `s`,
`‖Aᵐ v‖² = (m!)² ∑_T ∏_{i ∈ T} |uᵢ|²` over the sets `T ⊆ s` of `m` modes. -/
theorem normSq_superpose_pow_single (h : M.HasNumbers v n) {s : Finset B} (h1 : ∀ i ∈ s, n i = 1)
    (u : B → ℂ) (m : ℕ) :
    ‖(M.superpose s u ^ m) v‖ ^ 2 =
      (m.factorial : ℝ) ^ 2 * (∑ T ∈ s.powersetCard m, ∏ i ∈ T, ‖u i‖ ^ 2) * ‖v‖ ^ 2 := by
  rw [h.normSq_superpose_pow, Finset.mul_sum]
  congr 1
  symm
  refine Finset.sum_of_injOn (fun T i => if i ∈ T then 1 else 0) ?_ ?_ ?_ ?_
  · intro T _ T' _ e
    ext i
    have := congrFun e i
    by_cases hT : i ∈ T <;> by_cases hT' : i ∈ T' <;> simp_all
  · intro T hT
    obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.1 hT
    refine Finset.mem_coe.2 (Finset.mem_piAntidiag.2 ⟨?_, fun i hi => ?_⟩)
    · rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hs]; simp [hc]
    · exact hs (by by_contra h0; simp [h0] at hi)
  · intro k hk hk'
    obtain ⟨hsum, hsupp⟩ := Finset.mem_piAntidiag.1 hk
    suffices ∃ i ∈ s, 1 < k i by
      obtain ⟨i, hi, hki⟩ := this
      rw [Finset.prod_eq_zero hi, mul_zero]
      rw [h1 i hi, Nat.descFactorial_eq_zero_iff_lt.2 hki]; simp
    by_contra hno
    push Not at hno
    refine hk' ⟨s.filter fun i => k i = 1, ?_, ?_⟩
    · refine Finset.mem_coe.2 (Finset.mem_powersetCard.2 ⟨Finset.filter_subset _ _, ?_⟩)
      rw [Finset.card_filter, ← hsum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := hno i hi
      split_ifs <;> omega
    · funext i
      by_cases hi : i ∈ s
      · have := hno i hi
        simp only [Finset.mem_filter, hi, true_and]
        split_ifs <;> omega
      · have h0 : k i = 0 := by_contra fun h0 => hi (hsupp i h0)
        simp [hi, h0]
  · intro T hT
    obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.1 hT
    have e1 : Nat.multinomial s (fun i => if i ∈ T then 1 else 0) = m.factorial := by
      have e2 : ∏ i ∈ s, (if i ∈ T then 1 else 0 : ℕ).factorial = 1 :=
        Finset.prod_eq_one fun i _ => by split_ifs <;> rfl
      rw [Nat.multinomial, e2, Finset.sum_ite_mem, Finset.inter_eq_right.2 hs]
      simp [hc]
    rw [e1]
    congr 1
    rw [← Finset.prod_subset hs]
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp [hi, h1 i (hs hi)]
    · intro i _ hi
      simp [hi]

/-- With `N` modes of equal weight `|uᵢ|² = w`, `‖Aᵐ v‖² = (m!)² (N choose m) wᵐ`. -/
theorem normSq_superpose_pow_uniform (h : M.HasNumbers v n) {s : Finset B}
    (h1 : ∀ i ∈ s, n i = 1) {u : B → ℂ} {w : ℝ} (hu : ∀ i ∈ s, ‖u i‖ ^ 2 = w) (m : ℕ) :
    ‖(M.superpose s u ^ m) v‖ ^ 2 =
      (m.factorial : ℝ) ^ 2 * (s.card.choose m * w ^ m) * ‖v‖ ^ 2 := by
  rw [h.normSq_superpose_pow_single h1]
  congr 2
  have : ∀ T ∈ s.powersetCard m, ∏ i ∈ T, ‖u i‖ ^ 2 = w ^ m := by
    intro T hT
    obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.1 hT
    rw [Finset.prod_congr rfl fun i hi => hu i (hs hi), Finset.prod_const, hc]
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

/-- **All bosons in one mode**: with one particle in each of the `N` modes,
`‖Aᴺ v‖² = (N!)² ∏ |uᵢ|²`. For a normalised state and mode, the chance to find all of them in
`A` is this over `N!`, which is `N!` times the value `∏ |uᵢ|²` for distinguishable particles. -/
theorem normSq_superpose_pow_card (h : M.HasNumbers v n) {s : Finset B} (h1 : ∀ i ∈ s, n i = 1)
    (u : B → ℂ) :
    ‖(M.superpose s u ^ s.card) v‖ ^ 2 =
      (s.card.factorial : ℝ) ^ 2 * (∏ i ∈ s, ‖u i‖ ^ 2) * ‖v‖ ^ 2 := by
  rw [h.normSq_superpose_pow_single h1, Finset.powersetCard_self, Finset.sum_singleton]

/-- **`g⁽ᵐ⁾ = m! ∏_{j<m} (1 - j/N)`** in a mode fed equally by `N` modes with one boson each. For
`m = 2` this is `2(1 - 1/N)`. -/
theorem correlation_single (h : M.HasNumbers v n) (hv : ‖v‖ = 1) {s : Finset B}
    (h1 : ∀ i ∈ s, n i = 1) {u : B → ℂ} {w : ℝ} (hw : w ≠ 0) (hu : ∀ i ∈ s, ‖u i‖ ^ 2 = w)
    (hs : s.Nonempty) (m : ℕ) :
    ‖(M.superpose s u ^ m) v‖ ^ 2 / (‖M.superpose s u v‖ ^ 2) ^ m =
      m.factorial * ∏ j ∈ Finset.range m, (1 - (j : ℝ) / s.card) := by
  have hN : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have e1 := h.normSq_superpose_pow_uniform h1 hu 1
  rw [pow_one] at e1
  have e2 : ((s.card.choose m : ℕ) : ℝ) * m.factorial =
      s.card ^ m * ∏ j ∈ Finset.range m, (1 - (j : ℝ) / s.card) := by
    have : ((s.card.descFactorial m : ℕ) : ℝ) = ∏ j ∈ Finset.range m, ((s.card : ℝ) - j) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih, mul_comm]
        rcases le_or_gt m s.card with hm | hm
        · rw [Nat.cast_sub hm]
        · rw [Finset.prod_eq_zero (Finset.mem_range.2 hm) (sub_self _)]; simp
    rw [mul_comm, ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose, this,
      show (s.card : ℝ) ^ m = ∏ _j ∈ Finset.range m, (s.card : ℝ) by simp,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    field_simp
  rw [h.normSq_superpose_pow_uniform h1 hu, e1, hv]
  simp only [Nat.factorial_one, Nat.choose_one_right, one_pow, mul_one, one_mul, pow_one,
    Nat.cast_one]
  rw [mul_pow, div_eq_iff (mul_ne_zero (pow_ne_zero _ hN) (pow_ne_zero _ hw))]
  linear_combination (m.factorial * w ^ m : ℝ) * e2

end HasNumbers

/-- **Many weak sources look thermal**: `m! ∏_{j<m} (1 - j/N) → m!` for `N → ∞`. -/
theorem tendsto_correlation (m : ℕ) :
    Filter.Tendsto (fun N : ℕ => (m.factorial : ℝ) * ∏ j ∈ Finset.range m, (1 - (j : ℝ) / N))
      Filter.atTop (nhds m.factorial) := by
  have : Filter.Tendsto (fun N : ℕ => ∏ j ∈ Finset.range m, (1 - (j : ℝ) / N)) Filter.atTop
      (nhds (∏ _j ∈ Finset.range m, (1 - 0 : ℝ))) :=
    tendsto_finsetProd _ fun j _ =>
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (j : ℝ))
  simpa using this.const_mul (m.factorial : ℝ)

end BosonModes

namespace FermionModes

variable (M : FermionModes F E)

/-- **Fermions never bunch**: a superposition `A = ∑ uₖ cₖ` of fermion modes has `A² = 0`, so two
fermions are never found in one mode, for any state. -/
theorem superpose_sq (s : Finset F) (u : F → ℂ) :
    (∑ k ∈ s, u k • M.ann k) ^ 2 = 0 := by
  have h : (∑ k ∈ s, u k • M.ann k) * (∑ k ∈ s, u k • M.ann k) =
      -((∑ k ∈ s, u k • M.ann k) * (∑ k ∈ s, u k • M.ann k)) := by
    conv_lhs => rw [Finset.sum_mul_sum, Finset.sum_comm]
    rw [Finset.sum_mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_mul_smul_comm, smul_mul_smul_comm, M.ann_ann, smul_neg, mul_comm]
  have h2 : (2 : ℂ) • ((∑ k ∈ s, u k • M.ann k) * (∑ k ∈ s, u k • M.ann k)) = 0 := by
    rw [two_smul]; nth_rewrite 1 [h]; simp
  rw [sq]
  simpa using h2

end FermionModes

end PhyslibQuantumMechanics.ManyParticles
