/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.ManyParticles.FockSpace
import PhyslibQuantumMechanics.ManyParticles.GaussianStates
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Finsupp
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# The thermal state of free bosons and fermions

## Overview

Free particles in thermal equilibrium: every basis state `|s, n⟩` of the Fock space, with the fermion
modes in `s` filled and `n_p` bosons in mode `p`, has the Boltzmann weight

  `w(s, n) = ∏_{k ∈ s} y_k ∏_p x_p^{n_p}`, `x_p = e^{-β(E_p - μ)}`, `y_k = e^{-β(E_k - μ')}`,

and the mean of an operator is `⟨X⟩ = (1/Z) ∑ w(s, n) ⟨s, n|X|s, n⟩`. The number of modes may be
infinite, as in a trap; the sum over states is finite when `x_p < 1` and the sums of the `x_p` and of
the `y_k` are finite.

## Key results

* `summable_weight` : the partition sum is finite.
* `summable_mean` : so is the sum for the mean of any product of ladder operators.
* `isThermal_bose`, `isThermal_fermi` : this mean satisfies the rules of `IsThermal`, so **Wick's
  theorem holds in the thermal state**, `thermalMean_wick_bose` and `thermalMean_wick_fermi`.
* `thermalMean_number_bose`, `thermalMean_number_fermi` : the occupations are `x/(1 - x)` and
  `y/(1 + y)`.

## Scope

No interactions, and fixed temperature and chemical potential (the grand canonical ensemble). A
condensed mode would need `x_p → 1` and is not covered.
-/

namespace PhyslibQuantumMechanics.ManyParticles

open scoped InnerProductSpace ComplexConjugate

variable {B F : Type*}

/-! ## A. The sum over states -/

section sums

/-- A sum over all ways to put bosons into modes is a product of geometric sums, one for each mode;
it is finite when the Boltzmann factors are below one and have a finite sum. -/
theorem summable_prod_pow {x : B → ℝ} (h0 : ∀ p, 0 ≤ x p) (h1 : ∀ p, x p < 1) (hx : Summable x) :
    Summable fun n : B →₀ ℕ => n.prod fun p k => x p ^ k := by
  classical
  have hy : Summable fun p => x p / (1 - x p) := by
    have h2 : ∀ᶠ p in Filter.cofinite, x p < 1 / 2 :=
      hx.tendsto_cofinite_zero.eventually (gt_mem_nhds (by norm_num))
    refine (hx.mul_left 2).of_norm_bounded_eventually ?_
    filter_upwards [h2] with p hp
    have h3 : 0 < 1 - x p := by linarith [h1 p]
    rw [Real.norm_of_nonneg (div_nonneg (h0 p) h3.le), div_le_iff₀ h3]
    nlinarith [h0 p]
  have hnn : ∀ n : B →₀ ℕ, 0 ≤ n.prod fun p k => x p ^ k := fun n =>
    Finset.prod_nonneg fun p _ => pow_nonneg (h0 p) _
  refine summable_of_sum_le (c := Real.exp (∑' p, x p / (1 - x p))) hnn fun T => ?_
  set s := T.biUnion Finsupp.support with hs
  set N := (T.sup fun n => n.sum fun _ k => k) + 1 with hN
  have hT : T ⊆ s.finsupp fun _ => Finset.range N := fun n hn => by
    rw [Finset.mem_finsupp_iff]
    refine ⟨Finset.subset_biUnion_of_mem Finsupp.support hn, fun p _ => Finset.mem_range.2 ?_⟩
    have h2 : n.sum (fun _ k => k) ≤ T.sup fun n => n.sum fun _ k => k :=
      Finset.le_sup (f := fun n : B →₀ ℕ => n.sum fun _ k => k) hn
    have h3 : n p ≤ n.sum fun _ k => k := by
      by_cases hp : p ∈ n.support
      · exact Finset.single_le_sum (f := fun p => n p) (fun _ _ => Nat.zero_le _) hp
      · rw [Finsupp.notMem_support_iff.1 hp]; exact Nat.zero_le _
    omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg hT fun n _ _ => hnn n).trans ?_
  have h4 : ∑ n ∈ s.finsupp fun _ => Finset.range N, n.prod (fun p k => x p ^ k) =
      ∏ p ∈ s, ∑ k ∈ Finset.range N, x p ^ k := by
    rw [Finset.prod_sum, Finset.finsupp, Finset.sum_map]
    refine Finset.sum_congr rfl fun f hf => ?_
    change (Finsupp.indicator s f).prod (fun p k => x p ^ k) = _
    rw [Finsupp.prod_of_support_subset _ (Finsupp.support_indicator_subset _ _) _ (by simp),
      ← Finset.prod_attach]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp
  rw [h4]
  calc ∏ p ∈ s, ∑ k ∈ Finset.range N, x p ^ k ≤ ∏ p ∈ s, Real.exp (x p / (1 - x p)) := by
        refine Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun k _ => pow_nonneg (h0 p) k)
          fun p _ => ?_
        have h3 : 0 < 1 - x p := by linarith [h1 p]
        have h5 : ∑ k ∈ Finset.range N, x p ^ k ≤ (1 - x p)⁻¹ := by
          rw [← tsum_geometric_of_lt_one (h0 p) (h1 p)]
          exact (summable_geometric_of_lt_one (h0 p) (h1 p)).sum_le_tsum _
            fun k _ => pow_nonneg (h0 p) k
        have h6 : (1 - x p)⁻¹ = x p / (1 - x p) + 1 := by field_simp; ring
        exact h5.trans (h6.trans_le (Real.add_one_le_exp _))
    _ = Real.exp (∑ p ∈ s, x p / (1 - x p)) := (Real.exp_sum _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 (hy.sum_le_tsum _ fun p _ =>
        div_nonneg (h0 p) (by linarith [h1 p]))

/-- A sum over all sets of filled fermion modes is finite when the Boltzmann factors have a finite
sum. -/
theorem summable_prod_filled {y : F → ℝ} (h0 : ∀ k, 0 ≤ y k) (hy : Summable y) :
    Summable fun s : Finset F => ∏ k ∈ s, y k := by
  classical
  have hnn : ∀ s : Finset F, 0 ≤ ∏ k ∈ s, y k := fun s => Finset.prod_nonneg fun k _ => h0 k
  refine summable_of_sum_le (c := Real.exp (∑' k, y k)) hnn fun T => ?_
  have hT : T ⊆ (T.biUnion id).powerset := fun s hs =>
    Finset.mem_powerset.2 (Finset.subset_biUnion_of_mem id hs)
  calc ∑ s ∈ T, ∏ k ∈ s, y k ≤ ∑ s ∈ (T.biUnion id).powerset, ∏ k ∈ s, y k :=
        Finset.sum_le_sum_of_subset_of_nonneg hT fun s _ _ => hnn s
    _ = ∏ k ∈ T.biUnion id, (1 + y k) := (Finset.prod_one_add _).symm
    _ ≤ ∏ k ∈ T.biUnion id, Real.exp (y k) := Finset.prod_le_prod₀
        (fun k _ => by linarith [h0 k]) fun k _ => by linarith [Real.add_one_le_exp (y k)]
    _ = Real.exp (∑ k ∈ T.biUnion id, y k) := (Real.exp_sum _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 (hy.sum_le_tsum _ fun k _ => h0 k)

/-- There is room for a factor `r > 1` for each particle. -/
lemma exists_factor {x : B → ℝ} (h1 : ∀ p, x p < 1) (hx : Summable x) :
    ∃ r : ℝ, 1 < r ∧ ∀ p, r * x p < 1 := by
  have h2 : {p | ¬ x p < 1 / 2}.Finite :=
    hx.tendsto_cofinite_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨m, hm0, hm1, hm⟩ : ∃ m : ℝ, 1 / 2 ≤ m ∧ m < 1 ∧ ∀ p, x p ≤ m := by
    rcases h2.toFinset.eq_empty_or_nonempty with he | hne
    · refine ⟨1 / 2, le_rfl, by norm_num, fun p => ?_⟩
      by_contra h
      have : p ∈ h2.toFinset := by simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; linarith
      rw [he] at this; simp at this
    · obtain ⟨q, hq, hq'⟩ := h2.toFinset.exists_max_image x hne
      have hq2 : ¬ x q < 1 / 2 := by simpa using hq
      refine ⟨x q, not_lt.1 hq2, h1 q, fun p => ?_⟩
      by_cases hp : x p < 1 / 2
      · linarith
      · exact hq' p (by simpa using hp)
  have hm2 : 0 < m := by linarith
  refine ⟨2 / (1 + m), by rw [lt_div_iff₀ (by linarith)]; linarith, fun p => ?_⟩
  rw [div_mul_eq_mul_div, div_lt_one (by linarith)]
  linarith [hm p]

/-- A power of the particle number is beaten by any `r > 1` per particle. -/
lemma exists_pow_le {r : ℝ} (hr : 1 < r) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ((m : ℝ) + k) ^ k ≤ C * r ^ m := by
  have h1 : Summable fun n : ℕ => (n : ℝ) ^ k * (r⁻¹) ^ n := by
    refine summable_pow_mul_geometric_of_norm_lt_one k ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ hr
  have hr0 : 0 < r := by linarith
  refine ⟨(∑' n : ℕ, (n : ℝ) ^ k * (r⁻¹) ^ n) * r ^ k,
    mul_nonneg (tsum_nonneg fun n => by positivity) (by positivity), fun m => ?_⟩
  have h2 := h1.le_tsum (m + k) fun n _ => by positivity
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h2
  calc ((m : ℝ) + k) ^ k = (((m + k : ℕ)) : ℝ) ^ k := by push_cast; ring
    _ ≤ _ := h2
    _ = _ := by rw [pow_add]; ring

end sums

namespace Fock

/-- The number of bosons in a basis state. -/
def bosons (i : Label B F) : ℕ := i.2.sum fun _ k => k

lemma le_bosons (i : Label B F) (q : B) : i.2 q ≤ bosons i := by
  by_cases hp : q ∈ i.2.support
  · exact Finset.single_le_sum (f := fun p => i.2 p) (fun _ _ => Nat.zero_le _) hp
  · rw [Finsupp.notMem_support_iff.1 hp]; exact Nat.zero_le _

lemma bosons_add (i : Label B F) (s : Finset F) (q : B) :
    bosons (s, i.2 + Finsupp.single q 1) = bosons i + 1 := by
  classical
  rw [bosons, bosons, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  simp

lemma bosons_sub_le (i : Label B F) (s : Finset F) (q : B) :
    bosons (s, i.2 - Finsupp.single q 1) ≤ bosons i := by
  classical
  by_cases h : i.2 q = 0
  · have e : i.2 - Finsupp.single q 1 = i.2 := by
      ext p; by_cases hp : q = p
      · subst hp; simp [h]
      · simp [hp]
    rw [e]; exact le_rfl
  · have e : i.2 - Finsupp.single q 1 + Finsupp.single q 1 = i.2 := by
      ext p; by_cases hp : q = p
      · subst hp; simp; omega
      · simp [hp]
    have h1 := bosons_add (s, i.2 - Finsupp.single q 1) s q
    rw [e] at h1
    have h2 : bosons i = bosons (s, i.2) := rfl
    omega

/-- Boltzmann weight of a basis state, not normalised. -/
noncomputable def weight (x : B → ℝ) (y : F → ℝ) (i : Label B F) : ℝ :=
  (∏ k ∈ i.1, y k) * i.2.prod fun p n => x p ^ n

/-- The Boltzmann factors of a thermal state: not negative, below one for bosons, with finite
sums. -/
structure IsBoltzmann (x : B → ℝ) (y : F → ℝ) : Prop where
  bose_nonneg : ∀ p, 0 ≤ x p
  bose_lt_one : ∀ p, x p < 1
  bose_summable : Summable x
  fermi_nonneg : ∀ k, 0 ≤ y k
  fermi_summable : Summable y

variable {x : B → ℝ} {y : F → ℝ}

lemma weight_nonneg (h : IsBoltzmann x y) (i : Label B F) : 0 ≤ weight x y i :=
  mul_nonneg (Finset.prod_nonneg fun k _ => h.fermi_nonneg k)
    (Finset.prod_nonneg fun p _ => pow_nonneg (h.bose_nonneg p) _)

/-- **The sum over states is finite**, even with a factor `r` for each boson as long as
`r x_p < 1`. -/
theorem summable_weight_mul_pow (h : IsBoltzmann x y) {r : ℝ} (hr : 0 ≤ r)
    (hr1 : ∀ p, r * x p < 1) : Summable fun i : Label B F => weight x y i * r ^ bosons i := by
  have h1 : Summable fun s : Finset F => ∏ k ∈ s, y k :=
    summable_prod_filled h.fermi_nonneg h.fermi_summable
  have h2 := summable_prod_pow (fun p => mul_nonneg hr (h.bose_nonneg p)) hr1
    (h.bose_summable.mul_left r)
  have h3 := h1.mul_of_nonneg h2 (fun s => Finset.prod_nonneg fun k _ => h.fermi_nonneg k)
    fun n => Finset.prod_nonneg fun p _ => pow_nonneg (mul_nonneg hr (h.bose_nonneg p)) _
  refine h3.congr fun i => ?_
  rw [weight, mul_assoc]
  congr 1
  simp only [Finsupp.prod, bosons, Finsupp.sum, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

theorem summable_weight (h : IsBoltzmann x y) : Summable (weight x y) := by
  simpa using summable_weight_mul_pow h zero_le_one (by simpa using h.bose_lt_one)

/-- The partition sum. -/
noncomputable def partitionSum (x : B → ℝ) (y : F → ℝ) : ℝ := ∑' i : Label B F, weight x y i

lemma partitionSum_pos (h : IsBoltzmann x y) : 0 < partitionSum x y := by
  refine (summable_weight h).tsum_pos (weight_nonneg h) (∅, 0) ?_
  simp [weight]

/-- **The thermal mean** `⟨X⟩ = (1/Z) ∑ᵢ wᵢ ⟨i|X|i⟩` over the basis states `i` of the Fock space. -/
noncomputable def thermalMean (x : B → ℝ) (y : F → ℝ) (X : Module.End ℂ (Fock B F)) : ℂ :=
  ((partitionSum x y : ℝ) : ℂ)⁻¹ * ∑' i, ((weight x y i : ℝ) : ℂ) * ⟪ket i, X (ket i)⟫_ℂ

/-! ## B. Products of ladder operators -/

variable [DecidableEq B] [LinearOrder F]

/-- All the ladder operators. -/
noncomputable def ladders (B F : Type*) [DecidableEq B] [LinearOrder F] : Set (Module.End ℂ (Fock B F)) :=
  (Set.range lower ∪ Set.range raise) ∪ (Set.range empty ∪ Set.range fill)

/-- A ladder operator takes a basis state to a multiple of another, at most one boson away. -/
lemma ladder_ket {T : Module.End ℂ (Fock B F)} (hT : T ∈ ladders B F) (i : Label B F) :
    ∃ (c : ℂ) (j : Label B F), T (ket i) = c • ket j ∧ ‖c‖ ≤ bosons i + 1 ∧
      bosons j ≤ bosons i + 1 := by
  have hsq : ∀ m : ℕ, √((m : ℝ) + 1) ≤ m + 1 := fun m => by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  rcases hT with (⟨q, rfl⟩ | ⟨q, rfl⟩) | (⟨k, rfl⟩ | ⟨k, rfl⟩)
  · refine ⟨_, _, op_ket _ i, ?_, (bosons_sub_le i i.1 q).trans (Nat.le_succ _)⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine (Real.sqrt_le_sqrt ?_).trans (hsq (bosons i))
    have : ((i.2 q : ℕ) : ℝ) ≤ bosons i := by exact_mod_cast le_bosons i q
    linarith
  · refine ⟨_, _, op_ket _ i, ?_, (bosons_add i i.1 q).le⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine (Real.sqrt_le_sqrt ?_).trans (hsq (bosons i))
    have : ((i.2 q : ℕ) : ℝ) ≤ bosons i := by exact_mod_cast le_bosons i q
    linarith
  · by_cases hk : k ∈ i.1
    · refine ⟨sgn k i.1, (i.1.erase k, i.2), by simp [empty, hk], ?_, Nat.le_succ _⟩
      simp [sgn]
    · exact ⟨0, i, by simp [empty, hk], by simp; positivity, Nat.le_succ _⟩
  · by_cases hk : k ∈ i.1
    · exact ⟨0, i, by simp [fill, hk], by simp; positivity, Nat.le_succ _⟩
    · refine ⟨sgn k i.1, (insert k i.1, i.2), by simp [fill, hk], ?_, Nat.le_succ _⟩
      simp [sgn]

/-- A product of `m` ladder operators takes a basis state to a multiple of another, with a factor
that grows at most like the `m`-th power of the number of bosons. -/
lemma prod_ket : ∀ (l : List (Module.End ℂ (Fock B F))), (∀ T ∈ l, T ∈ ladders B F) →
    ∀ i : Label B F, ∃ (c : ℂ) (j : Label B F), l.prod (ket i) = c • ket j ∧
      ‖c‖ ≤ ((bosons i : ℝ) + l.length) ^ l.length ∧ bosons j ≤ bosons i + l.length
  | [], _, i => ⟨1, i, by simp, by simp, by simp⟩
  | T :: l, hl, i => by
    obtain ⟨c, j, h1, h2, h3⟩ := prod_ket l (fun S hS => hl S (List.mem_cons_of_mem _ hS)) i
    obtain ⟨d, j', g1, g2, g3⟩ := ladder_ket (hl T List.mem_cons_self) j
    refine ⟨c * d, j', ?_, ?_, ?_⟩
    · rw [List.prod_cons, mul_apply_eq_comp, h1, map_smul, g1, smul_smul]
    · rw [norm_mul, List.length_cons, pow_succ]
      have h3' : (bosons j : ℝ) ≤ bosons i + l.length := by exact_mod_cast h3
      have h5 : ((bosons i : ℝ) + l.length) ^ l.length ≤
          ((bosons i : ℝ) + (l.length + 1 : ℕ)) ^ l.length :=
        pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
      exact mul_le_mul (h2.trans h5) (g2.trans (by push_cast; linarith)) (norm_nonneg _)
        (by positivity)
    · rw [List.length_cons]; omega

/-- The operators with a finite mean: all combinations of products of ladder operators. -/
noncomputable def ladderAlgebra (B F : Type*) [DecidableEq B] [LinearOrder F] :
    Subalgebra ℂ (Module.End ℂ (Fock B F)) := Algebra.adjoin ℂ (ladders B F)

/-- **The sum for the mean converges** for every product of ladder operators. -/
theorem summable_mean (h : IsBoltzmann x y) {X : Module.End ℂ (Fock B F)}
    (hX : X ∈ ladderAlgebra B F) :
    Summable fun i => ((weight x y i : ℝ) : ℂ) * ⟪ket i, X (ket i)⟫_ℂ := by
  rw [ladderAlgebra, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hX
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hX
    obtain ⟨r, hr, hr1⟩ := exists_factor h.bose_lt_one h.bose_summable
    obtain ⟨C, hC, hCm⟩ := exists_pow_le hr l.length
    refine Summable.of_norm_bounded
      ((summable_weight_mul_pow h (by linarith) hr1).mul_left C) fun i => ?_
    obtain ⟨c, j, h1, h2, -⟩ := prod_ket l hl i
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg h i), h1, inner_smul_right,
      norm_mul]
    have h3 : ‖⟪(ket i : Fock B F), ket j⟫_ℂ‖ ≤ 1 := by
      rw [inner_ket]; split_ifs <;> simp
    calc weight x y i * (‖c‖ * ‖⟪(ket i : Fock B F), ket j⟫_ℂ‖)
        ≤ weight x y i * (C * r ^ bosons i * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (h2.trans (hCm _)) h3 (norm_nonneg _)
            (by positivity)) (weight_nonneg h i)
      _ = _ := by ring
  | zero => simp
  | add X Y _ _ h1 h2 =>
    simpa only [LinearMap.add_apply, inner_add_right, mul_add] using h1.add h2
  | smul c X _ h1 =>
    refine (h1.mul_left c).congr fun i => ?_
    rw [LinearMap.smul_apply, inner_smul_right]; ring

/-- The thermal mean as a linear functional on the combinations of products of ladder operators. -/
noncomputable def thermal (h : IsBoltzmann x y) : ladderAlgebra B F →ₗ[ℂ] ℂ where
  toFun X := thermalMean x y X
  map_add' X Y := by
    rw [thermalMean, thermalMean, thermalMean, ← mul_add,
      ← (summable_mean h X.2).tsum_add (summable_mean h Y.2)]
    congr 1
    refine tsum_congr fun i => ?_
    rw [Subalgebra.coe_add, LinearMap.add_apply, inner_add_right]; ring
  map_smul' c X := by
    have h1 : ∀ i : Label B F, ((weight x y i : ℝ) : ℂ) *
        ⟪ket i, ((c • X : ladderAlgebra B F) : Module.End ℂ (Fock B F)) (ket i)⟫_ℂ =
          c * (((weight x y i : ℝ) : ℂ) * ⟪ket i, (X : Module.End ℂ (Fock B F)) (ket i)⟫_ℂ) :=
      fun i => by rw [Subalgebra.coe_smul, LinearMap.smul_apply, inner_smul_right]; ring
    rw [thermalMean, thermalMean, RingHom.id_apply, smul_eq_mul, mul_left_comm, tsum_congr h1,
      tsum_mul_left]

lemma thermal_apply (h : IsBoltzmann x y) (X : ladderAlgebra B F) :
    thermal h X = thermalMean x y X := rfl

/-- `a_p` as an element of the algebra. -/
noncomputable def lowerA (p : B) : ladderAlgebra B F :=
  ⟨lower p, Algebra.subset_adjoin (Or.inl (Or.inl ⟨p, rfl⟩))⟩

/-- `a_p†` as an element of the algebra. -/
noncomputable def raiseA (p : B) : ladderAlgebra B F :=
  ⟨raise p, Algebra.subset_adjoin (Or.inl (Or.inr ⟨p, rfl⟩))⟩

/-- `c_k` as an element of the algebra. -/
noncomputable def emptyA (k : F) : ladderAlgebra B F :=
  ⟨empty k, Algebra.subset_adjoin (Or.inr (Or.inl ⟨k, rfl⟩))⟩

/-- `c_k†` as an element of the algebra. -/
noncomputable def fillA (k : F) : ladderAlgebra B F :=
  ⟨fill k, Algebra.subset_adjoin (Or.inr (Or.inr ⟨k, rfl⟩))⟩

theorem isLadder_bose : IsLadder 1 (lowerA (B := B) (F := F)) raiseA where
  sq := one_mul 1
  ann_cre p q := Subtype.ext (by
    have := ccr (B := B) (F := F) p q
    rw [one_smul]
    split_ifs at this ⊢ <;> simpa [lowerA, raiseA] using this)
  ann_ann p q := Subtype.ext (by simpa [lowerA] using lower_lower (B := B) (F := F) p q)
  cre_cre p q := Subtype.ext (by
    rw [one_smul]; exact (modes : MixedModes B F (Fock B F)).bose.cre_cre p q)

theorem isLadder_fermi : IsLadder (-1) (emptyA (B := B) (F := F)) fillA where
  sq := by norm_num
  ann_cre p q := Subtype.ext (by
    have := car (B := B) (F := F) p q
    rw [sub_eq_add_neg, add_comm] at this
    split_ifs at this ⊢ <;> simpa [emptyA, fillA] using this)
  ann_ann p q := Subtype.ext (by simpa [emptyA] using empty_empty (B := B) (F := F) p q)
  cre_cre p q := Subtype.ext (by
    rw [neg_one_smul]; exact (modes : MixedModes B F (Fock B F)).fermi.cre_cre p q)

/-! ## C. Carrying an operator round the mean -/

omit [DecidableEq B] [LinearOrder F] in
lemma weight_add (i : Label B F) (p : B) :
    weight x y (i.1, i.2 + Finsupp.single p 1) = x p * weight x y i := by
  rw [weight, weight, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp; ring

omit [LinearOrder F] in
/-- Sums over the states with at least one boson in mode `p`. -/
lemma tsum_shift (p : B) {f : Label B F → ℂ} (hf : ∀ i : Label B F, i.2 p = 0 → f i = 0) :
    ∑' i, f i = ∑' i : Label B F, f (i.1, i.2 + Finsupp.single p 1) := by
  have hinj : Function.Injective fun i : Label B F => (i.1, i.2 + Finsupp.single p 1) := by
    intro i j h
    have h' := Prod.ext_iff.1 h
    exact Prod.ext h'.1 (add_right_cancel h'.2)
  refine (hinj.tsum_eq fun i hi => ?_).symm
  have h0 : i.2 p ≠ 0 := fun h => hi (hf i h)
  refine ⟨(i.1, i.2 - Finsupp.single p 1), Prod.ext rfl ?_⟩
  ext q; by_cases hq : p = q
  · subst hq; simp; omega
  · simp [hq]

omit [DecidableEq B] [LinearOrder F] in
lemma raise_ket (p : B) (i : Label B F) : raise p (ket i) =
    ((√(i.2 p + 1) : ℝ) : ℂ) • ket (i.1, i.2 + Finsupp.single p 1) := op_ket _ i

omit [DecidableEq B] [LinearOrder F] in
lemma lower_ket (p : B) (i : Label B F) : lower p (ket i) =
    ((√(i.2 p) : ℝ) : ℂ) • ket (i.1, i.2 - Finsupp.single p 1) := op_ket _ i

omit [DecidableEq B] [LinearOrder F] in
lemma lower_ket_add (p : B) (i : Label B F) : lower p (ket (i.1, i.2 + Finsupp.single p 1)) =
    ((√(i.2 p + 1) : ℝ) : ℂ) • ket i := by
  rw [lower_ket]
  simp

lemma inner_lower (p : B) (u v : Fock B F) : ⟪lower p u, v⟫_ℂ = ⟪u, raise p v⟫_ℂ := by
  rw [← inner_conj_symm, ← inner_raise, inner_conj_symm]

/-- `⟨a_p† X⟩ = x_p ⟨X a_p†⟩`. -/
theorem thermalMean_raise_mul (p : B) (X : Module.End ℂ (Fock B F)) :
    thermalMean x y (raise p * X) = x p * thermalMean x y (X * raise p) := by
  rw [thermalMean, thermalMean, mul_left_comm]
  congr 1
  rw [← tsum_mul_left, tsum_shift p]
  · refine tsum_congr fun i => ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ← inner_lower, lower_ket_add,
      inner_smul_left, raise_ket, map_smul, inner_smul_right, weight_add, Complex.conj_ofReal]
    push_cast; ring
  · intro i hi
    rw [mul_apply_eq_comp, ← inner_lower, lower_ket, hi]
    simp

/-- `x_p ⟨a_p X⟩ = ⟨X a_p⟩`. -/
theorem thermalMean_lower_mul (p : B) (X : Module.End ℂ (Fock B F)) :
    x p * thermalMean x y (lower p * X) = thermalMean x y (X * lower p) := by
  have h1 := tsum_shift p (f := fun i => ((weight x y i : ℝ) : ℂ) *
    ⟪ket i, X (lower p (ket i))⟫_ℂ) fun i hi => by
      rw [lower_ket, hi, Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_smul, map_zero,
        inner_zero_right, mul_zero]
  rw [thermalMean, thermalMean, mul_left_comm]
  simp only [mul_apply_eq_comp]
  rw [h1, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun i => ?_
  rw [← inner_raise, lower_ket_add, raise_ket, inner_smul_left, map_smul, inner_smul_right,
    weight_add, Complex.conj_ofReal]
  push_cast; ring

/-- Fills the fermion mode `k` if it is empty and empties it if it is filled. -/
def toggle (k : F) : Label B F ≃ Label B F where
  toFun i := (if k ∈ i.1 then i.1.erase k else insert k i.1, i.2)
  invFun i := (if k ∈ i.1 then i.1.erase k else insert k i.1, i.2)
  left_inv i := by
    refine Prod.ext ?_ rfl
    by_cases hk : k ∈ i.1 <;> simp [hk]
  right_inv i := by
    refine Prod.ext ?_ rfl
    by_cases hk : k ∈ i.1 <;> simp [hk]

omit [DecidableEq B] in
lemma toggle_of_mem {k : F} {i : Label B F} (hk : k ∈ i.1) : toggle k i = (i.1.erase k, i.2) := by
  simp [toggle, hk]

omit [DecidableEq B] in
lemma toggle_of_notMem {k : F} {i : Label B F} (hk : k ∉ i.1) :
    toggle k i = (insert k i.1, i.2) := by simp [toggle, hk]

lemma inner_empty (k : F) (u v : Fock B F) : ⟪empty k u, v⟫_ℂ = ⟪u, fill k v⟫_ℂ := by
  rw [← inner_conj_symm, ← inner_fill, inner_conj_symm]

omit [DecidableEq B] in
lemma empty_ket (k : F) (i : Label B F) : empty k (ket i) =
    if k ∈ i.1 then sgn k i.1 • ket (i.1.erase k, i.2) else 0 := op_ket _ i

omit [DecidableEq B] in
lemma fill_ket (k : F) (i : Label B F) : fill k (ket i) =
    if k ∈ i.1 then 0 else sgn k i.1 • ket (insert k i.1, i.2) := op_ket _ i

omit [DecidableEq B] in
lemma empty_ket_insert {k : F} {i : Label B F} (hk : k ∉ i.1) :
    empty k (ket (insert k i.1, i.2)) = sgn k i.1 • ket i := by
  rw [empty_ket, ite_eq_left (Finset.mem_insert_self _ _), sgn_insert hk, ite_eq_right (lt_irrefl k),
    Finset.erase_insert hk]

omit [DecidableEq B] in
lemma weight_insert {k : F} {i : Label B F} (hk : k ∉ i.1) :
    weight x y (insert k i.1, i.2) = y k * weight x y i := by
  rw [weight, weight, Finset.prod_insert hk, mul_assoc]

/-- `⟨c_k† X⟩ = y_k ⟨X c_k†⟩`. -/
theorem thermalMean_fill_mul (k : F) (X : Module.End ℂ (Fock B F)) :
    thermalMean x y (fill k * X) = y k * thermalMean x y (X * fill k) := by
  rw [thermalMean, thermalMean, mul_left_comm]
  congr 1
  rw [← tsum_mul_left, ← (toggle k).tsum_eq]
  refine tsum_congr fun i => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← inner_empty]
  by_cases hk : k ∈ i.1
  · rw [toggle_of_mem hk, empty_ket, fill_ket, ite_eq_left hk]
    simp
  · rw [toggle_of_notMem hk, empty_ket_insert hk, fill_ket, ite_eq_right hk, weight_insert hk,
      inner_smul_left, conj_sgn, map_smul, inner_smul_right]
    push_cast; ring

/-- `y_k ⟨c_k X⟩ = ⟨X c_k⟩`. -/
theorem thermalMean_empty_mul (k : F) (X : Module.End ℂ (Fock B F)) :
    y k * thermalMean x y (empty k * X) = thermalMean x y (X * empty k) := by
  have h1 := (toggle k).tsum_eq fun i : Label B F => ((weight x y i : ℝ) : ℂ) *
    ⟪ket i, X (empty k (ket i))⟫_ℂ
  rw [thermalMean, thermalMean, mul_left_comm]
  simp only [mul_apply_eq_comp]
  rw [← h1, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun i => ?_
  rw [← inner_fill]
  by_cases hk : k ∈ i.1
  · rw [toggle_of_mem hk, fill_ket, empty_ket, ite_eq_left hk]
    simp
  · rw [toggle_of_notMem hk, empty_ket_insert hk, fill_ket, ite_eq_right hk, weight_insert hk,
      inner_smul_left, conj_sgn, map_smul, inner_smul_right]
    push_cast; ring

lemma thermal_one (h : IsBoltzmann x y) : thermal h (1 : ladderAlgebra B F) = 1 := by
  have e : ∀ i : Label B F, ((weight x y i : ℝ) : ℂ) *
      ⟪ket i, (1 : Module.End ℂ (Fock B F)) (ket i)⟫_ℂ = ((weight x y i : ℝ) : ℂ) := fun i => by
    rw [one_apply_eq_self, inner_ket, ite_eq_left rfl, mul_one]
  rw [thermal_apply, Subalgebra.coe_one, thermalMean, tsum_congr e, ← Complex.ofReal_tsum]
  exact inv_mul_cancel₀ (by exact_mod_cast (partitionSum_pos h).ne')

/-- **The bosons of the thermal state** satisfy the rules of `IsThermal`. -/
theorem isThermal_bose (h : IsBoltzmann x y) :
    IsThermal 1 (lowerA (B := B) (F := F)) raiseA (fun p => ((x p : ℝ) : ℂ)) (thermal h) :=
  IsThermal.of_bosons isLadder_bose (thermal_one h)
    (fun p X => thermalMean_raise_mul p (X : Module.End ℂ (Fock B F)))
    (fun p X => thermalMean_lower_mul p (X : Module.End ℂ (Fock B F)))
    fun p => by exact_mod_cast (h.bose_lt_one p).ne

omit [DecidableEq B] in
/-- A product of `m` fermion operators changes the number of fermions by an amount with the parity
of `m`. -/
lemma parity_ket : ∀ (l : List (Module.End ℂ (Fock B F))),
    (∀ T ∈ l, T ∈ Set.range empty ∪ Set.range fill) → ∀ i : Label B F,
    ∃ (c : ℂ) (j : Label B F), l.prod (ket i) = c • ket j ∧
      (c = 0 ∨ Even (j.1.card + i.1.card + l.length))
  | [], _, i => ⟨1, i, by simp, Or.inr (by simp)⟩
  | T :: l, hl, i => by
    obtain ⟨c, j, h1, h2⟩ := parity_ket l (fun S hS => hl S (List.mem_cons_of_mem _ hS)) i
    have hT := hl T List.mem_cons_self
    rw [List.prod_cons, mul_apply_eq_comp, h1, map_smul, List.length_cons]
    rcases hT with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [empty_ket]
      split_ifs with hk
      · refine ⟨c * sgn k j.1, (j.1.erase k, j.2), by rw [smul_smul], h2.imp (by simp_all) ?_⟩
        intro h3
        have := Finset.card_erase_add_one hk
        simp only; grind
      · exact ⟨0, j, by simp, Or.inl rfl⟩
    · rw [fill_ket]
      split_ifs with hk
      · exact ⟨0, j, by simp, Or.inl rfl⟩
      · refine ⟨c * sgn k j.1, (insert k j.1, j.2), by rw [smul_smul], h2.imp (by simp_all) ?_⟩
        intro h3
        have := Finset.card_insert_of_notMem hk
        simp only; grind

omit [DecidableEq B] in
/-- An odd number of fermion operators has mean zero. -/
lemma thermalMean_fermi_odd {l : List (Module.End ℂ (Fock B F))}
    (hl : ∀ T ∈ l, T ∈ Set.range empty ∪ Set.range fill) (ho : Odd l.length) :
    thermalMean x y l.prod = 0 := by
  classical
  rw [thermalMean]
  refine mul_eq_zero_of_right _ ((tsum_congr fun i => ?_).trans tsum_zero)
  obtain ⟨c, j, h1, h2⟩ := parity_ket l hl i
  rw [h1, inner_smul_right, inner_ket]
  rcases h2 with rfl | h2
  · simp
  · rw [ite_eq_right, mul_zero, mul_zero]
    rintro rfl
    grind

/-- **The fermions of the thermal state** satisfy the rules of `IsThermal`. -/
theorem isThermal_fermi (h : IsBoltzmann x y) :
    IsThermal (-1) (emptyA (B := B) (F := F)) fillA (fun k => ((y k : ℝ) : ℂ)) (thermal h) where
  ladder := isLadder_fermi
  one := thermal_one h
  cre_turn k X := thermalMean_fill_mul k (X : Module.End ℂ (Fock B F))
  ann_turn k X := thermalMean_empty_mul k (X : Module.End ℂ (Fock B F))
  ne k h0 := by
    have h1 : y k = -1 := by exact_mod_cast h0
    linarith [h.fermi_nonneg k]
  odd l hl ho := by
    have e : ((l.prod : ladderAlgebra B F) : Module.End ℂ (Fock B F)) =
        (l.map (ladderAlgebra B F).val).prod := map_list_prod (ladderAlgebra B F).val l
    rw [thermal_apply, e]
    refine thermalMean_fermi_odd (fun T hT => ?_) (by simpa using ho)
    obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hT
    rcases hl S hS with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact Or.inl ⟨k, rfl⟩
    · exact Or.inr ⟨k, rfl⟩

/-! ## D. Wick's theorem in the thermal state -/

omit [DecidableEq B] [LinearOrder F] in
/-- A list of fields is a list of elements of the algebra. -/
lemma exists_lift {S : Subalgebra ℂ (Module.End ℂ (Fock B F))} {G : Set S} :
    ∀ l : List (Module.End ℂ (Fock B F)), (∀ T ∈ l, T ∈ Submodule.span ℂ (S.val '' G)) →
      ∃ l' : List S, l'.map S.val = l ∧ ∀ T ∈ l', T ∈ Submodule.span ℂ G
  | [], _ => ⟨[], rfl, by simp⟩
  | T :: l, hl => by
    obtain ⟨l', h1, h2⟩ := exists_lift l fun S hS => hl S (List.mem_cons_of_mem _ hS)
    have h3 := hl T List.mem_cons_self
    have h4 : Submodule.span ℂ (S.val '' G) =
        (Submodule.span ℂ G).map S.val.toLinearMap := by
      rw [Submodule.map_span]; rfl
    rw [h4] at h3
    obtain ⟨T', hT, rfl⟩ := h3
    refine ⟨T' :: l', by rw [List.map_cons, h1]; rfl, ?_⟩
    intro U hU
    rcases List.mem_cons.1 hU with rfl | hU
    · exact hT
    · exact h2 U hU

private lemma wick_lift {ε : ℂ} {G : Set (ladderAlgebra B F)} (h : IsBoltzmann x y)
    (hw : IsWickState ε G (thermal h)) {l : List (Module.End ℂ (Fock B F))}
    (hl : ∀ T ∈ l, T ∈ Submodule.span ℂ ((ladderAlgebra B F).val '' G)) :
    thermalMean x y l.prod = pairSum ε (fun S T => thermalMean x y (S * T)) l := by
  obtain ⟨l', rfl, h2⟩ := exists_lift l hl
  have h3 := hw.wick h2
  rw [thermal_apply] at h3
  rw [← map_list_prod, pairSum_map]
  exact h3

/-- **Wick's theorem for bosons in thermal equilibrium**, for products of any fields
`∑ u_p a_p + v_p a_p†`. -/
theorem thermalMean_wick_bose (h : IsBoltzmann x y) {l : List (Module.End ℂ (Fock B F))}
    (hl : ∀ T ∈ l, T ∈ Submodule.span ℂ (Set.range lower ∪ Set.range raise)) :
    thermalMean x y l.prod = pairSum 1 (fun S T => thermalMean x y (S * T)) l := by
  refine wick_lift h (isThermal_bose h).isWickState fun T hT => ?_
  have e : (ladderAlgebra B F).val '' (Set.range lowerA ∪ Set.range raiseA) =
      Set.range lower ∪ Set.range raise := by
    rw [Set.image_union, ← Set.range_comp, ← Set.range_comp]; rfl
  rw [e]; exact hl T hT

/-- **Wick's theorem for fermions in thermal equilibrium**. -/
theorem thermalMean_wick_fermi (h : IsBoltzmann x y) {l : List (Module.End ℂ (Fock B F))}
    (hl : ∀ T ∈ l, T ∈ Submodule.span ℂ (Set.range empty ∪ Set.range fill)) :
    thermalMean x y l.prod = pairSum (-1) (fun S T => thermalMean x y (S * T)) l := by
  refine wick_lift h (isThermal_fermi h).isWickState fun T hT => ?_
  have e : (ladderAlgebra B F).val '' (Set.range emptyA ∪ Set.range fillA) =
      Set.range empty ∪ Set.range fill := by
    rw [Set.image_union, ← Set.range_comp, ← Set.range_comp]; rfl
  rw [e]; exact hl T hT

/-- **Bose-Einstein occupations**: `⟨a_p† a_q⟩ = δ_pq x_p/(1 - x_p)`. -/
theorem thermalMean_number_bose (h : IsBoltzmann x y) (p q : B) :
    thermalMean x y (raise p * lower q : Module.End ℂ (Fock B F)) =
      if p = q then ((x p / (1 - x p) : ℝ) : ℂ) else 0 := by
  have := (isThermal_bose (B := B) (F := F) h).cre_ann p q
  rw [one_mul] at this
  push_cast
  exact this

/-- **Fermi-Dirac occupations**: `⟨c_k† c_l⟩ = δ_kl y_k/(1 + y_k)`. -/
theorem thermalMean_number_fermi (h : IsBoltzmann x y) (k l : F) :
    thermalMean x y (fill k * empty l : Module.End ℂ (Fock B F)) =
      if k = l then ((y k / (1 + y k) : ℝ) : ℂ) else 0 := by
  have := (isThermal_fermi (B := B) (F := F) h).cre_ann k l
  rw [neg_one_mul, sub_neg_eq_add] at this
  push_cast
  exact this

end Fock

end PhyslibQuantumMechanics.ManyParticles
