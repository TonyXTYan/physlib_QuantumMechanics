/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# A state with no bound part leaves every other state again and again

## Overview

A bound state only turns its phase, so it stays where it is. This file shows the opposite for a
state at right angles to all bound states: there are later and later times at which its overlap with
every fixed state goes to zero. Nothing is assumed about the motion except that it repeats the same
symmetry `W` of the state space in each time step.

## Key results

* `exists_mean` : the mean of `|⟪f, Wⁿ ψ⟫|²` over the time has a limit point `⟪ψ, C ψ⟫`, where `C`
  is a compact map that commutes with `W`.
* `tendsto_mean_zero` : **without a bound part the mean is zero.**
* `exists_weakly_null` : **so there are times at which every overlap goes to zero.**

## Hypotheses

The space is complete, and separable for the last result. A bound state is a vector `v` with
`W v = c v` for a number `c`.
-/

namespace PhyslibQuantumMechanics.Dynamics.WeakReturn

open Filter Set Finset Module.End
open scoped InnerProductSpace Topology ComplexConjugate

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### The mean overlap with a sequence of states -/

/-- The mean of `⟪x, gₙ⟫⟪gₙ, y⟫` over the first `N` steps. -/
def form (g : ℕ → H) (N : ℕ) (x y : H) : ℂ := (N : ℂ)⁻¹ * ∑ n ∈ range N, ⟪x, g n⟫_ℂ * ⟪g n, y⟫_ℂ

variable {g : ℕ → H} {M : ℝ}

lemma norm_form_le (hg : ∀ n, ‖g n‖ ≤ M) (N : ℕ) (x y : H) :
    ‖form g N x y‖ ≤ M ^ 2 * ‖x‖ * ‖y‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hg 0)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [form, range_zero, sum_empty, mul_zero, norm_zero]; positivity
  · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [form, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hN']
    refine (norm_sum_le_of_le _ (f := fun n => ⟪x, g n⟫_ℂ * ⟪g n, y⟫_ℂ)
      (n := fun _ => M ^ 2 * ‖x‖ * ‖y‖) fun n _ => ?_).trans (by simp)
    rw [norm_mul]
    calc ‖⟪x, g n⟫_ℂ‖ * ‖⟪g n, y⟫_ℂ‖ ≤ (‖x‖ * ‖g n‖) * (‖g n‖ * ‖y‖) := by
          gcongr <;> exact norm_inner_le_norm _ _
      _ ≤ (‖x‖ * M) * (M * ‖y‖) := by gcongr <;> exact hg n
      _ = _ := by ring

lemma form_add_left (N : ℕ) (x x' y : H) : form g N (x + x') y = form g N x y + form g N x' y := by
  simp only [form, inner_add_left, add_mul, sum_add_distrib, mul_add]

lemma form_smul_left (N : ℕ) (c : ℂ) (x y : H) : form g N (c • x) y = conj c * form g N x y := by
  simp only [form, inner_smul_left, mul_sum]
  exact sum_congr rfl fun n _ => by ring

lemma form_add_right (N : ℕ) (x y y' : H) :
    form g N x (y + y') = form g N x y + form g N x y' := by
  simp only [form, inner_add_right, mul_add, sum_add_distrib]

lemma form_smul_right (N : ℕ) (c : ℂ) (x y : H) : form g N x (c • y) = c * form g N x y := by
  simp only [form, inner_smul_right, mul_sum]
  exact sum_congr rfl fun n _ => by ring

lemma form_symm (N : ℕ) (x y : H) : conj (form g N x y) = form g N y x := by
  simp only [form, map_mul, map_inv₀, Complex.conj_natCast, map_sum, inner_conj_symm]
  congr 1
  exact sum_congr rfl fun n _ => mul_comm _ _

/-- The mean chance to find `x` in the states `gₙ`. -/
def chance (g : ℕ → H) (N : ℕ) (x : H) : ℝ := (N : ℝ)⁻¹ * ∑ n ∈ range N, ‖⟪g n, x⟫_ℂ‖ ^ 2

lemma form_self (N : ℕ) (x : H) : form g N x x = (chance g N x : ℂ) := by
  simp only [form, chance]
  push_cast
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [← inner_conj_symm x (g n), Complex.conj_mul']

lemma chance_nonneg (N : ℕ) (x : H) : 0 ≤ chance g N x := by unfold chance; positivity

lemma norm_form_sq_le (N : ℕ) (x y : H) :
    ‖form g N x y‖ ^ 2 ≤ chance g N x * chance g N y := by
  have h1 : ‖∑ n ∈ range N, ⟪x, g n⟫_ℂ * ⟪g n, y⟫_ℂ‖ ^ 2 ≤
      (∑ n ∈ range N, ‖⟪g n, x⟫_ℂ‖ ^ 2) * ∑ n ∈ range N, ‖⟪g n, y⟫_ℂ‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simp only [norm_mul, norm_inner_symm x]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  rw [form, chance, chance, norm_mul, mul_pow, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ ^ 2 * ‖∑ n ∈ range N, ⟪x, g n⟫_ℂ * ⟪g n, y⟫_ℂ‖ ^ 2
      ≤ (N : ℝ)⁻¹ ^ 2 * ((∑ n ∈ range N, ‖⟪g n, x⟫_ℂ‖ ^ 2) * ∑ n ∈ range N, ‖⟪g n, y⟫_ℂ‖ ^ 2) := by
        gcongr
    _ = _ := by ring

/-- Orthogonal states share the chances, so these add up to a bounded number. -/
lemma sum_chance_le (hg : ∀ n, ‖g n‖ ≤ M) {ι : Type*} [Fintype ι] {e : ι → H}
    (he : Orthonormal ℂ e) (N : ℕ) : ∑ i, chance g N (e i) ≤ M ^ 2 := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hg 0)
  simp only [chance, ← mul_sum]
  rw [sum_comm]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp; positivity
  · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [inv_mul_le_iff₀ hN']
    refine (sum_le_sum (g := fun _ => M ^ 2) fun n _ => ?_).trans (by simp)
    simp only [norm_inner_symm (g n)]
    exact (he.sum_inner_products_le (g n)).trans (pow_le_pow_left₀ (norm_nonneg _) (hg n) 2)

/-! ### A limit of the means -/

lemma exists_limit {a : ℕ → ℂ} {R : ℝ} (ha : ∀ n, ‖a n‖ ≤ R) (𝒰 : Ultrafilter ℕ) :
    ∃ z, Tendsto a 𝒰 (𝓝 z) := by
  obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : ℂ) R).ultrafilter_le_nhds (𝒰.map a)
    (le_principal_iff.2 (Filter.mem_map.2 (Eventually.of_forall fun n => mem_closedBall_zero_iff.2
    (ha n))))
  exact ⟨z, hz⟩

/-- **The means have a limit `⟪x, C y⟫`**, for a bounded map `C`. -/
theorem exists_mean [CompleteSpace H] (hg : ∀ n, ‖g n‖ ≤ M) (𝒰 : Ultrafilter ℕ) :
    ∃ C : H →L[ℂ] H, ∀ x y, Tendsto (fun N => form g N x y) 𝒰 (𝓝 ⟪C x, y⟫_ℂ) := by
  choose B hB using fun x y => exists_limit (fun N => norm_form_le hg N x y) 𝒰
  let b : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) B
    (fun x x' y => tendsto_nhds_unique (hB (x + x') y)
      (((hB x y).add (hB x' y)).congr fun N => (form_add_left N x x' y).symm))
    (fun c x y => tendsto_nhds_unique (hB (c • x) y)
      (((hB x y).const_mul (conj c)).congr fun N => (form_smul_left N c x y).symm))
    (fun x y y' => tendsto_nhds_unique (hB x (y + y'))
      (((hB x y).add (hB x y')).congr fun N => (form_add_right N x y y').symm))
    (fun c x y => tendsto_nhds_unique (hB x (c • y))
      (((hB x y).const_mul c).congr fun N => (form_smul_right N c x y).symm))
  let b' : H →L⋆[ℂ] H →L[ℂ] ℂ := b.mkContinuous₂ (M ^ 2) fun x y =>
    le_of_tendsto (hB x y).norm (Eventually.of_forall fun N => norm_form_le hg N x y)
  refine ⟨InnerProductSpace.continuousLinearMapOfBilin b', fun x y => ?_⟩
  rw [InnerProductSpace.continuousLinearMapOfBilin_apply]
  exact hB x y

variable {C : H →L[ℂ] H} {𝒰 : Ultrafilter ℕ}
  (hC : ∀ x y, Tendsto (fun N => form g N x y) 𝒰 (𝓝 ⟪C x, y⟫_ℂ))

include hC

lemma tendsto_chance (x : H) : Tendsto (fun N => chance g N x) 𝒰 (𝓝 (⟪C x, x⟫_ℂ).re) := by
  have h := (Complex.continuous_re.tendsto _).comp (hC x x)
  refine h.congr fun N => ?_
  rw [Function.comp_apply, form_self, Complex.ofReal_re]

lemma isSymmetric_mean : (C : H →ₗ[ℂ] H).IsSymmetric := fun x y => by
  have h1 := (Complex.continuous_conj.tendsto _).comp (hC y x)
  rw [inner_conj_symm] at h1
  exact tendsto_nhds_unique (hC x y) (h1.congr fun N => form_symm N y x)

lemma mean_nonneg (x : H) : 0 ≤ (⟪C x, x⟫_ℂ).re :=
  ge_of_tendsto (tendsto_chance hC x) (Eventually.of_forall fun N => chance_nonneg N x)

lemma norm_mean_sq_le (x y : H) : ‖⟪C x, y⟫_ℂ‖ ^ 2 ≤ (⟪C x, x⟫_ℂ).re * (⟪C y, y⟫_ℂ).re :=
  le_of_tendsto_of_tendsto' ((hC x y).norm.pow 2)
    ((tendsto_chance hC x).mul (tendsto_chance hC y)) fun N => norm_form_sq_le N x y

lemma sum_mean_le (hg : ∀ n, ‖g n‖ ≤ M) {ι : Type*} [Fintype ι] {e : ι → H}
    (he : Orthonormal ℂ e) : ∑ i, (⟪C (e i), e i⟫_ℂ).re ≤ M ^ 2 :=
  le_of_tendsto (tendsto_finsetSum _ fun i _ => tendsto_chance hC (e i))
    (Eventually.of_forall fun N => sum_chance_le hg he N)

/-- Outside a space with finitely many directions the mean is small. -/
lemma exists_finite (hg : ∀ n, ‖g n‖ ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (e : Fin n → H), Orthonormal ℂ e ∧
      ∀ v, (∀ i, ⟪e i, v⟫_ℂ = 0) → (⟪C v, v⟫_ℂ).re ≤ δ * ‖v‖ ^ 2 := by
  by_contra! hc
  have key : ∀ n : ℕ, ∃ e : Fin n → H, Orthonormal ℂ e ∧ ∀ i, δ ≤ (⟪C (e i), e i⟫_ℂ).re := by
    intro n
    induction n with
    | zero => exact ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
    | succ n ih =>
      obtain ⟨e, he, h1⟩ := ih
      obtain ⟨v, hv, h2⟩ := hc n e he
      have hv0 : v ≠ 0 := by rintro rfl; simp at h2
      have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
      set w : H := ((‖v‖⁻¹ : ℝ) : ℂ) • v with hw
      have hw1 : ‖w‖ = 1 := by
        rw [hw, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have hw2 : ∀ i, ⟪e i, w⟫_ℂ = 0 := fun i => by rw [hw, inner_smul_right, hv, mul_zero]
      refine ⟨Fin.cons w e, ⟨fun i => ?_, fun i j hij => ?_⟩, fun i => ?_⟩
      · refine Fin.cases ?_ (fun i => ?_) i
        · simpa using hw1
        · simpa using he.1 i
      · revert hij
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · intro h; exact absurd rfl h
        · intro _
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [← inner_conj_symm, hw2, map_zero]
        · intro _; simpa using hw2 i
        · intro h
          simpa using he.2 fun hh => h (by rw [hh])
      · refine Fin.cases ?_ (fun i => ?_) i
        · simp only [Fin.cons_zero]
          have h3 : (⟪C w, w⟫_ℂ).re = (‖v‖ ^ 2)⁻¹ * (⟪C v, v⟫_ℂ).re := by
            rw [hw, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_ofReal,
              ← Complex.ofReal_mul, Complex.re_ofReal_mul]
            congr 1
            rw [sq, mul_inv]
          rw [h3, le_inv_mul_iff₀ (by positivity), mul_comm]
          exact h2.le
        · simpa using h1 i
  obtain ⟨n, hn⟩ := exists_nat_gt (M ^ 2 / δ)
  obtain ⟨e, he, h1⟩ := key n
  have h2 := sum_mean_le hC hg he
  have h3 : (n : ℝ) * δ ≤ ∑ i, (⟪C (e i), e i⟫_ℂ).re := by
    refine le_trans (by simp) (sum_le_sum fun i _ => h1 i)
  rw [div_lt_iff₀ hδ] at hn
  linarith

/-- **The mean is a compact map.** -/
theorem isCompact_mean [CompleteSpace H] (hg : ∀ n, ‖g n‖ ≤ M) : IsCompactOperator C := by
  have key : ∀ k : ℕ, ∃ F : H →L[ℂ] H, IsCompactOperator F ∧ ‖F - C‖ ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    set η : ℝ := 1 / ((k : ℝ) + 1)
    have hη : 0 < η := by positivity
    obtain ⟨n, e, he, h1⟩ := exists_finite hC hg (δ := η ^ 2 / (‖C‖ + 1)) (by positivity)
    let S : Submodule ℂ H := Submodule.span ℂ (Set.range e)
    have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range e)
    let P : H →L[ℂ] H := S.subtypeL ∘L S.orthogonalProjectionOnto
    have hP : IsCompactOperator P :=
      (isCompactOperator_of_locallyCompactSpace_dom S.orthogonalProjectionOnto).clm_comp S.subtypeL
    refine ⟨C ∘L P, hP.clm_comp C, ContinuousLinearMap.opNorm_le_bound _ hη.le fun x => ?_⟩
    set v := x - P x
    have hv : ∀ i, ⟪e i, v⟫_ℂ = 0 := fun i =>
      (S.mem_orthogonal v).1 (S.sub_starProjection_mem_orthogonal x) (e i)
        (Submodule.subset_span (Set.mem_range_self i))
    have hvx : ‖v‖ ≤ ‖x‖ := by
      have h2 := S.norm_sq_eq_add_norm_sq_projection x
      have h3 : ‖v‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        have h4 : v = (Sᗮ.orthogonalProjectionOnto x : H) := by
          rw [Submodule.orthogonalProjectionOnto_orthogonal]; rfl
        rw [h2, h4]
        have : ‖(Sᗮ.orthogonalProjectionOnto x : H)‖ = ‖Sᗮ.orthogonalProjectionOnto x‖ := rfl
        rw [this]
        nlinarith [sq_nonneg ‖S.orthogonalProjectionOnto x‖]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3
    have e1 : (C ∘L P - C) x = -C v := by
      change C (P x) - C x = -C (x - P x)
      rw [map_sub, neg_sub]
    rw [e1, norm_neg]
    have h5 := norm_mean_sq_le hC v (C v)
    have h6 : ‖⟪C v, C v⟫_ℂ‖ = ‖C v‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
    have h7 : (⟪C (C v), C v⟫_ℂ).re ≤ ‖C‖ * ‖C v‖ ^ 2 := by
      refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      rw [sq, ← mul_assoc]
      gcongr
      exact C.le_opNorm _
    have h8 := h1 v hv
    have h9 : ‖C v‖ ^ 2 ≤ (η * ‖x‖) ^ 2 := by
      rcases eq_or_ne (C v) 0 with h0 | h0
      · rw [h0, norm_zero, zero_pow two_ne_zero]; positivity
      · have hp : 0 < ‖C v‖ ^ 2 := by positivity
        have h10 : ‖C v‖ ^ 2 * ‖C v‖ ^ 2 ≤
            (η ^ 2 / (‖C‖ + 1) * ‖v‖ ^ 2 * ‖C‖) * ‖C v‖ ^ 2 := by
          rw [h6] at h5
          calc ‖C v‖ ^ 2 * ‖C v‖ ^ 2 = (‖C v‖ ^ 2) ^ 2 := by ring
            _ ≤ _ := h5
            _ ≤ (η ^ 2 / (‖C‖ + 1) * ‖v‖ ^ 2) * (‖C‖ * ‖C v‖ ^ 2) := by
              gcongr
              exact mean_nonneg hC (C v)
            _ = _ := by ring
        have h11 := le_of_mul_le_mul_right h10 hp
        refine h11.trans ?_
        have h12 : ‖C‖ / (‖C‖ + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [norm_nonneg C]
        calc η ^ 2 / (‖C‖ + 1) * ‖v‖ ^ 2 * ‖C‖ = η ^ 2 * ‖v‖ ^ 2 * (‖C‖ / (‖C‖ + 1)) := by ring
          _ ≤ η ^ 2 * ‖x‖ ^ 2 * 1 := by gcongr
          _ = _ := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h9
  choose F hF hn using key
  refine isCompactOperator_of_tendsto (F := F) (l := atTop) ?_ (Eventually.of_forall hF)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) hn tendsto_one_div_add_atTop_nhds_zero_nat

omit hC

/-! ### A motion in steps -/

variable (W : H ≃ₗᵢ[ℂ] H)

/-- The state `f` taken `n` steps back. -/
def back (f : H) (n : ℕ) : H := W.symm^[n] f

lemma norm_back (f : H) (n : ℕ) : ‖back W f n‖ = ‖f‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [back, Function.iterate_succ_apply', LinearIsometryEquiv.norm_map]; exact ih

lemma inner_back (f x : H) (n : ℕ) : ⟪back W f n, x⟫_ℂ = ⟪f, W^[n] x⟫_ℂ := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ← ih, back, Function.iterate_succ_apply', ← W.inner_map_map,
      W.apply_symm_apply]
    rfl

/-- The limit doesn't change from one step to the next. -/
lemma mean_commute {f : H} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (hC : ∀ x y, Tendsto (fun N => form (back W f) N x y) 𝒰 (𝓝 ⟪C x, y⟫_ℂ)) (x : H) :
    C (W x) = W (C x) := by
  refine ext_inner_right ℂ fun y => ?_
  obtain ⟨z, rfl⟩ := W.surjective y
  rw [W.inner_map_map]
  refine tendsto_nhds_unique (hC (W x) (W z)) ?_
  have h1 : ∀ x n, ⟪W x, back W f n⟫_ℂ = ⟪x, back W f (n + 1)⟫_ℂ := fun x n => by
    have e : back W f n = W (back W f (n + 1)) := by
      rw [back, back, Function.iterate_succ_apply', W.apply_symm_apply]
    rw [e, W.inner_map_map]
  have h2 : ∀ n, ⟪back W f n, W z⟫_ℂ = ⟪back W f (n + 1), z⟫_ℂ := fun n => by
    rw [← inner_conj_symm, h1, inner_conj_symm]
  set t : ℕ → ℂ := fun n => ⟪x, back W f n⟫_ℂ * ⟪back W f n, z⟫_ℂ with ht
  have h3 : ∀ N, form (back W f) N (W x) (W z) =
      form (back W f) N x z + (N : ℂ)⁻¹ * (t N - t 0) := fun N => by
    have h4 := sum_range_succ t N
    rw [sum_range_succ'] at h4
    rw [form, form, ← mul_add]
    congr 1
    simp only [h1, h2]
    linear_combination h4
  have h5 : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * (t N - t 0)) atTop (𝓝 0) := by
    have h6 : ∀ n, ‖t n‖ ≤ ‖x‖ * ‖f‖ * (‖f‖ * ‖z‖) := fun n => by
      rw [norm_mul]
      have a := norm_inner_le_norm (𝕜 := ℂ) x (back W f n)
      have b := norm_inner_le_norm (𝕜 := ℂ) (back W f n) z
      rw [norm_back] at a b
      gcongr
    have h7 : Tendsto (fun N : ℕ => ((N : ℝ)⁻¹) * (2 * (‖x‖ * ‖f‖ * (‖f‖ * ‖z‖)))) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ) |>.mul_const _
    refine squeeze_zero_norm (fun N => ?_) h7
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    gcongr
    exact (norm_sub_le _ _).trans (by linarith [h6 0, h6 N])
  have h8 := (hC x z).add (h5.mono_left h𝒰)
  rw [add_zero] at h8
  exact h8.congr fun N => (h3 N).symm

/-- A space with finitely many directions that `W` keeps is made of bound states. -/
lemma orthogonal_of_finite {S : Submodule ℂ H} [FiniteDimensional ℂ S] (hS : ∀ x ∈ S, W x ∈ S)
    {ψ : H} (hψ : ∀ (v : H) (c : ℂ), W v = c • v → ⟪v, ψ⟫_ℂ = 0) : ψ ∈ Sᗮ := by
  have hmap : S.map (W.toLinearEquiv : H →ₗ[ℂ] H) = S := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ (LinearEquiv.finrank_map_eq W.toLinearEquiv S)
    rintro _ ⟨x, hx, rfl⟩
    exact hS x hx
  have hinv : ∀ x ∈ S, W.symm x ∈ S := fun x hx => by
    rw [← hmap] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have : W.symm (W y) = y := W.symm_apply_apply y
    change W.symm (W y) ∈ S
    rw [this]
    exact hy
  -- the part of `S` with no bound states
  let N : Submodule ℂ H :=
    { carrier := {x | x ∈ S ∧ ∀ v ∈ S, ∀ c : ℂ, W v = c • v → ⟪v, x⟫_ℂ = 0}
      add_mem' := fun {a b} ha hb => ⟨S.add_mem ha.1 hb.1, fun v hv c h => by
        rw [inner_add_right, ha.2 v hv c h, hb.2 v hv c h, add_zero]⟩
      zero_mem' := ⟨S.zero_mem, fun v _ c _ => inner_zero_right v⟩
      smul_mem' := fun a x hx => ⟨S.smul_mem a hx.1, fun v hv c h => by
        rw [inner_smul_right, hx.2 v hv c h, mul_zero]⟩ }
  have hNS : N ≤ S := fun x hx => hx.1
  have hN : ∀ x ∈ N, W x ∈ N := fun x hx => ⟨hS x hx.1, fun v hv c h => by
    rcases eq_or_ne v 0 with rfl | hv0
    · exact inner_zero_left _
    · have hc : c ≠ 0 := by
        rintro rfl
        rw [zero_smul] at h
        exact hv0 (W.injective (by rw [h, map_zero]))
      have h1 : W (c⁻¹ • v) = v := by rw [map_smul, h, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [← h1, W.inner_map_map, inner_smul_left, hx.2 v hv c h, mul_zero]⟩
  have hNfin : FiniteDimensional ℂ N := Submodule.finiteDimensional_of_le hNS
  have hbot : N = ⊥ := by
    by_contra hne
    have : Nontrivial N := (Submodule.nontrivial_iff_ne_bot).2 hne
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue
      ((W.toLinearEquiv : H →ₗ[ℂ] H).restrict hN)
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    have h1 : W (v : H) = c • (v : H) := congrArg Subtype.val hv.apply_eq_smul
    have h2 := v.2.2 v v.2.1 c h1
    rw [inner_self_eq_zero] at h2
    exact hv.2 (Subtype.ext h2)
  have hp : (S.orthogonalProjectionOnto ψ : H) ∈ N := by
    refine ⟨(S.orthogonalProjectionOnto ψ).2, fun v hv c h => ?_⟩
    have h1 := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (⟨v, hv⟩ : S) ψ
    exact h1.trans (hψ v c h)
  rw [hbot, Submodule.mem_bot] at hp
  have h2 := S.sub_starProjection_mem_orthogonal ψ
  have h3 : S.starProjection ψ = 0 := hp
  rwa [h3, sub_zero] at h2

/-- **Without a bound part the mean chance to return to any state is zero.** -/
theorem tendsto_mean_zero [CompleteSpace H] {ψ : H}
    (hψ : ∀ (v : H) (c : ℂ), W v = c • v → ⟪v, ψ⟫_ℂ = 0) (f : H) :
    Tendsto (fun N => chance (back W f) N ψ) atTop (𝓝 0) := by
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒰 h𝒰 => ?_
  have hg : ∀ n, ‖back W f n‖ ≤ ‖f‖ := fun n => (norm_back W f n).le
  obtain ⟨C, hC⟩ := exists_mean hg 𝒰
  have hsym := isSymmetric_mean hC
  have hcomp := isCompact_mean hC hg
  have hcomm := mean_commute W h𝒰 hC
  have h0 : C ψ = 0 := by
    have h1 : C ψ ∈ (⨆ μ, eigenspace (C : Module.End ℂ H) μ)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.iSup_induction _ (motive := fun u => ⟪u, C ψ⟫_ℂ = 0) hu (fun μ x hx => ?_)
        (inner_zero_left _) fun x y hx hy => by rw [inner_add_left, hx, hy, add_zero]
      have hx' : C x = μ • x := mem_eigenspace_iff.1 hx
      have h2 : ⟪x, C ψ⟫_ℂ = ⟪C x, ψ⟫_ℂ := (hsym x ψ).symm
      rw [h2, hx', inner_smul_left]
      rcases eq_or_ne μ 0 with rfl | hμ
      · simp
      · have := ContinuousLinearMap.finite_dimensional_eigenspace hcomp μ hμ
        have h3 := orthogonal_of_finite W (S := eigenspace (C : Module.End ℂ H) μ)
          (fun y hy => mem_eigenspace_iff.2 (by
            have hy' : C y = μ • y := mem_eigenspace_iff.1 hy
            change C (W y) = μ • W y
            rw [hcomm, hy', map_smul])) hψ
        rw [(Submodule.mem_orthogonal _ _).1 h3 x hx, mul_zero]
    rwa [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hcomp hsym,
      Submodule.mem_bot] at h1
  have h4 := tendsto_chance hC ψ
  rwa [h0, inner_zero_left, Complex.zero_re] at h4

/-- **There are later and later times at which a state without a bound part has no overlap with
anything.** -/
theorem exists_weakly_null [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {ψ : H}
    (hψ : ∀ (v : H) (c : ℂ), W v = c • v → ⟪v, ψ⟫_ℂ = 0) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧
      ∀ f, Tendsto (fun j => ⟪f, W^[n j] ψ⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq H
  have key : ∀ j : ℕ, ∃ n, j ≤ n ∧ ∀ i < j, ‖⟪d i, W^[n] ψ⟫_ℂ‖ ^ 2 ≤ 1 / ((j : ℝ) + 1) := by
    intro j
    by_contra! hc
    set ε : ℝ := 1 / ((j : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have h1 : Tendsto (fun N => ∑ i ∈ range j, chance (back W (d i)) N ψ) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (range j) fun i _ => tendsto_mean_zero W hψ (d i)
    have h2 : Tendsto (fun N : ℕ => ε * (1 - j * (N : ℝ)⁻¹)) atTop (𝓝 (ε * (1 - j * 0))) :=
      ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (j : ℝ) |>.const_sub 1).const_mul ε
    have h3 : ε * (1 - j * 0) ≤ 0 := by
      refine le_of_tendsto_of_tendsto h2 h1 ?_
      filter_upwards [eventually_gt_atTop j] with N hN
      have hN0 : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le j).trans_lt hN
      have h4 : ∀ n ∈ Finset.Ico j N, ε ≤ ∑ i ∈ range j, ‖⟪d i, W^[n] ψ⟫_ℂ‖ ^ 2 := fun n hn => by
        obtain ⟨i, hi, h5⟩ := hc n (Finset.mem_Ico.1 hn).1
        exact h5.le.trans (single_le_sum (f := fun i => ‖⟪d i, W^[n] ψ⟫_ℂ‖ ^ 2)
          (fun _ _ => sq_nonneg _) (mem_range.2 hi))
      have h6 : ((N : ℝ) - j) * ε ≤ ∑ n ∈ range N, ∑ i ∈ range j, ‖⟪d i, W^[n] ψ⟫_ℂ‖ ^ 2 := by
        calc ((N : ℝ) - j) * ε = ∑ n ∈ Finset.Ico j N, ε := by
              rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hN.le]
          _ ≤ ∑ n ∈ Finset.Ico j N, ∑ i ∈ range j, ‖⟪d i, W^[n] ψ⟫_ℂ‖ ^ 2 := sum_le_sum h4
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg
              (fun n hn => mem_range.2 (Finset.mem_Ico.1 hn).2)
              fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _
      have h7 : ∑ i ∈ range j, chance (back W (d i)) N ψ =
          (N : ℝ)⁻¹ * ∑ n ∈ range N, ∑ i ∈ range j, ‖⟪d i, W^[n] ψ⟫_ℂ‖ ^ 2 := by
        simp only [chance, inner_back, ← mul_sum]
        rw [sum_comm]
      rw [h7]
      calc ε * (1 - j * (N : ℝ)⁻¹) = (N : ℝ)⁻¹ * (((N : ℝ) - j) * ε) := by
            field_simp
        _ ≤ _ := by gcongr
    rw [mul_zero, sub_zero, mul_one] at h3
    exact absurd hε (not_lt.2 h3)
  choose n hn hs using key
  refine ⟨n, tendsto_atTop_mono hn tendsto_id, fun f => ?_⟩
  have hnorm : ∀ m, ‖W^[m] ψ‖ = ‖ψ‖ := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', W.norm_map, ih]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨i, hi⟩ := hd.exists_dist_lt f (ε := ε / (2 * (‖ψ‖ + 1))) (by positivity)
  have h1 : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds (show 0 < (ε / 2) ^ 2 by
    positivity)))
  refine ⟨max J (i + 1), fun j hj => ?_⟩
  have h2 := hs j i (lt_of_lt_of_le (Nat.lt_succ_self i) ((le_max_right _ _).trans hj))
  have h3 := hJ j ((le_max_left _ _).trans hj)
  have h4 : ‖⟪d i, W^[n j] ψ⟫_ℂ‖ < ε / 2 :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) (h2.trans_lt h3)
  rw [dist_zero_right]
  have h5 : ⟪f, W^[n j] ψ⟫_ℂ = ⟪f - d i, W^[n j] ψ⟫_ℂ + ⟪d i, W^[n j] ψ⟫_ℂ := by
    rw [← inner_add_left, sub_add_cancel]
  rw [h5]
  have h6 : ‖⟪f - d i, W^[n j] ψ⟫_ℂ‖ ≤ ε / 2 := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hnorm]
    rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at hi
    nlinarith [norm_nonneg (f - d i), norm_nonneg ψ]
  exact (norm_add_le _ _).trans_lt (by linarith)

end

end PhyslibQuantumMechanics.Dynamics.WeakReturn
