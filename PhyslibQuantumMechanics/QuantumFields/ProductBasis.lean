/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A basis for functions of two positions

## Overview

If the functions `u_p` are a basis for the wave functions of one particle and `v_k` for those of
another, the products `u_p(x) v_k(y)` are a basis for the wave functions of both. This is standard,
and it wasn't found in Mathlib at the version used here.

## Key results

* `product` : the function `f(x) g(y)`.
* `inner_product` : `⟨f ⊗ g | f' ⊗ g'⟩ = ⟨f|f'⟩ ⟨g|g'⟩`.
* `countable_basis` : a basis of a separable space is countable.
* `productBasis` : **the products of the basis functions are a Hilbert basis.**

## Hypotheses

Both spaces carry s-finite measures, and the functions are square-integrable. The second basis is
countable, as for every basis of the square-integrable functions on ordinary space.
-/

namespace PhyslibQuantumMechanics.QuantumFields

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [SFinite μ] [SFinite ν]

omit [SFinite μ] [SFinite ν] in
lemma memLp_product (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    MemLp (fun q : X × Y => f q.1 * g q.2) 2 (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun q : X × Y => f q.1 * g q.2) (μ.prod ν) :=
    (Lp.aestronglyMeasurable f).comp_fst.mul (Lp.aestronglyMeasurable g).comp_snd
  rw [memLp_two_iff_integrable_sq_norm hm]
  have h1 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  have h2 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)
  refine (h1.mul_prod h2).congr (Filter.Eventually.of_forall fun q => ?_)
  simp only [norm_mul, mul_pow]

/-- The function `f(x) g(y)` of two positions. -/
def product (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) : Lp ℂ 2 (μ.prod ν) := (memLp_product f g).toLp

/-- The overlap of `f(x) g(y)` with any function of two positions. -/
lemma inner_product_left (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) (φ : Lp ℂ 2 (μ.prod ν)) :
    ⟪product f g, φ⟫_ℂ = ∫ x, conj (f x) * ∫ y, conj (g y) * φ (x, y) ∂ν ∂μ := by
  have h1 := L2.integrable_inner (𝕜 := ℂ) (product f g) φ
  have h2 : (fun q => ⟪product f g q, φ q⟫_ℂ) =ᵐ[μ.prod ν]
      fun q => conj (f q.1) * (conj (g q.2) * φ q) := by
    filter_upwards [(memLp_product f g).coeFn_toLp] with q hq
    rw [product, hq, RCLike.inner_apply, map_mul]
    ring
  rw [L2.inner_def, integral_congr_ae h2, integral_prod _ (h1.congr h2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [integral_const_mul]

/-- Inner products of products. -/
theorem inner_product (f f' : Lp ℂ 2 μ) (g g' : Lp ℂ 2 ν) :
    ⟪product f g, product f' g'⟫_ℂ = ⟪f, f'⟫_ℂ * ⟪g, g'⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_prod_mul]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_product f g).coeFn_toLp, (memLp_product f' g').coeFn_toLp] with q h1 h2
  rw [product, product, h1, h2]
  simp only [RCLike.inner_apply, map_mul]
  ring

lemma eq_zero_of_basis {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) {x : H} (h : ∀ i, ⟪b i, x⟫_ℂ = 0) : x = 0 := by
  refine b.repr.injective (lp.ext (funext fun i => ?_))
  rw [b.repr_apply_apply, h, map_zero]
  rfl

/-- A basis of a separable space is countable. -/
theorem countable_basis {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace.SeparableSpace H] (b : HilbertBasis ι ℂ H) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (b i) (1 / 2))
    (fun i j hij => ?_) (fun i => Metric.isOpen_ball)
    (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  refine Metric.ball_disjoint_ball ?_
  have h1 : ‖b i - b j‖ ^ 2 = 2 := by
    have h2 := norm_sub_sq (𝕜 := ℂ) (b i) (b j)
    rw [b.orthonormal.2 hij, b.orthonormal.1 i, b.orthonormal.1 j] at h2
    rw [h2]
    norm_num
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (b i - b j)]

variable {B F : Type*} (u : HilbertBasis B ℂ (Lp ℂ 2 μ)) (v : HilbertBasis F ℂ (Lp ℂ 2 ν))

lemma orthonormal_product : Orthonormal ℂ fun a : B × F => product (u a.1) (v a.2) := by
  classical
  rw [orthonormal_iff_ite]
  intro a b
  rw [inner_product, orthonormal_iff_ite.1 u.orthonormal, orthonormal_iff_ite.1 v.orthonormal]
  by_cases h1 : a.1 = b.1 <;> by_cases h2 : a.2 = b.2 <;> simp [Prod.ext_iff, h1, h2]

/-- A function of two positions with no overlap with any product of basis functions vanishes. -/
lemma eq_zero_of_product [Countable F] {φ : Lp ℂ 2 (μ.prod ν)}
    (h : ∀ p k, ⟪product (u p) (v k), φ⟫_ℂ = 0) : φ = 0 := by
  have hφm := Lp.aestronglyMeasurable φ
  have hsq : Integrable (fun q => ‖φ q‖ ^ 2) (μ.prod ν) :=
    (memLp_two_iff_integrable_sq_norm hφm).1 (Lp.memLp φ)
  have hslice : ∀ᵐ x ∂μ, MemLp (fun y => φ (x, y)) 2 ν := by
    filter_upwards [hφm.prodMk_left, hsq.prod_right_ae] with x h1 h2
    exact (memLp_two_iff_integrable_sq_norm h1).2 h2
  have hg : ∀ k, ∀ᵐ x ∂μ, ∫ y, conj (v k y) * φ (x, y) ∂ν = 0 := fun k => by
    have hm : AEStronglyMeasurable (fun x => ∫ y, conj (v k y) * φ (x, y) ∂ν) μ :=
      AEStronglyMeasurable.integral_prod_right'
        (f := fun q : X × Y => conj (v k q.2) * φ q)
        ((Complex.continuous_conj.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (v k)).comp_snd).mul hφm)
    have hL : MemLp (fun x => ∫ y, conj (v k y) * φ (x, y) ∂ν) 2 μ := by
      rw [memLp_two_iff_integrable_sq_norm hm]
      refine hsq.integral_prod_left.mono' (hm.norm.pow 2) ?_
      filter_upwards [hslice] with x hx
      have e : ∫ y, conj (v k y) * φ (x, y) ∂ν = ⟪v k, hx.toLp⟫_ℂ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hx.coeFn_toLp] with y hy
        rw [hy, RCLike.inner_apply, mul_comm]
      have e2 : ‖hx.toLp‖ ^ 2 = ∫ y, ‖φ (x, y)‖ ^ 2 ∂ν := by
        have h3 : ((‖hx.toLp‖ ^ 2 : ℝ) : ℂ) = ((∫ y, ‖φ (x, y)‖ ^ 2 ∂ν : ℝ) : ℂ) := by
          rw [← integral_complex_ofReal]
          have h4 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) hx.toLp
          rw [L2.inner_def] at h4
          push_cast
          refine h4.symm.trans (integral_congr_ae ?_)
          filter_upwards [hx.coeFn_toLp] with y hy
          rw [hy, inner_self_eq_norm_sq_to_K]
          rfl
        exact_mod_cast h3
      rw [Real.norm_of_nonneg (by positivity), e, ← e2]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans ?_) 2
      rw [v.orthonormal.1 k, one_mul]
    have h0 : hL.toLp = 0 := eq_zero_of_basis u fun p => by
      have h1 := h p k
      rw [inner_product_left] at h1
      rw [L2.inner_def, ← h1]
      refine integral_congr_ae ?_
      filter_upwards [hL.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, mul_comm]
    have h1 := hL.coeFn_toLp
    rw [h0] at h1
    filter_upwards [h1, Lp.coeFn_zero ℂ 2 μ] with x h2 h3
    rw [← h2, h3]
    rfl
  have hzero : ∀ᵐ x ∂μ, ∫ y, ‖φ (x, y)‖ ^ 2 ∂ν = 0 := by
    filter_upwards [hslice, ae_all_iff.2 hg] with x hx hx0
    have h0 : hx.toLp = 0 := eq_zero_of_basis v fun k => by
      rw [← hx0 k, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hx.coeFn_toLp] with y hy
      rw [hy, RCLike.inner_apply, mul_comm]
    have h1 := hx.coeFn_toLp
    rw [h0] at h1
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h1, Lp.coeFn_zero ℂ 2 ν] with y h2 h3
    rw [← h2, h3]
    simp
  have h1 : ∫ q, ‖φ q‖ ^ 2 ∂(μ.prod ν) = 0 := by
    rw [integral_prod _ hsq]
    exact integral_eq_zero_of_ae hzero
  have h2 : ∀ᵐ q ∂(μ.prod ν), ‖φ q‖ ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hsq).1 h1
  refine Lp.ext ?_
  filter_upwards [h2, Lp.coeFn_zero ℂ 2 (μ.prod ν)] with q h3 h4
  rw [h4]
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)

/-- **Products of basis functions are a basis for the functions of two positions.** -/
def productBasis [Countable F] : HilbertBasis (B × F) ℂ (Lp ℂ 2 (μ.prod ν)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_product u v) (by
    rw [Submodule.eq_bot_iff]
    intro φ hφ
    refine eq_zero_of_product u v fun p k => ?_
    exact hφ _ (Submodule.subset_span ⟨(p, k), rfl⟩))

theorem productBasis_apply [Countable F] (a : B × F) :
    productBasis u v a = product (u a.1) (v a.2) := by
  rw [productBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

end

end PhyslibQuantumMechanics.QuantumFields
