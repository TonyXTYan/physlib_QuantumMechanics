/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.TwoWaves
import Mathlib.MeasureTheory.Function.SimpleFuncDense

/-!
# A bound for each place of the other particles is a bound for the whole

## Overview

One particle moves while the others stand still, and it meets forces that depend on where the others
are. For each fixed place `y` of the others this is a problem for one particle. This file shows that
a bound which holds for every `y` holds for the whole state. The places `y` are first rounded to
finitely many ones. Then the state splits into blocks that don't mix, and the limit gives the rest.

## Key results

* `tendsto_mult` : multiplying by `hₙ` tends to multiplying by `h` if `hₙ` tends to `h` everywhere.
* `first_mult_snd` : a map in the first position commutes with a function of the second one.
* `norm_sq_blocks` : the size of a state from its blocks.
* `fibre_bound` : **a bound for each place of the others is one for the whole.**

## Hypotheses

The functions are bounded by `1`, measurable, and continuous in the place of the others, which are
in a separable metric space.
-/

namespace PhyslibQuantumMechanics.Dynamics.PairMotion

open Filter MeasureTheory Set Complex
open PhyslibQuantumMechanics.QuantumFields
open scoped InnerProductSpace Topology ComplexConjugate

noncomputable section

section Limit

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

lemma norm_sq_eq_integral (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h3 : ((‖f‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f).symm.trans ?_
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  exact_mod_cast h3

/-- **Multiplying by `hₙ` tends to multiplying by `h`**, if the functions have a common bound. -/
theorem tendsto_mult {h : ℕ → X → ℂ} {h₀ : X → ℂ} (mh : ∀ n, AEStronglyMeasurable (h n) μ)
    (mh₀ : AEStronglyMeasurable h₀ μ) (hh : ∀ n x, ‖h n x‖ ≤ 1) (hh₀ : ∀ x, ‖h₀ x‖ ≤ 1)
    (hl : ∀ x, Tendsto (fun n => h n x) atTop (𝓝 (h₀ x))) (f : Lp ℂ 2 μ) :
    Tendsto (fun n => mult (h n) 1 (mh n) (hh n) f) atTop (𝓝 (mult h₀ 1 mh₀ hh₀ f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : ∀ n, ‖mult (h n) 1 (mh n) (hh n) f - mult h₀ 1 mh₀ hh₀ f‖ ^ 2 =
      ∫ x, ‖(h n x - h₀ x) * f x‖ ^ 2 ∂μ := fun n => by
    rw [norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (mult (h n) 1 (mh n) (hh n) f) (mult h₀ 1 mh₀ hh₀ f),
      mult_ae (mh n) (hh n) f, mult_ae mh₀ hh₀ f] with x e1 e2 e3
    rw [e1, Pi.sub_apply, e2, e3, sub_mul]
  have hg : Integrable (fun x => 4 * ‖f x‖ ^ 2) μ :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)).const_mul 4
  have h5 := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => ‖(h n x - h₀ x) * f x‖ ^ 2) (f := fun _ => 0) (fun x => 4 * ‖f x‖ ^ 2)
    (fun n => (((mh n).sub mh₀).mul (Lp.aestronglyMeasurable f)).norm.pow 2) hg
    (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · rw [integral_zero] at h5
    have h6 := h5.sqrt
    rw [Real.sqrt_zero] at h6
    refine h6.congr fun n => ?_
    rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  · rw [norm_pow, norm_norm, norm_mul, mul_pow]
    have h7 : ‖h n x - h₀ x‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hh n x, hh₀ x])
    have h8 : ‖h n x - h₀ x‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (h n x - h₀ x)]
    gcongr
  · have h9 := (((hl x).sub_const (h₀ x)).mul_const (f x)).norm.pow 2
    simpa using h9

end Limit

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [SFinite μ] [SFinite ν]
variable {B F : Type*} [Countable F] (u : HilbertBasis B ℂ (Lp ℂ 2 μ))
  (v : HilbertBasis F ℂ (Lp ℂ 2 ν))

/-! ### Functions of one of the two positions -/

section Functions

/-- **A map in the first position commutes with a function of the second one.** -/
theorem first_mult_snd (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) {g : Y → ℂ} {M : ℝ} (mg : Measurable g)
    (hg : ∀ y, ‖g y‖ ≤ M) (x : Lp ℂ 2 (μ.prod ν)) :
    (first u v).lift A (mult (fun q : X × Y => g q.2) M
      (mg.comp measurable_snd).aestronglyMeasurable (fun _ => hg _) x) = mult (fun q : X × Y => g q.2) M
        (mg.comp measurable_snd).aestronglyMeasurable (fun _ => hg _) ((first u v).lift A x) := by
  have h1 : ∀ (f : Lp ℂ 2 μ) (k : Lp ℂ 2 ν), mult (fun q : X × Y => g q.2) M
      (mg.comp measurable_snd).aestronglyMeasurable (fun _ => hg _) (product f k) =
        product f (mult g M mg.aestronglyMeasurable hg k) := fun f k => by
    refine Lp.ext ?_
    filter_upwards [mult_ae (mg.comp measurable_snd).aestronglyMeasurable (fun _ => hg _)
      (product f k), product_ae f k, product_ae f (mult g M mg.aestronglyMeasurable hg k),
      Measure.quasiMeasurePreserving_snd.ae (mult_ae mg.aestronglyMeasurable hg k)]
      with q e1 e2 e3 e4
    have e4' : (mult g M mg.aestronglyMeasurable hg k) q.2 = g q.2 * k q.2 := e4
    refine e1.trans ?_
    rw [e2, e3, e4', Function.comp_apply]
    ring
  have h2 : (first u v).lift A ∘L mult (fun q : X × Y => g q.2) M
      (mg.comp measurable_snd).aestronglyMeasurable (fun _ => hg _) =
        mult (fun q : X × Y => g q.2) M (mg.comp measurable_snd).aestronglyMeasurable
          (fun _ => hg _) ∘L (first u v).lift A := ext_product u v fun f k => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1, first_lift, first_lift,
      h1]
  exact congrArg (fun T : Lp ℂ 2 (μ.prod ν) →L[ℂ] Lp ℂ 2 (μ.prod ν) => T x) h2

/-- Multiplying by a function of the first position, as a map on the first factor. -/
lemma first_mult {g : X → ℂ} {M : ℝ} (mg : Measurable g) (hg : ∀ y, ‖g y‖ ≤ M) :
    (first u v).lift (mult g M mg.aestronglyMeasurable hg) = mult (fun q : X × Y => g q.1) M
      (mg.comp measurable_fst).aestronglyMeasurable (fun _ => hg _) :=
  ext_product u v fun f k => by
    rw [first_lift]
    refine Lp.ext ?_
    filter_upwards [mult_ae (mg.comp measurable_fst).aestronglyMeasurable (fun _ => hg _)
      (product f k), product_ae f k, product_ae (mult g M mg.aestronglyMeasurable hg f) k,
      Measure.quasiMeasurePreserving_fst.ae (mult_ae mg.aestronglyMeasurable hg f)]
      with q e1 e2 e3 e4
    have e4' : (mult g M mg.aestronglyMeasurable hg f) q.1 = g q.1 * f q.1 := e4
    refine Eq.trans ?_ e1.symm
    rw [e2, e3, e4', Function.comp_apply]
    ring

end Functions

/-! ### Blocks -/

section Blocks

open Classical in
/-- `1` where the rounded place of the others is `c`, and `0` elsewhere. -/
def block (p : SimpleFunc Y Y) (c y : Y) : ℂ := if p y = c then 1 else 0

lemma measurable_block (p : SimpleFunc Y Y) (c : Y) : Measurable (block p c) := by
  classical
  unfold block
  exact Measurable.ite (p.measurableSet_fiber c) measurable_const measurable_const

omit [SFinite ν] in
lemma norm_block_le (p : SimpleFunc Y Y) (c y : Y) : ‖block p c y‖ ≤ 1 := by
  unfold block
  split_ifs <;> simp

/-- The part of a state where the rounded place of the others is `c`. -/
def part (p : SimpleFunc Y Y) (c : Y) : Lp ℂ 2 (μ.prod ν) →L[ℂ] Lp ℂ 2 (μ.prod ν) :=
  mult (fun q : X × Y => block p c q.2) 1
    ((measurable_block p c).comp measurable_snd).aestronglyMeasurable fun _ => norm_block_le _ _ _

omit [SFinite μ] [SFinite ν] in
lemma part_ae (p : SimpleFunc Y Y) (c : Y) (x : Lp ℂ 2 (μ.prod ν)) :
    part p c x =ᵐ[μ.prod ν] fun q => block p c q.2 * x q := mult_ae _ _ x

omit [SFinite μ] [SFinite ν] in
/-- **The size of a state from its blocks.** -/
theorem norm_sq_blocks (p : SimpleFunc Y Y) (x : Lp ℂ 2 (μ.prod ν)) :
    ‖x‖ ^ 2 = ∑ c ∈ p.range, ‖part p c x‖ ^ 2 := by
  have hi : ∀ y : Lp ℂ 2 (μ.prod ν), Integrable (fun q => ‖y q‖ ^ 2) (μ.prod ν) := fun y =>
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable y)).1 (Lp.memLp y)
  simp only [norm_sq_eq_integral]
  rw [← integral_finsetSum _ fun c _ => hi _]
  refine integral_congr_ae ?_
  have h1 : ∀ᵐ q ∂(μ.prod ν), ∀ c ∈ p.range, part p c x q = block p c q.2 * x q :=
    (Finset.eventually_all p.range).2 fun c _ => part_ae p c x
  filter_upwards [h1] with q h2
  rw [Finset.sum_congr rfl fun c hc => by rw [h2 c hc],
    Finset.sum_eq_single_of_mem (p q.2) (p.mem_range_self _) fun c _ hc => ?_]
  · simp [block]
  · simp [block, hc.symm]

omit [SFinite μ] [SFinite ν] in
/-- A map that doesn't mix the blocks is bounded by what it does in each. -/
lemma norm_le_of_blocks (p : SimpleFunc Y Y) {C : ℝ} (hC : 0 ≤ C) {x y : Lp ℂ 2 (μ.prod ν)}
    (h : ∀ c, ‖part p c y‖ ≤ C * ‖part p c x‖) : ‖y‖ ≤ C * ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, norm_sq_blocks p y, norm_sq_blocks p x, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h c) 2

end Blocks

/-! ### The bound -/

section Bound

variable [PseudoMetricSpace Y] [OpensMeasurableSpace Y] [TopologicalSpace.SeparableSpace Y]
  {W W' : X × Y → ℂ} (mW : Measurable W) (mW' : Measurable W') (hW : ∀ q, ‖W q‖ ≤ 1)
  (hW' : ∀ q, ‖W' q‖ ≤ 1)

omit [PseudoMetricSpace Y] [OpensMeasurableSpace Y] [TopologicalSpace.SeparableSpace Y] in
/-- A map in the first position doesn't mix the blocks. -/
lemma part_first (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (p : SimpleFunc Y Y) (c : Y)
    (z : Lp ℂ 2 (μ.prod ν)) :
    part p c ((first u v).lift A z) = (first u v).lift A (part p c z) := by
  have h := first_mult_snd u v A (g := block p c) (measurable_block p c) (norm_block_le p c) z
  exact h.symm

omit [PseudoMetricSpace Y] [OpensMeasurableSpace Y] [TopologicalSpace.SeparableSpace Y] in
/-- In the block `c` a function of both positions is one of the first position. -/
lemma part_rounded {G : X × Y → ℂ} (mG : Measurable G) (hG : ∀ q, ‖G q‖ ≤ 1) (p : SimpleFunc Y Y)
    (c : Y) (z : Lp ℂ 2 (μ.prod ν)) : part p c (mult (fun q : X × Y => G (q.1, p q.2)) 1
      (mG.comp (measurable_fst.prodMk (p.measurable.comp measurable_snd))).aestronglyMeasurable
        (fun _ => hG _) z) = (first u v).lift (mult (fun x => G (x, c)) 1
          (mG.comp measurable_prodMk_right).aestronglyMeasurable (fun _ => hG _)) (part p c z) := by
  have mc : Measurable fun x => G (x, c) := mG.comp measurable_prodMk_right
  have mr : Measurable fun q : X × Y => G (q.1, p q.2) :=
    mG.comp (measurable_fst.prodMk (p.measurable.comp measurable_snd))
  have hf := congrArg (fun T : Lp ℂ 2 (μ.prod ν) →L[ℂ] Lp ℂ 2 (μ.prod ν) => T (part p c z))
    (first_mult u v mc fun _ => hG _)
  refine Eq.trans ?_ hf.symm
  refine Lp.ext ?_
  filter_upwards [part_ae p c (mult (fun q : X × Y => G (q.1, p q.2)) 1
      (mG.comp (measurable_fst.prodMk (p.measurable.comp measurable_snd))).aestronglyMeasurable
        (fun _ => hG _) z), mult_ae (μ := μ.prod ν) mr.aestronglyMeasurable (fun _ => hG _) z,
    part_ae p c z, mult_ae (μ := μ.prod ν)
      (mc.comp measurable_fst).aestronglyMeasurable (fun _ => hG _) (part p c z)] with q e1 e2 e3 e4
  refine Eq.trans ?_ e4.symm
  rw [e1, e2, e3]
  simp only [Function.comp_apply, block]
  split_ifs with h1
  · rw [h1]; simp
  · simp

include u v in
omit [PseudoMetricSpace Y] [OpensMeasurableSpace Y] [TopologicalSpace.SeparableSpace Y] in
/-- The bound when the others can only be at finitely many places. -/
lemma fibre_bound_simple (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y f, ‖mult (fun x => W (x, y)) 1 (mW.comp measurable_prodMk_right).aestronglyMeasurable
      (fun _ => hW _) (A (mult (fun x => W' (x, y)) 1
        (mW'.comp measurable_prodMk_right).aestronglyMeasurable (fun _ => hW' _) f))‖ ≤ C * ‖f‖)
    (p : SimpleFunc Y Y) (x : Lp ℂ 2 (μ.prod ν)) :
    ‖mult (fun q : X × Y => W (q.1, p q.2)) 1
      (mW.comp (measurable_fst.prodMk (p.measurable.comp measurable_snd))).aestronglyMeasurable
      (fun _ => hW _) ((first u v).lift A (mult (fun q : X × Y => W' (q.1, p q.2)) 1
        (mW'.comp (measurable_fst.prodMk (p.measurable.comp measurable_snd))).aestronglyMeasurable
          (fun _ => hW' _) x))‖ ≤ C * ‖x‖ := by
  refine norm_le_of_blocks p hC fun c => ?_
  rw [part_rounded u v mW hW, part_first u v, part_rounded u v mW' hW', Copies.lift_comp,
    Copies.lift_comp]
  refine (first u v).norm_lift_le hC (fun f => ?_) _
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact h c f

include u v in
/-- **A bound for each place of the others is one for the whole.** -/
theorem fibre_bound (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (cW : ∀ x, Continuous fun y => W (x, y)) (cW' : ∀ x, Continuous fun y => W' (x, y))
    (h : ∀ y f, ‖mult (fun x => W (x, y)) 1 (mW.comp measurable_prodMk_right).aestronglyMeasurable
      (fun _ => hW _) (A (mult (fun x => W' (x, y)) 1
        (mW'.comp measurable_prodMk_right).aestronglyMeasurable (fun _ => hW' _) f))‖ ≤ C * ‖f‖)
    (x : Lp ℂ 2 (μ.prod ν)) : ‖mult W 1 mW.aestronglyMeasurable hW ((first u v).lift A
      (mult W' 1 mW'.aestronglyMeasurable hW' x))‖ ≤ C * ‖x‖ := by
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · have h0 : x = 0 := by
      refine Lp.ext (Eventually.of_forall fun q => (hY.false q.2).elim)
    simp [h0]
  let p : ℕ → SimpleFunc Y Y := SimpleFunc.approxOn id measurable_id univ y₀ (mem_univ _)
  have hp : ∀ y, Tendsto (fun n => p n y) atTop (𝓝 y) := fun y =>
    SimpleFunc.tendsto_approxOn measurable_id (mem_univ _) (by simp)
  have mp : ∀ n, Measurable fun q : X × Y => (q.1, p n q.2) := fun n =>
    measurable_fst.prodMk ((p n).measurable.comp measurable_snd)
  have h1 := tendsto_mult (μ := μ.prod ν) (h := fun n q => W' (q.1, p n q.2)) (h₀ := W')
    (fun n => (mW'.comp (mp n)).aestronglyMeasurable) mW'.aestronglyMeasurable (fun _ _ => hW' _)
    hW' (fun q => ((cW' q.1).tendsto q.2).comp (hp q.2)) x
  have h2 := ((((first u v).lift A).continuous.tendsto _).comp h1)
  have h3 := tendsto_mult (μ := μ.prod ν) (h := fun n q => W (q.1, p n q.2)) (h₀ := W)
    (fun n => (mW.comp (mp n)).aestronglyMeasurable) mW.aestronglyMeasurable (fun _ _ => hW _)
    hW (fun q => ((cW q.1).tendsto q.2).comp (hp q.2))
    ((first u v).lift A (mult W' 1 mW'.aestronglyMeasurable hW' x))
  have h4 : Tendsto (fun n => mult (fun q : X × Y => W (q.1, p n q.2)) 1
      (mW.comp (mp n)).aestronglyMeasurable (fun _ => hW _) ((first u v).lift A
        (mult (fun q : X × Y => W' (q.1, p n q.2)) 1 (mW'.comp (mp n)).aestronglyMeasurable
          (fun _ => hW' _) x))) atTop (𝓝 (mult W 1 mW.aestronglyMeasurable hW
            ((first u v).lift A (mult W' 1 mW'.aestronglyMeasurable hW' x)))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at h2 h3 ⊢
    have h5 := h2.add h3
    rw [add_zero] at h5
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h5
    refine (norm_sub_le_norm_sub_add_norm_sub _ (mult (fun q : X × Y => W (q.1, p n q.2)) 1
      (mW.comp (mp n)).aestronglyMeasurable (fun _ => hW _) ((first u v).lift A
        (mult W' 1 mW'.aestronglyMeasurable hW' x))) _).trans (add_le_add_left ?_ _)
    rw [← map_sub]
    exact (norm_mult_apply_le _ _ _).trans_eq (one_mul _)
  exact le_of_tendsto h4.norm (Eventually.of_forall fun n =>
    fibre_bound_simple u v mW mW' hW hW' A hC h (p n) x)

end Bound

end

end PhyslibQuantumMechanics.Dynamics.PairMotion
