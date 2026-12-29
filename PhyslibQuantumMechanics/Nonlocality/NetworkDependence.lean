/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.Network

/-!
# How much dependence between two sources can the swapping test tolerate?

Keep the three station responses local but allow the two finite sources
to have a joint law p. Its distance d from the product of its own
marginals is measured in total variation. The two marginal constraints
are essential. Centring each end response at 1/2 costs d/2 in a product
average, rather than the d available for a general bounded observable.

* `product_bound` gives the centred bound.
* `balanced_bound` gives 2 min(|I|, |J|) ≤ 1/2 + d for every such model.

Use the full four-output experiment with the same joint source law for
all settings. No central result is selected. This bound concerns the
unobserved source law, not the distance between measured marginals.
-/

namespace PhyslibQuantumMechanics.Network.Model

open Weights

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Model ι κ) (p : Weights (ι × κ))

/-- The reference sources must be the two marginals of the joint law. -/
def Marginals : Prop :=
  (∀ i, ∑ j, p.mass (i,j) = M.left.mass i) ∧
  (∀ j, ∑ i, p.mass (i,j) = M.right.mass j)

/-- Total variation from the product source weights. -/
def dependence : ℝ :=
  (∑ ij, |p.mass ij - (M.left.product M.right).mass ij|) / 2

theorem product_marginals : M.Marginals (M.left.product M.right) := by
  constructor <;> intro <;> simp only [product, ← Finset.sum_mul, ← Finset.mul_sum,
    total, one_mul, mul_one]

theorem product_zero : M.dependence (M.left.product M.right) = 0 := by
  simp [dependence]

private theorem centred (hp : M.Marginals p) (f : ι → ℝ) (g : κ → ℝ) :
    p.mean (fun ij => (f ij.1 - 1/2) * (g ij.2 - 1/2)) =
      p.mean (fun ij => f ij.1 * g ij.2) - M.left.mean f / 2 - M.right.mean g / 2 + 1/4 := by
  have hf : p.mean (fun ij => f ij.1) = M.left.mean f := by
    simp only [mean, Fintype.sum_prod_type, ← Finset.sum_mul, hp.1]
  have hg : p.mean (fun ij => g ij.2) = M.right.mean g := by
    rw [mean, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [← Finset.sum_mul, hp.2, mean]
  rw [← hf, ← hg, show (1:ℝ)/4 = p.mean (fun _ => 1/4) from (p.mean_const _).symm]
  simp only [mean, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ij _ => by ring

/-- Bound a product expectation by centring both factors. -/
theorem product_bound (hp : M.Marginals p) (f : ι → ℝ) (g : κ → ℝ)
    (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) (hg : ∀ j, g j ∈ Set.Icc (0:ℝ) 1) :
    p.mean (fun ij => f ij.1 * g ij.2) ≤
      M.left.mean f * M.right.mean g + M.dependence p / 2 := by
  let q := M.left.product M.right
  let u := fun ij : ι × κ => (f ij.1 - 1/2) * (g ij.2 - 1/2)
  have hq : q.mean (fun ij => f ij.1 * g ij.2) = M.left.mean f * M.right.mean g := by
    simp only [q, mean, product, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h : p.mean u - q.mean u ≤ M.dependence p / 2 := by
    rw [mean, mean, ← Finset.sum_sub_distrib, dependence, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_le_sum fun ij _ => ?_
    rw [← sub_mul]
    apply (le_abs_self _).trans
    rw [abs_mul]
    have hu : |u ij| ≤ 1/4 := by
      unfold u
      rw [abs_mul]
      have h₁ := hf ij.1
      have h₂ := hg ij.2
      apply le_trans (mul_le_mul (b := 1/2) (d := 1/2) _ _ (abs_nonneg _) (by norm_num))
      · norm_num
      · exact abs_le.mpr ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
      · exact abs_le.mpr ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
    exact (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans_eq (by ring)
  unfold u at h
  rw [centred M p hp, centred M q M.product_marginals, hq] at h
  linarith

/-- The two signed averages still factor conditionally on both hidden
variables even though their joint weights need not factor. -/
theorem coupled_score (k : Bit) :
    score (M.coupled p) k = p.mean fun ij =>
      split (fun x => M.alice x ij.1) k * (M.bob ij.1 ij.2).mean (fun b => sign (middle b k)) *
        split (fun z => M.charlie z ij.2) k := by
  simp only [score, corr, coupled, p.mean_mul, p.mean_sum, corr_fixed, div_eq_mul_inv,
    p.mul_mean, p.mean_add]
  congr 1
  funext ij
  unfold split
  linear_combination -((M.alice 1 ij.1).mean sign *
    (M.bob ij.1 ij.2).mean (fun b => sign (middle b k)) * (M.charlie 1 ij.2).mean sign / 4) *
    sign_sq k

private theorem split_unit (A : Bit → Weights Bit) (k : Bit) :
    |split A k| ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨abs_nonneg _, ?_⟩
  fin_cases k <;> norm_num <;> linarith [split_le A, abs_nonneg (split A 0), abs_nonneg (split A 1)]

/-- One witness component is bounded by the two marginal budgets and
half the allowed dependence. -/
theorem component_bound (hp : M.Marginals p) (k : Bit) :
    |score (M.coupled p) k| ≤
      M.left.mean (fun i => |split (fun x => M.alice x i) k|) *
      M.right.mean (fun j => |split (fun z => M.charlie z j) k|) + M.dependence p / 2 := by
  rw [coupled_score]
  refine (p.abs_mean_le _).trans ((p.mean_mono ?_).trans
    (M.product_bound p hp _ _ (fun _ => split_unit ..) (fun _ => split_unit ..)))
  intro ij
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (abs_nonneg _) ((M.bob ij.1 ij.2).abs_mean_sign _)) (abs_nonneg _)

/-- Test the weaker of the two correlations. This linear bound in
dependence is tight on the symmetric swapping family. -/
theorem balanced_bound (hp : M.Marginals p) :
    2 * min |score (M.coupled p) 0| |score (M.coupled p) 1| ≤ 1/2 + M.dependence p := by
  let a (k : Bit) := M.left.mean fun i => |split (fun x => M.alice x i) k|
  let b (k : Bit) := M.right.mean fun j => |split (fun z => M.charlie z j) k|
  have h (k : Bit) (hs : a k + b k ≤ 1) : 2 * |score (M.coupled p) k| ≤ 1/2 + M.dependence p := by
    have ha : 0 ≤ a k := Finset.sum_nonneg fun i _ => mul_nonneg (M.left.nonneg i) (abs_nonneg _)
    have hb : 0 ≤ b k := Finset.sum_nonneg fun j _ => mul_nonneg (M.right.nonneg j) (abs_nonneg _)
    have h₁ : |score (M.coupled p) k| ≤ a k * b k + M.dependence p / 2 :=
      M.component_bound p hp k
    nlinarith only [h₁, sq_nonneg (a k - b k), pow_le_pow_left₀ (add_nonneg ha hb) hs 2]
  by_cases h₀ : a 0 + b 0 ≤ 1
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 2)).trans (h 0 h₀)
  · have ha : a 0 + a 1 ≤ 1 := split_mean_le M.left M.alice
    have hb : b 0 + b 1 ≤ 1 := split_mean_le M.right M.charlie
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
      (h 1 (by linarith))

end
end PhyslibQuantumMechanics.Network.Model
