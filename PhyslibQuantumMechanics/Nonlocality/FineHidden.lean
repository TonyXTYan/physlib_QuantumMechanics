/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.Fine
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Stochastic local responses and Fine's joint law

The hidden state may have any probability distribution. At each state
the two stations sample independently from binary responses depending
only on their own setting. The same hidden law is used at all settings.

* `joint_of_responses` averages products of local responses to construct
  a distribution on all sixteen plans.
* `factorises_iff_local` also proves the converse by choosing the plan
  as the hidden state, so stochastic responses give the same polytope.
* `local_of_means` applies Fine's theorem when the model reproduces just
  the correlations, provided the tables have compatible marginals.
-/

namespace PhyslibQuantumMechanics.Fine

open MeasureTheory

noncomputable section

/-- An output distribution given a local setting and a hidden state. -/
structure Response (Ω : Type*) [MeasurableSpace Ω] where
  /-- Conditional probability of answer a at setting x and state ω. -/
  mass : Bool → Bool → Ω → ℝ
  /-- Measurability in the hidden state. -/
  measurable : ∀ x a, Measurable (mass x a)
  /-- Each output probability is nonnegative. -/
  nonneg : ∀ x a ω, 0 ≤ mass x a ω
  /-- All outputs count. -/
  total : ∀ x ω, ∑ a, mass x a ω = 1

/-- A common setting-independent probability measure and two local
response distributions reproduce every measured pair probability. -/
def Factorises (p : Table) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (A B : Response Ω), ∀ x y a b, p x y a b = ∫ ω, A.mass x a ω * B.mass y b ω ∂μ

variable {p : Table}

section Hidden

variable {Ω : Type*} [MeasurableSpace Ω] (A B : Response Ω)

private def pairWeight (i : Answers) (ω : Ω) : ℝ := A.mass false i.1 ω * A.mass true i.2 ω

private theorem pair_total (ω : Ω) : ∑ i, pairWeight A i ω = 1 := by
  rw [Fintype.sum_prod_type]
  unfold pairWeight
  change ∑ a, ∑ b, A.mass false a ω * A.mass true b ω = 1
  rw [← Fintype.sum_mul_sum, A.total, A.total, one_mul]

private theorem pair_marginal (x a : Bool) (ω : Ω) :
    (∑ i, if answer i x = a then pairWeight A i ω else 0) = A.mass x a ω := by
  have h₀ := A.total false ω
  have h₁ := A.total true ω
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at h₀ h₁ ⊢
  cases x <;> cases a <;> simp [answer, pairWeight, ← mul_add, ← add_mul, h₀, h₁]

private def weight (q : Plan) (ω : Ω) : ℝ := pairWeight A q.1 ω * pairWeight B q.2 ω

private theorem weight_nonneg (q : Plan) (ω : Ω) : 0 ≤ weight A B q ω :=
  mul_nonneg (mul_nonneg (A.nonneg _ _ _) (A.nonneg _ _ _))
    (mul_nonneg (B.nonneg _ _ _) (B.nonneg _ _ _))

private theorem weight_total (ω : Ω) : ∑ q, weight A B q ω = 1 := by
  rw [Fintype.sum_prod_type]
  change ∑ i, ∑ j, pairWeight A i ω * pairWeight B j ω = 1
  rw [← Fintype.sum_mul_sum, pair_total, pair_total, one_mul]

private theorem weight_marginal (x y a b : Bool) (ω : Ω) :
    (∑ q : Plan, if answer q.1 x = a ∧ answer q.2 y = b then weight A B q ω else 0) =
      A.mass x a ω * B.mass y b ω := by
  rw [← pair_marginal A x a ω, ← pair_marginal B y b ω, Fintype.sum_mul_sum,
    Fintype.sum_prod_type (α₁ := Answers)]
  simp only [ite_and, weight, ite_mul, zero_mul]
  simp only [mul_ite, mul_zero]

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

private theorem weight_integrable (q : Plan) : Integrable (weight A B q) μ := by
  have hm : Measurable (weight A B q) :=
    ((A.measurable _ _).mul (A.measurable _ _)).mul
      ((B.measurable _ _).mul (B.measurable _ _))
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all μ fun ω => ?_)
  rw [Real.norm_of_nonneg (weight_nonneg A B q ω), ← weight_total A B ω]
  exact Finset.single_le_sum (fun i _ => weight_nonneg A B i ω) (Finset.mem_univ _)

/-- Any probability space of hidden states with factorised local responses
admits an extension to the four-answer law. The products used for pairs of
incompatible settings are a construction of one such extension. -/
theorem joint_of_responses
    (h : ∀ x y a b, p x y a b = ∫ ω, A.mass x a ω * B.mass y b ω ∂μ) : HasJoint p := by
  refine ⟨fun q => ∫ ω, weight A B q ω ∂μ, fun q => integral_nonneg (weight_nonneg A B q), ?_, ?_⟩
  · rw [← integral_finsetSum _ (fun q _ => weight_integrable A B μ q)]
    simp [weight_total]
  · intro x y a b
    rw [h]
    let f (q : Plan) (ω : Ω) :=
      if answer q.1 x = a ∧ answer q.2 y = b then weight A B q ω else 0
    have hf (q) : Integrable (f q) μ := by
      by_cases hq : answer q.1 x = a ∧ answer q.2 y = b
      · simpa [f, hq] using weight_integrable A B μ q
      · simp [f, hq]
    have he : (fun ω => A.mass x a ω * B.mass y b ω) = fun ω => ∑ q, f q ω :=
      funext fun ω => (weight_marginal A B x y a b ω).symm
    rw [he, integral_finsetSum _ (fun i _ => hf i)]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : answer q.1 x = a ∧ answer q.2 y = b <;> simp [f, hq]

/-- Matching the four correlations by products of bounded local means
already suffices for valid tables with compatible marginals. The extension
may use a different hidden variable from the given one. -/
theorem local_of_means (hv : Valid p) (hn : NoSignalling p) (f g : Bool → Ω → ℝ)
    (mf : ∀ x, AEStronglyMeasurable (f x) μ) (mg : ∀ y, AEStronglyMeasurable (g y) μ)
    (hf : ∀ x ω, |f x ω| ≤ 1) (hg : ∀ y ω, |g y ω| ≤ 1)
    (he : ∀ x y, corr p x y = ∫ ω, f x ω * g y ω ∂μ) : p ∈ localPolytope := by
  refine mem_localPolytope_iff.mpr ⟨hv, hn, fun x y => ?_⟩
  simp only [score, he]
  exact CHSH.abs_chsh_correlations_le_two μ (mf x) (mf (!x)) (mg y) (mg (!y))
    (hf _) (hf _) (hg _) (hg _)

end Hidden

private def prescribed (read : Plan → Answers) : Response Plan where
  mass x a q := if answer (read q) x = a then 1 else 0
  measurable _ _ := measurable_of_finite _
  nonneg := by intros; split <;> norm_num
  total x q := by
    simp only [Fintype.sum_bool]
    cases h : answer (read q) x <;> simp

/-- The distribution on answer plans itself serves as a hidden law. -/
theorem HasJoint.factorises (h : HasJoint p) : Factorises p := by
  obtain ⟨w, hw, ht, he⟩ := h
  let m := PMF.ofFintype (fun q => ENNReal.ofReal (w q)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ => hw q), ht, ENNReal.ofReal_one])
  refine ⟨Plan, inferInstance, m.toMeasure, inferInstance, prescribed Prod.fst,
    prescribed Prod.snd, ?_⟩
  intro x y a b
  rw [he, integral_fintype]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [Measure.real, PMF.toMeasure_apply_singleton m q (measurableSet_singleton q)]
    simp only [m, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw q), prescribed, smul_eq_mul,
      ite_and, ite_mul, zero_mul, one_mul]
    simp only [mul_ite, mul_zero, mul_one]
  · refine Integrable.of_bound (measurable_of_finite _).aestronglyMeasurable 1
      (ae_of_all _ fun q => ?_)
    simp only [prescribed]
    split <;> split <;> simp

/-- Arbitrary stochastic local models and the convex hull of sixteen
deterministic strategies give exactly the same binary tables. -/
theorem factorises_iff_local : Factorises p ↔ p ∈ localPolytope := by
  constructor
  · rintro ⟨Ω, _, μ, _, A, B, h⟩
    exact (joint_of_responses A B μ h).mem_localPolytope
  · intro h
    exact (local_iff_joint.mp h).factorises

end
end PhyslibQuantumMechanics.Fine
