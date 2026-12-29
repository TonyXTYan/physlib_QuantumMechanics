/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.NetworkBilocal
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Reducing measurable independent sources to four response plans per side

Allow arbitrary probability spaces for the two sources and measurable,
possibly stochastic response laws at all three stations. Integrate against
the product measure. For each source, sample a potential answer for each
of its two settings. The resulting two-bit plan reproduces the response
at whichever setting is chosen. The plans remain independent.

Average the central response conditional on these two plans. A pair with
zero weight may be given any central response. The resulting finite
model has deterministic edges and reproduces every cell of the original
table. Conversely every finite model has a realisation on discrete
probability spaces.
-/

namespace PhyslibQuantumMechanics.Network

noncomputable section
open MeasureTheory

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- Measurable stochastic station responses for arbitrary hidden spaces.
The same responses and source laws serve all four pairs of settings. -/
structure Responses (Ω Ξ : Type*) [MeasurableSpace Ω] [MeasurableSpace Ξ] where
  /-- Alice's conditional law at either setting. -/
  alice : Bit → Ω → Weights Bit
  /-- The centre may depend on both hidden variables. -/
  bob : Ω × Ξ → Weights Bits
  /-- Charlie's conditional law at either setting. -/
  charlie : Bit → Ξ → Weights Bit
  /-- Alice's probabilities are measurable in the left variable. -/
  ma : ∀ x a, Measurable fun i => (alice x i).mass a
  /-- Central probabilities are jointly measurable. -/
  mb : ∀ b, Measurable fun ij => (bob ij).mass b
  /-- Charlie's probabilities are measurable in the right variable. -/
  mc : ∀ z c, Measurable fun j => (charlie z j).mass c

namespace Weights

/-- Each elementary probability is at most one. -/
theorem mass_le_one {ι : Type*} [Fintype ι] (w : Weights ι) (i : ι) : w.mass i ≤ 1 :=
  (Finset.single_le_sum (f := w.mass) (fun j _ => w.nonneg j)
    (Finset.mem_univ i)).trans_eq w.total

/-- Assign both potential outcomes by independent sampling conditional
on the source. This is one possible coupling of the two responses. -/
def plans (A : Bit → Weights Bit) : Weights Bits where
  mass p := (A 0).mass p.1 * (A 1).mass p.2
  nonneg p := mul_nonneg ((A 0).nonneg p.1) ((A 1).nonneg p.2)
  total := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, total, mul_one]

/-- A deterministic local response, selecting the entry at the chosen setting. -/
def read (x : Bit) (p : Bits) : Weights Bit where
  mass a := if a = middle p x then 1 else 0
  nonneg a := by split <;> norm_num
  total := by simp

/-- Reading a random plan recovers the original stochastic response. -/
theorem read_plans (A : Bit → Weights Bit) (x a : Bit) :
    ∑ p, (read x p).mass a * (plans A).mass p = (A x).mass a := by
  rw [Fintype.sum_prod_type]
  fin_cases x
  · simp [read, plans, middle, ite_mul, ← Finset.mul_sum, total]
  · rw [Finset.sum_comm]
    simp [read, plans, middle, ite_mul, ← Finset.sum_mul, total]

private lemma mass_integrable {ι : Type*} [Fintype ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (w : Ω → Weights ι) (i : ι) (h : Measurable fun t => (w t).mass i) :
    Integrable (fun t => (w t).mass i) μ := by
  apply Integrable.of_bound h.aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg ((w t).nonneg i)]
    exact (w t).mass_le_one i

/-- Average any measurable finite law over the hidden source. -/
def average {ι : Type*} [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : Ω → Weights ι) (h : ∀ i, Measurable fun t => (w t).mass i) : Weights ι where
  mass i := ∫ t, (w t).mass i ∂μ
  nonneg i := integral_nonneg fun t => (w t).nonneg i
  total := by
    rw [← integral_finsetSum _ (fun i _ => mass_integrable μ w i (h i))]
    simp [total]

/-- Product distribution on two finite sets. -/
def product {ι κ : Type*} [Fintype ι] [Fintype κ] (w : Weights ι) (v : Weights κ) :
    Weights (ι × κ) where
  mass ij := w.mass ij.1 * v.mass ij.2
  nonneg ij := mul_nonneg (w.nonneg ij.1) (v.nonneg ij.2)
  total := by simp only [Fintype.sum_prod_type, ← Finset.mul_sum, total, mul_one]

private def conditional {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : Weights (ι × κ)) (i : ι) (w : Weights κ) : Weights κ :=
  if h : 0 < ∑ j, p.mass (i,j) then
    { mass := fun j => p.mass (i,j) / ∑ k, p.mass (i,k)
      nonneg := fun j => div_nonneg (p.nonneg _) h.le
      total := by rw [← Finset.sum_div, div_self h.ne'] }
  else w

private lemma conditional_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : Weights (ι × κ)) (i : ι) (j : κ) (w : Weights κ) :
    (∑ k, p.mass (i,k)) * (conditional p i w).mass j = p.mass (i,j) := by
  unfold conditional
  split
  next h => exact mul_div_cancel₀ _ h.ne'
  next h =>
    have hz : ∑ k, p.mass (i,k) = 0 :=
      le_antisymm (not_lt.mp h) (Finset.sum_nonneg fun k _ => p.nonneg _)
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => p.nonneg (i,k))).mp hz
    rw [hz, zero_mul, hz' j (Finset.mem_univ _)]

end Weights

namespace Responses
open Weights
variable (D : Responses Ω Ξ) (μ : Measure Ω) (ν : Measure Ξ)

/-- The response probabilities factor conditional on the two independent
variables. The averaging measure is the product of their source laws. -/
def table : Table := fun x z a b c => ∫ ij : Ω × Ξ,
  (D.alice x ij.1).mass a * (D.bob ij).mass b * (D.charlie z ij.2).mass c ∂μ.prod ν

private def pa (i : Ω) := plans fun x => D.alice x i
private def pc (j : Ξ) := plans fun z => D.charlie z j
private def full (ij : Ω × Ξ) := ((D.pa ij.1).product (D.pc ij.2)).product (D.bob ij)

private lemma pa_meas (p : Bits) : Measurable fun i => (D.pa i).mass p :=
  (D.ma 0 p.1).mul (D.ma 1 p.2)

private lemma pc_meas (q : Bits) : Measurable fun j => (D.pc j).mass q :=
  (D.mc 0 q.1).mul (D.mc 1 q.2)

private lemma full_meas (t : (Bits × Bits) × Bits) :
    Measurable fun ij => (D.full ij).mass t :=
  (((D.pa_meas t.1.1).comp measurable_fst).mul
    ((D.pc_meas t.1.2).comp measurable_snd)).mul (D.mb t.2)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private def joint := average (μ.prod ν) D.full D.full_meas
private def left := average μ D.pa D.pa_meas
private def right := average ν D.pc D.pc_meas

private theorem independent_plans (p q : Bits) :
    ∑ b, (D.joint μ ν).mass ((p,q),b) = (D.left μ).mass p * (D.right ν).mass q := by
  change ∑ b, ∫ ij, (D.full ij).mass ((p,q),b) ∂μ.prod ν = _
  rw [← integral_finsetSum _ (fun b _ => mass_integrable (μ.prod ν) D.full _ (D.full_meas _))]
  simp only [full, product, ← Finset.mul_sum, total, mul_one]
  exact integral_prod_mul (μ := μ) (ν := ν) (fun i => (D.pa i).mass p)
    (fun j => (D.pc j).mass q)

private def fallback : Weights Bits := (read 0 (0,0)).product (read 0 (0,0))

/-- At most four hidden values on each edge suffice, with deterministic
edge responses. An unreachable pair of plans uses a fixed fallback at the centre. -/
def reduced : Model Bits Bits where
  left := D.left μ
  right := D.right ν
  alice := read
  charlie := read
  bob p q := conditional (D.joint μ ν) (p,q) fallback

private theorem reduced_entry (p q : Bits) (b : Bits) :
    (D.left μ).mass p * (D.right ν).mass q * ((D.reduced μ ν).bob p q).mass b =
      (D.joint μ ν).mass ((p,q),b) := by
  rw [← D.independent_plans μ ν p q]
  exact conditional_mul _ _ _ _


private def term (x z a : Bit) (b : Bits) (c : Bit) (p q : Bits) (ij : Ω × Ξ) : ℝ :=
  ((read x p).mass a * (read z q).mass c) * (D.full ij).mass ((p,q),b)

private theorem term_integrable (x z a : Bit) (b : Bits) (c : Bit) (p q : Bits) :
    Integrable (D.term x z a b c p q) (μ.prod ν) :=
  (mass_integrable (μ.prod ν) D.full ((p,q),b) (D.full_meas _)).const_mul _

private theorem term_integral (x z a : Bit) (b : Bits) (c : Bit) (p q : Bits) :
    let M := D.reduced μ ν
    M.left.mass p * (M.right.mass q *
      ((M.alice x p).mass a * (M.bob p q).mass b * (M.charlie z q).mass c)) =
      ∫ ij, D.term x z a b c p q ij ∂μ.prod ν := by
  simp only [term, integral_const_mul]
  change (D.left μ).mass p * ((D.right ν).mass q *
      ((read x p).mass a * ((D.reduced μ ν).bob p q).mass b * (read z q).mass c)) =
    _ * (D.joint μ ν).mass ((p,q),b)
  rw [← D.reduced_entry]
  ring

private theorem reconstruct (x z a : Bit) (b : Bits) (c : Bit) (ij : Ω × Ξ) :
    ∑ p, ∑ q, D.term x z a b c p q ij =
      (D.alice x ij.1).mass a * (D.bob ij).mass b * (D.charlie z ij.2).mass c := by
  have h (p q) : D.term x z a b c p q ij =
      (read x p).mass a * (D.pa ij.1).mass p *
      ((read z q).mass c * (D.pc ij.2).mass q) * (D.bob ij).mass b := by
    simp only [term, full, product]
    ring
  simp only [h, ← Finset.sum_mul, ← Finset.mul_sum, pa, pc, read_plans]
  ring

/-- **Exact reduction.** The finite independent model agrees with the
product-measure experiment in *every* entry, even at settings with
vanishing outcome probabilities. -/
theorem reduced_table : (D.reduced μ ν).table = D.table μ ν := by
  funext x z a b c
  simp only [Model.table, mean, Finset.mul_sum, D.term_integral μ ν x z a b c]
  have h (p : Bits) : Integrable (fun ij => ∑ q, D.term x z a b c p q ij) (μ.prod ν) :=
    integrable_finsetSum _ fun q _ => D.term_integrable μ ν _ _ _ _ _ p q
  have hs (p : Bits) : (∑ q, ∫ ij, D.term x z a b c p q ij ∂μ.prod ν) =
      ∫ ij, ∑ q, D.term x z a b c p q ij ∂μ.prod ν :=
    (integral_finsetSum _ (fun q _ => D.term_integrable μ ν x z a b c p q)).symm
  simp only [hs]
  rw [← integral_finsetSum _ (fun p _ => h p)]
  simp only [reconstruct, table]

/-- Any measurable independent-source model belongs to the finite bilocal set. -/
theorem isBilocal : IsBilocal (D.table μ ν) :=
  ⟨Bits, Bits, inferInstance, inferInstance, D.reduced μ ν, D.reduced_table μ ν⟩

/-- The nonlinear bound holds on arbitrary hidden probability spaces. -/
theorem bilocal : witness (D.table μ ν) ≤ 1 := (D.isBilocal μ ν).witness_le

end Responses

namespace Weights
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] (w : Weights ι)

/-- View the finite weights as a sum of point masses. -/
def measure : Measure ι := ∑ i, ENNReal.ofReal (w.mass i) • Measure.dirac i

/-- This atomic measure has total mass one. -/
theorem probability : IsProbabilityMeasure w.measure := by
  constructor
  simp only [measure, sum_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => w.nonneg i), w.total, ENNReal.ofReal_one]

/-- Integration against the point masses agrees with the original mean. -/
theorem integral_measure [MeasurableSingletonClass ι] (f : ι → ℝ) :
    ∫ i, f i ∂w.measure = w.mean f := by
  have h (i : ι) : Integrable f (ENNReal.ofReal (w.mass i) • Measure.dirac i) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [measure, integral_finsetSum_measure (fun i _ => h i), mean]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (w.nonneg _), smul_eq_mul]

end Weights

namespace Model
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace ι] [MeasurableSpace κ]
    [MeasurableSingletonClass ι] [MeasurableSingletonClass κ] (M : Model ι κ)

/-- Finite response laws on the discrete spaces are measurable. -/
def responses : Responses ι κ where
  alice := M.alice
  bob ij := M.bob ij.1 ij.2
  charlie := M.charlie
  ma _ _ := measurable_of_finite _
  mb _ := measurable_of_finite _
  mc _ _ := measurable_of_finite _

/-- **Converse embedding.** Every finite model is a product-measure model. -/
theorem responses_table :
    M.responses.table M.left.measure M.right.measure = M.table := by
  let _ := M.left.probability
  let _ := M.right.probability
  funext x z a b c
  let f (ij : ι × κ) := (M.alice x ij.1).mass a * (M.bob ij.1 ij.2).mass b *
    (M.charlie z ij.2).mass c
  have hi : Integrable f (M.left.measure.prod M.right.measure) := by
    apply Integrable.of_bound (measurable_of_finite f).aestronglyMeasurable 1
    refine Filter.Eventually.of_forall fun ij => ?_
    unfold f
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (mul_nonneg ((M.alice _ _).nonneg _) ((M.bob _ _).nonneg _)) ((M.charlie _ _).nonneg _))]
    have h (a b : ℝ) (ha : a ≤ 1) (h₀ : 0 ≤ b) (h₁ : b ≤ 1) : a * b ≤ 1 :=
      (mul_le_of_le_one_left h₀ ha).trans h₁
    exact h _ _ (h _ _ ((M.alice _ _).mass_le_one _) ((M.bob _ _).nonneg _)
      ((M.bob _ _).mass_le_one _)) ((M.charlie _ _).nonneg _) ((M.charlie _ _).mass_le_one _)
  change ∫ ij, f ij ∂M.left.measure.prod M.right.measure = _
  rw [integral_prod _ hi]
  simp only [Weights.integral_measure]
  rfl

end Model

/-- Product-measure realisation with arbitrary measurable hidden spaces. -/
def HasSources (P : Table) : Prop :=
  ∃ (Ω Ξ : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Ξ) (μ : Measure Ω)
    (ν : Measure Ξ) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
    (D : Responses Ω Ξ), D.table μ ν = P

/-- For this experiment arbitrary measurable independent sources generate
exactly the same tables as finite independent sources. -/
theorem hasSources_iff (P : Table) : HasSources P ↔ IsBilocal P := by
  constructor
  · rintro ⟨Ω, Ξ, _, _, μ, ν, _, _, D, rfl⟩
    exact D.isBilocal μ ν
  · rintro ⟨ι, κ, _, _, M, rfl⟩
    let _ : MeasurableSpace ι := ⊤
    let _ : MeasurableSpace κ := ⊤
    let _ : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
    let _ : MeasurableSingletonClass κ := ⟨fun _ => trivial⟩
    exact ⟨ι, κ, inferInstance, inferInstance, M.left.measure, M.right.measure,
      M.left.probability, M.right.probability, M.responses, M.responses_table⟩

/-- A table is bilocal exactly when a model with four plans at each source,
deterministic edge responses and a joint stochastic central response fits it. -/
theorem four_plans_iff (P : Table) :
    HasSources P ↔ ∃ M : Model Bits Bits, M.alice = Weights.read ∧
      M.charlie = Weights.read ∧ M.table = P := by
  constructor
  · rintro ⟨Ω, Ξ, _, _, μ, ν, _, _, D, rfl⟩
    exact ⟨D.reduced μ ν, rfl, rfl, D.reduced_table μ ν⟩
  · rintro ⟨M, _, _, h⟩
    exact (hasSources_iff _).mpr ⟨Bits, Bits, inferInstance, inferInstance, M, h⟩

end
end PhyslibQuantumMechanics.Network
