/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The change to the frame of a quantum particle

## Overview

A laboratory C sees two particles at the positions `a` and `b`. Seen from the first particle A, the
second is at `b - a` and the laboratory at `-a`. For a quantum state the same rule moves the
amplitude: `(S ψ)(b, c) = ψ(-c, b - c)`. Here `S` is a unitary on the square-integrable functions of
two positions. It is `𝒫 exp(i x_A p_B / ħ)` in equation 2 of Giacomini, Castro-Ruiz and Brukner,
Nature Communications 10, 494 (2019), arXiv:1712.07207.

The positions may lie in any commutative group `G` with an invariant measure: the line, space, a
ring, or a ring of finitely many points. The values lie in any complex normed space `F`, so that
internal states such as spin are carried along unchanged.

## Key results

* `place`, `measurePreserving_place` : the map `(a, b) ↦ (b - a, -a)` is a bijection that keeps the
  measure.
* `frameChange`, `frameChange_ae` : **the unitary `S`** and its formula.
* `frameChange_three` : from C to A, on to B and back to C gives the state back.
* `frameChange_symm` : so one change is undone by two more.
* `exchange_frameChange_exchange` : the way back from A to C follows the same rule, with the
  laboratory in the role of the particle.
* `integral_frameChange`, `separations_kept` : where the probability goes, and **every mean that
  depends only on the three separations is the same in both frames**.

## Hypotheses

The measure `μ` on `G` is s-finite and invariant under translations and under `x ↦ -x`. Lebesgue
measure on the line or in space and the counting measure on a finite group qualify (see the
examples at the end). The frame is ideal: its position is the only property of A that is used.
-/

namespace PhyslibQuantumMechanics.ReferenceFrames

open MeasureTheory
open scoped ENNReal

/-! ## A. Where the positions go -/

section Places
variable {G : Type*} [AddCommGroup G]

/-- From the laboratory's frame to the frame of A. The pair `(a, b)` of the positions of A and B
goes to `(b - a, -a)`, the positions of B and of the laboratory as A sees them. -/
def place : G × G ≃ G × G where
  toFun p := (p.2 - p.1, -p.1)
  invFun q := (-q.2, q.1 - q.2)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp

@[simp] theorem place_apply (p : G × G) : place p = (p.2 - p.1, -p.1) := rfl

@[simp] theorem place_symm_apply (q : G × G) : place.symm q = (-q.2, q.1 - q.2) := rfl

/-- Round the three frames C, A, B and back to C. -/
theorem place_three (p : G × G) : place (place (place p)) = p := by
  ext <;> simp; abel

/-- The way back from A to C is the same rule with the laboratory in the role of A: exchange the
two entries, change the frame and exchange them again. -/
theorem place_symm_eq_swap (q : G × G) : place.symm q = (place q.swap).swap := by
  ext <;> simp

end Places

/-! ## B. The unitary -/

section Unitary
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  (μ : Measure G) [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- `place` as a measurable equivalence. -/
def placeEquiv (G : Type*) [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
    [MeasurableNeg G] : G × G ≃ᵐ G × G where
  toEquiv := place
  measurable_toFun := by
    change Measurable fun p : G × G => (p.2 - p.1, -p.1)
    simp only [sub_eq_add_neg]
    exact (measurable_snd.add measurable_fst.neg).prodMk measurable_fst.neg
  measurable_invFun := by
    change Measurable fun q : G × G => (-q.2, q.1 - q.2)
    simp only [sub_eq_add_neg]
    exact measurable_snd.neg.prodMk (measurable_fst.add measurable_snd.neg)

/-- The change of frame keeps the measure on pairs of positions. -/
theorem measurePreserving_place : MeasurePreserving (place (G := G)) (μ.prod μ) (μ.prod μ) :=
  ((MeasurePreserving.id μ).prod (Measure.measurePreserving_neg μ)).comp
    ((measurePreserving_sub_prod μ μ).comp Measure.measurePreserving_swap)

theorem measurePreserving_place_symm :
    MeasurePreserving (place (G := G)).symm (μ.prod μ) (μ.prod μ) :=
  MeasurePreserving.symm (placeEquiv G) (measurePreserving_place μ)

omit [μ.IsAddLeftInvariant] [μ.IsNegInvariant] [NormedSpace ℂ F] [SFinite μ] [AddCommGroup G]
  [MeasurableAdd₂ G] [MeasurableNeg G] in
private theorem comp_eq_self {f : G × G → G × G} (hf : MeasurePreserving f (μ.prod μ) (μ.prod μ))
    (h : f = id) (ψ : Lp F 2 (μ.prod μ)) : Lp.compMeasurePreserving f hf ψ = ψ := by
  subst h
  exact Lp.compMeasurePreserving_id_apply ψ

/-- **The change of frame.** The unitary from the states of A and B in the laboratory's frame to
the states of B and the laboratory in the frame of A. -/
noncomputable def frameChange : Lp F 2 (μ.prod μ) ≃ₗᵢ[ℂ] Lp F 2 (μ.prod μ) where
  toFun := Lp.compMeasurePreservingₗᵢ ℂ place.symm (measurePreserving_place_symm μ)
  map_add' := map_add _
  map_smul' := map_smul _
  invFun := Lp.compMeasurePreserving place (measurePreserving_place μ)
  left_inv ψ := by
    change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ ψ) = ψ
    rw [← Lp.compMeasurePreserving_comp_apply]
    exact comp_eq_self μ _ (funext place.symm_apply_apply) ψ
  right_inv ψ := by
    change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ ψ) = ψ
    rw [← Lp.compMeasurePreserving_comp_apply]
    exact comp_eq_self μ _ (funext place.apply_symm_apply) ψ
  norm_map' := LinearIsometry.norm_map _

/-- **The formula.** The amplitude for B at `b` and the laboratory at `c`, seen from A, is the
amplitude that the laboratory gives to A at `-c` and B at `b - c`. -/
theorem frameChange_ae (ψ : Lp F 2 (μ.prod μ)) :
    frameChange μ ψ =ᵐ[μ.prod μ] fun q => ψ (-q.2, q.1 - q.2) :=
  Lp.coeFn_compMeasurePreserving ψ (measurePreserving_place_symm μ)

/-- The inverse, from the frame of A to the laboratory's. -/
theorem frameChange_symm_ae (ψ : Lp F 2 (μ.prod μ)) :
    (frameChange μ).symm ψ =ᵐ[μ.prod μ] fun p => ψ (p.2 - p.1, -p.1) :=
  Lp.coeFn_compMeasurePreserving ψ (measurePreserving_place μ)

/-- The same formula for a state that is given by a function. -/
theorem frameChange_toLp {f : G × G → F} (hf : MemLp f 2 (μ.prod μ)) :
    frameChange μ (hf.toLp f) =
      (hf.comp_measurePreserving (measurePreserving_place_symm μ)).toLp (f ∘ place.symm) := rfl

/-- **Round the three frames.** From the laboratory to A, on to B and back to the laboratory gives
the state back. -/
theorem frameChange_three (ψ : Lp F 2 (μ.prod μ)) :
    frameChange μ (frameChange μ (frameChange μ ψ)) = ψ := by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _
    (Lp.compMeasurePreserving _ _ ψ)) = ψ
  rw [← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
  refine comp_eq_self μ _ (funext fun q => ?_) ψ
  ext <;> simp; abel

/-- One change is undone by two more. -/
theorem frameChange_symm (ψ : Lp F 2 (μ.prod μ)) :
    (frameChange μ).symm ψ = frameChange μ (frameChange μ ψ) := by
  rw [LinearIsometryEquiv.symm_apply_eq, frameChange_three]

/-- The exchange of the two bodies. -/
noncomputable def exchange (ψ : Lp F 2 (μ.prod μ)) : Lp F 2 (μ.prod μ) :=
  Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap ψ

/-- **The laboratory is a frame like any other.** From A back to the laboratory the rule is the
same, with the laboratory in the role of the particle. -/
theorem exchange_frameChange_exchange (ψ : Lp F 2 (μ.prod μ)) :
    exchange μ (frameChange μ (exchange μ ψ)) = (frameChange μ).symm ψ := by
  rw [eq_comm, LinearIsometryEquiv.symm_apply_eq, eq_comm]
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _
    (Lp.compMeasurePreserving _ _ ψ))) = ψ
  rw [← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply,
    ← Lp.compMeasurePreserving_comp_apply]
  refine comp_eq_self μ _ (funext fun q => ?_) ψ
  ext <;> simp

/-! ## C. Where the probability goes -/

/-- The mean of `f` in the frame of A is the mean of `f ∘ place` in the laboratory's frame. -/
theorem integral_frameChange (ψ : Lp F 2 (μ.prod μ)) (f : G × G → ℝ) :
    ∫ q, f q * ‖frameChange μ ψ q‖ ^ 2 ∂μ.prod μ = ∫ p, f (place p) * ‖ψ p‖ ^ 2 ∂μ.prod μ := by
  have h := (measurePreserving_place μ).integral_comp (placeEquiv G).measurableEmbedding
    fun q => f q * ‖ψ (place.symm q)‖ ^ 2
  simp only [Equiv.symm_apply_apply] at h
  rw [h]
  refine integral_congr_ae ?_
  filter_upwards [frameChange_ae μ ψ] with q hq
  rw [hq, place_symm_apply]

/-- **Separations do not depend on the frame.** Take anything that depends only on the separations
from A to B, from B to the laboratory and from the laboratory to A. Its mean is the same in both
frames. The laboratory is at 0 in its own frame, and so is A in the frame of A. -/
theorem separations_kept (ψ : Lp F 2 (μ.prod μ)) (f : G → G → G → ℝ) :
    ∫ q, f q.1 (q.2 - q.1) (-q.2) * ‖frameChange μ ψ q‖ ^ 2 ∂μ.prod μ =
      ∫ p, f (p.2 - p.1) (-p.2) p.1 * ‖ψ p‖ ^ 2 ∂μ.prod μ := by
  rw [integral_frameChange μ ψ fun q => f q.1 (q.2 - q.1) (-q.2)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  have h : -p.1 - (p.2 - p.1) = -p.2 := by abel
  simp only [place_apply, neg_neg, h]

end Unitary

/-! ## D. The hypotheses hold on the line, in space and on a ring of points -/

noncomputable example :
    Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  frameChange volume

noncomputable example (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] [NormedAddCommGroup F]
    [NormedSpace ℂ F] : Lp F 2 (μ.prod μ) ≃ₗᵢ[ℂ] Lp F 2 (μ.prod μ) :=
  frameChange μ

noncomputable example (G : Type*) [AddCommGroup G] [Finite G] [MeasurableSpace G]
    [DiscreteMeasurableSpace G] :
    Lp ℂ 2 ((Measure.count : Measure G).prod (Measure.count : Measure G)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((Measure.count : Measure G).prod (Measure.count : Measure G)) :=
  frameChange .count

end PhyslibQuantumMechanics.ReferenceFrames
