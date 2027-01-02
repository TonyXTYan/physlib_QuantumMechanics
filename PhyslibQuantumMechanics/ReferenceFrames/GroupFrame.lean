/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.ReferenceFrames.MassShell
import Mathlib.MeasureTheory.Group.Prod

/-!
# Quantum reference frames for a group that doesn't commute

## Overview

`FrameChange` treats frames that differ by an element of a commutative group, such as a distance on a
line. Turns in space do not commute, and neither do boosts in different directions. Let A, B and the
laboratory each carry a full frame, an element of a group `G`. If the laboratory sees A at `a` and B at
`b`, then A sees B at `a⁻¹ b` and the laboratory at `a⁻¹`.

## Key results

* `groupPlace`, `groupPlace_three` : the rule, and **three changes in a row give the identity, without
  commutativity**.
* `measurePreserving_groupPlace`, `groupFrameChange`, `groupFrameChange_ae` : **the unitary**.
* `groupFrameChange_three` : round the three frames on states.
* `groupPlace_mul_left` : a change of the laboratory's own frame changes nothing that A sees of B.

## Hypotheses

The measure is s-finite, invariant under multiplication from the left and under `g ↦ g⁻¹`. The invariant
measure of any unimodular group qualifies, such as that of the rotations. The example at the end is a
finite group; the Lorentz group isn't worked out here. The frame is ideal: A carries a whole element of `G`. A particle without spin carries only a velocity, and
that case is not covered here.
-/

namespace PhyslibQuantumMechanics.ReferenceFrames

open MeasureTheory

variable {G : Type*} [Group G]

/-- From the laboratory's frame to that of A: `(a, b) ↦ (a⁻¹ b, a⁻¹)`. -/
def groupPlace : G × G ≃ G × G where
  toFun p := (p.1⁻¹ * p.2, p.1⁻¹)
  invFun q := (q.2⁻¹, q.2⁻¹ * q.1)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp

@[simp] theorem groupPlace_apply (p : G × G) : groupPlace p = (p.1⁻¹ * p.2, p.1⁻¹) := rfl

@[simp] theorem groupPlace_symm_apply (q : G × G) :
    groupPlace.symm q = (q.2⁻¹, q.2⁻¹ * q.1) := rfl

/-- **Round the three frames** C, A, B and back to C. -/
theorem groupPlace_three (p : G × G) : groupPlace (groupPlace (groupPlace p)) = p := by
  ext <;> simp

/-- The way back from A is the same rule with the two bodies exchanged. -/
theorem groupPlace_symm_eq_swap (q : G × G) : groupPlace.symm q = (groupPlace q.swap).swap := by
  ext <;> simp

/-- If the laboratory changes its own frame by `g`, then A sees B as before, and only the laboratory
moves. -/
theorem groupPlace_mul_left (g : G) (p : G × G) :
    groupPlace (g * p.1, g * p.2) = ((groupPlace p).1, (groupPlace p).2 * g⁻¹) := by
  ext <;> simp [mul_assoc]

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

/-- `groupPlace` as a measurable equivalence. -/
def groupPlaceEquiv (G : Type*) [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] :
    G × G ≃ᵐ G × G where
  toEquiv := groupPlace
  measurable_toFun := by
    change Measurable fun p : G × G => (p.1⁻¹ * p.2, p.1⁻¹)
    exact (measurable_fst.inv.mul measurable_snd).prodMk measurable_fst.inv
  measurable_invFun := by
    change Measurable fun q : G × G => (q.2⁻¹, q.2⁻¹ * q.1)
    exact measurable_snd.inv.prodMk (measurable_snd.inv.mul measurable_fst)

variable (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsInvInvariant]

theorem measurePreserving_groupPlace :
    MeasurePreserving (groupPlaceEquiv G) (μ.prod μ) (μ.prod μ) := by
  have h := ((MeasurePreserving.id μ).prod (Measure.measurePreserving_inv μ)).comp
    (Measure.measurePreserving_swap.comp (measurePreserving_prod_inv_mul μ μ))
  exact h

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The change of frame** for a group that need not commute. -/
noncomputable def groupFrameChange : Lp F 2 (μ.prod μ) ≃ₗᵢ[ℂ] Lp F 2 (μ.prod μ) :=
  Relativistic.transport (groupPlaceEquiv G) (measurePreserving_groupPlace μ)

/-- The formula: `(S ψ)(b, c) = ψ(c⁻¹, c⁻¹ b)`. -/
theorem groupFrameChange_ae (ψ : Lp F 2 (μ.prod μ)) :
    groupFrameChange μ ψ =ᵐ[μ.prod μ] fun q => ψ (q.2⁻¹, q.2⁻¹ * q.1) :=
  Relativistic.transport_ae _ (measurePreserving_groupPlace μ) ψ

/-- **Round the three frames**: the state comes back. -/
theorem groupFrameChange_three (ψ : Lp F 2 (μ.prod μ)) :
    groupFrameChange μ (groupFrameChange μ (groupFrameChange μ ψ)) = ψ := by
  have hs := (measurePreserving_groupPlace μ).symm (groupPlaceEquiv G)
  ext1
  filter_upwards [groupFrameChange_ae μ (groupFrameChange μ (groupFrameChange μ ψ)),
    hs.quasiMeasurePreserving.ae (groupFrameChange_ae μ (groupFrameChange μ ψ)),
    (hs.comp hs).quasiMeasurePreserving.ae (groupFrameChange_ae μ ψ)] with q h1 h2 h3
  rw [h1]
  refine h2.trans (h3.trans ?_)
  congr 1
  apply groupPlace.injective; apply groupPlace.injective; apply groupPlace.injective
  rw [groupPlace_three]
  simp [groupPlaceEquiv]

/-- The hypotheses hold for a finite group, commutative or not, with the counting measure. -/
noncomputable example (G : Type*) [Group G] [Finite G] [MeasurableSpace G] [DiscreteMeasurableSpace G] :
    Lp ℂ 2 ((Measure.count : Measure G).prod (Measure.count : Measure G)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((Measure.count : Measure G).prod (Measure.count : Measure G)) :=
  groupFrameChange .count

end PhyslibQuantumMechanics.ReferenceFrames
