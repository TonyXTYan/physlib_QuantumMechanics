/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.ManyParticles.Modes
import Mathlib.Tactic.Ring

/-!
# Noise of a beat between two bosonic modes

## Overview

The beat transfers one boson between distinct modes. Symmetrising the two
orders of the transfer and its reverse gives a joint number moment plus
half the sum of the mean populations. Symmetrising each intensity separately
before multiplying adds a further quarter, even on the vacuum.

The identities use the commutation rules on the common operator domain of
`BosonModes`. They apply to correlated states. There is no factorisation of
the joint number moment and no assumption about the dynamics of a detector.

## Key results

* `BosonModes.beat_product` orders the transfer operators before taking a mean.
* `BosonModes.beat_weight` gives the symmetrised weight for a linear expectation.
* `BosonModes.intensity_offset` isolates the additional quarter for a normalised mean.
-/

namespace PhyslibQuantumMechanics.ManyParticles.BosonModes

variable {B E : Type*} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : BosonModes B E) {p q : B}

/-- Transfer one boson from q to p. The reverse transfer is its adjoint. -/
def beat (p q : B) : Module.End ℂ E := M.cre p * M.ann q

/-- Occupation of one mode. -/
def population (p : B) : Module.End ℂ E := M.cre p * M.ann p

/-- Commuting the annihilator past its creator contributes one population. -/
theorem beat_product (h : p ≠ q) :
    M.beat p q * M.beat q p = M.population p * M.population q + M.population p := by
  ext v
  change M.cre p (M.ann q (M.cre q (M.ann p v))) =
    M.cre p (M.ann p (M.cre q (M.ann q v))) + M.cre p (M.ann p v)
  rw [M.ann_cre_apply q q, ite_eq_left rfl, map_add, M.ann_cre_apply p q, ite_eq_right h, add_zero,
    M.ann_ann_apply q p]

/-- The two populations commute on the common domain. -/
theorem population_commute (h : p ≠ q) :
    M.population p * M.population q = M.population q * M.population p := by
  ext v
  change M.cre p (M.ann p (M.cre q (M.ann q v))) = M.cre q (M.ann q (M.cre p (M.ann p v)))
  rw [M.ann_cre_apply p q, ite_eq_right h, add_zero, M.ann_cre_apply q p, ite_eq_right h.symm, add_zero,
    M.ann_ann_apply p q, M.cre_cre_apply p q]

variable (ω : Module.End ℂ E →ₗ[ℂ] ℂ)

/-- Symmetrising the beat and its adjoint retains the joint number moment.
For one empty mode, the other contributes half its occupation. -/
theorem beat_weight (h : p ≠ q) :
    (ω (M.beat p q * M.beat q p) + ω (M.beat q p * M.beat p q)) / 2 =
      ω (M.population p * M.population q) +
        (ω (M.population p) + ω (M.population q)) / 2 := by
  rw [M.beat_product h, M.beat_product h.symm, M.population_commute h.symm, map_add, map_add]
  ring

/-- The mean of the product of the two separately symmetrised intensities
exceeds the symmetrised beat weight by exactly one quarter. -/
theorem intensity_offset (h : p ≠ q) (hω : ω 1 = 1) :
    ω ((M.cre p * M.ann p + M.ann p * M.cre p) *
       (M.cre q * M.ann q + M.ann q * M.cre q)) / 4 =
    (ω (M.beat p q * M.beat q p) + ω (M.beat q p * M.beat p q)) / 2 + 1/4 := by
  rw [M.beat_weight ω h, M.ann_cre p p, ite_eq_left rfl, M.ann_cre q q, ite_eq_left rfl]
  simp only [population, add_mul, mul_add, one_mul, mul_one, map_add, hω]
  ring

end PhyslibQuantumMechanics.ManyParticles.BosonModes
