/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.ReferenceFrames.FrameChange
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Positions and momenta in the frame of a quantum particle

## Overview

`frameChange` acts on all square-integrable states. Positions and momenta are defined on fewer of
them. This file takes smooth states that decay rapidly (Schwartz functions of two positions), which
both operators keep and which are dense in the square-integrable states. The positions lie in any
real normed space `E`: the line, the plane or space.

## Key results

* `change`, `change_toLp` : the change of frame on Schwartz functions, and its **agreement with the
  unitary** on `L²`.
* `momentumB_change`, `momentumC_change` : B keeps its momentum, `π_B S = S p_B`, and the laboratory
  recoils, `π_C S = -S (p_A + p_B)`.
* `change_momentumA` : **`S p_A = -(π_B + π_C) S`**, equation 1d of Giacomini, Castro-Ruiz and Brukner,
  arXiv:1712.07207.
* `change_positionA`, `change_positionB` : `S x_A = -q_C S` and `S x_B = (q_B - q_C) S`, equations 1a
  and 1b.
* `position_momentum` : the canonical commutator `x p - p x = iħ`, so these are the usual operators.

## Hypotheses

The states are Schwartz functions. Self-adjointness on the full domains is not treated here.
Agreement with `L²` needs a finite-dimensional `E`.
-/

namespace PhyslibQuantumMechanics.ReferenceFrames

open MeasureTheory SchwartzMap LineDeriv Complex
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- `place` as a continuous linear equivalence. -/
def placeL (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : (E × E) ≃L[ℝ] E × E where
  toFun := place
  invFun := place.symm
  map_add' p q := by ext <;> simp <;> abel
  map_smul' r p := by ext <;> simp [smul_sub]
  left_inv := place.left_inv
  right_inv := place.right_inv
  continuous_toFun := by change Continuous fun p : E × E => (p.2 - p.1, -p.1); fun_prop
  continuous_invFun := by change Continuous fun q : E × E => (-q.2, q.1 - q.2); fun_prop

@[simp] theorem placeL_apply (p : E × E) : placeL E p = (p.2 - p.1, -p.1) := rfl

@[simp] theorem placeL_symm_apply (q : E × E) : (placeL E).symm q = (-q.2, q.1 - q.2) := rfl

/-! ## A. The change of frame on Schwartz functions -/

/-- The change of frame on Schwartz functions: `(S ψ)(b, c) = ψ(-c, b - c)`. -/
noncomputable def change : 𝓢(E × E, F) ≃L[ℂ] 𝓢(E × E, F) :=
  ContinuousLinearEquiv.equivOfInverse (compCLMOfContinuousLinearEquiv ℂ (placeL E).symm)
    (compCLMOfContinuousLinearEquiv ℂ (placeL E))
    (fun ψ => by ext p; simp) (fun ψ => by ext q; simp)

@[simp] theorem change_apply (ψ : 𝓢(E × E, F)) (q : E × E) : change ψ q = ψ (-q.2, q.1 - q.2) := rfl

/-- Round the three frames. -/
theorem change_three (ψ : 𝓢(E × E, F)) : change (change (change ψ)) = ψ := by
  ext q
  simp only [change_apply]
  congr 1
  ext <;> simp; abel

/-- **Agreement with the unitary.** On Schwartz functions `frameChange` is `change`. These functions
are dense in `L²` (`SchwartzMap.denseRange_toLpCLM`), so this determines the unitary. -/
theorem change_toLp [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (ψ : 𝓢(E × E, F)) :
    (change ψ).toLp 2 (μ.prod μ) = frameChange μ (ψ.toLp 2 (μ.prod μ)) := by
  ext1
  filter_upwards [coeFn_toLp (change ψ) 2 (μ.prod μ), frameChange_ae μ (ψ.toLp 2 (μ.prod μ)),
    (measurePreserving_place_symm μ).quasiMeasurePreserving.ae (coeFn_toLp ψ 2 (μ.prod μ))]
    with q h1 h2 h3
  rw [h1, h2, change_apply]
  exact h3.symm

/-! ## B. Momenta -/

/-- The momentum `-iħ ∂` along a direction `m` in the space of both positions. -/
noncomputable def momentum (ħ : ℝ) (m : E × E) : 𝓢(E × E, F) →L[ℂ] 𝓢(E × E, F) :=
  (-(I * ħ)) • lineDerivOpCLM ℂ 𝓢(E × E, F) m

theorem momentum_apply (ħ : ℝ) (m : E × E) (ψ : 𝓢(E × E, F)) :
    momentum ħ m ψ = (-(I * ħ)) • ∂_{m} ψ := rfl

/-- The momentum of the body in the first place along `v`: A for the laboratory, B for A. -/
noncomputable abbrev momentum₁ (ħ : ℝ) (v : E) : 𝓢(E × E, F) →L[ℂ] 𝓢(E × E, F) := momentum ħ (v, 0)

/-- The momentum of the body in the second place along `v`: B for the laboratory, the laboratory
for A. -/
noncomputable abbrev momentum₂ (ħ : ℝ) (v : E) : 𝓢(E × E, F) →L[ℂ] 𝓢(E × E, F) := momentum ħ (0, v)

theorem momentum_add (ħ : ℝ) (m n : E × E) (ψ : 𝓢(E × E, F)) :
    momentum ħ (m + n) ψ = momentum ħ m ψ + momentum ħ n ψ := by
  simp only [momentum_apply, lineDerivOp_left_add, smul_add]

theorem momentum_neg (ħ : ℝ) (m : E × E) (ψ : 𝓢(E × E, F)) :
    momentum ħ (-m) ψ = -momentum ħ m ψ := by
  simp only [momentum_apply, lineDerivOp_left_neg, smul_neg]

/-- The chain rule for the change of frame. -/
theorem momentum_change (ħ : ℝ) (m : E × E) (ψ : 𝓢(E × E, F)) :
    momentum ħ m (change ψ) = change (momentum ħ ((placeL E).symm m) ψ) := by
  rw [momentum_apply, momentum_apply, map_smul]
  congr 1
  exact lineDerivOp_compCLMOfContinuousLinearEquiv (𝕜 := ℂ) m (placeL E).symm ψ

/-- **B keeps its momentum**: `π_B S = S p_B`. -/
theorem momentumB_change (ħ : ℝ) (v : E) (ψ : 𝓢(E × E, F)) :
    momentum₁ ħ v (change ψ) = change (momentum₂ ħ v ψ) := by
  rw [momentum₁, momentum_change]; simp

/-- **The laboratory recoils**: seen from A its momentum is minus the total momentum of A and B,
`π_C S = -S (p_A + p_B)`. -/
theorem momentumC_change (ħ : ℝ) (v : E) (ψ : 𝓢(E × E, F)) :
    momentum₂ ħ v (change ψ) = -change (momentum₁ ħ v ψ + momentum₂ ħ v ψ) := by
  rw [momentum₂, momentum_change, ← momentum_add, ← map_neg, ← momentum_neg]; simp

/-- **The momentum of A**: `S p_A = -(π_B + π_C) S`. -/
theorem change_momentumA (ħ : ℝ) (v : E) (ψ : 𝓢(E × E, F)) :
    change (momentum₁ ħ v ψ) = -(momentum₁ ħ v (change ψ) + momentum₂ ħ v (change ψ)) := by
  rw [momentumB_change, momentumC_change, map_add]; abel

/-! ## C. Positions -/

private theorem growth₁ (ℓ : E →L[ℝ] ℝ) :
    Function.HasTemperateGrowth fun p : E × E => ((ℓ p.1 : ℝ) : ℂ) :=
  (ofRealCLM.comp (ℓ.comp (.fst ℝ E E))).hasTemperateGrowth

private theorem growth₂ (ℓ : E →L[ℝ] ℝ) :
    Function.HasTemperateGrowth fun p : E × E => ((ℓ p.2 : ℝ) : ℂ) :=
  (ofRealCLM.comp (ℓ.comp (.snd ℝ E E))).hasTemperateGrowth

/-- The position operator of the first body, for the coordinate `ℓ`. -/
noncomputable def position₁ (ℓ : E →L[ℝ] ℝ) : 𝓢(E × E, F) →L[ℂ] 𝓢(E × E, F) :=
  smulLeftCLM F fun p : E × E => ((ℓ p.1 : ℝ) : ℂ)

/-- The position operator of the second body, for the coordinate `ℓ`. -/
noncomputable def position₂ (ℓ : E →L[ℝ] ℝ) : 𝓢(E × E, F) →L[ℂ] 𝓢(E × E, F) :=
  smulLeftCLM F fun p : E × E => ((ℓ p.2 : ℝ) : ℂ)

@[simp] theorem position₁_apply (ℓ : E →L[ℝ] ℝ) (ψ : 𝓢(E × E, F)) (p : E × E) :
    position₁ ℓ ψ p = (ℓ p.1 : ℂ) • ψ p :=
  smulLeftCLM_apply_apply (growth₁ ℓ) ψ p

@[simp] theorem position₂_apply (ℓ : E →L[ℝ] ℝ) (ψ : 𝓢(E × E, F)) (p : E × E) :
    position₂ ℓ ψ p = (ℓ p.2 : ℂ) • ψ p :=
  smulLeftCLM_apply_apply (growth₂ ℓ) ψ p

/-- **The position of A**: `S x_A = -q_C S`. -/
theorem change_positionA (ℓ : E →L[ℝ] ℝ) (ψ : 𝓢(E × E, F)) :
    change (position₁ ℓ ψ) = -position₂ ℓ (change ψ) := by
  ext q; simp

/-- **The position of B**: `S x_B = (q_B - q_C) S`. -/
theorem change_positionB (ℓ : E →L[ℝ] ℝ) (ψ : 𝓢(E × E, F)) :
    change (position₂ ℓ ψ) = position₁ ℓ (change ψ) - position₂ ℓ (change ψ) := by
  ext q; simp [sub_smul]

/-- **The canonical commutator** `x p - p x = iħ`, for the first body: along `v` with the
coordinate `ℓ` it is `iħ ℓ(v)`. -/
theorem position_momentum (ħ : ℝ) (ℓ : E →L[ℝ] ℝ) (v : E) (ψ : 𝓢(E × E, F)) :
    position₁ ℓ (momentum₁ ħ v ψ) - momentum₁ ħ v (position₁ ℓ ψ) = (I * ħ * ℓ v) • ψ := by
  ext p
  have hl : HasFDerivAt (fun p : E × E => ((ℓ p.1 : ℝ) : ℂ))
      (ofRealCLM.comp (ℓ.comp (.fst ℝ E E))) p :=
    (ofRealCLM.comp (ℓ.comp (.fst ℝ E E))).hasFDerivAt
  have e : (⇑(position₁ ℓ ψ) : E × E → F) = fun p => ((ℓ p.1 : ℝ) : ℂ) • ψ p :=
    funext fun p => position₁_apply ℓ ψ p
  have hd : ∂_{((v, 0) : E × E)} (position₁ ℓ ψ) p =
      ((ℓ p.1 : ℝ) : ℂ) • ∂_{((v, 0) : E × E)} ψ p + ((ℓ v : ℝ) : ℂ) • ψ p := by
    rw [lineDerivOp_apply_eq_fderiv, lineDerivOp_apply_eq_fderiv, e,
      (hl.fun_smul (ψ.hasFDerivAt p)).fderiv]
    simp
  simp only [momentum₁, momentum_apply, sub_apply, smul_apply, position₁_apply, hd]
  module

end PhyslibQuantumMechanics.ReferenceFrames
