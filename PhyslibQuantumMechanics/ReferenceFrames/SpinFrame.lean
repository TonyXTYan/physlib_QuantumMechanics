/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import PhyslibQuantumMechanics.ReferenceFrames.SpinBoost
import PhyslibQuantumMechanics.ReferenceFrames.VelocityFrame

/-!
# What a relativistic particle sees of the spin of another

## Overview

The laboratory sees A and B with the four-velocities `a` and `b`, and B has a spin ½. In the rest frame of A,
B has the velocity `L(a)⁻¹ b`, and its spin is turned by the Wigner rotation of the boost `L(a)⁻¹`. The turn
depends on both velocities. So in a superposition of velocities the spin of B becomes correlated with the
motion.

## Key results

* `turnB`, `turnB_eq_spinWigner` : the turn of the spin of B, a matrix of `SU(2)`.
* `spinFrame`, `spinFrame_ae` : **the unitary to the rest frame of A** for two velocities and one spin.
* `spinFrame_entangled` : **if the laboratory sees the spin of B in one fixed state, independent of all
  velocities, then A does not.** This holds for every spin state and every wave function of the
  velocities that is never zero.

## Hypotheses

Three space dimensions, positive masses. The spin of B is the one in the rest frame of B, reached by the
boost without a turn. The spin of A isn't used: in its own rest frame A keeps it. That A sees the others by
this rule is the definition of the frame.
-/

namespace PhyslibQuantumMechanics.ReferenceFrames.Relativistic

open MeasureTheory Lorentz LorentzGroup Real Matrix MatrixGroups
open Lorentz.Vector (minkowskiProduct minkowskiProduct_toCoord apply_add apply_sub apply_smul)
open scoped Lorentz.Vector
open Lorentz.SL2C (toLorentzGroup toRestrictedLorentzGroup)
open scoped ENNReal

/-! ## A. A rotation that depends on the point -/

section Pointwise
variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem memLp_pointwise {U : X → F →L[ℂ] F} (hU : AEStronglyMeasurable U μ)
    (hn : ∀ x v, ‖U x v‖ = ‖v‖) (ψ : Lp F 2 μ) : MemLp (fun x => U x (ψ x)) 2 μ :=
  (Lp.memLp ψ).congr_norm 
    ((ContinuousLinearMap.id ℂ (F →L[ℂ] F)).aestronglyMeasurable_comp₂ hU (Lp.aestronglyMeasurable ψ))
    (.of_forall fun x => (hn x _).symm)

/-- The unitary on `L²` that turns the value at `x` by `U x`. -/
noncomputable def pointwise (U : X → F ≃ₗᵢ[ℂ] F)
    (hU : AEStronglyMeasurable (fun x => ((U x : F ≃L[ℂ] F) : F →L[ℂ] F)) μ)
    (hV : AEStronglyMeasurable (fun x => (((U x).symm : F ≃L[ℂ] F) : F →L[ℂ] F)) μ) :
    Lp F 2 μ ≃ₗᵢ[ℂ] Lp F 2 μ where
  toFun ψ := (memLp_pointwise hU (fun x v => (U x).norm_map v) ψ).toLp _
  map_add' ψ φ := by
    ext1
    filter_upwards [MemLp.coeFn_toLp (memLp_pointwise hU (fun x v => (U x).norm_map v) (ψ + φ)),
      MemLp.coeFn_toLp (memLp_pointwise hU (fun x v => (U x).norm_map v) ψ),
      MemLp.coeFn_toLp (memLp_pointwise hU (fun x v => (U x).norm_map v) φ), Lp.coeFn_add ψ φ,
      Lp.coeFn_add ((memLp_pointwise hU (fun x v => (U x).norm_map v) ψ).toLp _)
        ((memLp_pointwise hU (fun x v => (U x).norm_map v) φ).toLp _)] with x h1 h2 h3 h4 h5
    rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, map_add]
  map_smul' r ψ := by
    ext1
    filter_upwards [MemLp.coeFn_toLp (memLp_pointwise hU (fun x v => (U x).norm_map v) (r • ψ)),
      MemLp.coeFn_toLp (memLp_pointwise hU (fun x v => (U x).norm_map v) ψ), Lp.coeFn_smul r ψ,
      Lp.coeFn_smul r ((memLp_pointwise hU (fun x v => (U x).norm_map v) ψ).toLp _)] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, map_smul]
  invFun ψ := (memLp_pointwise hV (fun x v => (U x).symm.norm_map v) ψ).toLp _
  left_inv ψ := by
    ext1
    filter_upwards [MemLp.coeFn_toLp (memLp_pointwise hV (fun x v => (U x).symm.norm_map v)
        ((memLp_pointwise hU (fun x v => (U x).norm_map v) ψ).toLp _)),
      MemLp.coeFn_toLp (memLp_pointwise hU (fun x v => (U x).norm_map v) ψ)] with x h1 h2
    rw [h1, h2]
    exact (U x).symm_apply_apply _
  right_inv ψ := by
    ext1
    filter_upwards [MemLp.coeFn_toLp (memLp_pointwise hU (fun x v => (U x).norm_map v)
        ((memLp_pointwise hV (fun x v => (U x).symm.norm_map v) ψ).toLp _)),
      MemLp.coeFn_toLp (memLp_pointwise hV (fun x v => (U x).symm.norm_map v) ψ)] with x h1 h2
    rw [h1, h2]
    exact (U x).apply_symm_apply _
  norm_map' ψ := by
    change ‖(memLp_pointwise hU (fun x v => (U x).norm_map v) ψ).toLp _‖ = ‖ψ‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    exact eLpNorm_congr_norm_ae
      (memLp_pointwise hU (fun x v => (U x).norm_map v) ψ).aestronglyMeasurable
      (Lp.aestronglyMeasurable ψ) (.of_forall fun x => (U x).norm_map _)

theorem pointwise_ae (U : X → F ≃ₗᵢ[ℂ] F)
    (hU : AEStronglyMeasurable (fun x => ((U x : F ≃L[ℂ] F) : F →L[ℂ] F)) μ)
    (hV : AEStronglyMeasurable (fun x => (((U x).symm : F ≃L[ℂ] F) : F →L[ℂ] F)) μ) (ψ : Lp F 2 μ) :
    pointwise U hU hV ψ =ᵐ[μ] fun x => U x (ψ x) :=
  MemLp.coeFn_toLp (memLp_pointwise hU (fun x v => (U x).norm_map v) ψ)

end Pointwise

/-! ## B. The turn of the spin of B -/

/-- The turn of the spin of B, when the laboratory sees A at `a` and B at `b`. -/
noncomputable def turnB (a b : Velocity 3) : SL(2, ℂ) :=
  (spinBoost ((boostTo a)⁻¹ • b))⁻¹ * (spinBoost a)⁻¹ * spinBoost b

/-- **It is the Wigner rotation** of the boost to the rest frame of A. -/
theorem turnB_eq_spinWigner (a b : Velocity 3) : turnB a b = spinWigner (spinBoost a)⁻¹ b := by
  rw [turnB, spinWigner, map_inv, toRestricted_spinBoost]

theorem turnB_unitary (a b : Velocity 3) : (turnB a b).1 ∈ unitaryGroup (Fin 2) ℂ := by
  rw [turnB_eq_spinWigner]; exact spinWigner_unitary _ _

/-- The spin boost to a body at rest is trivial. -/
theorem spinBoost_zero : spinBoost (0 : Velocity 3) = 1 := by
  have r0 : (0 : Velocity 3).1 (Sum.inl 0) = 1 := Velocity.zero_timeComponent
  have r1 (i : Fin 3) : (0 : Velocity 3).1 (Sum.inr i) = 0 := by
    change Lorentz.Vector.basis (Sum.inl 0) (Sum.inr i) = 0
    simp [Lorentz.Vector.basis_apply]
  have hn : √(boostNorm 0) = 2 := by
    rw [boostNorm, r0, show (2 : ℝ) * (1 + 1) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  apply Subtype.ext
  rw [spinBoost_val, hn]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> norm_num [boostMatrix, r0, r1]

/-- If A doesn't move, nothing turns. -/
theorem turnB_zero (b : Velocity 3) : turnB 0 b = 1 := by
  rw [turnB, boostTo_zero, inv_one, one_smul, spinBoost_zero]; group

/-- The state space of a spin ½. -/
abbrev Spin := EuclideanSpace ℂ (Fin 2)

/-- A matrix of `SU(2)` as a unitary on spin states. -/
noncomputable def turnSpin (M : SL(2, ℂ)) (hM : M.1 ∈ unitaryGroup (Fin 2) ℂ) : Spin ≃ₗᵢ[ℂ] Spin where
  toFun := toEuclideanCLM (𝕜 := ℂ) M.1
  map_add' := map_add _
  map_smul' := map_smul _
  invFun := toEuclideanCLM (𝕜 := ℂ) M⁻¹.1
  left_inv v := by
    rw [← mul_apply_eq_comp, ← map_mul, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
      SpecialLinearGroup.coe_one, map_one, one_apply_eq_self]
  right_inv v := by
    rw [← mul_apply_eq_comp, ← map_mul, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
      SpecialLinearGroup.coe_one, map_one, one_apply_eq_self]
  norm_map' v := by
    have h : toEuclideanCLM (𝕜 := ℂ) M.1 ∈ unitary (Spin →L[ℂ] Spin) :=
      Unitary.map_mem (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) hM
    exact (Unitary.linearIsometryEquiv ⟨_, h⟩).norm_map v

@[simp] theorem turnSpin_apply (M : SL(2, ℂ)) (hM : M.1 ∈ unitaryGroup (Fin 2) ℂ) (v : Spin) :
    turnSpin M hM v = toEuclideanCLM (𝕜 := ℂ) M.1 v := rfl

/-! ## C. The unitary -/

theorem continuous_boostMatrix : Continuous boostMatrix := by
  have hc (μ : Fin 1 ⊕ Fin 3) : Continuous fun u : Velocity 3 => u.1 μ := by
    have : Continuous fun x : Lorentz.Vector 3 => x μ := by fun_prop
    exact this.comp continuous_subtype_val
  have hm {f g : Velocity 3 → ℝ} (hf : Continuous f) (hg : Continuous g) :
      Continuous fun u => (⟨f u, g u⟩ : ℂ) := by
    simp only [Complex.mk_eq_add_mul_I]; fun_prop
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact hm ((continuous_const.add (hc _)).sub (hc _)) continuous_const
  · exact hm (hc _).neg (hc _)
  · exact hm (hc _).neg (hc _).neg
  · exact hm ((continuous_const.add (hc _)).add (hc _)) continuous_const

theorem continuous_spinBoost : Continuous fun u : Velocity 3 => (spinBoost u).1 := by
  have hc : Continuous fun u : Velocity 3 => u.1 (Sum.inl 0) := by
    have : Continuous fun x : Lorentz.Vector 3 => x (Sum.inl 0) := by fun_prop
    exact this.comp continuous_subtype_val
  have hN : Continuous boostNorm := continuous_const.mul (continuous_const.add hc)
  have hr : Continuous fun u : Velocity 3 => ((√(boostNorm u) : ℝ) : ℂ)⁻¹ :=
    (Complex.continuous_ofReal.comp hN.sqrt).inv₀ fun u => by
      simpa using (sqrt_pos.2 (boostNorm_pos u)).ne'
  exact hr.smul continuous_boostMatrix

theorem continuous_turnB : Continuous fun p : Velocity 3 × Velocity 3 => (turnB p.1 p.2).1 := by
  simp only [turnB, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv]
  exact ((continuous_spinBoost.comp continuous_boostTo_inv_smul).matrix_adjugate.mul
    (continuous_spinBoost.comp continuous_fst).matrix_adjugate).mul
      (continuous_spinBoost.comp continuous_snd)

/-- The turn of the spin of B in terms of what A sees: B at `q.1` and the laboratory at `q.2`. -/
noncomputable def turnSeen (q : Velocity 3 × Velocity 3) : Spin ≃ₗᵢ[ℂ] Spin :=
  turnSpin (turnB (reverse q.2) ((boostTo q.2)⁻¹ • q.1)) (turnB_unitary _ _)

private theorem continuous_clm {f : Velocity 3 × Velocity 3 → Matrix (Fin 2) (Fin 2) ℂ} (hf : Continuous f) :
    Continuous fun q => (toEuclideanCLM (𝕜 := ℂ) (f q) : Spin →L[ℂ] Spin) :=
  (LinearMap.continuous_of_finiteDimensional
    (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toAlgEquiv.toLinearMap).comp hf

private theorem continuous_turnB_seen : Continuous fun q : Velocity 3 × Velocity 3 =>
    (turnB (reverse q.2) ((boostTo q.2)⁻¹ • q.1)).1 :=
  Continuous.comp (g := fun p : Velocity 3 × Velocity 3 => (turnB p.1 p.2).1)
    (f := fun q : Velocity 3 × Velocity 3 => (reverse q.2, (boostTo q.2)⁻¹ • q.1))
    continuous_turnB continuous_spacePlace_symm

theorem continuous_turnSeen :
    Continuous fun q => ((turnSeen q : Spin ≃L[ℂ] Spin) : Spin →L[ℂ] Spin) :=
  (continuous_clm continuous_turnB_seen).congr fun _ => ContinuousLinearMap.ext fun _ => rfl

theorem continuous_turnSeen_symm :
    Continuous fun q => (((turnSeen q).symm : Spin ≃L[ℂ] Spin) : Spin →L[ℂ] Spin) := by
  have h : Continuous fun q : Velocity 3 × Velocity 3 =>
      ((turnB (reverse q.2) ((boostTo q.2)⁻¹ • q.1))⁻¹).1 := by
    simp only [SpecialLinearGroup.coe_inv]
    exact continuous_turnB_seen.matrix_adjugate
  exact (continuous_clm h).congr fun _ => ContinuousLinearMap.ext fun _ => rfl

/-- **The change to the rest frame of A**, for the velocities of A and B and the spin of B. -/
noncomputable def spinFrame :
    Lp Spin 2 ((velocityMeasure 3).prod (velocityMeasure 3)) ≃ₗᵢ[ℂ]
      Lp Spin 2 ((velocityMeasure 3).prod (velocityMeasure 3)) :=
  spaceFrame.trans (pointwise turnSeen continuous_turnSeen.aestronglyMeasurable
    continuous_turnSeen_symm.aestronglyMeasurable)

/-- **The formula.** The velocities change as without spin, and the spin of B is turned. -/
theorem spinFrame_ae (ψ : Lp Spin 2 ((velocityMeasure 3).prod (velocityMeasure 3))) :
    spinFrame ψ =ᵐ[(velocityMeasure 3).prod (velocityMeasure 3)]
      fun q => turnSeen q (ψ (reverse q.2, (boostTo q.2)⁻¹ • q.1)) := by
  filter_upwards [pointwise_ae turnSeen continuous_turnSeen.aestronglyMeasurable
    continuous_turnSeen_symm.aestronglyMeasurable (spaceFrame ψ), spaceFrame_ae ψ] with q h1 h2
  exact h1.trans (congrArg (turnSeen q) h2)

/-! ## D. The spin becomes correlated with the motion -/

/-- `v₀ w₁ - v₁ w₀`, which is zero exactly when the two spin states are parallel. -/
def cross (v w : Spin) : ℂ := v 0 * w 1 - v 1 * w 0

/-- A velocity from its components. -/
def velocityOf (t x y z : ℝ) (h : t ^ 2 = 1 + x ^ 2 + y ^ 2 + z ^ 2) (ht : 0 < t) : Velocity 3 :=
  ⟨⟨fun μ => match μ with
    | Sum.inl 0 => t
    | Sum.inr 0 => x
    | Sum.inr 1 => y
    | Sum.inr 2 => z⟩, by
    rw [Velocity.mem_iff]
    refine ⟨?_, ht⟩
    rw [minkowskiProduct_toCoord, Fin.sum_univ_three]
    dsimp only
    linarith⟩

/-- What A sees of B, in components. -/
theorem boostTo_inv_smul_apply (a b : Velocity 3) (μ : Fin 1 ⊕ Fin 3) :
    ((boostTo a)⁻¹ • b).1 μ = b.1 μ + 2 * ⟪b.1, a.1⟫ₘ * rest 3 μ -
      (⟪b.1, a.1⟫ₘ + b.1 (Sum.inl 0)) / (1 + a.1 (Sum.inl 0)) * (a.1 μ + rest 3 μ) := by
  have h : ((boostTo a)⁻¹ • b).1 = b.1 + (2 * ⟪b.1, a.1⟫ₘ) • rest 3 -
      (⟪b.1, a.1 + rest 3⟫ₘ / (1 + ⟪a.1, rest 3⟫ₘ)) • (a.1 + rest 3) := by
    change (generalizedBoost 0 a)⁻¹ • b.1 = _
    rw [generalizedBoost_inv, generalizedBoost_apply_expand]
  have h1 (x : Lorentz.Vector 3) : ⟪x, rest 3⟫ₘ = x (Sum.inl 0) := by
    rw [Lorentz.Vector.minkowskiProduct_symm, product_rest]
  rw [h, map_add, h1, h1, apply_sub, apply_add, apply_smul, apply_smul, apply_add]

theorem turnB_val (a b w : Velocity 3) (hw : (boostTo a)⁻¹ • b = w) :
    ∃ r : ℂ, r ≠ 0 ∧ (turnB a b).1 =
      r • ((boostMatrix w).adjugate * (boostMatrix a).adjugate * boostMatrix b) := by
  have hn (u : Velocity 3) : ((√(boostNorm u) : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (by simpa using (sqrt_pos.2 (boostNorm_pos u)).ne')
  refine ⟨_, mul_ne_zero (mul_ne_zero (hn w) (hn a)) (hn b), ?_⟩
  rw [turnB, hw, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
    SpecialLinearGroup.coe_inv, spinBoost_val, spinBoost_val, spinBoost_val, adjugate_smul,
    adjugate_smul, Fintype.card_fin, pow_one, pow_one]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1; ring

theorem cross_turn {a b w : Velocity 3} (hw : (boostTo a)⁻¹ • b = w) {χ : Spin}
    (h : cross χ (toEuclideanCLM (𝕜 := ℂ) (turnB a b).1 χ) = 0) :
    cross χ (toEuclideanCLM (𝕜 := ℂ)
      ((boostMatrix w).adjugate * (boostMatrix a).adjugate * boostMatrix b) χ) = 0 := by
  obtain ⟨r, hr, e⟩ := turnB_val a b w hw
  rw [e, map_smul, _root_.smul_apply] at h
  have h' : r * cross χ (toEuclideanCLM (𝕜 := ℂ)
      ((boostMatrix w).adjugate * (boostMatrix a).adjugate * boostMatrix b) χ) = 0 := by
    rw [← h]; simp only [cross, PiLp.smul_apply, smul_eq_mul]; ring
  exact (mul_eq_zero.1 h').resolve_left hr

/-- **No spin state is left alone by every turn.** -/
theorem eq_zero_of_cross_turn {χ : Spin}
    (h : ∀ a b, cross χ (toEuclideanCLM (𝕜 := ℂ) (turnB a b).1 χ) = 0) : χ = 0 := by
  have hz : cross χ χ = 0 := by simp [cross, mul_comm]
  -- A along the first axis and B along the second: a turn about the third
  have h1 := cross_turn (a := velocityOf (5 / 4) (3 / 4) 0 0 (by norm_num) (by norm_num))
    (b := velocityOf (5 / 4) 0 (3 / 4) 0 (by norm_num) (by norm_num))
    (w := velocityOf (25 / 16) (-(15 / 16)) (3 / 4) 0 (by norm_num) (by norm_num)) (by
      apply Velocity.ext
      apply Lorentz.Vector.ext_of_apply
      intro μ
      rw [boostTo_inv_smul_apply, minkowskiProduct_toCoord, Fin.sum_univ_three, rest_eq]
      rcases μ with μ | μ <;> fin_cases μ <;>
        norm_num [velocityOf, Lorentz.Vector.basis_apply]) (h _ _)
  -- A along the second axis and B along the third: a turn about the first
  have h2 := cross_turn (a := velocityOf (5 / 4) 0 (3 / 4) 0 (by norm_num) (by norm_num))
    (b := velocityOf (5 / 4) 0 0 (3 / 4) (by norm_num) (by norm_num))
    (w := velocityOf (25 / 16) 0 (-(15 / 16)) (3 / 4) (by norm_num) (by norm_num)) (by
      apply Velocity.ext
      apply Lorentz.Vector.ext_of_apply
      intro μ
      rw [boostTo_inv_smul_apply, minkowskiProduct_toCoord, Fin.sum_univ_three, rest_eq]
      rcases μ with μ | μ <;> fin_cases μ <;>
        norm_num [velocityOf, Lorentz.Vector.basis_apply]) (h _ _)
  have e1 : (boostMatrix (velocityOf (25 / 16) (-(15 / 16)) (3 / 4) 0 (by norm_num)
        (by norm_num))).adjugate *
      (boostMatrix (velocityOf (5 / 4) (3 / 4) 0 0 (by norm_num) (by norm_num))).adjugate *
      boostMatrix (velocityOf (5 / 4) 0 (3 / 4) 0 (by norm_num) (by norm_num)) =
      !![⟨81 / 8, -(9 / 8)⟩, 0; 0, ⟨81 / 8, 9 / 8⟩] := by
    simp only [boostMatrix, velocityOf, adjugate_fin_two_of]
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have e2 : (boostMatrix (velocityOf (25 / 16) 0 (-(15 / 16)) (3 / 4) (by norm_num)
        (by norm_num))).adjugate *
      (boostMatrix (velocityOf (5 / 4) 0 (3 / 4) 0 (by norm_num) (by norm_num))).adjugate *
      boostMatrix (velocityOf (5 / 4) 0 0 (3 / 4) (by norm_num) (by norm_num)) =
      !![⟨81 / 8, 0⟩, ⟨0, -(9 / 8)⟩; ⟨0, -(9 / 8)⟩, ⟨81 / 8, 0⟩] := by
    simp only [boostMatrix, velocityOf, adjugate_fin_two_of]
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  rw [e1] at h1
  rw [e2] at h2
  simp only [cross, ofLp_toEuclideanCLM, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Complex.mk_eq_add_mul_I] at h1 h2
  push_cast at h1 h2
  have k1 : χ 0 * χ 1 = 0 := by
    have : (9 / 4 * Complex.I) * (χ 0 * χ 1) = 0 := by linear_combination h1
    exact (mul_eq_zero.1 this).resolve_left (by simp)
  have k2 : χ 0 ^ 2 = χ 1 ^ 2 := by
    have : (-(9 / 8) * Complex.I) * (χ 0 ^ 2 - χ 1 ^ 2) = 0 := by linear_combination h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (by simp))
  ext i
  rcases mul_eq_zero.1 k1 with h0 | h0
  · have h3 : χ 1 = 0 := by rw [h0] at k2; simpa using k2.symm
    fin_cases i <;> simp [h0, h3]
  · have h3 : χ 0 = 0 := by rw [h0] at k2; simpa using k2
    fin_cases i <;> simp [h0, h3]

/-- **The spin of B becomes entangled with the motion.** The laboratory sees the spin of B in the state
`χ` for all velocities. For A there is no such state: no function `g` of the velocities and no spin state
`χ'` give `g ⊗ χ'`. -/
theorem spinFrame_entangled {f : Velocity 3 × Velocity 3 → ℂ}
    (hf : ∀ᵐ p ∂(velocityMeasure 3).prod (velocityMeasure 3), f p ≠ 0) {χ : Spin} (hχ : χ ≠ 0)
    {ψ : Lp Spin 2 ((velocityMeasure 3).prod (velocityMeasure 3))}
    (hψ : ψ =ᵐ[(velocityMeasure 3).prod (velocityMeasure 3)] fun p => f p • χ) :
    ¬ ∃ (g : Velocity 3 × Velocity 3 → ℂ) (χ' : Spin),
      spinFrame ψ =ᵐ[(velocityMeasure 3).prod (velocityMeasure 3)] fun q => g q • χ' := by
  rintro ⟨g, χ', hg⟩
  have hm := ((measurePreserving_spacePlace (d := 3)).symm (spacePlaceEquiv 3)).quasiMeasurePreserving
  have hq : ∀ᵐ q ∂(velocityMeasure 3).prod (velocityMeasure 3),
      ∃ r s : ℂ, r ≠ 0 ∧ r • turnSeen q χ = s • χ' := by
    filter_upwards [spinFrame_ae ψ, hg, hm.ae hψ, hm.ae hf] with q h1 h2 h3 h4
    refine ⟨_, g q, h4, ?_⟩
    rw [← h2, h1, ← map_smul]
    exact congrArg (turnSeen q) h3.symm
  -- the fixed spin state for A isn't zero
  have hχ' : χ' ≠ 0 := by
    rintro rfl
    obtain ⟨q, r, s, hr, h⟩ := hq.exists
    rw [smul_zero, smul_eq_zero] at h
    exact hχ ((turnSeen q).map_eq_zero_iff.1 (h.resolve_left hr))
  -- by continuity every turn takes `χ` to a multiple of it
  have hall (q : Velocity 3 × Velocity 3) : cross χ' (turnSeen q χ) = 0 := by
    have hc : Continuous fun q => cross χ' (turnSeen q χ) := by
      have h := continuous_turnSeen.clm_apply (continuous_const (y := χ))
      have h' (i : Fin 2) : Continuous fun q => turnSeen q χ i :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) i).comp h
      exact (continuous_const.mul (h' 1)).sub (continuous_const.mul (h' 0))
    have hd : Dense {q | cross χ' (turnSeen q χ) = 0} := by
      refine Measure.dense_of_ae (μ := (velocityMeasure 3).prod (velocityMeasure 3)) ?_
      filter_upwards [hq] with q ⟨r, s, hr, h⟩
      have h1 : r * cross χ' (turnSeen q χ) = cross χ' (r • turnSeen q χ) := by
        simp only [cross, PiLp.smul_apply, smul_eq_mul]; ring
      have h2 : cross χ' (s • χ') = 0 := by simp only [cross, PiLp.smul_apply, smul_eq_mul]; ring
      rw [h, h2] at h1
      exact (mul_eq_zero.1 h1).resolve_left hr
    exact (isClosed_eq hc continuous_const).closure_subset_iff.2 subset_rfl (hd q)
  have hpair (a b : Velocity 3) : cross χ' (toEuclideanCLM (𝕜 := ℂ) (turnB a b).1 χ) = 0 := by
    have h := hall (spacePlace (a, b))
    have e : (reverse (spacePlace (a, b)).2, (boostTo (spacePlace (a, b)).2)⁻¹ • (spacePlace (a, b)).1) =
        (a, b) := spacePlace.symm_apply_apply (a, b)
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    dsimp only at e1 e2
    rw [turnSeen, turnSpin_apply, e1, e2] at h
    exact h
  have h0 : cross χ' χ = 0 := by
    have h := hpair 0 0
    rwa [turnB_zero, SpecialLinearGroup.coe_one, map_one, one_apply_eq_self] at h
  refine hχ (eq_zero_of_cross_turn fun a b => ?_)
  have h1 := hpair a b
  generalize toEuclideanCLM (𝕜 := ℂ) (turnB a b).1 χ = v at h1 ⊢
  have h2 : χ' 0 ≠ 0 ∨ χ' 1 ≠ 0 := by
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    exact hχ' (by ext i; fin_cases i <;> simp [hc.1, hc.2])
  simp only [cross] at h0 h1 ⊢
  rcases h2 with h2 | h2
  · refine (mul_eq_zero.1 ?_ : χ' 0 = 0 ∨ _).resolve_left h2
    linear_combination χ 0 * h1 - v 0 * h0
  · refine (mul_eq_zero.1 ?_ : χ' 1 = 0 ∨ _).resolve_left h2
    linear_combination χ 1 * h1 - v 1 * h0

end PhyslibQuantumMechanics.ReferenceFrames.Relativistic
