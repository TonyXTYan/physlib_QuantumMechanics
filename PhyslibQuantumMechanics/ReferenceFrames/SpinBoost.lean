/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Physlib.Relativity.SL2C.Cover
import PhyslibQuantumMechanics.ReferenceFrames.WignerRotation

/-!
# Boosts and Wigner rotations of a spin ½

## Overview

A spin ½ turns under the matrices of `SL(2, ℂ)`, of which Physlib's `toLorentzGroup` is the map to Lorentz
transformations. The boost without a turn that takes a body at rest to the four-velocity `u` is the
positive matrix `(1 + u⁰ - u·σ) / √(2 (1 + u⁰))`, in the signs of Physlib. Its Wigner rotation is a matrix
of `SU(2)`, which acts on the spin in the rest frame of the body.

## Key results

* `spinBoost`, `toLorentzGroup_spinBoost` : **the spin boost, and that it covers `boostTo`.**
* `spinWigner`, `spinWigner_unitary` : **the Wigner rotation of a spin ½ is unitary.**
* `toLorentzGroup_spinWigner` : it covers the Wigner rotation in space.
* `spinWigner_mul` : the rule for two transformations in a row.

## Hypotheses

Three space dimensions, units with `c = 1`, and positive mass. The overall sign of a spin-½ rotation is
fixed here by the choice of `spinBoost`.
-/

namespace PhyslibQuantumMechanics.ReferenceFrames.Relativistic

open Lorentz LorentzGroup Real Matrix MatrixGroups PauliMatrix
open Lorentz.Vector (minkowskiProduct minkowskiProduct_toCoord)
open scoped Lorentz.Vector
open Lorentz.SL2C (toLorentzGroup toRestrictedLorentzGroup)

/-- The matrix of a spin boost before it is normalised. -/
noncomputable def boostMatrix (u : Velocity 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨1 + u.1 (Sum.inl 0) - u.1 (Sum.inr 2), 0⟩, ⟨-u.1 (Sum.inr 0), u.1 (Sum.inr 1)⟩;
    ⟨-u.1 (Sum.inr 0), -u.1 (Sum.inr 1)⟩, ⟨1 + u.1 (Sum.inl 0) + u.1 (Sum.inr 2), 0⟩]

/-- The normalisation `2 (1 + u⁰)`, which is the determinant. -/
noncomputable def boostNorm (u : Velocity 3) : ℝ := 2 * (1 + u.1 (Sum.inl 0))

theorem boostNorm_pos (u : Velocity 3) : 0 < boostNorm u := by
  have h : 0 < u.1 (Sum.inl 0) := Velocity.timeComponent_pos u
  unfold boostNorm; linarith

theorem shell_eq (u : Velocity 3) : u.1 (Sum.inl 0) ^ 2 =
    1 + u.1 (Sum.inr 0) ^ 2 + u.1 (Sum.inr 1) ^ 2 + u.1 (Sum.inr 2) ^ 2 := by
  have h := Velocity.minkowskiProduct_self_eq_one u
  rw [minkowskiProduct_toCoord, Fin.sum_univ_three] at h
  linarith

theorem det_boostMatrix (u : Velocity 3) : (boostMatrix u).det = (boostNorm u : ℂ) := by
  have h := shell_eq u
  rw [boostMatrix, det_fin_two_of]
  apply Complex.ext <;> simp [boostNorm]
  · linarith
  · ring

/-- **The spin boost**. -/
noncomputable def spinBoost (u : Velocity 3) : SL(2, ℂ) :=
  ⟨((√(boostNorm u))⁻¹ : ℂ) • boostMatrix u, by
    have h : ((√(boostNorm u) : ℝ) : ℂ) ^ 2 = boostNorm u := by
      rw [← Complex.ofReal_pow, sq_sqrt (boostNorm_pos u).le]
    have h0 : (boostNorm u : ℂ) ≠ 0 := by exact_mod_cast (boostNorm_pos u).ne'
    rw [det_smul, det_boostMatrix, Fintype.card_fin, inv_pow, h, inv_mul_cancel₀ h0]⟩

theorem spinBoost_val (u : Velocity 3) :
    (spinBoost u).1 = ((√(boostNorm u))⁻¹ : ℂ) • boostMatrix u := rfl

/-- The spin boost is a Hermitian matrix. -/
theorem spinBoost_hermitian (u : Velocity 3) : (spinBoost u).1ᴴ = (spinBoost u).1 := by
  rw [spinBoost_val, conjTranspose_smul]
  congr 1
  · simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [boostMatrix, Complex.ext_iff]

set_option maxHeartbeats 800000 in
-- sixteen matrix entries, each with a real and an imaginary part
/-- **The spin boost covers the boost of velocities.** -/
theorem toLorentzGroup_spinBoost (u : Velocity 3) : toLorentzGroup (spinBoost u) = (boostTo u).1 := by
  have hN := boostNorm_pos u
  have hu := shell_eq u
  have hp : (1 : ℝ) + u.1 (Sum.inl 0) ≠ 0 := by unfold boostNorm at hN; linarith
  have h2 : (((√(boostNorm u))⁻¹ : ℂ)) * ((√(boostNorm u))⁻¹ : ℂ) = ((boostNorm u)⁻¹ : ℝ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, mul_self_sqrt hN.le, Complex.ofReal_inv]
  apply Subtype.ext
  ext μ ν
  apply Complex.ofReal_injective
  rw [SL2C.toLorentzGroup_eq_trace, spinBoost_hermitian, spinBoost_val, smul_mul_assoc,
    mul_smul_comm, smul_mul_assoc, smul_smul, h2, trace_pauliSelfAdjoint'_mul_apply]
  change _ = (((generalizedBoost 0 u).1 μ ν : ℝ) : ℂ)
  rw [generalizedBoost_apply_eq_toCoord]
  have hr : ⟪(0 : Velocity 3).1, u.1⟫ₘ = u.1 (Sum.inl 0) := product_rest u.1
  rw [hr]
  have r0 : (0 : Velocity 3).1 (Sum.inl 0) = 1 := Velocity.zero_timeComponent
  have r1 (i : Fin 3) : (0 : Velocity 3).1 (Sum.inr i) = 0 := by
    change Lorentz.Vector.basis (Sum.inl 0) (Sum.inr i) = 0
    simp [Lorentz.Vector.basis_apply]
  have hn : boostNorm u = 2 * (1 + u.1 (Sum.inl 0)) := rfl
  rw [hn]
  simp only [boostMatrix]
  generalize ht : u.1 (Sum.inl 0) = t at *
  generalize hx : u.1 (Sum.inr 0) = x at *
  generalize hy : u.1 (Sum.inr 1) = y at *
  generalize hz : u.1 (Sum.inr 2) = z at *
  have hq : Complex.normSq (1 + (t : ℂ)) = (1 + t) ^ 2 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.normSq_ofReal]; ring
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, r0, r1, ht, hx, hy, hz, minkowskiMatrix.inl_0_inl_0,
      minkowskiMatrix.inr_i_inr_i, Matrix.one_apply, pauliSelfAdjoint', pauliMatrix] <;>
    apply Complex.ext <;>
    simp only [Complex.ofReal_re, Complex.ofReal_im] <;>
    simp [hq] <;>
    field_simp <;>
    grind

theorem toRestricted_spinBoost (u : Velocity 3) : toRestrictedLorentzGroup (spinBoost u) = boostTo u :=
  Subtype.ext (toLorentzGroup_spinBoost u)

/-- **The Wigner rotation of a spin ½** under `M` for a body of velocity `u`. -/
noncomputable def spinWigner (M : SL(2, ℂ)) (u : Velocity 3) : SL(2, ℂ) :=
  (spinBoost (toRestrictedLorentzGroup M • u))⁻¹ * M * spinBoost u

/-- It covers the Wigner rotation in space. -/
theorem toRestricted_spinWigner (M : SL(2, ℂ)) (u : Velocity 3) :
    toRestrictedLorentzGroup (spinWigner M u) = wigner (toRestrictedLorentzGroup M) u := by
  simp only [spinWigner, map_mul, map_inv, toRestricted_spinBoost, wigner]

theorem spinWigner_mul (M N : SL(2, ℂ)) (u : Velocity 3) :
    spinWigner (M * N) u = spinWigner M (toRestrictedLorentzGroup N • u) * spinWigner N u := by
  simp only [spinWigner, map_mul, mul_smul]; group

/-- A matrix that leaves a body at rest is unitary. -/
theorem unitary_of_smul_zero (M : SL(2, ℂ))
    (h : toRestrictedLorentzGroup M • (0 : Velocity 3) = 0) : M.1 ∈ unitaryGroup (Fin 2) ℂ := by
  have h1 : ∀ j, (toLorentzGroup M).1 j (Sum.inl 0) = Lorentz.Vector.basis (Sum.inl 0) j := by
    intro j
    rw [← toVector_apply]
    exact congrArg (fun v : Velocity 3 => v.1 j) h
  have h2 := congrArg Subtype.val (SL2C.toSelfAdjointMap_basis (M := M) (Sum.inl 0))
  simp only [h1, SL2C.toSelfAdjointMap_apply_coe] at h2
  have h3 : pauliMatrix (Sum.inl 0) = 1 := rfl
  rw [mem_unitaryGroup_iff]
  simpa [h3, Lorentz.Vector.basis_apply, PauliMatrix.pauliBasis', pauliSelfAdjoint', star_eq_conjTranspose]
    using h2

/-- **It is unitary.** -/
theorem spinWigner_unitary (M : SL(2, ℂ)) (u : Velocity 3) :
    (spinWigner M u).1 ∈ unitaryGroup (Fin 2) ℂ :=
  unitary_of_smul_zero _ (by rw [toRestricted_spinWigner, wigner_smul_zero])

end PhyslibQuantumMechanics.ReferenceFrames.Relativistic
