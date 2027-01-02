/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.QuantumFields.TwoBodySector

/-!
# Field operators of two species

## Overview

The field `ψ(x) = ∑ u_p(x) a_p` removes a particle at `x`. The `u_p` are the wave functions of the
modes. This file has the boson field `ψ` and the fermion field `χ` of one system.

## Key results

* `boson_commutator`, `fermion_anticommutator` : `[ψ(x), ψ†(y)] = ∑ u_p(x) ū_p(y)` and
  `{χ(x), χ†(y)} = ∑ v_k(x) v̄_k(y)`. For a complete set of modes the sum is the delta function. At
  two different times it is the propagator of one free particle.
* `twoField_pairState` : `⟨0|χ(y) ψ(x)|φ⟩ = ∑ φ(p,k) u_p(x) v_k(y)`, the Schrödinger wave function of
  the two particles.

## Hypotheses

There are finitely many modes. The mode functions are any complex functions on any two sets, so `x`
can be a position, a momentum or a position and a time.
-/

namespace PhyslibQuantumMechanics.QuantumFields

open PhyslibQuantumMechanics.ManyParticles
open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {B F E X Y : Type*} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [Fintype B] [Fintype F]

variable (M : MixedModes B F E)

/-- The boson field `ψ(x) = ∑ u_p(x) b_p`. -/
def bosonField (u : B → X → ℂ) (x : X) : Module.End ℂ E := ∑ p, u p x • M.bose.ann p

/-- Its adjoint `ψ†(x) = ∑ ū_p(x) b†_p`. -/
def bosonFieldCre (u : B → X → ℂ) (x : X) : Module.End ℂ E := ∑ p, conj (u p x) • M.bose.cre p

/-- The fermion field `χ(y) = ∑ v_k(y) c_k`. -/
def fermionField (v : F → Y → ℂ) (y : Y) : Module.End ℂ E := ∑ k, v k y • M.fermi.ann k

/-- Its adjoint `χ†(y) = ∑ v̄_k(y) c†_k`. -/
def fermionFieldCre (v : F → Y → ℂ) (y : Y) : Module.End ℂ E :=
  ∑ k, conj (v k y) • M.fermi.cre k

omit [Fintype F] in
/-- `ψ†(x)` is the adjoint of `ψ(x)`. -/
theorem inner_bosonFieldCre (u : B → X → ℂ) (x : X) (a b : E) :
    ⟪bosonFieldCre M u x a, b⟫_ℂ = ⟪a, bosonField M u x b⟫_ℂ := by
  simp [bosonField, bosonFieldCre, LinearMap.sum_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, M.bose.inner_cre]

omit [Fintype B] in
/-- `χ†(y)` is the adjoint of `χ(y)`. -/
theorem inner_fermionFieldCre (v : F → Y → ℂ) (y : Y) (a b : E) :
    ⟪fermionFieldCre M v y a, b⟫_ℂ = ⟪a, fermionField M v y b⟫_ℂ := by
  simp [fermionField, fermionFieldCre, LinearMap.sum_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, M.fermi.inner_cre]

omit [Fintype F] in
/-- **The commutator of a boson field is a number.** -/
theorem boson_commutator (u : B → X → ℂ) (x y : X) :
    bosonField M u x * bosonFieldCre M u y - bosonFieldCre M u y * bosonField M u x =
      (∑ p, u p x * conj (u p y)) • (1 : Module.End ℂ E) := by
  simp only [bosonField, bosonFieldCre, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
    M.bose.ann_cre, smul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j i => (conj (u i y) * u j x) • (M.bose.cre i * M.bose.ann j))]
  simp [mul_comm, Finset.sum_smul]

omit [Fintype B] in
/-- **The anticommutator of a fermion field is a number.** -/
theorem fermion_anticommutator (v : F → Y → ℂ) (x y : Y) :
    fermionField M v x * fermionFieldCre M v y + fermionFieldCre M v y * fermionField M v x =
      (∑ k, v k x * conj (v k y)) • (1 : Module.End ℂ E) := by
  simp only [fermionField, fermionFieldCre, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
    M.fermi.ann_cre, smul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun j i => (conj (v i y) * v j x) • (M.fermi.cre i * M.fermi.ann j))]
  simp [mul_comm, Finset.sum_smul]

/-- **The wave function of two particles** is the amplitude for both fields to find one. -/
theorem twoField_pairState {Ω : E} (h : IsVacuum M Ω) (u : B → X → ℂ) (v : F → Y → ℂ)
    (φ : B × F → ℂ) (x : X) (y : Y) :
    ⟪Ω, fermionField M v y (bosonField M u x (pairState M Ω φ))⟫_ℂ =
      ∑ a : B × F, φ a * (u a.1 x * v a.2 y) := by
  have key : ∀ a : B × F, fermionField M v y (bosonField M u x
      (M.bose.cre a.1 (M.fermi.cre a.2 Ω))) = (u a.1 x * v a.2 y) • Ω := by
    intro a
    have h1 : bosonField M u x (M.bose.cre a.1 (M.fermi.cre a.2 Ω)) =
        u a.1 x • M.fermi.cre a.2 Ω := by
      simp [bosonField, LinearMap.sum_apply, bose_ann_pair h]
    rw [h1, map_smul, mul_smul]
    congr 1
    simp [fermionField, LinearMap.sum_apply, M.fermi.ann_cre_apply, h.fermi]
  simp only [pairState, map_sum, map_smul, key, inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_self_eq_norm_sq_to_K, h.norm]
  simp

end

end PhyslibQuantumMechanics.QuantumFields
