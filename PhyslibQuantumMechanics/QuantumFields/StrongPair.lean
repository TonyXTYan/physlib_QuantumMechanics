/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.StrongForce
import PhyslibQuantumMechanics.Dynamics.StrongCopies
import PhyslibQuantumMechanics.QuantumFields.FieldScattering

/-!
# A boson and a fermion with a force of any strength

## Overview

`FieldScattering` shows that a boson and a fermion fly apart freely when the force between them is
weak. A strong force can also bind them. This file covers both: every state of the two is a part
where they stay bound and a part where they fly apart freely, and two that come in freely go out
freely. The centre of mass moves on its own in all of it. The result holds in the field theory of
the two species.

## Key results

* `pairCollision` : two particles with a potential of any strength between them, `pairForce_ae`.
* `pair_scattering` : **what comes in as two free particles goes out as two free particles.**
* `pair_exists_add` : **every state is a bound pair and two particles that fly apart.**
* `evolve_boundPair` : a bound pair moves as one free particle.
* `field_scattering`, `field_exists_add` : **the same in the field theory**, where each motion
  solves
  the Schrödinger equation of the field.

## Hypotheses

The potential between the two is measurable and at most `c/(1 + r²)` for some `c > 0`, however
large. Any dimension except zero, and two positive rates `τ = 2π²ħ/m`. For the field, also those of
`FieldScattering`: a vacuum, finitely many modes filled in each state of `E`, and a finite kinetic
energy for each mode, which `exists_kinetic_model` meets. A potential that is infinite at short
distance isn't covered, and states with more than two particles aren't treated here.
-/

namespace PhyslibQuantumMechanics.QuantumFields.StrongPair

open Filter MeasureTheory Set Complex UniformSpace
open PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Dynamics.FreeWaves
open PhyslibQuantumMechanics.Dynamics.PairMotion PhyslibQuantumMechanics.Dynamics.Copies
open PhyslibQuantumMechanics.Dynamics.OutgoingWaves PhyslibQuantumMechanics.ManyParticles
open PhyslibQuantumMechanics.QuantumFields.PairScattering
open scoped InnerProductSpace Topology ComplexConjugate

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

variable {B F : Type*} [Countable F] (u : HilbertBasis B ℂ (Wave V)) (v : HilbertBasis F ℂ (Wave V))
  {U : V → ℝ} (mU : Measurable U) {c : ℝ} (hc : 0 < c) (hU : ∀ x, |U x| ≤ c * near x)

/-! ### The two particles -/

/-- **Two particles with the potential `U` between them**, over `ħ`. -/
def pairCollision (τ₁ τ₂ : ℝ) : Collision (Pair V) :=
  Collision.ofForce (pairFree u v τ₁ τ₂) (pairFree_add u v τ₁ τ₂) (continuous_pairFree u v τ₁ τ₂)
    (apart (Complex.measurable_ofReal.comp mU) (StrongForce.norm_potential_le hc hU))
    (inner_mult _ _ fun _ => Complex.conj_ofReal _) hc (norm_mult_apply_le _ _)

omit [Nontrivial V] in
lemma pairCollision_free (τ₁ τ₂ t : ℝ) :
    (pairCollision u v mU hc hU τ₁ τ₂).free t = pairFree u v τ₁ τ₂ t := rfl

omit [Nontrivial V] in
lemma pairCollision_force (τ₁ τ₂ : ℝ) (x : Pair V) : (pairCollision u v mU hc hU τ₁ τ₂).force x =
    apart (Complex.measurable_ofReal.comp mU) (StrongForce.norm_potential_le hc hU) x :=
  Collision.ofForce_force _ _ _ _ _ _ _ x

omit [Nontrivial V] in
/-- The force multiplies the wave function by the potential at the distance of the particles. -/
theorem pairForce_ae (τ₁ τ₂ : ℝ) (x : Pair V) : (pairCollision u v mU hc hU τ₁ τ₂).force x
    =ᵐ[both V] fun q => (U (q.1 - q.2) : ℂ) * x q := by
  rw [pairCollision_force]
  exact apart_ae _ _ x

section Copies

variable {τ₁ τ₂ : ℝ} (h : 0 < τ₁ + τ₂)

omit [Nontrivial V] in
lemma free_copy (t : ℝ) (x : Pair V) : (pairCollision u v mU hc hU τ₁ τ₂).free t x =
    centreFree u v h t ((byRelative u v h).lift
      (asMap ((StrongForce.collision mU hc hU (τ₁ + τ₂)).free t)) x) := by
  rw [pairCollision_free, StrongForce.collision_free]
  exact pairFree_eq u v h t x

omit [Nontrivial V] in
lemma force_copy (x : Pair V) : (pairCollision u v mU hc hU τ₁ τ₂).force x =
    (byRelative u v h).lift (StrongForce.collision mU hc hU (τ₁ + τ₂)).force x := by
  have h1 : (StrongForce.collision mU hc hU (τ₁ + τ₂)).force =
      onWave (Complex.measurable_ofReal.comp mU) (StrongForce.norm_potential_le hc hU) :=
    ContinuousLinearMap.ext fun f => Collision.ofForce_force _ _ _ _ _ _ _ f
  rw [pairCollision_force, h1, apart_eq u v h]

/-- **Two particles with a force of any strength: what comes in freely goes out freely.** The map
from the state before to the state after is that of the relative motion alone. -/
theorem pair_scattering : ∃ S : Wave V ≃ₗᵢ[ℂ] Wave V,
    (∀ χ φ, (StrongForce.collision mU hc hU (τ₁ + τ₂)).IsMotion χ →
      (Tendsto χ atBot (𝓝 φ) ↔ Tendsto χ atTop (𝓝 (S φ)))) ∧
    ∀ φ : Pair V, ∃ χ, (pairCollision u v mU hc hU τ₁ τ₂).IsMotion χ ∧ Tendsto χ atBot (𝓝 φ) ∧
      Tendsto χ atTop (𝓝 ((byRelative u v h).lift (asMap S) φ)) := by
  obtain ⟨S, -, hS⟩ := StrongForce.exists_scattering mU hc hU h
  exact ⟨S, hS, Strong.exists_scattering (byRelative u v h) (centreFree_lift u v h)
    (free_copy u v mU hc hU h) (force_copy u v mU hc hU h)
    (StrongForce.isSplit_collision mU hc hU h) hS⟩

/-- **The bound pairs**: the relative motion is bound, and the centre of mass is in any state. -/
def boundPairs : Submodule ℂ (Pair V) :=
  Strong.boundPart (StrongForce.collision mU hc hU (τ₁ + τ₂)) (byRelative u v h)

/-- **Every state of two particles is a bound pair and two particles that fly apart freely**, at
right angles to each other. -/
theorem pair_exists_add (x : Pair V) : ∃ b y φ φ', x = b + y ∧ b ∈ boundPairs u v mU hc hU h ∧
    ⟪b, y⟫_ℂ = 0 ∧ Tendsto ((pairCollision u v mU hc hU τ₁ τ₂).path y) atBot (𝓝 φ) ∧
      Tendsto ((pairCollision u v mU hc hU τ₁ τ₂).path y) atTop (𝓝 φ') :=
  Strong.exists_add (byRelative u v h) (centreFree_lift u v h) (free_copy u v mU hc hU h)
    (force_copy u v mU hc hU h) (StrongForce.isSplit_collision mU hc hU h) x

omit [Nontrivial V] in
/-- **A bound pair moves as one free particle.** The bound state `w` only turns its phase, and the
centre of mass moves freely. -/
theorem evolve_boundPair {w : Wave V} {E : ℝ}
    (hw : ∀ t, (StrongForce.collision mU hc hU (τ₁ + τ₂)).evolve t w = cexp (-(E * t : ℝ) * I) • w)
    (n : F) (t : ℝ) : (pairCollision u v mU hc hU τ₁ τ₂).evolve t ((byRelative u v h).J n w) =
      cexp (-(E * t : ℝ) * I) • centreFree u v h t ((byRelative u v h).J n w) :=
  Strong.evolve_bound (byRelative u v h) (centreFree_lift u v h) (free_copy u v mU hc hU h)
    (force_copy u v mU hc hU h) hw n t

end Copies

/-! ### The field -/

variable {E : Type*} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : MixedModes B F E) {Ω : E} (h : IsVacuum M Ω)
  (hB : ∀ x, {n | M.bose.ann n x ≠ 0}.Finite) (hF : ∀ x, {n | M.fermi.ann n x ≠ 0}.Finite)

/-- The wave function `Φ` of a boson and a fermion solves the Schrödinger equation of the field,
tested against every state of `E`. `S` and `T` are the kinetic energies of the modes. -/
def SolvesField (S : B → Wave V) (T : F → Wave V) (τ₁ τ₂ : ℝ) (Φ : ℝ → Pair V) : Prop :=
  ∀ t (w : E), HasDerivAt (fun s => ⟪(w : Completion E), fieldState u v M h (Φ s)⟫_ℂ)
    (-I * ⟪fieldHamiltonian M (positionPairs u v) hB hF S T
      (fun a => (pairCollision u v mU hc hU τ₁ τ₂).force (product (u a.1) (v a.2))) w,
        fieldState u v M h (Φ t)⟫_ℂ) t

variable {τ₁ τ₂ : ℝ} (h₁ : 0 < τ₁) (h₂ : 0 < τ₂) {S : B → Wave V} {T : F → Wave V}
  (hS : ∀ n, IsKinetic τ₁ (u n) (S n)) (hT : ∀ n, IsKinetic τ₂ (v n) (T n))

include h₁ h₂ hS hT

omit [Nontrivial V] in
/-- Every motion of the two particles solves the field equation. -/
theorem solvesField {χ : ℝ → Pair V} (hχ : (pairCollision u v mU hc hU τ₁ τ₂).IsMotion χ) :
    SolvesField u v mU hc hU M h hB hF S T τ₁ τ₂ (state u v τ₁ τ₂ χ) := fun t => by
  have h5 := (schrodinger_iff M (positionPairs u v) hB hF h S T
    (fun a => (pairCollision u v mU hc hU τ₁ τ₂).force (product (u a.1) (v a.2))) 1
    (state u v τ₁ τ₂ χ) t).2 fun a => by
      have h6 := hasDerivAt_state_of_free u v h₁.ne' h₂.ne' (hS a.1) (hT a.2)
        (C := pairCollision u v mU hc hU τ₁ τ₂) rfl hχ t
      change HasDerivAt (fun s => ⟪productBasis u v a, _⟫_ℂ) _ t
      rw [productBasis_apply]
      refine h6.congr_deriv ?_
      rw [Complex.ofReal_one, div_one]
      rfl
  simp only [Complex.ofReal_one, div_one] at h5
  exact h5

omit h₁ h₂ hS hT [Nontrivial V] in
lemma tendsto_field {χ : ℝ → Pair V} {l : Filter ℝ} {η : Pair V} (hη : Tendsto χ l (𝓝 η)) :
    Tendsto (fun t => ‖fieldState u v M h (state u v τ₁ τ₂ χ t) -
      fieldState u v M h (pairFree u v τ₁ τ₂ t η)‖) l (𝓝 0) := by
  refine (tendsto_iff_norm_sub_tendsto_zero.1 hη).congr fun t => ?_
  rw [fieldState, fieldState, ← map_sub, LinearIsometry.norm_map, state, ← map_sub,
    LinearIsometryEquiv.norm_map]

/-- **In the field theory a boson and a fermion that come in freely go out freely, whatever the
strength of the force between them.** For every free pair `φ` there is a solution `Φ` of the
Schrödinger equation of the field that is the free pair `φ` long before the collision, and long
after it the free pair with the relative motion changed by `A`. -/
theorem field_scattering : ∃ A : Wave V ≃ₗᵢ[ℂ] Wave V, ∀ φ : Pair V, ∃ Φ : ℝ → Pair V,
    SolvesField u v mU hc hU M h hB hF S T τ₁ τ₂ Φ ∧
    Tendsto (fun t => ‖fieldState u v M h (Φ t) - fieldState u v M h (pairFree u v τ₁ τ₂ t φ)‖)
      atBot (𝓝 0) ∧
    Tendsto (fun t => ‖fieldState u v M h (Φ t) - fieldState u v M h (pairFree u v τ₁ τ₂ t
      ((byRelative u v (add_pos h₁ h₂)).lift (asMap A) φ))‖) atTop (𝓝 0) := by
  obtain ⟨A, -, hA⟩ := pair_scattering u v mU hc hU (add_pos h₁ h₂)
  refine ⟨A, fun φ => ?_⟩
  obtain ⟨χ, hχ, h3, h4⟩ := hA φ
  exact ⟨state u v τ₁ τ₂ χ, solvesField u v mU hc hU M h hB hF h₁ h₂ hS hT hχ,
    tendsto_field u v M h h3, tendsto_field u v M h h4⟩

/-- **Every state of the field with one boson and one fermion is a bound pair and two particles that
fly apart freely**, at right angles to each other. Each of the two parts has a motion `Φb`, `Φy`
that solves the Schrödinger equation of the field. -/
theorem field_exists_add (ψ : Pair V) : ∃ (Φb Φy : ℝ → Pair V) (φ φ' : Pair V),
    ψ = Φb 0 + Φy 0 ∧ Φb 0 ∈ boundPairs u v mU hc hU (add_pos h₁ h₂) ∧ ⟪Φb 0, Φy 0⟫_ℂ = 0 ∧
    SolvesField u v mU hc hU M h hB hF S T τ₁ τ₂ Φb ∧
    SolvesField u v mU hc hU M h hB hF S T τ₁ τ₂ Φy ∧
    Tendsto (fun t => ‖fieldState u v M h (Φy t) - fieldState u v M h (pairFree u v τ₁ τ₂ t φ)‖)
      atBot (𝓝 0) ∧
    Tendsto (fun t => ‖fieldState u v M h (Φy t) - fieldState u v M h (pairFree u v τ₁ τ₂ t φ')‖)
      atTop (𝓝 0) := by
  obtain ⟨b, y, φ, φ', h3, h4, h5, h6, h7⟩ := pair_exists_add u v mU hc hU (add_pos h₁ h₂) ψ
  set C := pairCollision u v mU hc hU τ₁ τ₂
  have h0 : ∀ x, state u v τ₁ τ₂ (C.path x) 0 = x := fun x => by
    rw [state, C.path_zero, pairFree_zero]
  refine ⟨state u v τ₁ τ₂ (C.path b), state u v τ₁ τ₂ (C.path y), φ, φ', ?_, ?_, ?_,
    solvesField u v mU hc hU M h hB hF h₁ h₂ hS hT (C.path_isMotion b),
    solvesField u v mU hc hU M h hB hF h₁ h₂ hS hT (C.path_isMotion y),
    tendsto_field u v M h h6, tendsto_field u v M h h7⟩
  · rw [h0, h0, h3]
  · rw [h0]; exact h4
  · rw [h0, h0]; exact h5

end

end PhyslibQuantumMechanics.QuantumFields.StrongPair
