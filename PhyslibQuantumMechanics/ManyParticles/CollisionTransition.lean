/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.DysonRamp
import PhyslibQuantumMechanics.Dynamics.Transitions
import PhyslibQuantumMechanics.ManyParticles.MixedCollision

/-!
# A selected Bose–Fermi collision at finite time

## Overview

A boson changes mode from p to q and a fermion from k to l. The squared matrix
element is `w = |g|² n_p (1 + n_q) f_k (1 - f_l)`. With energy difference Δ the
leading probability is `w (t / ħ)² sinc²(Δt / (2ħ))`.

## Key results

* `firstOrder_norm_sq` and `probability_error_le` apply when the selected matrix
  element of the perturbation is the Fock matrix element.
* `twoState_error_le` gives a realisation with just the selected transition and
  its reverse. Here the error depends only on w, t and ħ.
* `twoState_blocked` gives zero exact probability for a forbidden transition in
  this two-state model. `twoState_example` gives a positive lower bound for an
  allowed transition on resonance.

## Hypotheses

The general error bound assumes bounded self-adjoint operators and orthonormal
free eigenstates. Other channels may contribute through the operator norm.
The two-state model omits all other channels. The Fock operators are used only
to evaluate the matrix element, so no boundedness on full Fock space is needed.
-/

namespace PhyslibQuantumMechanics.ManyParticles.CollisionTransition

open Dynamics Dynamics.Transitions
open scoped InnerProductSpace Real
noncomputable section

variable {B F : Type*} [DecidableEq B] [LinearOrder F] {p q : B} {k l : F}
  {ħ t : ℝ}

/-- The forward matrix element, including the complex coupling and fermionic sign. -/
def matrixElement (i : Label B F) (p q : B) (k l : F) (g : ℂ) : ℂ :=
  ⟪Fock.ket (Fock.collisionLabel i p q k l),
    g • Fock.modes.collision p q k l (Fock.ket i)⟫_ℂ

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {H₀ V : E →L[ℂ] E} {x y : E} {e e' : ℝ}

/-- **Bose stimulation and Pauli blocking in the first Dyson term.** The occupation
factor multiplies the squared sinc line shape, including at equal energies. -/
theorem firstOrder_norm_sq (i : Label B F) (hpq : p ≠ q) (hkl : k ≠ l) (g : ℂ)
    (hH : IsSelfAdjoint H₀) (hx : H₀ x = (e : ℂ) • x) (hy : H₀ y = (e' : ℂ) • y)
    (hm : ⟪y, V x⟫_ℂ = matrixElement i p q k l g) (ħ t : ℝ) :
    ‖firstAmplitude ħ H₀ V x y t‖ ^ 2 = firstProbability ħ t (e' - e)
      (‖g‖ ^ 2 * MixedModes.collisionFactor i.2 i.1 p q k l) := by
  rw [Transitions.firstOrder_norm_sq hH hx hy, hm, matrixElement,
    Fock.normSq_collision_matrix i hpq hkl]

/-- For a selected transition, other matrix elements can affect the exact probability.
The error bound uses the norm of the entire perturbation. -/
theorem probability_error_le (i : Label B F) (hpq : p ≠ q) (hkl : k ≠ l) (g : ℂ)
    (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
    (hx : H₀ x = (e : ℂ) • x) (hy : H₀ y = (e' : ℂ) • y) (nx : ‖x‖ = 1) (ny : ‖y‖ = 1)
    (horth : ⟪y, x⟫_ℂ = 0) (hm : ⟪y, V x⟫_ℂ = matrixElement i p q k l g) (ht : 0 ≤ t) :
    let P₁ := firstProbability ħ t (e' - e) (‖g‖ ^ 2 * MixedModes.collisionFactor i.2 i.1 p q k l)
    let ε := (t * ‖V‖ / ħ) ^ 2 / 2
    |‖⟪y, evol ħ (H₀ + V) t x⟫_ℂ‖ ^ 2 - P₁| ≤ ε * (2 * √P₁ + ε) := by
  simpa only [hm, matrixElement, Fock.normSq_collision_matrix i hpq hkl] using
    transition_error_le hħ hH hV hx hy nx ny horth ht

end General

/-! ## A closed two-state model -/

private lemma norm_sq_offDiagonal (z : ℂ) :
    ‖Dyson.spinOp z.re z.im 0‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [← (Dyson.spinOp_selfAdjoint _ _ _).norm_mul_self, Dyson.spinOp,
    ← map_mul, SpinHalf.axisMatrix_mul_self, map_smul, map_one, norm_smul, norm_one,
    mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Exact transition probability for two states of energies `-Δ/2` and `Δ/2`.
The perturbation has zero diagonal, forward element z and reverse element z*. -/
def twoStateProbability (ħ t Δ : ℝ) (z : ℂ) : ℝ :=
  let H₀ := Dyson.spinOp 0 0 (-(Δ / 2))
  let V := Dyson.spinOp z.re z.im 0
  ‖⟪EuclideanSpace.single 1 (1 : ℂ),
      evol ħ (H₀ + V) t (EuclideanSpace.single 0 1)⟫_ℂ‖ ^ 2

/-- **One channel and its reverse.** The squared operator norm is precisely the
occupation weight w. This yields a probability bound with no further dynamical inputs. -/
theorem twoState_error_le (i : Label B F) (hpq : p ≠ q) (hkl : k ≠ l) (g : ℂ)
    (Δ : ℝ) (hħ : 0 < ħ) (ht : 0 ≤ t) :
    let w := ‖g‖ ^ 2 * MixedModes.collisionFactor i.2 i.1 p q k l
    let P₁ := firstProbability ħ t Δ w
    let ε := w * (t / ħ) ^ 2 / 2
    |twoStateProbability ħ t Δ (matrixElement i p q k l g) - P₁| ≤ ε * (2 * √P₁ + ε) := by
  let z := matrixElement i p q k l g
  let x := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  let y := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  let H₀ := Dyson.spinOp 0 0 (-(Δ / 2))
  let V := Dyson.spinOp z.re z.im 0
  have hx : H₀ x = ((-(Δ / 2) : ℝ) : ℂ) • x := by
    ext j
    fin_cases j <;> simp [H₀, x, Dyson.spinOp, SpinHalf.axisMatrix]
  have hy : H₀ y = ((Δ / 2 : ℝ) : ℂ) • y := by
    ext j
    fin_cases j <;> simp [H₀, y, Dyson.spinOp, SpinHalf.axisMatrix]
  have hm : ⟪y, V x⟫_ℂ = z := by
    rw [EuclideanSpace.inner_single_left]
    simp [V, x, Dyson.spinOp, SpinHalf.axisMatrix, mul_comm Complex.I, Complex.re_add_im]
  have h := probability_error_le i hpq hkl g hħ (Dyson.spinOp_selfAdjoint _ _ _)
    (Dyson.spinOp_selfAdjoint _ _ _) hx hy (by simp [x]) (by simp [y])
    (by simp [x, y, EuclideanSpace.inner_single_left]) hm ht
  have hw : (t * ‖V‖ / ħ) ^ 2 = (‖g‖ ^ 2 * MixedModes.collisionFactor i.2 i.1 p q k l) *
      (t / ħ) ^ 2 := by
    rw [show t * ‖V‖ / ħ = ‖V‖ * (t / ħ) by ring, mul_pow,
      norm_sq_offDiagonal, show ‖z‖ ^ 2 = _ from Fock.normSq_collision_matrix i hpq hkl g]
  dsimp only at h
  rw [show Δ / 2 - -(Δ / 2) = Δ by ring, hw] at h
  exact h

/-- In the two-state model, an empty incoming mode or a filled fermion destination
forbids a transition at every non-negative time. -/
theorem twoState_blocked (i : Label B F) (hpq : p ≠ q) (hkl : k ≠ l) (g : ℂ)
    (Δ : ℝ) (hħ : 0 < ħ) (ht : 0 ≤ t) (hb : i.2 p = 0 ∨ k ∉ i.1 ∨ l ∈ i.1) :
    twoStateProbability ħ t Δ (matrixElement i p q k l g) = 0 := by
  have hz : MixedModes.collisionFactor i.2 i.1 p q k l = 0 := by
    rcases hb with h | h | h <;> simp [MixedModes.collisionFactor, h]
  simpa only [hz, mul_zero, firstProbability, zero_mul, zero_div, sub_zero,
    abs_nonpos_iff] using twoState_error_le i hpq hkl g Δ hħ ht

/-- One particle of each species starts in mode zero. For a resonant transition
to mode one with unit coupling and ħ = 1, the leading probability at t = 1/2 is
1/4 and the error is at most 9/64. -/
theorem twoState_example :
    let i : Label (Fin 2) (Fin 2) := ({0}, Finsupp.single 0 1)
    7 / 64 ≤ twoStateProbability 1 (1 / 2) 0 (matrixElement i 0 1 0 1 1) := by
  let i : Label (Fin 2) (Fin 2) := ({0}, Finsupp.single 0 1)
  have h := twoState_error_le i (show 0 ≠ (1 : Fin 2) by decide)
    (show 0 ≠ (1 : Fin 2) by decide) 1 0 (show (0 : ℝ) < 1 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  dsimp only at h ⊢
  have hw : ‖(1 : ℂ)‖ ^ 2 * MixedModes.collisionFactor i.2 i.1 0 1 0 1 = 1 := by
    norm_num [MixedModes.collisionFactor, i]
  rw [firstProbability_zero_gap, hw, one_mul, div_one,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
  linarith [(abs_le.mp h).1]

end
end PhyslibQuantumMechanics.ManyParticles.CollisionTransition
