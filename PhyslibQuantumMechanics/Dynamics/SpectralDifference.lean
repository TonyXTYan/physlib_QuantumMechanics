/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PhyslibQuantumMechanics.Dynamics.CoherentRemainder
import PhyslibQuantumMechanics.Dynamics.PhaseDifference

/-!
# Resolving the first Dyson error in the exact energy basis

## Overview

Let x have free energy e and write Vx as a sum of modes with free
energies e + Δⱼ. Test the error after the first Dyson correction against
a vector of energy e + y for the full Hamiltonian. The resulting amplitude
is a sum of differences φ(y) − φ(Δⱼ), where φ is the integrated phase
with the gap reversed. This evaluates the outer time integral before
taking a norm.

The difference of phases has a factor |y − Δⱼ| in its bound. Multiplying
by the overlap of the two modes turns this factor into a matrix element
of V. The argument also applies when the two energies coincide.

## Key results

* `gap_mul_inner_eq` relates an energy difference to a matrix element.
* `inner_interaction_error_eq` gives the amplitude in any exact eigenvector.
* `norm_inner_interaction_error_le` bounds it by free phase weights.

## Hypotheses

H₀ and V are bounded self-adjoint operators on a complex Hilbert space.
The eigenvalue equations use real energies. The free decomposition is
finite and need not be orthogonal. The estimate uses positive ħ and
nonnegative time. The exact eigenvector can have any norm.
-/

namespace PhyslibQuantumMechanics.Dynamics.Transitions

open Complex (I)
open scoped InnerProductSpace ComplexConjugate

variable {ħ t : ℝ} {ι : Type*} [Fintype ι] {Δ : ι → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {H₀ V : E →L[ℂ] E} {x b : E} {e y : ℝ} {w : ι → E}

/-- **Matrix element between a free mode and an exact mode.** The
eigenvectors can belong to degenerate eigenspaces. -/
theorem gap_mul_inner_eq (h : IsSelfAdjoint (H₀ + V))
    (hb : (H₀ + V) b = ((e + y : ℝ) : ℂ) • b)
    {z : E} {d : ℝ} (hz : H₀ z = ((e + d : ℝ) : ℂ) • z) :
    ((y : ℂ) - (d : ℂ)) * ⟪b, z⟫_ℂ = ⟪b, V z⟫_ℂ := by
  have he := h.isSymmetric.apply_clm b z
  rw [hb, add_apply, hz, inner_smul_left, inner_add_right,
    inner_smul_right, Complex.conj_ofReal] at he
  push_cast at he
  linear_combination he

private lemma projected_evolution (h : IsSelfAdjoint (H₀ + V))
    (hb : (H₀ + V) b = ((e + y : ℝ) : ℂ) • b)
    (hx : H₀ x = (e : ℂ) • x) (ħ t : ℝ) :
    ⟪b, evol ħ (H₀ + V) t x⟫_ℂ = Complex.exp (-(I * e / ħ) * t) *
      (⟪b, x⟫_ℂ + phaseIntegral ħ t (-y) * ⟪b, V x⟫_ℂ) := by
  have hg : (y : ℂ) * ⟪b, x⟫_ℂ = ⟪b, V x⟫_ℂ := by
    simpa only [Complex.ofReal_zero, sub_zero] using
      gap_mul_inner_eq h hb (d := 0) (z := x) (by simpa using hx)
  have hf : conj (Complex.exp (-(I * ((e + y : ℝ) : ℂ) / ħ) * ((-t : ℝ) : ℂ))) =
      Complex.exp (-(I * e / ħ) * t) *
      Complex.exp (I * (((-y / ħ : ℝ) : ℂ)) * t) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_evol ħ h,
    evol_apply_eigenvector ħ _ hb, inner_smul_left, hf, ← hg,
    ← mul_assoc (phaseIntegral _ _ _), mul_comm (phaseIntegral _ _ _),
    mul_phaseIntegral_neg]
  ring

/-- **Exact amplitude of the remainder.** Undo the change to the
interaction picture. After extracting the free phase of the incident
state, each summand is a difference of integrated phases times the
overlap with the exact mode. -/
theorem inner_interaction_error_eq (h : IsSelfAdjoint (H₀ + V))
    (hb : (H₀ + V) b = ((e + y : ℝ) : ℂ) • b) (hx : H₀ x = (e : ℂ) • x)
    (hw : ∀ j, H₀ (w j) = ((e + Δ j : ℝ) : ℂ) • w j) (hsum : V x = ∑ j, w j) (ħ t : ℝ) :
    ⟪b, evol ħ H₀ t (interaction ħ H₀ V x t - (x + Dyson.term ħ (heisenberg ħ H₀ V) x 1 t))⟫_ℂ =
      Complex.exp (-(I * e / ħ) * t) *
        ∑ j, (phaseIntegral ħ t (-y) - phaseIntegral ħ t (-Δ j)) * ⟪b, w j⟫_ℂ := by
  rw [map_sub, interaction, ← clm_mul_apply, evol_mul_neg, one_apply_eq_self, map_add,
    evol_apply_eigenvector ħ _ hx, evol_firstTerm_modes hx hw hsum, inner_sub_right,
    projected_evolution h hb hx, inner_add_right, inner_smul_right, inner_smul_right,
    hsum, inner_sum, inner_sum]
  simp_rw [inner_smul_right, sub_add_cancel_left, sub_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

/-- **Projection bound after the outer integration.** The exact gap y
enters twice, once directly and once through its differences from all
the free gaps. No division by a level separation is needed. -/
theorem norm_inner_interaction_error_le (hħ : 0 < ħ) (ht : 0 ≤ t)
    (h : IsSelfAdjoint (H₀ + V)) (hb : (H₀ + V) b = ((e + y : ℝ) : ℂ) • b)
    (hx : H₀ x = (e : ℂ) • x)
    (hw : ∀ j, H₀ (w j) = ((e + Δ j : ℝ) : ℂ) • w j) (hsum : V x = ∑ j, w j) :
    ‖⟪b, evol ħ H₀ t (interaction ħ H₀ V x t - (x + Dyson.term ħ (heisenberg ħ H₀ V) x 1 t))⟫_ℂ‖ ≤
      ∑ j, phaseBound ħ t y * (phaseBound ħ t (Δ j) + phaseBound ħ t (y - Δ j)) / 2 *
        ‖⟪b, V (w j)⟫_ℂ‖ := by
  have he : ‖Complex.exp (-(I * e / ħ) * t)‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.div_re, Complex.mul_re]
  rw [inner_interaction_error_eq h hb hx hw hsum, norm_mul, he, one_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, ← gap_mul_inner_eq h hb (hw j), norm_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (norm_phaseIntegral_sub_le_half hħ ht y (Δ j))
    (norm_nonneg _)).trans_eq (by ring)

end PhyslibQuantumMechanics.Dynamics.Transitions
