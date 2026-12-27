/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.Stability
import PhyslibQuantumMechanics.Dynamics.Transitions

/-!
# Transition bounds for an incoming energy eigenstate

## Overview

A perturbation V can act weakly on the initial state x even when its
operator norm is large. If x is a free energy eigenstate, the free motion
only changes its phase. The norm of the perturbation applied to this
reference trajectory remains ‖Vx‖.

Comparing the exact state with free evolution gives a distance at most
t‖Vx‖/ħ. Each further Dyson step integrates the preceding error bound
multiplied by ‖V‖/ħ. At every order the estimate retains one factor
of ‖Vx‖ in place of ‖V‖‖x‖.

## Key results

* `norm_heisenberg_apply_eigen` gives the constant norm of the perturbation
  applied to the initial state in the interaction picture.
* `interaction_sub_eigen_le` bounds the departure from free evolution.
* `interaction_remainder_eigen_le` gives a factorial bound at any Dyson order.
* `interaction_error_eigen_le` bounds the first-order remainder by
  t²‖V‖‖Vx‖/(2ħ²).
* `transition_error_eigen_le` inserts this bound into the squared sinc formula.

## Hypotheses

The free Hamiltonian and the constant perturbation are bounded self-adjoint
operators on a complex Hilbert space. The estimates take ħ positive and
time nonnegative. The initial state satisfies the free eigenvalue equation
with real energy and may have any norm. The transition estimate takes an
orthogonal unit final eigenstate. The usual probability interpretation
also takes a unit initial state.
-/

namespace PhyslibQuantumMechanics.Dynamics.Transitions

open scoped InnerProductSpace Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ħ t : ℝ} {H₀ V : E →L[ℂ] E} {x : E} {e : ℝ}

/-- On a free eigenstate, the interaction-picture perturbation has constant
output norm. Free evolution contributes only a phase before V acts. -/
theorem norm_heisenberg_apply_eigen (hH : IsSelfAdjoint H₀) (hx : H₀ x = (e : ℂ) • x)
    (V : E →L[ℂ] E) (ħ t : ℝ) : ‖heisenberg ħ H₀ V t x‖ = ‖V x‖ := by
  rw [heisenberg, clm_mul_apply, clm_mul_apply, norm_evol_apply ħ hH,
    evol_apply_eigenvector ħ H₀ hx, ContinuousLinearMap.map_smul, norm_smul, Complex.norm_exp]
  simp [Complex.div_re, Complex.mul_re]

/-- **Departure from free evolution.** The distance between the exact and
free states is at most t‖Vx‖/ħ for an initial free eigenstate x. -/
theorem interaction_sub_eigen_le (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
    (hx : H₀ x = (e : ℂ) • x) (ht : 0 ≤ t) :
    ‖interaction ħ H₀ V x t - x‖ ≤ t * ‖V x‖ / ħ := by
  have h := Stability.perturbation_le (K := fun _ => 0) (φ := fun _ => x)
    hħ ht (continuous_heisenberg ħ H₀ V) continuous_const (isSelfAdjoint_heisenberg hH hV ħ)
    (hasDerivAt_interaction ħ H₀ V x) (fun s => by simpa [gen] using hasDerivAt_const s x)
  simpa only [interaction_zero, sub_self, norm_zero, zero_add, sub_zero,
    norm_heisenberg_apply_eigen hH hx, intervalIntegral.integral_const, smul_eq_mul,
    mul_div_assoc] using h

/-- **Remainder after any Dyson order for a free eigenstate.** One factor
in the bound measures V acting on the incoming state x. Each of the m
further factors uses the operator norm of V. The bound vanishes if Vx = 0. -/
theorem interaction_remainder_eigen_le (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (hx : H₀ x = (e : ℂ) • x) (m : ℕ) (ht : 0 ≤ t) :
    ‖interaction ħ H₀ V x t - Dyson.partialSum ħ (heisenberg ħ H₀ V) x m t‖ ≤
      (t * ‖V x‖ / ħ) * (t * ‖V‖ / ħ) ^ m / (m + 1).factorial := by
  have ha (s : ℝ) : Dyson.action ħ (heisenberg ħ H₀ V) s = s * ‖V‖ / ħ := by
    simp [Dyson.action, norm_heisenberg hH, mul_div_assoc]
  have hb (s : ℝ) :
      ‖V x‖ / ‖V‖ * Dyson.action ħ (heisenberg ħ H₀ V) s = s * ‖V x‖ / ħ := by
    rw [ha]
    by_cases hv : V = 0
    · simp [hv]
    · have := norm_ne_zero_iff.mpr hv
      field_simp
  have h := Dyson.norm_error_le_of_first hħ (continuous_heisenberg ħ H₀ V)
    (hasDerivAt_interaction ħ H₀ V x) (B := ‖V x‖ / ‖V‖) (fun s hs => by
      rw [interaction_zero, hb]
      exact interaction_sub_eigen_le hħ hH hV hx hs) m ht
  rw [interaction_zero, pow_succ', ← mul_assoc, hb, ha] at h
  exact h

/-- **First-order remainder for a free eigenstate.** The bound uses the
action of V on the incoming state once and its operator norm once.
It holds for any norm of x and includes the case Vx = 0. -/
theorem interaction_error_eigen_le (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
    (hx : H₀ x = (e : ℂ) • x) (ht : 0 ≤ t) :
    ‖interaction ħ H₀ V x t - (x + Dyson.term ħ (heisenberg ħ H₀ V) x 1 t)‖ ≤
      (t * ‖V‖ / ħ) * (t * ‖V x‖ / ħ) / 2 := by
  have h := interaction_remainder_eigen_le hħ hH hV hx 1 ht
  norm_num [Dyson.partialSum, Finset.sum_range_succ, Nat.factorial] at h
  rw [mul_comm _ (t * ‖V x‖ / ħ)]
  exact h

/-- **Transition probability for an incoming eigenstate.** The first-order
error uses ‖Vx‖ and applies at zero energy gap as well as off resonance. -/
theorem transition_error_eigen_le {y : E} {e' : ℝ} (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (hx : H₀ x = (e : ℂ) • x) (hy : H₀ y = (e' : ℂ) • y)
    (ny : ‖y‖ = 1) (horth : ⟪y, x⟫_ℂ = 0) (ht : 0 ≤ t) :
    let P₁ := firstProbability ħ t (e' - e) (‖⟪y, V x⟫_ℂ‖ ^ 2)
    let δ := (t * ‖V‖ / ħ) * (t * ‖V x‖ / ħ) / 2
    |‖⟪y, evol ħ (H₀ + V) t x⟫_ℂ‖ ^ 2 - P₁| ≤ δ * (2 * √P₁ + δ) :=
  transition_error_of_state hH hx hy ny horth (interaction_error_eigen_le hħ hH hV hx ht)

end PhyslibQuantumMechanics.Dynamics.Transitions
