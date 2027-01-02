/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.PhaseInterference

/-!
# Interference between free modes in the Dyson remainder

## Overview

Suppose the perturbation V sends the initial free eigenstate x of energy e
to a sum of free eigenvectors wⱼ with energies Eⱼ. After free evolution
the first Dyson correction carries a common phase from e. Relative to
that phase the coefficient of each wⱼ is the integrated phase for the
reversed gap e − Eⱼ.

The second application of V can send different wⱼ to the same direction.
For the residual of the first approximation, we can add the vectors Vwⱼ
with their complex coefficients before taking the norm. If all the Vwⱼ
are the same vector, only a complex scalar sum is needed. This retains
interference between modes, even when the wⱼ are mutually orthogonal.

## Key results

* `evol_firstTerm_modes` extracts the common free phase.
* `firstTerm_residual_eq` gives the residual norm as a single vector norm.
* `interaction_error_coherent_le` bounds the state error by its time integral.
* `interaction_error_common_le` treats a common image under V.
* `transition_error_coherent_le` bounds the error of the transition probability.
* `coherent_le_modes` compares the integral with the sum of separate bounds.

## Hypotheses

The state and transition estimates take bounded self-adjoint H₀ and V
on a complex Hilbert space, positive ħ and nonnegative time. The initial
vector and the finitely many summands of Vx obey the free eigenvalue
equations for real energies. Repeated energies and nonorthogonal summands
are allowed. The transition estimate uses an orthogonal unit final
eigenstate. The probability interpretation also assumes a unit initial state.
-/

namespace PhyslibQuantumMechanics.Dynamics.Transitions

open Complex (I)
open scoped InnerProductSpace Real

variable {ħ t : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {H₀ V : E →L[ℂ] E} {x : E} {e : ℝ} {ι : Type*} [Fintype ι]
  {w : ι → E} {energy : ι → ℝ}

private lemma shift_phase (ħ t e e' : ℝ) :
    phaseIntegral ħ t (e' - e) * Complex.exp (-(I * e' / ħ) * t) =
      Complex.exp (-(I * e / ħ) * t) * phaseIntegral ħ t (e - e') := by
  have hs : Real.sinc ((e - e') / ħ * t / 2) = Real.sinc ((e' - e) / ħ * t / 2) := by
    rw [show (e - e') / ħ * t / 2 = -((e' - e) / ħ * t / 2) by ring, Real.sinc_neg]
  rw [phaseIntegral, phaseIntegral, integral_phase, integral_phase, hs]
  rw [mul_assoc, mul_right_comm (Complex.exp _), mul_left_comm (Complex.exp _),
    ← mul_assoc (Complex.exp _), ← Complex.exp_add, ← Complex.exp_add]
  push_cast
  ring_nf

/-- **Free evolution of the first correction.** A common phase of the
initial state factors out. Each integrated phase then uses the energy
of the initial state minus the energy of its intermediate mode. -/
theorem evol_firstTerm_modes (hx : H₀ x = (e : ℂ) • x)
    (hw : ∀ j, H₀ (w j) = (energy j : ℂ) • w j) (hsum : V x = ∑ j, w j) (ħ t : ℝ) :
    evol ħ H₀ t (Dyson.term ħ (heisenberg ħ H₀ V) x 1 t) =
      Complex.exp (-(I * e / ħ) * t) • ∑ j, phaseIntegral ħ t (e - energy j) • w j := by
  rw [firstTerm_modes hx hw hsum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousLinearMap.map_smul, evol_apply_eigenvector ħ H₀ (hw j),
    smul_smul, smul_smul, shift_phase]

/-- **Exact residual norm.** The common phase and the last free evolution
preserve the norm, leaving the coherent sum of the images of the modes. -/
theorem firstTerm_residual_eq (hH : IsSelfAdjoint H₀) (hx : H₀ x = (e : ℂ) • x)
    (hw : ∀ j, H₀ (w j) = (energy j : ℂ) • w j) (hsum : V x = ∑ j, w j) (ħ s : ℝ) :
    ‖heisenberg ħ H₀ V s (Dyson.term ħ (heisenberg ħ H₀ V) x 1 s)‖ =
      ‖∑ j, phaseIntegral ħ s (e - energy j) • V (w j)‖ := by
  rw [heisenberg, clm_mul_apply, clm_mul_apply, norm_evol_apply ħ hH,
    evol_firstTerm_modes hx hw hsum, ContinuousLinearMap.map_smul, map_sum,
    norm_smul, Complex.norm_exp]
  simp [Complex.div_re, Complex.mul_re]

/-- **State error with interference.** Add the amplitudes reaching each
direction through different intermediate modes before taking the norm.
Only the integral over the remaining time variable uses a norm bound. -/
theorem interaction_error_coherent_le (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (hx : H₀ x = (e : ℂ) • x)
    (hw : ∀ j, H₀ (w j) = (energy j : ℂ) • w j) (hsum : V x = ∑ j, w j)
    (ht : 0 ≤ t) :
    ‖interaction ħ H₀ V x t - (x + Dyson.term ħ (heisenberg ħ H₀ V) x 1 t)‖ ≤
      (∫ s in (0 : ℝ)..t, ‖∑ j, phaseIntegral ħ s (e - energy j) • V (w j)‖) / ħ := by
  have h := Stability.first_remainder_le_integral hħ ht (continuous_heisenberg ħ H₀ V)
    (isSelfAdjoint_heisenberg hH hV ħ) (hasDerivAt_interaction ħ H₀ V x)
  simp_rw [interaction_zero, firstTerm_residual_eq hH hx hw hsum] at h
  exact h

/-- **Common image under the perturbation.** If every intermediate
component maps to the same vector z, the interference is described by
one complex sum, with the norm of z factored out of the integral. -/
theorem interaction_error_common_le (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (hx : H₀ x = (e : ℂ) • x)
    (hw : ∀ j, H₀ (w j) = (energy j : ℂ) • w j) (hsum : V x = ∑ j, w j)
    {z : E} (hz : ∀ j, V (w j) = z) (ht : 0 ≤ t) :
    ‖interaction ħ H₀ V x t - (x + Dyson.term ħ (heisenberg ħ H₀ V) x 1 t)‖ ≤
      (∫ s in (0 : ℝ)..t, ‖∑ j, phaseIntegral ħ s (e - energy j)‖) * ‖z‖ / ħ := by
  have h := interaction_error_coherent_le hħ hH hV hx hw hsum ht
  simp_rw [hz, ← Finset.sum_smul, norm_smul, intervalIntegral.integral_mul_const] at h
  exact h

/-- **Transition probability with interference in the remainder.**
The first probability uses the gap of the final eigenstate. Its error
uses the coherent sum over all intermediate modes. -/
theorem transition_error_coherent_le {y : E} {e' : ℝ} (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (hx : H₀ x = (e : ℂ) • x) (hy : H₀ y = (e' : ℂ) • y)
    (ny : ‖y‖ = 1) (horth : ⟪y, x⟫_ℂ = 0)
    (hw : ∀ j, H₀ (w j) = (energy j : ℂ) • w j) (hsum : V x = ∑ j, w j) (ht : 0 ≤ t) :
    let P₁ := firstProbability ħ t (e' - e) (‖⟪y, V x⟫_ℂ‖ ^ 2)
    let δ := (∫ s in (0 : ℝ)..t, ‖∑ j, phaseIntegral ħ s (e - energy j) • V (w j)‖) / ħ
    |‖⟪y, evol ħ (H₀ + V) t x⟫_ℂ‖ ^ 2 - P₁| ≤ δ * (2 * √P₁ + δ) :=
  transition_error_of_state hH hx hy ny horth (interaction_error_coherent_le hħ hH hV hx hw hsum ht)

omit [CompleteSpace E] in
/-- **Comparison with separate phase bounds.** The coherent integral
is at most the previous estimate using a sum of weighted norms.
The vectors zⱼ may be arbitrary, for example Vwⱼ. -/
theorem coherent_le_modes (hħ : 0 < ħ) (ht : 0 ≤ t) (e : ℝ) (energy : ι → ℝ) (z : ι → E) :
    (∫ s in (0 : ℝ)..t, ‖∑ j, phaseIntegral ħ s (e - energy j) • z j‖) / ħ ≤
      t / ħ * ∑ j, phaseBound ħ (t / 2) (energy j - e) * ‖z j‖ := by
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hħ.le
  let f := fun j (s : ℝ) => ‖phaseIntegral ħ s (e - energy j)‖ * ‖z j‖
  have hf (j : ι) : Continuous (f j) :=
    (continuous_phaseIntegral _ _).norm.mul continuous_const
  have hc (j : ι) : Continuous fun s => phaseIntegral ħ s (e - energy j) • z j :=
    (continuous_phaseIntegral _ _).smul continuous_const
  refine (intervalIntegral.integral_mono_on ht
    ((continuous_finsetSum Finset.univ (fun j _ => hc j)).norm.intervalIntegrable _ _)
    ((continuous_finsetSum Finset.univ (fun j _ => hf j)).intervalIntegrable _ _)
    (fun s _ => by
      simpa only [norm_smul, f] using
        norm_sum_le Finset.univ (fun j => phaseIntegral ħ s (e - energy j) • z j))).trans ?_
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hf j).intervalIntegrable _ _),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold f
  rw [intervalIntegral.integral_mul_const, ← mul_assoc, ← phaseBound_neg _ _ (energy j - e),
    neg_sub]
  exact mul_le_mul_of_nonneg_right (integral_norm_phaseIntegral_le hħ ht _) (norm_nonneg _)

end PhyslibQuantumMechanics.Dynamics.Transitions
