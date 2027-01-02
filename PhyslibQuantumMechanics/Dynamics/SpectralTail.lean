/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.ModeResolvent
import PhyslibQuantumMechanics.Dynamics.SpectralDifference

/-!
# The first Dyson error at large exact energy gaps

## Overview

Choose a time scale τ at most the observation time t. For an exact
energy gap y of magnitude at least 2ħ/τ, the integrated phase at y is
bounded by 2/|y|. The same inverse gap controls the overlap with any
free mode whose gap has magnitude at most ħ/τ. This follows from the
eigenvalue equations, since the two energies are separated by at least
|y|/2.

The remaining free modes can have energies arbitrarily close to the
exact energy. Their amplitudes form a single vector independent of y.
A second vector, obtained using the free resolvent at resolution ħ/τ,
controls the sum of the low modes and the exact amplitude. Both vectors
can be estimated before summing over the exact eigenstates.

## Key results

* `outerPhase` retains only the phases beyond the free gap cut-off.
* `norm_outerPhase_le` bounds them using the shorter time τ.
* `inner_error_high_le` controls the error projected onto any exact
  eigenvector above the threshold in gap magnitude.

## Hypotheses

The operators are bounded on a complex Hilbert space and their sum
is self-adjoint. The initial state and the finitely many components
of its image under the perturbation are free eigenvectors. The
perturbation sends each component to a multiple of the same image.
The sum of the magnitudes of these multiples weighted by the free
phase bounds at t is at most one half. Take positive ħ and 0 < τ ≤ t.
The free gaps may coincide and may have either sign.
-/

namespace PhyslibQuantumMechanics.Dynamics.Transitions

open Complex (I)
open scoped InnerProductSpace

/-- The free amplitude beyond the gap cut-off ħ/τ, with the return
phase evaluated at the full observation time t. -/
noncomputable def outerPhase (ħ t τ d : ℝ) : ℂ :=
  if |d| ≤ ħ / τ then 0 else phaseIntegral ħ t (-d)

variable {ħ t τ y : ℝ}

/-- Above the cut-off the inverse gap gives a bound independent of
the observation time. Equality at the cut-off belongs to the low modes. -/
theorem norm_outerPhase_le (hħ : 0 < ħ) (hτ : 0 < τ) (ht : 0 ≤ t) (d : ℝ) :
    ‖outerPhase ħ t τ d‖ ≤ 2 * phaseBound ħ τ d := by
  rw [outerPhase]
  split
  · exact norm_zero.trans_le (mul_nonneg zero_le_two (phaseBound_nonneg hħ hτ.le _))
  · rename_i hd
    have hg := lt_of_not_ge hd
    have hp := (div_pos hħ hτ).trans hg
    have hne := abs_pos.mp hp
    have hl : 1 / |d| ≤ phaseBound ħ τ d := by
      rw [phaseBound, ite_eq_right hne]
      refine le_min ?_ (div_le_div_of_nonneg_right one_le_two hp.le)
      rw [div_le_div_iff₀ hp hħ, one_mul, mul_comm τ]
      exact (div_lt_iff₀ hτ).mp hg |>.le
    calc
      _ ≤ phaseBound ħ t d := by
        simpa only [phaseBound_neg] using norm_phaseIntegral_le hħ ⟨ht, le_rfl⟩ (-d)
      _ ≤ 2 / |d| := phaseBound_le_gap _ _ hne
      _ = 2 * (1 / |d|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl zero_le_two

private lemma high_bound (hħ : 0 < ħ) (hτ : 0 < τ) (hy : 2 * ħ / τ ≤ |y|) :
    phaseBound ħ τ y = 2 / |y| := by
  have hp : 0 < |y| := lt_of_lt_of_le (by positivity) hy
  rw [phaseBound, ite_eq_right (abs_pos.mp hp), min_eq_right]
  rw [div_le_div_iff₀ hp hħ, mul_comm τ]
  exact (div_le_iff₀ hτ).mp hy

private lemma low_term_le (hħ : 0 < ħ) (hτ : 0 < τ) (ht : τ ≤ t)
    (hy : 2 * ħ / τ ≤ |y|) {d : ℝ} {v a u : ℂ}
    (hshift : ((y : ℂ) - (d : ℂ)) * v = a * u) :
    ‖(phaseIntegral ħ t (-d) - outerPhase ħ t τ d) * v‖ ≤
      ‖a‖ * phaseBound ħ t d * (phaseBound ħ τ y * ‖u‖) := by
  have ht' := hτ.le.trans ht
  have hp := phaseBound_nonneg hħ ht' d
  rw [outerPhase]
  split
  · rename_i hd
    have hy' : 0 < |y| := lt_of_lt_of_le (by positivity) hy
    have hgap : |y| / 2 ≤ |y - d| := by
      rw [mul_div_assoc] at hy
      linarith [abs_sub_abs_le_abs_sub y d]
    have he := congrArg norm hshift
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_mul] at he
    have hv : ‖v‖ ≤ 2 / |y| * (‖a‖ * ‖u‖) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hy']
      linarith [mul_le_mul_of_nonneg_right hgap (norm_nonneg v)]
    have hφ : ‖phaseIntegral ħ t (-d)‖ ≤ phaseBound ħ t d := by
      simpa only [phaseBound_neg] using norm_phaseIntegral_le hħ ⟨ht', le_rfl⟩ (-d)
    rw [sub_zero, norm_mul, high_bound hħ hτ hy]
    exact (mul_le_mul hφ hv (norm_nonneg _) hp).trans_eq (by ring)
  · rw [sub_self, zero_mul, norm_zero]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) hp)
      (mul_nonneg (phaseBound_nonneg hħ hτ.le _) (norm_nonneg _))

variable {ι : Type*} [Fintype ι] {Δ : ι → ℝ} {a : ι → ℂ}

private lemma high_sum_le (hħ : 0 < ħ) (hτ : 0 < τ) (ht : τ ≤ t)
    (hy : 2 * ħ / τ ≤ |y|) {v : ι → ℂ} {u : ℂ}
    (hsum : u = ∑ j, v j) (hshift : ∀ j, ((y : ℂ) - (Δ j : ℂ)) * v j = a j * u)
    (hs : ∑ j, ‖a j‖ * phaseBound ħ t (Δ j) ≤ 1 / 2) :
    ‖∑ j, (phaseIntegral ħ t (-y) - phaseIntegral ħ t (-Δ j)) * v j‖ ≤
      9 * ‖∑ j, modeResolvent ħ τ (Δ j) * v j‖ + ‖∑ j, outerPhase ħ t τ (Δ j) * v j‖ := by
  have hs' : ∑ j, ‖a j‖ * phaseBound ħ τ (Δ j) ≤ 1 / 2 := by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) hs
    exact mul_le_mul_of_nonneg_left (phaseBound_mono hħ _ ht) (norm_nonneg _)
  have hr := phaseBound_mul_norm_le_resolvent hħ hτ hsum hshift hs'
  have hlow :
      ‖∑ j, (phaseIntegral ħ t (-Δ j) - outerPhase ħ t τ (Δ j)) * v j‖ ≤
        1 / 2 * (phaseBound ħ τ y * ‖u‖) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ =>
      low_term_le hħ hτ ht hy (hshift j)).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hs
      (mul_nonneg (phaseBound_nonneg hħ hτ.le _) (norm_nonneg _))
  have hφ : ‖phaseIntegral ħ t (-y) * u‖ ≤ phaseBound ħ τ y * ‖u‖ := by
    have hy' : 0 < |y| := lt_of_lt_of_le (by positivity) hy
    rw [norm_mul, high_bound hħ hτ hy]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (phaseBound_le_gap ħ t (abs_pos.mp hy')))
      (norm_nonneg _)
    simpa only [phaseBound_neg] using norm_phaseIntegral_le hħ ⟨hτ.le.trans ht, le_rfl⟩ (-y)
  have he : (∑ j, (phaseIntegral ħ t (-y) - phaseIntegral ħ t (-Δ j)) * v j) =
      phaseIntegral ħ t (-y) * u -
      (∑ j, (phaseIntegral ħ t (-Δ j) - outerPhase ħ t τ (Δ j)) * v j) -
      ∑ j, outerPhase ħ t τ (Δ j) * v j := by
    rw [hsum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
  refine ((norm_sub_le _ _).trans (add_le_add hφ hlow)).trans ?_
  linarith only [hr]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {H₀ V : E →L[ℂ] E} {x b : E} {e : ℝ} {w : ι → E}

/-- **Exact modes with large gaps.** The two vectors on the right are
formed using only free modes. In the second vector the high free modes
are kept together to allow for resonances between free and exact modes. -/
theorem inner_error_high_le (hħ : 0 < ħ) (hτ : 0 < τ) (ht : τ ≤ t)
    (h : IsSelfAdjoint (H₀ + V)) (hx : H₀ x = (e : ℂ) • x)
    (hw : ∀ j, H₀ (w j) = ((e + Δ j : ℝ) : ℂ) • w j) (hsum : V x = ∑ j, w j)
    (ha : ∀ j, V (w j) = a j • V x)
    (hs : ∑ j, ‖a j‖ * phaseBound ħ t (Δ j) ≤ 1 / 2)
    (hb : (H₀ + V) b = ((e + y : ℝ) : ℂ) • b) (hy : 2 * ħ / τ ≤ |y|) :
    ‖⟪b, evol ħ H₀ t (interaction ħ H₀ V x t - (x + Dyson.term ħ (heisenberg ħ H₀ V) x 1 t))⟫_ℂ‖ ≤
      9 * ‖⟪b, ∑ j, modeResolvent ħ τ (Δ j) • w j⟫_ℂ‖ +
      ‖⟪b, ∑ j, outerPhase ħ t τ (Δ j) • w j⟫_ℂ‖ := by
  have he : ‖Complex.exp (-(I * e / ħ) * t)‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.div_re, Complex.mul_re]
  have hsum' : ⟪b, V x⟫_ℂ = ∑ j, ⟪b, w j⟫_ℂ := by rw [hsum, inner_sum]
  have hshift (j : ι) :
      ((y : ℂ) - (Δ j : ℂ)) * ⟪b, w j⟫_ℂ = a j * ⟪b, V x⟫_ℂ := by
    rw [gap_mul_inner_eq h hb (hw j), ha, inner_smul_right]
  rw [inner_interaction_error_eq h hb hx hw hsum, norm_mul, he, one_mul]
  simp_rw [inner_sum, inner_smul_right]
  exact high_sum_le hħ hτ ht hy hsum' hshift hs

end PhyslibQuantumMechanics.Dynamics.Transitions
