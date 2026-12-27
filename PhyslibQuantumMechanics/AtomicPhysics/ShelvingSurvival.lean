/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.AtomicPhysics.Shelving

/-!
# Persistence of the dark state

## Overview

Population in the dark state leaves at rate κ. The leakage from the
excited state can only replenish it. Removing a fraction η of the
bright jump output does not change this balance directly, because that
jump resets the atom to the ground state. An extra uniform loss rate b
does contribute to loss of dark weight.

## Key results

* `dark_deriv` gives the exact rate of change, without normalisation.
* `dark_survival` gives a lower bound even if bright jump output is removed.
* `dark_propagate` applies it to an interval with no removal of output.

## Hypotheses

For the survival inequality the subnormalised state must be positive
semidefinite at all forward times and must solve the stated linear
equation. Its physical loss interpretation uses 0 ≤ η ≤ 1 and b ≥ 0.
The inequality itself requires no bound on η or b. Both can be set to
zero for an interval of ordinary dynamics.
-/

namespace PhyslibQuantumMechanics.AtomicPhysics.Shelving

open Matrix Complex Lindblad
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {Γ Δ Ω β κ η b T : ℝ} {ρ : ℝ → Mat}

/-- The total weight of a positive matrix dominates its dark weight. -/
theorem dark_le_trace {A : Mat} (hA : A.PosSemidef) : dark A ≤ A.trace.re := by
  rw [dark, trace_fin_three, add_re, add_re]
  exact le_add_of_nonneg_left
    (add_nonneg (hA.diag_nonneg (i := 0)).1 (hA.diag_nonneg (i := 1)).1)

/-- Bright emission never feeds the dark state. Uniform loss contributes
to dark decay with the same rate as for all other populations. -/
theorem dark_deriv (hΓ : 0 ≤ Γ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 ≤ κ)
    {t : ℝ} (hd : HasDerivAt ρ
      (generator (drive Δ Ω) (jumps Γ β κ) (ρ t) -
       (η : ℂ) • (jumps Γ β κ 0 * ρ t * (jumps Γ β κ 0)ᴴ) - (b : ℂ) • ρ t) t) :
    HasDerivAt (fun u => dark (ρ u)) (β * Γ * (ρ t 1 1).re - (κ + b) * dark (ρ t)) t := by
  let entry : Mat →ₗ[ℂ] ℂ :=
    ⟨⟨fun A => A 2 2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have d := (entry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have d' := reCLM.hasFDerivAt.comp_hasDerivAt t d
  change HasDerivAt (fun u => dark (ρ u))
    (((generator (drive Δ Ω) (jumps Γ β κ) (ρ t) -
       (η : ℂ) • (jumps Γ β κ 0 * ρ t * (jumps Γ β κ 0)ᴴ) - (b : ℂ) • ρ t) 2 2).re) t at d'
  rw [bright_reset hΓ hβ, Matrix.sub_apply, Matrix.sub_apply, generator_dark hΓ hβ hκ] at d'
  simp only [Matrix.smul_apply, single_apply, show (0 : Fin 3) ≠ 2 by decide,
    false_and, ite_false, Complex.zero_re, sub_re, smul_eq_mul, Complex.re_ofReal_mul] at d'
  convert d' using 1
  unfold dark
  ring

/-- Lower bound from the part initially shelved, with no assumption on
the excited population or the probability of re-entering the dark state. -/
theorem dark_survival (hΓ : 0 < Γ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 < κ)
    (hρ : ∀ t, 0 ≤ t → (ρ t).PosSemidef)
    (hd : ∀ t, HasDerivAt ρ
      (generator (drive Δ Ω) (jumps Γ β κ) (ρ t) -
       (η : ℂ) • (jumps Γ β κ 0 * ρ t * (jumps Γ β κ 0)ᴴ) - (b : ℂ) • ρ t) t)
    (hT : 0 ≤ T) :
    dark (ρ 0) * Real.exp (-(κ + b) * T) ≤ dark (ρ T) := by
  have d (t : ℝ) :
      HasDerivAt (fun u => dark (ρ u) * Real.exp ((κ + b) * u))
        (β * Γ * (ρ t 1 1).re * Real.exp ((κ + b) * t)) t := by
    have he := ((hasDerivAt_id' t).const_mul (κ + b)).exp
    convert (dark_deriv hΓ.le hβ hκ.le (hd t)).mul he using 1
    ring
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
    (f := fun u => dark (ρ u) * Real.exp ((κ + b) * u))
    (fun t _ => (d t).continuousAt.continuousWithinAt)
    (fun t _ => (d t).hasDerivWithinAt)
    (fun t ht => mul_nonneg
      (mul_nonneg (mul_nonneg hβ.1 hΓ.le)
        ((hρ t (interior_subset ht)).diag_nonneg (i := 1)).1) (Real.exp_pos _).le)
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  simpa using hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hT) hT

/-- Ordinary evolution during a gap respects the same bound with b = 0.
It applies to an unnormalised initial state. -/
theorem dark_propagate (hΓ : 0 < Γ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 < κ)
    (Δ Ω : ℝ) {A : Mat} (hA : A.PosSemidef) (hT : 0 ≤ T) :
    dark A * Real.exp (-κ * T) ≤ dark (evolve (drive Δ Ω) (jumps Γ β κ) T A) := by
  have d (t : ℝ) := hasDerivAt_evolve (drive Δ Ω) (jumps Γ β κ) A t
  simpa using dark_survival (Δ := Δ) (Ω := Ω) (η := 0) (b := 0)
    (ρ := fun t => evolve (drive Δ Ω) (jumps Γ β κ) t A) hΓ hβ hκ
    (fun _ ht => posSemidef_evolve (drive_hermitian Δ Ω) _ ht hA)
    (fun t => by simpa using d t) hT

end
end PhyslibQuantumMechanics.AtomicPhysics.Shelving
