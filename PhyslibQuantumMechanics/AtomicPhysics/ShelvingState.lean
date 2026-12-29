/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.AtomicPhysics.ShelvingBlocks

/-!
# Stationary population and bright rate with shelving

## Overview

Let R be the scattering rate of the original two-level system, including
all its decays. A fraction β of them takes the atom out of that system.
Balance with a return of rate κ leaves a fraction κ/(κ + βR) of the atoms
in the driven pair of levels. Even within this fraction only the branch
1 − β returns directly to the ground state and gives a bright photon.

## Key results

* `stationary_posSemidef` and `stationary_trace` verify a physical state.
* `stationary_zero`, `stationary_unique` and `stationary_fixed` identify
  the unique equilibrium and its evolution by the full channel.
* `stationary_dark` gives the probability of occupying the dark state.
* `stationary_rate` gives the bright rate including the time spent dark.

## Hypotheses

Use a constant real drive, positive total linewidth Γ, branching fraction
0 ≤ β ≤ 1 and positive incoherent return rate κ. The three decay channels
are independent, and only the return from the excited to the ground state
is counted in the bright rate.
-/

namespace PhyslibQuantumMechanics.AtomicPhysics.Shelving

open Matrix Complex Lindblad
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

/-- The fraction of atoms in the two driven levels. -/
def active (Γ Δ Ω β κ : ℝ) := κ / (κ + β * scattering Γ Δ Ω)

/-- The two-level stationary state weighted by the active fraction, with
the remaining population in the dark state. -/
def stationary (Γ Δ Ω β κ : ℝ) : Mat :=
  block ((active Γ Δ Ω β κ : ℂ) • AtomicPhysics.stationary Γ Δ Ω)
    (1 - active Γ Δ Ω β κ)

variable {Γ Δ Ω β κ : ℝ}

private theorem leak_nonneg (hΓ : 0 < Γ) (hβ : 0 ≤ β) (Δ Ω : ℝ) :
    0 ≤ β * scattering Γ Δ Ω :=
  mul_nonneg hβ (mul_nonneg hΓ.le (div_nonneg (sq_nonneg _) (width_pos hΓ Δ Ω).le))

/-- For positive κ there is always nonzero weight on the driven pair. -/
theorem active_bounds (hΓ : 0 < Γ) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hκ : 0 < κ) (Δ Ω : ℝ) : active Γ Δ Ω β κ ∈ Set.Ioc (0 : ℝ) 1 := by
  have hr := leak_nonneg hΓ hβ.1 Δ Ω
  unfold active
  exact ⟨div_pos hκ (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

/-- Weight on the dark state as a fraction of the total. -/
theorem stationary_dark (hΓ : 0 < Γ) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hκ : 0 < κ) (Δ Ω : ℝ) :
    dark (stationary Γ Δ Ω β κ) = β * scattering Γ Δ Ω / (κ + β * scattering Γ Δ Ω) := by
  have hr := leak_nonneg hΓ hβ.1 Δ Ω
  rw [stationary, dark_block, active, one_sub_div (by linarith)]
  ring

/-- The stationary excitation is reduced by the active fraction. -/
theorem stationary_excited (Γ Δ Ω β κ : ℝ) :
    (stationary Γ Δ Ω β κ 1 1).re = active Γ Δ Ω β κ * excitation Γ Δ Ω := by
  change ((active Γ Δ Ω β κ : ℂ) * AtomicPhysics.stationary Γ Δ Ω 1 1).re = _
  rw [AtomicPhysics.stationary_ee, Complex.re_ofReal_mul, Complex.ofReal_re]

/-- The factor 1 − β selects bright emissions from all decays of the
excited level. The additional factor κ/(κ + βR) accounts for shelving. -/
theorem stationary_rate (hΓ : 0 ≤ Γ) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (Δ Ω κ : ℝ) :
    brightRate Γ β (stationary Γ Δ Ω β κ) =
      (1 - β) * κ * scattering Γ Δ Ω / (κ + β * scattering Γ Δ Ω) := by
  rw [brightRate_eq hΓ hβ, stationary_excited, active, scattering]
  ring

/-- The two blocks together have trace one. -/
@[simp] theorem stationary_trace (Γ Δ Ω β κ : ℝ) :
    (stationary Γ Δ Ω β κ).trace = 1 := by
  rw [stationary, block_trace, trace_smul, AtomicPhysics.stationary_trace,
    smul_eq_mul, ofReal_sub, ofReal_one]
  ring

/-- Positivity includes zero drive and vanishing branching fraction. -/
theorem stationary_posSemidef (hΓ : 0 < Γ) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hκ : 0 < κ) (Δ Ω : ℝ) : (stationary Γ Δ Ω β κ).PosSemidef := by
  obtain ⟨hp, hu⟩ := active_bounds hΓ hβ hκ Δ Ω
  exact block_posSemidef ((AtomicPhysics.stationary_posSemidef hΓ Δ Ω).smul
    (Complex.zero_le_real.mpr hp.le)) (sub_nonneg.mpr hu)

/-- The full three-level generator vanishes at this state. -/
theorem stationary_zero (hΓ : 0 < Γ) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hκ : 0 < κ) (Δ Ω : ℝ) :
    generator (drive Δ Ω) (jumps Γ β κ) (stationary Γ Δ Ω β κ) = 0 := by
  apply (stationary_iff hΓ hβ hκ Δ Ω
    (stationary_posSemidef hΓ hβ hκ Δ Ω).isHermitian).mpr
  refine ⟨by simp [stationary], ?_, ?_⟩
  · rw [stationary_excited, stationary_dark hΓ hβ hκ, active, scattering]
    ring
  · rw [stationary, coupled_block, map_smul, AtomicPhysics.stationary_zero hΓ, smul_zero]

/-- The Lindblad channel fixes the equilibrium. -/
theorem stationary_fixed (hΓ : 0 < Γ) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hκ : 0 < κ) (Δ Ω t : ℝ) :
    evolve (drive Δ Ω) (jumps Γ β κ) t (stationary Γ Δ Ω β κ) = stationary Γ Δ Ω β κ :=
  evolve_of_generator_eq_zero (stationary_zero hΓ hβ hκ Δ Ω) t

/-- Complete the driven block to unit trace by adding the missing weight
on the two-level equilibrium. This avoids dividing by its unknown trace. -/
private theorem coupled_eq (hΓ : 0 < Γ) {ρ : Mat} (hh : ρ.IsHermitian) (ht : ρ.trace = 1)
    (hz : generator (AtomicPhysics.drive Δ Ω) (decay Γ) (coupled ρ) = 0) :
    coupled ρ = (↑(1 - dark ρ) : ℂ) • AtomicPhysics.stationary Γ Δ Ω := by
  let B := (dark ρ : ℂ) • AtomicPhysics.stationary Γ Δ Ω
  have hB : B.IsHermitian :=
    (AtomicPhysics.stationary_posSemidef hΓ Δ Ω).isHermitian.smul
      (by simp [IsSelfAdjoint])
  have htr : (coupled ρ + B).trace = 1 := by
    rw [trace_add, trace_fin_two]
    unfold B
    rw [trace_smul, AtomicPhysics.stationary_trace, smul_eq_mul, mul_one, dark,
      conj_eq_iff_re.mp (hh.apply 2 2)]
    rw [trace_fin_three] at ht
    exact ht
  have hgen : generator (AtomicPhysics.drive Δ Ω) (decay Γ) (coupled ρ + B) = 0 := by
    unfold B
    rw [map_add, hz, map_smul, AtomicPhysics.stationary_zero hΓ, smul_zero, zero_add]
  have h := AtomicPhysics.stationary_unique hΓ
    ((hh.submatrix Fin.castSucc).add hB) htr hgen
  rw [ofReal_sub, ofReal_one, sub_smul, one_smul]
  exact eq_sub_of_add_eq h

/-- Any Hermitian trace-one zero of the generator is the state above.
No initial condition on the coherences with the dark level is needed. -/
theorem stationary_unique (hΓ : 0 < Γ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 < κ)
    {ρ : Mat} (hh : ρ.IsHermitian) (ht : ρ.trace = 1)
    (hz : generator (drive Δ Ω) (jumps Γ β κ) ρ = 0) : ρ = stationary Γ Δ Ω β κ := by
  obtain ⟨hb, hp, hs⟩ := (stationary_iff hΓ hβ hκ Δ Ω hh).mp hz
  have hc := coupled_eq hΓ hh ht hs
  have h1 : (ρ 1 1).re = (1 - dark ρ) * excitation Γ Δ Ω := by
    change (coupled ρ 1 1).re = _
    rw [hc, Matrix.smul_apply, smul_eq_mul, AtomicPhysics.stationary_ee, Complex.re_ofReal_mul,
      Complex.ofReal_re]
  rw [h1] at hp
  have hact : 1 - dark ρ = active Γ Δ Ω β κ := by
    have hr := leak_nonneg hΓ hβ.1 Δ Ω
    rw [active, eq_div_iff (by linarith), scattering]
    linear_combination hp
  rw [hact] at hc
  rw [hb, hc, stationary, ← hact, sub_sub_cancel]

end
end PhyslibQuantumMechanics.AtomicPhysics.Shelving
