/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.AtomicPhysics.ShelvingState

/-!
# Matching the brightness of a shelved emitter

## Overview

A bright photon certifies that the decay returned directly to the
ground state. If some decays go to the dark state, a stronger drive
can compensate, up to a ceiling set by the return rate. Once the
bright rate is fixed, the dark population is determined by branching
and return alone. It need not be small even for weak leakage.

## Key results

* `rate_spectrum` expresses the stationary bright rate in the drive parameters.
* `achievable_iff` characterises the range attainable by any finite drive.
* `rate_iff_power` fixes the squared drive for any rate in that range.
* `dark_of_rate` recovers the dark population from the bright rate.
* `benchmark` gives a bright rate of one photon per four lifetimes while
  more than one quarter of the atoms are dark.

## Hypotheses

Assume Markovian shelving and return as in `Shelving`, Γ > 0 and κ > 0.
The inverse problem requires an open bright branch, β < 1. All rates
refer to the stationary state, with no corrections for detection.
-/

namespace PhyslibQuantumMechanics.AtomicPhysics.Shelving

noncomputable section

/-- The limiting bright rate at high intensity. -/
def ceiling (Γ β κ : ℝ) := (1 - β) * κ * Γ / (2 * κ + β * Γ)

/-- The squared Rabi frequency for a target R strictly below the ceiling. -/
def power (Γ Δ β κ R : ℝ) :=
  R * κ * (Γ ^ 2 + 4 * Δ ^ 2) / ((1 - β) * κ * Γ - R * (2 * κ + β * Γ))

variable {Γ Δ Ω β κ R : ℝ}

private theorem den_pos (hΓ : 0 < Γ) (hβ : 0 ≤ β) (hκ : 0 < κ) (Δ Ω : ℝ) :
    0 < κ * (Γ ^ 2 + 4 * Δ ^ 2) + (2 * κ + β * Γ) * Ω ^ 2 := by
  positivity

/-- Line shape of the bright branch. When β = 0 this is the two-level rate. -/
theorem rate_spectrum (hΓ : 0 < Γ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 < κ)
    (Δ Ω : ℝ) :
    brightRate Γ β (stationary Γ Δ Ω β κ) =
    (1 - β) * κ * Γ * Ω ^ 2 / (κ * (Γ ^ 2 + 4 * Δ ^ 2) + (2 * κ + β * Γ) * Ω ^ 2) := by
  rw [stationary_rate hΓ.le hβ]
  have hw := width_pos hΓ Δ Ω
  have hg := hβ.1
  unfold scattering excitation
  have h1 : 0 < κ + β * (Γ * (Ω ^ 2 / width Γ Δ Ω)) := by positivity
  rw [div_eq_div_iff h1.ne' (den_pos hΓ hg hκ Δ Ω).ne']
  field_simp
  unfold width
  ring

/-- Balance between shelving and return fixes the dark weight whenever
the bright branch has nonzero probability. -/
theorem dark_of_rate (hΓ : 0 < Γ) (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hκ : 0 < κ)
    (Δ Ω : ℝ) :
    dark (stationary Γ Δ Ω β κ) =
      β * brightRate Γ β (stationary Γ Δ Ω β κ) / ((1 - β) * κ) := by
  have hc : β ∈ Set.Icc (0 : ℝ) 1 := ⟨hβ.1, hβ.2.le⟩
  rw [stationary_dark hΓ hc hκ, stationary_rate hΓ.le hc]
  have hb := sub_pos.mpr hβ.2
  rw [eq_div_iff (mul_pos hb hκ).ne']
  ring

/-- The finite-drive rate is nonnegative and strictly below the ceiling. -/
theorem rate_bounds (hΓ : 0 < Γ) (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hκ : 0 < κ)
    (Δ Ω : ℝ) :
    brightRate Γ β (stationary Γ Δ Ω β κ) ∈ Set.Ico (0 : ℝ) (ceiling Γ β κ) := by
  have hb := sub_pos.mpr hβ.2
  have h0 := hβ.1
  have hs : 0 < 2 * κ + β * Γ := by positivity
  have hn : 0 < (1 - β) * κ * Γ := by positivity
  have hd := den_pos hΓ h0 hκ Δ Ω
  rw [rate_spectrum hΓ ⟨h0, hβ.2.le⟩ hκ]
  refine ⟨by positivity, ?_⟩
  rw [ceiling, div_lt_div_iff₀ hd hs]
  nlinarith only [mul_pos hn (show 0 < κ * (Γ ^ 2 + 4 * Δ ^ 2) by positivity)]

private theorem margin (hΓ : 0 < Γ) (hβ : 0 ≤ β) (hκ : 0 < κ)
    (hR : R < ceiling Γ β κ) :
    0 < (1 - β) * κ * Γ - R * (2 * κ + β * Γ) :=
  sub_pos.mpr ((lt_div_iff₀ (by positivity : 0 < 2 * κ + β * Γ)).mp hR)

/-- Up to the sign of the real drive, the target rate fixes the drive
uniquely. The strength R = 0 requires switching off the drive. -/
theorem rate_iff_power (hΓ : 0 < Γ) (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hκ : 0 < κ)
    (hR : R < ceiling Γ β κ) (Δ Ω : ℝ) :
    brightRate Γ β (stationary Γ Δ Ω β κ) = R ↔ Ω ^ 2 = power Γ Δ β κ R := by
  rw [rate_spectrum hΓ ⟨hβ.1, hβ.2.le⟩ hκ, power,
    div_eq_iff (den_pos hΓ hβ.1 hκ Δ Ω).ne', eq_div_iff (margin hΓ hβ.1 hκ hR).ne']
  constructor <;> intro h <;> linear_combination h

/-- Every rate in the half-open interval is achieved by a real drive. -/
theorem achievable_iff (hΓ : 0 < Γ) (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hκ : 0 < κ)
    (Δ R : ℝ) :
    (∃ Ω, brightRate Γ β (stationary Γ Δ Ω β κ) = R) ↔
      R ∈ Set.Ico (0 : ℝ) (ceiling Γ β κ) := by
  constructor
  · rintro ⟨Ω, rfl⟩
    exact rate_bounds hΓ hβ hκ Δ Ω
  · rintro ⟨h0, h1⟩
    refine ⟨Real.sqrt (power Γ Δ β κ R), (rate_iff_power hΓ hβ hκ h1 Δ _).mpr ?_⟩
    apply Real.sq_sqrt
    exact div_nonneg (by positivity) (margin hΓ hβ.1 hκ h1).le

/-- In linewidth units a leakage fraction of one per cent and a return
rate of 1/100 give the same bright rate as a two-level atom at Ω = 1,
Δ = −1/2, despite a dark population above one quarter. -/
theorem benchmark (hΩ : Ω ^ 2 = 25/12) :
    brightRate 1 (1/100) (stationary 1 (-1/2) Ω (1/100) (1/100)) = 1/4 ∧
    dark (stationary 1 (-1/2) Ω (1/100) (1/100)) = 25/99 := by
  have hΓ : (0 : ℝ) < 1 := zero_lt_one
  have hβ : (1/100 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hκ : (0 : ℝ) < 1/100 := by norm_num
  rw [rate_spectrum hΓ hβ hκ, stationary_dark hΓ hβ hκ]
  norm_num [scattering, excitation, width, hΩ]

end
end PhyslibQuantumMechanics.AtomicPhysics.Shelving
