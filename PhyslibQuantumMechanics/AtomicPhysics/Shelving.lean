/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.AtomicPhysics.DrivenAtom

/-!
# A driven transition with shelving and repumping

## Overview

In the order ground, excited, dark, the laser drives only the first
two states. The excited state decays at total rate Γ. A fraction β of
these decays takes the atom off the driven transition, into the dark
state. An incoherent return of rate κ can bring it back without an
excitation by the laser. Only the excited-to-ground branch is bright.

## Key results

* `bright_reset` gives the output of the bright jump on any input.
* `generator_eq` expands the three independent jumps.
* `generator_dark` gives the balance of inflow and outflow of dark atoms.
* `propagate_density` applies the quantum channel to all three levels.

## Hypotheses

Use a constant rotating-frame drive, laser minus atom detuning Δ,
independent Markovian jumps and no additional dephasing. The energy
of the dark state is set to zero. All frequencies are angular. Use
nonnegative Γ and κ, and β between zero and one.
-/

namespace PhyslibQuantumMechanics.AtomicPhysics.Shelving

open Matrix Complex Lindblad
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

/-- Ground, excited and dark, in that order. -/
abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

/-- Rotating-frame Hamiltonian divided by ℏ. Only the ground and excited
states are coupled coherently. -/
def drive (Δ Ω : ℝ) : Mat :=
  !![0, ↑(Ω / 2), 0; ↑(Ω / 2), ↑(-Δ), 0; 0, 0, 0]

/-- Real symmetric drive at every detuning. -/
theorem drive_hermitian (Δ Ω : ℝ) : (drive Δ Ω).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [drive]

/-- The jumps are bright emission, shelving and incoherent return.
The first two rates add to the population linewidth Γ. -/
def jumps (Γ β κ : ℝ) : Fin 3 → Mat :=
  ![single 0 1 ↑(Real.sqrt ((1 - β) * Γ)), single 2 1 ↑(Real.sqrt (β * Γ)),
    single 0 2 ↑(Real.sqrt κ)]

/-- Dark-state population. For a subnormalised state this is the weight
in the dark state before conditioning. -/
def dark (ρ : Mat) := (ρ 2 2).re

/-- Instantaneous bright photon rate. Leakage and return are unobserved. -/
def brightRate (Γ β : ℝ) (ρ : Mat) :=
  (jumps Γ β 0 0 * ρ * (jumps Γ β 0 0)ᴴ).trace.re

variable {Γ Δ Ω β κ : ℝ}

private theorem gain {r : ℝ} (hr : 0 ≤ r) (i j : Fin 3) (ρ : Mat) :
    single i j (Real.sqrt r : ℂ) * ρ * (single i j (Real.sqrt r : ℂ))ᴴ =
    single i i ((r : ℂ) * ρ j j) := by
  rw [conjTranspose_single, single_mul_mul_single, Complex.star_def, conj_ofReal,
    mul_right_comm, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt hr]

private theorem loss {r : ℝ} (hr : 0 ≤ r) (i j : Fin 3) :
    (single i j (Real.sqrt r : ℂ))ᴴ * single i j (Real.sqrt r : ℂ) =
    single j j (r : ℂ) := by
  rw [conjTranspose_single, single_mul_single_same, Complex.star_def, conj_ofReal,
    ← sq, ← Complex.ofReal_pow, Real.sq_sqrt hr]

/-- The bright jump puts all its output weight in the ground state. -/
theorem bright_reset (hΓ : 0 ≤ Γ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (κ : ℝ) (ρ : Mat) :
    jumps Γ β κ 0 * ρ * (jumps Γ β κ 0)ᴴ =
    single 0 0 (↑((1 - β) * Γ) * ρ 1 1) :=
  gain (mul_nonneg (sub_nonneg.mpr hβ.2) hΓ) 0 1 ρ

/-- The bright jump has the same output for every return rate. -/
theorem brightRate_trace (Γ β κ : ℝ) (ρ : Mat) :
    brightRate Γ β ρ = (jumps Γ β κ 0 * ρ * (jumps Γ β κ 0)ᴴ).trace.re := rfl

/-- The bright jump alone cannot produce an immediate second bright emission. -/
theorem brightRate_reset (hΓ : 0 ≤ Γ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (κ : ℝ) (ρ : Mat) :
    brightRate Γ β (jumps Γ β κ 0 * ρ * (jumps Γ β κ 0)ᴴ) = 0 := by
  rw [brightRate, bright_reset hΓ hβ, bright_reset hΓ hβ]
  simp

/-- The radiative branch rate times the excited population. -/
theorem brightRate_eq (hΓ : 0 ≤ Γ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (ρ : Mat) :
    brightRate Γ β ρ = (1 - β) * Γ * (ρ 1 1).re := by
  rw [brightRate, bright_reset hΓ hβ, trace_single_eq_same, Complex.re_ofReal_mul]

/-- Separate the incoherent inflows from the half-loss of the row and
column in each density matrix entry. -/
theorem generator_eq (hΓ : 0 ≤ Γ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 ≤ κ)
    (Δ Ω : ℝ) (ρ : Mat) :
    generator (drive Δ Ω) (jumps Γ β κ) ρ =
      (-I) • (drive Δ Ω * ρ - ρ * drive Δ Ω) +
      (single 0 0 (↑((1 - β) * Γ) * ρ 1 1) + single 2 2 (↑(β * Γ) * ρ 1 1) +
        single 0 0 ((κ : ℂ) * ρ 2 2)) -
      (1 / 2 : ℂ) • ((single 1 1 (Γ : ℂ) + single 2 2 (κ : ℂ)) * ρ +
        ρ * (single 1 1 (Γ : ℂ) + single 2 2 (κ : ℂ))) := by
  have h1 := mul_nonneg (sub_nonneg.mpr hβ.2) hΓ
  have h2 := mul_nonneg hβ.1 hΓ
  have hl : single 1 1 (Γ : ℂ) =
      (single 1 1 (↑((1 - β) * Γ) : ℂ) + single 1 1 (↑(β * Γ) : ℂ) : Mat) := by
    rw [← single_add, ← Complex.ofReal_add, show (1 - β) * Γ + β * Γ = Γ by ring]
  have j0 : jumps Γ β κ 0 = single 0 1 ↑(Real.sqrt ((1 - β) * Γ)) := rfl
  have j1 : jumps Γ β κ 1 = single 2 1 ↑(Real.sqrt (β * Γ)) := rfl
  have j2 : jumps Γ β κ 2 = single 0 2 ↑(Real.sqrt κ) := rfl
  rw [generator_apply, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib]
  simp only [Matrix.mul_assoc ρ, ← Finset.sum_mul, ← Finset.mul_sum, Fin.sum_univ_three,
    j0, j1, j2, gain h1, gain h2, gain hκ, loss h1, loss h2, loss hκ]
  rw [hl, ← add_sub_assoc]

/-- The dark state gains population through leakage and loses it through return.
This identity applies to arbitrary input matrices, including subnormalised states. -/
theorem generator_dark (hΓ : 0 ≤ Γ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 ≤ κ)
    (Δ Ω : ℝ) (ρ : Mat) :
    generator (drive Δ Ω) (jumps Γ β κ) ρ 2 2 = ↑(β * Γ) * ρ 1 1 - (κ : ℂ) * ρ 2 2 := by
  rw [generator_eq hΓ hβ hκ]
  simp [drive, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, single_apply]
  ring

/-- The Lindblad channel sends every density matrix to another density matrix. -/
theorem propagate_density (Γ Δ Ω β κ : ℝ) {t : ℝ} (ht : 0 ≤ t) {ρ : Mat}
    (hρ : ρ.PosSemidef) (h1 : ρ.trace = 1) :
    (evolve (drive Δ Ω) (jumps Γ β κ) t ρ).PosSemidef ∧
    (evolve (drive Δ Ω) (jumps Γ β κ) t ρ).trace = 1 :=
  ⟨posSemidef_evolve (drive_hermitian Δ Ω) (jumps Γ β κ) ht hρ,
    (trace_evolve_of_matrix _ _ _ _).trans h1⟩

end
end PhyslibQuantumMechanics.AtomicPhysics.Shelving
