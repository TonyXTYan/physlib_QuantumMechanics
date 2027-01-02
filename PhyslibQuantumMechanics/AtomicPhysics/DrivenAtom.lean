/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.AtomicPhysics.OpticalBloch
import PhyslibQuantumMechanics.Dynamics.LindbladChannel
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases

/-!
# From spontaneous emission to the optical Bloch equations

## Overview

Choose ground, excited order. A real drive Ω couples the levels and Δ
is the drive frequency minus the transition frequency. Use angular
frequencies throughout, including for `H/ℏ`. The only jump returns the
atom to the ground state at rate Γ times the excited population.

## Key results

* `generator_density` derives all entries of the generator in Bloch coordinates.
* `bloch_evolve` constructs a solution from the matrix exponential for
  every Hermitian initial matrix of trace one.
* `stationary_posSemidef`, `stationary_fixed` and `stationary_unique`
  identify the unique stationary density matrix for Γ > 0.
* `jump_rate_limit` gives the limiting jump rate for any initial state.

## Hypotheses

This is a two-level system with a constant drive in a rotating frame,
the rotating-wave approximation and a Markovian radiative decay channel.
The linewidth Γ is an input. Motion, extra levels, extra dephasing and
interactions with other atoms are excluded.
-/

namespace PhyslibQuantumMechanics.AtomicPhysics

open Matrix Complex Lindblad Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

/-- Matrices in the basis (ground, excited). -/
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

/-- Rotating-frame Hamiltonian divided by ℏ, with the ground energy set to zero. -/
def drive (Δ Ω : ℝ) : Mat := !![0, ↑(Ω / 2); ↑(Ω / 2), ↑(-Δ)]

/-- The two off-diagonal couplings are real and equal. -/
theorem drive_hermitian (Δ Ω : ℝ) : (drive Δ Ω).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [drive]

/-- A single radiative jump. Use Γ ≥ 0. -/
def decay (Γ : ℝ) (_ : Unit) : Mat := !![0, ↑(Real.sqrt Γ); 0, 0]

/-- Evolution as a function on matrices, also defined on unnormalised jump outputs. -/
def propagate (Γ Δ Ω t : ℝ) (ρ : Mat) : Mat := evolve (drive Δ Ω) (decay Γ) t ρ

/-- At zero time propagation leaves the matrix unchanged. -/
@[simp] theorem propagate_zero (Γ Δ Ω : ℝ) (ρ : Mat) : propagate Γ Δ Ω 0 ρ = ρ := by
  simp [propagate]

/-- A scalar weight can be applied either before or after propagation. -/
theorem propagate_smul (Γ Δ Ω t : ℝ) (c : ℂ) (ρ : Mat) :
    propagate Γ Δ Ω t (c • ρ) = c • propagate Γ Δ Ω t ρ := by
  simp [propagate]

/-- The increment in a Hermitian trace-one matrix. -/
def variation (x y p : ℝ) : Mat :=
  !![↑(-p), ↑(x / 2) + ↑(y / 2) * I; ↑(x / 2) - ↑(y / 2) * I, ↑p]

/-- A Hermitian trace-one matrix in Bloch coordinates.
Positivity further restricts the coordinates to the Bloch ball. -/
def density (x y p : ℝ) : Mat :=
  !![↑(1 - p), ↑(x / 2) + ↑(y / 2) * I; ↑(x / 2) - ↑(y / 2) * I, ↑p]

/-- Every matrix in these coordinates is normalised. -/
theorem density_trace (x y p : ℝ) : (density x y p).trace = 1 := by
  simp [density, trace_fin_two]

/-- Ground state projector. -/
def ground : Mat := density 0 0 0

/-- Both coherences and the excited population vanish in the ground state. -/
theorem ground_eq : ground = !![(1 : ℂ), 0; 0, 0] := by
  simp [ground, density]

/-- The ground state has a positive semidefinite density matrix. -/
theorem ground_posSemidef : ground.PosSemidef := by
  have ha : groundᴴ * ground = ground := by
    rw [ground_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  exact ha ▸ posSemidef_conjTranspose_mul_self ground

/-- Twice the real part of the coherence. -/
def xCoord (ρ : Mat) := 2 * (ρ 0 1).re

/-- Twice the imaginary part of the coherence. -/
def yCoord (ρ : Mat) := 2 * (ρ 0 1).im

/-- Population of the upper level. -/
def population (ρ : Mat) := (ρ 1 1).re

/-- The three Bloch coordinates determine a Hermitian trace-one matrix. -/
theorem density_coords {ρ : Mat} (hh : ρ.IsHermitian) (ht : ρ.trace = 1) :
    density (xCoord ρ) (yCoord ρ) (population ρ) = ρ := by
  have hd : ((ρ 1 1).re : ℂ) = ρ 1 1 := conj_eq_iff_re.mp (hh.apply 1 1)
  rw [trace_fin_two] at ht
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [density, xCoord, yCoord, population, hd, ← eq_sub_of_add_eq ht,
      ← hh.apply 0 1] <;>
    apply Complex.ext <;> simp <;> ring

variable {Γ Δ Ω : ℝ} {ρ : Mat}

/-- The jump part alone resets the atom, without renormalising it. -/
theorem reset (hΓ : 0 ≤ Γ) (ρ : Mat) :
    decay Γ () * ρ * (decay Γ ())ᴴ = ((Γ : ℂ) * ρ 1 1) • ground := by
  rw [ground_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [decay, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  rw [mul_right_comm, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt hΓ]

/-- The three optical Bloch equations are exactly the matrix generator. -/
theorem generator_density (hΓ : 0 ≤ Γ) (Δ Ω x y p : ℝ) :
    generator (drive Δ Ω) (decay Γ) (density x y p) =
    variation (Δ * y - Γ * x / 2) (-Δ * x + Ω * (1 - 2 * p) - Γ * y / 2)
      (Ω * y / 2 - Γ * p) := by
  have cc : (decay Γ ())ᴴ * decay Γ () = !![(0 : ℂ), 0; 0, ↑Γ] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [decay, Matrix.mul_apply, Fin.sum_univ_two, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt hΓ]
  rw [generator_apply, Fintype.sum_unique, show (default : Unit) = () from rfl, reset hΓ,
    Matrix.mul_assoc (density x y p), cc, ground_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [density, variation, drive] <;>
    ring_nf <;> rw [Complex.I_sq] <;> ring

private theorem at_generator (hΓ : 0 ≤ Γ) (Δ Ω : ℝ)
    (hh : ρ.IsHermitian) (ht : ρ.trace = 1) :
    generator (drive Δ Ω) (decay Γ) ρ =
      variation (Δ * yCoord ρ - Γ * xCoord ρ / 2)
        (-Δ * xCoord ρ + Ω * (1 - 2 * population ρ) - Γ * yCoord ρ / 2)
        (Ω * yCoord ρ / 2 - Γ * population ρ) := by
  have a := generator_density hΓ Δ Ω (xCoord ρ) (yCoord ρ) (population ρ)
  rw [density_coords hh ht] at a
  exact a

/-- Real Bloch coordinates of the matrix exponential obey all three scalar equations. -/
theorem bloch_evolve (hΓ : 0 ≤ Γ) (Δ Ω : ℝ) (hh : ρ.IsHermitian) (ht : ρ.trace = 1) :
    Bloch Γ Δ Ω (fun t => xCoord (propagate Γ Δ Ω t ρ))
      (fun t => yCoord (propagate Γ Δ Ω t ρ)) (fun t => population (propagate Γ Δ Ω t ρ)) := by
  have der := fun t i j => hasDerivAt_evolve_entry (drive Δ Ω) (decay Γ) ρ t i j
  have eqn (t : ℝ) := at_generator hΓ Δ Ω
    (isHermitian_evolve (drive_hermitian Δ Ω) (decay Γ) t hh)
    ((trace_evolve_of_matrix _ _ _ _).trans ht)
  constructor
  · intro t
    have d := der t 0 1
    rw [eqn t] at d
    have a := (reCLM.hasFDerivAt.comp_hasDerivAt t d).const_mul 2
    simpa [variation, xCoord, propagate, Function.comp_def, mul_div_cancel₀] using a
  · intro t
    have d := der t 0 1
    rw [eqn t] at d
    have a := (imCLM.hasFDerivAt.comp_hasDerivAt t d).const_mul 2
    simpa [variation, yCoord, propagate, Function.comp_def, mul_div_cancel₀] using a
  · intro t
    have d := der t 1 1
    rw [eqn t] at d
    simpa [variation, population, propagate, Function.comp_def] using
      reCLM.hasFDerivAt.comp_hasDerivAt t d

/-- The stationary density matrix at any detuning for a positive decay rate. -/
def stationary (Γ Δ Ω : ℝ) :=
  density (inPhase Γ Δ Ω) (quadrature Γ Δ Ω) (excitation Γ Δ Ω)

/-- The stationary matrix has trace one. -/
@[simp] theorem stationary_trace (Γ Δ Ω : ℝ) : (stationary Γ Δ Ω).trace = 1 :=
  density_trace _ _ _

/-- The excited diagonal entry gives the stationary population. -/
@[simp] theorem stationary_ee (Γ Δ Ω : ℝ) :
    stationary Γ Δ Ω 1 1 = (excitation Γ Δ Ω : ℂ) := rfl

/-- The stationary density matrix lies in the kernel of the generator. -/
theorem stationary_zero (hΓ : 0 < Γ) (Δ Ω : ℝ) :
    generator (drive Δ Ω) (decay Γ) (stationary Γ Δ Ω) = 0 := by
  obtain ⟨hx, hy, hp⟩ := equilibrium_eq hΓ Δ Ω
  rw [stationary, generator_density hΓ.le, hx, hy, hp]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [variation]

/-- The stationary density matrix is unchanged by the full evolution. -/
theorem stationary_fixed (hΓ : 0 < Γ) (Δ Ω t : ℝ) :
    propagate Γ Δ Ω t (stationary Γ Δ Ω) = stationary Γ Δ Ω :=
  evolve_of_generator_eq_zero (stationary_zero hΓ Δ Ω) t

/-- A Gram factorisation verifies positivity, including the undriven case Ω = 0. -/
theorem stationary_posSemidef (hΓ : 0 < Γ) (Δ Ω : ℝ) : (stationary Γ Δ Ω).PosSemidef := by
  let A : Mat := !![↑Ω, 0; ↑(2 * Δ) - ↑Γ * I, ↑Ω]
  have hd := width_pos hΓ Δ Ω
  have h : stationary Γ Δ Ω = (width Γ Δ Ω)⁻¹ • (Aᴴ * A) := by
    have hc : (width Γ Δ Ω : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [stationary, density, inPhase, quadrature, excitation, A, Complex.real_smul,
        Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring_nf
    all_goals norm_num [Complex.I_sq, width, map_ofNat]; ring
  rw [h]
  exact (posSemidef_conjTranspose_mul_self A).smul (inv_nonneg.mpr hd.le)

/-- No other Hermitian trace-one matrix is a zero of the generator. -/
theorem stationary_unique (hΓ : 0 < Γ) (hh : ρ.IsHermitian) (ht : ρ.trace = 1)
    (hz : generator (drive Δ Ω) (decay Γ) ρ = 0) : ρ = stationary Γ Δ Ω := by
  have h := (bloch_evolve hΓ.le Δ Ω hh ht).relaxes hΓ
  simp only [propagate, evolve_of_generator_eq_zero hz] at h
  have hx := tendsto_nhds_unique tendsto_const_nhds h.1
  have hy := tendsto_nhds_unique tendsto_const_nhds h.2.1
  have hp := tendsto_nhds_unique tendsto_const_nhds h.2.2
  rw [stationary, ← hx, ← hy, ← hp, density_coords hh ht]

/-- Instantaneous rate for the jump operator, computed before normalisation. -/
def jumpRate (Γ : ℝ) (ρ : Mat) := (decay Γ () * ρ * (decay Γ ())ᴴ).trace.re

/-- One radiative decay channel gives rate Γ times the excited population. -/
theorem jumpRate_eq (hΓ : 0 ≤ Γ) (ρ : Mat) : jumpRate Γ ρ = Γ * population ρ := by
  rw [jumpRate, reset hΓ, trace_smul, ground, density_trace]
  simp [population]

/-- The saturated line shape follows from the stationary density matrix. -/
theorem stationary_rate (hΓ : 0 < Γ) (Δ Ω : ℝ) :
    jumpRate Γ (stationary Γ Δ Ω) = Γ * Ω ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2 + 4 * Δ ^ 2) := by
  rw [jumpRate_eq hΓ.le, population, stationary_ee, ofReal_re, excitation, width, mul_div_assoc]

/-- Long-time jump rate obtained from the matrix dynamics. -/
theorem jump_rate_limit (hΓ : 0 < Γ) (Δ Ω : ℝ) (hh : ρ.IsHermitian) (ht : ρ.trace = 1) :
    Tendsto (fun t => jumpRate Γ (propagate Γ Δ Ω t ρ)) atTop (𝓝 (scattering Γ Δ Ω)) := by
  simp only [jumpRate_eq hΓ.le]
  exact (bloch_evolve hΓ.le Δ Ω hh ht).scattering_limit hΓ

/-- A physical input gives a physical output at every forward time. -/
theorem propagate_density (Γ Δ Ω : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hρ : ρ.PosSemidef) (h1 : ρ.trace = 1) :
    (propagate Γ Δ Ω t ρ).PosSemidef ∧ (propagate Γ Δ Ω t ρ).trace = 1 :=
  ⟨posSemidef_evolve (drive_hermitian Δ Ω) (decay Γ) ht hρ,
    (trace_evolve_of_matrix _ _ _ _).trans h1⟩

/-- A population read from the evolving matrix is a probability. -/
theorem population_bounds (Γ Δ Ω : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hρ : ρ.PosSemidef) (h1 : ρ.trace = 1) :
    population (propagate Γ Δ Ω t ρ) ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hp, hn⟩ := propagate_density Γ Δ Ω ht hρ h1
  rw [trace_fin_two] at hn
  have ha := congrArg Complex.re hn
  rw [add_re, one_re] at ha
  have h0 : 0 ≤ (propagate Γ Δ Ω t ρ 0 0).re := (hp.diag_nonneg (i := 0)).1
  exact ⟨(hp.diag_nonneg (i := 1)).1, ha ▸ le_add_of_nonneg_left h0⟩

end
end PhyslibQuantumMechanics.AtomicPhysics
