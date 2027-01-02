/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.AtomicPhysics.ShelvingRates
import PhyslibQuantumMechanics.States.SpinHalf

/-!
# Polarisation and branching between two Zeeman doublets

## Overview

Take a dipole transition between opposite-parity doublets with angular
momenta J = J′ = 1/2. In each doublet the order is +1/2, −1/2. The
transition matrices have upper-state rows and lower-state columns. Label
the three spherical components by 0, 1, 2 for σ⁺, π, σ⁻. Four commutator
identities determine the three matrices up to a common complex amplitude.

## Key results

* `vector_unique` derives the angular factors from the spin ladder relations.
* `selection` gives the exact allowed lines. `strength_sum` normalises
  the radiative weights for each upper state.
* `sigmaPlus` isolates one driven transition. `resolvedJumps_eq` recovers
  the three shelving jumps, including a prescribed incoherent return.
* `benchmark_rates` realises one per cent leakage with a polarisation-selective
  reservoir. In an isotropic reservoir the same doublets give one third.

## Hypotheses

Assume a rank-one spherical tensor between the doublets and a nonzero
reduced dipole amplitude. The radial factor and common frequency dependence
are absorbed into the overall rate. The reservoir supplies independent
Markovian σ⁺ and π channels with specified nonnegative relative weights.
These weights describe the emission environment, not the incident laser or
the probability of detection. Assume a pure σ⁺ drive, the unused upper
sublevel initially empty, no other pumps into it and a separate incoherent
transfer between lower sublevels. Use the rotating frame and jump phases
of `Shelving`, with the uncoupled dark level at zero energy.
-/

namespace PhyslibQuantumMechanics.AtomicPhysics.Zeeman

open Matrix Complex SpinHalf
noncomputable section

/-- A transition from the lower to the upper spin doublet. -/
abbrev Line := Matrix (Fin 2) (Fin 2) ℂ

/-- The spin raising matrix J₊ in units of ℏ. -/
def raiseSpin : Line := !![0, 1; 0, 0]

/-- The spin lowering matrix J₋ in units of ℏ. -/
def lowerSpin : Line := !![0, 0; 1, 0]

/-- Rank-one tensor identities in the two spin bases. The z operator
is twice the angular momentum component, in units of ℏ. -/
structure VectorDipole (D : Fin 3 → Line) : Prop where
  axial : axisMatrix 0 0 1 * D 1 = D 1 * axisMatrix 0 0 1
  middle : raiseSpin * D 2 - D 2 * raiseSpin = (Real.sqrt 2 : ℂ) • D 1
  raising : raiseSpin * D 1 - D 1 * raiseSpin = (Real.sqrt 2 : ℂ) • D 0
  lowering : lowerSpin * D 1 - D 1 * lowerSpin = (Real.sqrt 2 : ℂ) • D 2

/-- Spherical components with π amplitude one on the positive sublevels. -/
def dipole : Fin 3 → Line :=
  ![-(Real.sqrt 2 : ℂ) • raiseSpin, axisMatrix 0 0 1, (Real.sqrt 2 : ℂ) • lowerSpin]

private theorem sqrt_sq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  rw [← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem sqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (by positivity)

/-- The three angular matrices realise the tensor identities. -/
theorem vector_dipole : VectorDipole dipole := by
  constructor
  · rfl
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dipole, raiseSpin, lowerSpin, axisMatrix, sqrt_sq]
  all_goals norm_num

/-- The commutators leave only one free complex matrix element. -/
theorem vector_unique {D : Fin 3 → Line} (h : VectorDipole D) (q : Fin 3) :
    D q = D 1 0 0 • dipole q := by
  have tr := congrArg Matrix.trace h.middle
  rw [trace_sub, trace_mul_comm, sub_self, trace_smul, smul_eq_mul, trace_fin_two] at tr
  have ht := (mul_eq_zero.mp tr.symm).resolve_left sqrt_ne
  have h01 := congrArg (fun A : Line => A 0 1) h.axial
  have h10 := congrArg (fun A : Line => A 1 0) h.axial
  simp [axisMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
  have hz : D 1 = D 1 0 0 • dipole 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dipole, axisMatrix]
    · linear_combination h01 / 2
    · linear_combination -h10 / 2
    · linear_combination ht
  fin_cases q
  · apply smul_right_injective Line sqrt_ne
    change (Real.sqrt 2 : ℂ) • D 0 = (Real.sqrt 2 : ℂ) • (D 1 0 0 • dipole 0)
    rw [← h.raising, smul_comm, ← vector_dipole.raising]
    conv_lhs => rw [hz, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
  · exact hz
  · apply smul_right_injective Line sqrt_ne
    change (Real.sqrt 2 : ℂ) • D 2 = (Real.sqrt 2 : ℂ) • (D 1 0 0 • dipole 2)
    rw [← h.lowering, smul_comm, ← vector_dipole.lowering]
    conv_lhs => rw [hz, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]

/-- Angular line strength in units of the total isotropic strength. -/
def strength (q : Fin 3) (e g : Fin 2) : ℝ := normSq (dipole q e g) / 3

/-- For a covariant dipole the total strength per upper sublevel
is three times the squared π amplitude. Each line carries its angular fraction. -/
theorem strength_eq {D : Fin 3 → Line} (h : VectorDipole D) (q : Fin 3) (e g : Fin 2) :
    normSq (D q e g) = 3 * normSq (D 1 0 0) * strength q e g := by
  rw [vector_unique h q, Matrix.smul_apply, smul_eq_mul, map_mul, strength]
  ring

/-- A line has positive strength exactly when the upper minus lower
magnetic quantum number is the photon's axial projection 1 − q. Here e and g
index m = 1/2 − e and m = 1/2 − g. -/
theorem selection (q : Fin 3) (e g : Fin 2) :
    0 < strength q e g ↔ (g.val : ℤ) - e.val = 1 - q.val := by
  fin_cases q <;> fin_cases e <;> fin_cases g <;>
    norm_num [strength, dipole, raiseSpin, lowerSpin, axisMatrix,
      Complex.normSq_ofReal, Real.mul_self_sqrt]

/-- Summing over both final sublevels and all polarisations gives unity. -/
theorem strength_sum (e : Fin 2) :
    ∑ q, ∑ g, strength q e g = 1 := by
  fin_cases e <;>
    norm_num [Fin.sum_univ_three, Fin.sum_univ_two, strength, dipole, raiseSpin,
      lowerSpin, axisMatrix, Complex.normSq_ofReal, Real.mul_self_sqrt]

/-- Coherent drive in spherical components. -/
def coupling (E : Fin 3 → ℂ) : Line := ∑ q, E q • dipole q

/-- Each matrix entry samples just one spherical component, even
when the incident field is a coherent superposition. -/
theorem coupling_eq (E : Fin 3 → ℂ) :
    coupling E = !![E 1, -(E 0 * (Real.sqrt 2 : ℂ)); E 2 * (Real.sqrt 2 : ℂ), -E 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coupling, Fin.sum_univ_three, dipole, axisMatrix, raiseSpin, lowerSpin,
      Matrix.smul_apply]

/-- For equal incoherent populations in the two lower sublevels the
averaged sum of squared excitation amplitudes equals the field intensity
in the chosen units. The identity is independent of polarisation. -/
theorem unpolarised (E : Fin 3 → ℂ) :
    (∑ g, ∑ e, normSq (coupling E e g)) / 2 = ∑ q, normSq (E q) := by
  simp [coupling_eq, Fin.sum_univ_two, Fin.sum_univ_three, Complex.normSq_ofReal,
    Real.mul_self_sqrt]
  ring

/-- Pure σ⁺ light drives only m = −1/2 to m′ = +1/2. -/
theorem sigmaPlus (a : ℂ) :
    coupling ![a, 0, 0] = (-(a * (Real.sqrt 2 : ℂ))) • raiseSpin := by
  rw [coupling_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [raiseSpin]

/-- Rate of the m′ = +1/2 to m = −1/2 transition for isotropic linewidth
γ and relative σ⁺ mode weight s. -/
def circular (γ s : ℝ) : ℝ := γ * s * strength 0 0 1

/-- Rate of the m′ = +1/2 to m = +1/2 transition for relative π weight p. -/
def linear (γ p : ℝ) : ℝ := γ * p * strength 1 0 0

/-- Linewidth of the upper sublevel selected by σ⁺. -/
def linewidth (γ s p : ℝ) : ℝ := circular γ s + linear γ p

/-- Dark branching fraction, used only when the total linewidth is positive. -/
def leakage (γ s p : ℝ) : ℝ := linear γ p / linewidth γ s p

/-- The angular matrix elements give a two-to-one ratio at equal weights. -/
theorem partial_rates (γ s p : ℝ) :
    circular γ s = γ * s * (2 / 3) ∧ linear γ p = γ * p * (1 / 3) := by
  norm_num [circular, linear, strength, dipole, raiseSpin, axisMatrix,
    Complex.normSq_ofReal, Real.mul_self_sqrt]

variable {γ s p : ℝ}

/-- A positive mode density in at least one allowed channel suffices. -/
theorem linewidth_pos (hγ : 0 < γ) (hs : 0 ≤ s) (_hp : 0 ≤ p) (h : 0 < s + p) :
    0 < linewidth γ s p := by
  rw [linewidth, (partial_rates γ s p).1, (partial_rates γ s p).2]
  nlinarith [mul_pos hγ h, mul_nonneg hγ.le hs]

/-- Branching is independent of the common positive decay scale. -/
theorem leakage_eq (hγ : 0 < γ) (hs : 0 ≤ s) (hp : 0 ≤ p) (h : 0 < s + p) :
    leakage γ s p = p / (2 * s + p) := by
  rw [leakage, div_eq_div_iff (linewidth_pos hγ hs hp h).ne' (by linarith : 2 * s + p ≠ 0),
    linewidth, (partial_rates γ s p).1, (partial_rates γ s p).2]
  ring

/-- The two branch fractions form a probability distribution. -/
theorem branching (hγ : 0 < γ) (hs : 0 ≤ s) (hp : 0 ≤ p) (h : 0 < s + p) :
    leakage γ s p ∈ Set.Icc (0 : ℝ) 1 ∧
    circular γ s / linewidth γ s p + leakage γ s p = 1 := by
  constructor
  · rw [leakage_eq hγ hs hp h]
    exact ⟨div_nonneg hp (by linarith), (div_le_one (by linarith : 0 < 2 * s + p)).mpr
      (by linarith)⟩
  · rw [leakage, ← add_div]
    exact div_self (linewidth_pos hγ hs hp h).ne'

/-- An isotropic reservoir fixes the dark fraction at 1/3 regardless
of the incident drive amplitude. -/
theorem isotropic (hγ : 0 < γ) : linewidth γ 1 1 = γ ∧ leakage γ 1 1 = 1/3 := by
  rw [leakage_eq hγ zero_le_one zero_le_one (by norm_num), linewidth,
    (partial_rates γ 1 1).1, (partial_rates γ 1 1).2]
  constructor <;> ring

/-- The two polarisation-resolved decays and the independent return,
ordered as bright, shelving and repumping. Basis order is lower −,
upper +, lower +. -/
def resolvedJumps (γ s p κ : ℝ) : Fin 3 → Shelving.Mat :=
  ![single 0 1 ↑(Real.sqrt (circular γ s)), single 2 1 ↑(Real.sqrt (linear γ p)),
    single 0 2 ↑(Real.sqrt κ)]

/-- The polarisation-resolved jumps match the shelving model exactly.
The identities on rates hold at either endpoint, including a closed
bright or dark branch. For a physical return take κ ≥ 0. -/
theorem resolvedJumps_eq (hγ : 0 < γ) (hs : 0 ≤ s) (hp : 0 ≤ p) (h : 0 < s + p)
    (κ : ℝ) :
    resolvedJumps γ s p κ = Shelving.jumps (linewidth γ s p) (leakage γ s p) κ := by
  have hd : leakage γ s p * linewidth γ s p = linear γ p :=
    div_mul_cancel₀ _ (linewidth_pos hγ hs hp h).ne'
  have hb : (1 - leakage γ s p) * linewidth γ s p = circular γ s := by
    rw [sub_mul, hd, one_mul, linewidth]
    ring
  rw [resolvedJumps, Shelving.jumps, hd, hb]

/-- At a fixed positive total linewidth every fraction β in the unit
interval is realised by a unique pair of nonnegative mode weights.
The common scale is chosen to equal the target linewidth. -/
theorem design (hγ : 0 < γ) (hs : 0 ≤ s) (hp : 0 ≤ p) (h : 0 < s + p) (β : ℝ) :
    linewidth γ s p = γ ∧ leakage γ s p = β ↔ s = 3 * (1 - β) / 2 ∧ p = 3 * β := by
  constructor
  · rintro ⟨hw, hb⟩
    rw [leakage, hw, div_eq_iff hγ.ne', (partial_rates γ s p).2] at hb
    rw [linewidth, (partial_rates γ s p).1, (partial_rates γ s p).2] at hw
    constructor
    · apply mul_left_cancel₀ hγ.ne'
      linear_combination 3/2 * hw - 3/2 * hb
    · apply mul_left_cancel₀ hγ.ne'
      linear_combination 3 * hb
  · rintro ⟨hs', hp'⟩
    rw [leakage_eq hγ hs hp h, linewidth, (partial_rates γ s p).1,
      (partial_rates γ s p).2, hs', hp']
    constructor
    · ring
    · rw [show 2 * (3 * (1 - β) / 2) + 3 * β = 3 by ring]
      ring

/-- Polarisation-selective reservoir giving a one per cent leak at unit linewidth. -/
theorem benchmark_rates :
    linewidth 1 (297/200) (3/100) = 1 ∧ leakage 1 (297/200) (3/100) = 1/100 := by
  apply (design zero_lt_one (by norm_num) (by norm_num) (by norm_num) _).mpr
  norm_num

/-- The previous shelving benchmark including the incoherent return. -/
theorem benchmark_jumps :
    resolvedJumps 1 (297/200) (3/100) (1/100) = Shelving.jumps 1 (1/100) (1/100) := by
  rw [resolvedJumps_eq zero_lt_one (by norm_num) (by norm_num) (by norm_num),
    benchmark_rates.1, benchmark_rates.2]

/-- Nonnegative weights that realise any target β, including both endpoints. -/
theorem design_exists (hγ : 0 < γ) {β : ℝ} (hb : β ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s p : ℝ, 0 ≤ s ∧ 0 ≤ p ∧ 0 < s + p ∧ linewidth γ s p = γ ∧ leakage γ s p = β := by
  have hs : 0 ≤ 3 * (1 - β) / 2 := by linarith [hb.2]
  have hp : 0 ≤ 3 * β := by linarith [hb.1]
  have h : 0 < 3 * (1 - β) / 2 + 3 * β := by linarith [hb.1]
  exact ⟨_, _, hs, hp, h, (design hγ hs hp h β).mpr ⟨rfl, rfl⟩⟩

end
end PhyslibQuantumMechanics.AtomicPhysics.Zeeman
