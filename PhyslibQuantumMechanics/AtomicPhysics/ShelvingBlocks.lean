/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.AtomicPhysics.Shelving

/-!
# The driven block of a shelved atom

## Overview

In the two-dimensional driven subspace, leakage subtracts exactly the
net probability current into the dark state from the ground-state
equation. Thus at stationarity the driven block satisfies the original
two-level equation, with a generally smaller trace. The two coherences
linking it to the dark state vanish because the return rate is positive.

## Key results

* `coupled_generator` gives the current term for any input.
* `stationary_iff` separates the three-level steady-state problem into
  a two-level equation, balance of dark population and zero cross terms.

## Hypotheses

Use the rotating-frame Hamiltonian and independent jumps of `Shelving`.
The stationary equivalence uses positive linewidth and return rate.
It does not assume a normalised state or a nonzero drive.
-/

namespace PhyslibQuantumMechanics.AtomicPhysics.Shelving

open Matrix Complex Lindblad
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

/-- Restriction to the ground and excited levels, without renormalising. -/
def coupled (ρ : Mat) : AtomicPhysics.Mat := ρ.submatrix Fin.castSucc Fin.castSucc

/-- A two-level block and a real weight on the dark state. -/
def block (A : AtomicPhysics.Mat) (w : ℝ) : Mat :=
  !![A 0 0, A 0 1, 0; A 1 0, A 1 1, 0; 0, 0, ↑w]

/-- Restricting a block recovers the original two-level matrix. -/
@[simp] theorem coupled_block (A : AtomicPhysics.Mat) (w : ℝ) :
    coupled (block A w) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block, coupled]

/-- The dark weight in the block matrix. -/
@[simp] theorem dark_block (A : AtomicPhysics.Mat) (w : ℝ) :
    dark (block A w) = w := Complex.ofReal_re _

/-- Total weight splits as a sum over the two subspaces. -/
theorem block_trace (A : AtomicPhysics.Mat) (w : ℝ) :
    (block A w).trace = A.trace + (w : ℂ) := by
  rw [trace_fin_three, trace_fin_two]
  rfl

/-- A positive block and a nonnegative weight make a positive matrix. -/
theorem block_posSemidef {A : AtomicPhysics.Mat} (hA : A.PosSemidef) {w : ℝ} (hw : 0 ≤ w) :
    (block A w).PosSemidef := by
  let U : Matrix (Fin 3) (Fin 2) ℂ := !![1,0; 0,1; 0,0]
  let D : Mat := single 2 2 1
  have hd : D.PosSemidef := by
    have e : Dᴴ * D = D := by simp [D]
    exact e ▸ posSemidef_conjTranspose_mul_self D
  have h : block A w = U * A * Uᴴ + w • D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [block, U, D, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        Complex.real_smul]
  rw [h]
  exact (hA.mul_mul_conjTranspose_same U).add (hd.smul hw)

variable {Γ Δ Ω β κ : ℝ} {ρ : Mat}

/-- The only change to the two-level equation is a current out of the
ground state, equal to the net rate of increase of dark population. -/
theorem coupled_generator (hΓ : 0 ≤ Γ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 ≤ κ)
    (Δ Ω : ℝ) (ρ : Mat) :
    coupled (generator (drive Δ Ω) (jumps Γ β κ) ρ) =
      generator (AtomicPhysics.drive Δ Ω) (decay Γ) (coupled ρ) -
      single 0 0 (generator (drive Δ Ω) (jumps Γ β κ) ρ 2 2) := by
  have loss : (decay Γ ())ᴴ * decay Γ () = !![(0 : ℂ), 0; 0, ↑Γ] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [decay, Matrix.mul_apply, Fin.sum_univ_two, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt hΓ]
  rw [generator_dark hΓ hβ hκ, generator_eq hΓ hβ hκ, generator_apply, Fintype.sum_unique,
    show (default : Unit) = () from rfl, reset hΓ, Matrix.mul_assoc (coupled ρ), loss,
    ground_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coupled, drive, AtomicPhysics.drive, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_two, single_apply] <;> ring

private theorem cross (hΓ : 0 ≤ Γ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 ≤ κ)
    (Δ Ω : ℝ) (ρ : Mat) :
    2 * generator (drive Δ Ω) (jumps Γ β κ) ρ 0 2 =
      -(κ : ℂ) * ρ 0 2 - I * Ω * ρ 1 2 ∧
    2 * generator (drive Δ Ω) (jumps Γ β κ) ρ 1 2 =
      -I * Ω * ρ 0 2 - (↑Γ + ↑κ - 2 * I * Δ) * ρ 1 2 := by
  rw [generator_eq hΓ hβ hκ]
  constructor <;> simp [drive, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_three, single_apply] <;> ring

private theorem off_block_zero (hΓ : 0 < Γ) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hκ : 0 < κ) (hz : generator (drive Δ Ω) (jumps Γ β κ) ρ = 0) :
    ρ 0 2 = 0 ∧ ρ 1 2 = 0 := by
  obtain ⟨h0, h1⟩ := cross hΓ.le hβ hκ.le Δ Ω ρ
  rw [hz, Matrix.zero_apply, mul_zero] at h0 h1
  have hc : (κ : ℂ) * (↑Γ + ↑κ - 2 * I * Δ) + Ω ^ 2 ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp [sq] at he
    nlinarith [mul_pos hκ (add_pos hΓ hκ)]
  have hy : ρ 1 2 = 0 := by
    apply (mul_eq_zero.mp (show ((κ : ℂ) * (↑Γ + ↑κ - 2 * I * Δ) + Ω ^ 2) * ρ 1 2 = 0 from
      ?_)).resolve_left hc
    linear_combination (κ : ℂ) * h1 - I * Ω * h0 + (Ω : ℂ)^2 * ρ 1 2 * I_sq
  rw [hy, mul_zero, sub_zero] at h0
  exact ⟨(mul_eq_zero.mp h0.symm).resolve_left (neg_ne_zero.mpr
    (ofReal_ne_zero.mpr hκ.ne')), hy⟩

private theorem as_block (hh : ρ.IsHermitian) (h0 : ρ 0 2 = 0) (h1 : ρ 1 2 = 0) :
    ρ = block (coupled ρ) (dark ρ) := by
  have hd := conj_eq_iff_re.mp (hh.apply 2 2)
  have h2 : ρ 2 0 = 0 := by rw [← hh.apply 2 0, h0, star_zero]
  have h3 : ρ 2 1 = 0 := by rw [← hh.apply 2 1, h1, star_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coupled, block, dark, hd, h0, h1, h2, h3]

/-- Necessary and sufficient conditions on the blocks, including the vanishing
of the dark coherences. The driven block itself is not rescaled to trace one. -/
theorem stationary_iff (hΓ : 0 < Γ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 < κ)
    (Δ Ω : ℝ) (hh : ρ.IsHermitian) :
    generator (drive Δ Ω) (jumps Γ β κ) ρ = 0 ↔
      ρ = block (coupled ρ) (dark ρ) ∧ β * Γ * (ρ 1 1).re = κ * dark ρ ∧
      generator (AtomicPhysics.drive Δ Ω) (decay Γ) (coupled ρ) = 0 := by
  have hc := coupled_generator hΓ.le hβ hκ.le Δ Ω ρ
  have hd := generator_dark hΓ.le hβ hκ.le Δ Ω ρ
  constructor
  · intro hz
    obtain ⟨h0, h1⟩ := off_block_zero hΓ hβ hκ hz
    refine ⟨as_block hh h0 h1, ?_, ?_⟩
    · rw [hz, Matrix.zero_apply] at hd
      have h := congrArg Complex.re hd.symm
      rw [sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, zero_re] at h
      exact sub_eq_zero.mp h
    · rw [hz, Matrix.zero_apply, single_zero, sub_zero] at hc
      exact hc.symm
  · rintro ⟨hb, hp, hs⟩
    have h0 : ρ 0 2 = 0 := by rw [hb]; rfl
    have h1 : ρ 1 2 = 0 := by rw [hb]; rfl
    have hG : (generator (drive Δ Ω) (jumps Γ β κ) ρ).IsHermitian :=
      (conjTranspose_generator (drive_hermitian Δ Ω) _ _).trans (by rw [hh.eq])
    have hdd : dark (generator (drive Δ Ω) (jumps Γ β κ) ρ) = 0 := by
      rw [dark, hd, sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hp]
      exact sub_self _
    obtain ⟨h02, h12⟩ := cross hΓ.le hβ hκ.le Δ Ω ρ
    rw [h0, h1, mul_zero, mul_zero, sub_zero] at h02 h12
    rw [as_block hG ((mul_eq_zero.mp h02).resolve_left (by norm_num))
      ((mul_eq_zero.mp h12).resolve_left (by norm_num)), hc, hs, hdd]
    rw [← conj_eq_iff_re.mp (hG.apply 2 2), show
      (generator (drive Δ Ω) (jumps Γ β κ) ρ 2 2).re = 0 from hdd]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block]

end
end PhyslibQuantumMechanics.AtomicPhysics.Shelving
