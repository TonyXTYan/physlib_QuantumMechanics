/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.SchmidtBlock

/-!
# A two-mode witness in a number-resolved Schmidt basis

The input is a finite pure state in Schmidt form. Local basis phases
absorb the phases of the coefficients, so real coefficients suffice.
For any two indices the tested mass is the sum of their squared
coefficients. The rest of the state contributes a deterministic table.
-/

namespace PhyslibQuantumMechanics.NumberSSR.Schmidt

open Matrix TwoQubit Real
open scoped ComplexOrder Kronecker

noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-- In these local bases only matched indices have nonzero amplitude. -/
def amplitude (c : ι → ℝ) (p : ι × ι) : ℂ := if p.1 = p.2 then c p.1 else 0

def pure (c : ι → ℝ) := vecMulVec (amplitude c) (star (amplitude c))

theorem positive (c : ι → ℝ) : (pure c).PosSemidef :=
  posSemidef_vecMulVec_self_star _

variable [Fintype ι] {c : ι → ℝ} {i j : ι}

theorem normalised (hc : ∑ r, c r ^ 2 = 1) : (pure c).trace = 1 := by
  have h := congrArg Complex.ofReal hc
  simpa [pure, trace_vecMulVec, dotProduct, Fintype.sum_prod_type, amplitude, ite_mul,
    mul_ite, sq] using h

theorem mean (c : ι → ℝ) (X Y : Matrix ι ι ℂ) :
    (pure c * (X ⊗ₖ Y)).trace =
    ∑ r, ∑ s, X r s * ((c r : ℂ) * (c s * Y r s)) := by
  simp only [trace, diag_apply, Matrix.mul_apply, pure, vecMulVec_apply,
    kroneckerMap_apply, Pi.star_apply, Fintype.sum_prod_type]
  simp [amplitude, ite_mul, mul_ite, apply_ite (starRingEnd ℂ)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- Polynomial form avoids dividing by the tested mass. -/
def block (a b : ℝ) (X Y : Q) : ℂ :=
  X 0 0 * (a * (a * Y 0 0)) + X 0 1 * (a * (b * Y 0 1)) +
  X 1 0 * (b * (a * Y 1 0)) + X 1 1 * (b * (b * Y 1 1))

theorem lift_mean (hc : ∑ r, c r ^ 2 = 1) (h : i ≠ j) (X Y : Q) (u v : ℂ) :
    (pure c * (lift i j X u ⊗ₖ lift i j Y v)).trace =
    block (c i) (c j) X Y + (1 - (c i : ℂ) ^ 2 - (c j : ℂ) ^ 2) * u * v := by
  rw [mean]
  let f (r : ι) := ∑ s, lift i j X u r s * ((c r : ℂ) * (c s * lift i j Y v r s))
  let g (r : ι) := (c r : ℂ) ^ 2 * u * v
  have hs : ∑ r, g r = u * v := by
    have hn := congrArg Complex.ofReal hc
    push_cast at hn
    simp only [g, ← Finset.sum_mul, hn, one_mul]
  have e (r : ι) : f r = g r + (if r = i then f i - g i else 0) +
      (if r = j then f j - g j else 0) := by
    by_cases hi : r = i
    · subst r; simp [h]
    by_cases hj : r = j
    · subst r; simp [h.symm]
    unfold f
    rw [row h]
    simp [lift, hi, hj, g]
    ring
  change ∑ r, f r = _
  rw [Finset.sum_congr rfl (fun r _ => e r)]
  simp only [Finset.sum_add_distrib, hs, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [f, row h]
  simp [g, lift, h, h.symm, block]
  ring

/-- The normalised ket on the selected modes, used only to choose axes. -/
def pair (a b : ℝ) (hp : 0 < a ^ 2 + b ^ 2) : Ket where
  C := !![(a / √(a ^ 2 + b ^ 2) : ℝ), 0; 0, (b / √(a ^ 2 + b ^ 2) : ℝ)]
  unit := by
    simp only [trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
    simp
    have ha := Real.sq_sqrt hp.le
    have hb := Real.sqrt_pos.mpr hp
    field_simp
    exact_mod_cast ha.symm

theorem block_mean (a b : ℝ) (hp : 0 < a ^ 2 + b ^ 2) (X Y : Q) :
    block a b X Y = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) * ((pair a b hp).state.ρ * (X ⊗ₖ Y)).trace := by
  have hs : ((a ^ 2 + b ^ 2 : ℝ) : ℂ) = (↑(√(a ^ 2 + b ^ 2)) : ℂ) ^ 2 :=
    by exact_mod_cast (Real.sq_sqrt hp.le).symm
  rw [hs]
  simp [vecMulVec_apply, block, Ket.state, Ket.amp, pair, trace, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.mul_apply]
  have h := Real.sqrt_pos.mpr hp
  field_simp
  ring

end
end PhyslibQuantumMechanics.NumberSSR.Schmidt
