/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.LindbladBounds

/-!
# Sensitivity to the Hamiltonian and jumps

## Overview

Small errors in a Hamiltonian or decay rate change the predicted state.
One can compare the two master equations in the trace norm, starting
with the difference between their generators. The resulting bound
grows at most linearly with the duration.

## Key results

* `evolve_add_scalar` allows one to choose the energy zero before comparing Hamiltonians.
* `rateBound_of_rates` replaces square-root amplitudes by rate differences
  for fixed jump directions.
* `generator_sub_le` measures the effect of perturbing the Hamiltonian
  and each individual jump.
* `evolve_sub_evolve_le` bounds the final trace norm of the difference
  between two evolved states with possibly different initial data.

## Hypotheses

Both systems are finite, with fixed Hermitian Hamiltonians in angular-frequency
units and aligned lists of jumps. Use a zero matrix for a missing jump.
The first input is positive of trace one. Any second input is allowed.
Time is nonnegative and all matrix norms on the parameters are operator
norms. The comparison depends on the chosen representation of the jumps.
-/

namespace PhyslibQuantumMechanics.Lindblad

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
local notation "M" => Matrix ι ι ℂ

/-- A scalar energy shift cancels in the commutator. -/
theorem generator_add_scalar (H : M) (J : κ → M) (c : ℂ) :
    generator (H + c • (1 : M)) J = generator H J := by
  ext1 ρ
  rw [generator_apply, generator_apply, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, one_mul, mul_one, add_sub_add_right_eq_sub]

/-- The choice of energy zero has no effect on the density matrix. -/
theorem evolve_add_scalar (H : M) (J : κ → M) (c : ℂ) (t : ℝ) :
    evolve (H + c • (1 : M)) J t = evolve H J t := by
  rw [evolve, evolve, generator_add_scalar]

private theorem adjoint_norm (A : M) : ‖Aᴴ‖ = ‖A‖ := norm_star A

private theorem square_sub_le (A B : M) :
    ‖Aᴴ * A - Bᴴ * B‖ ≤ (‖A‖ + ‖B‖) * ‖A - B‖ := by
  have he : Aᴴ * A - Bᴴ * B = (A - B)ᴴ * A + Bᴴ * (A - B) := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  rw [adjoint_norm, adjoint_norm, add_mul, mul_comm ‖A - B‖]

private theorem jump_sub_le (A B ρ : M) :
    (A * ρ * Aᴴ - B * ρ * Bᴴ).traceNorm ≤ (‖A‖ + ‖B‖) * ‖A - B‖ * ρ.traceNorm := by
  have he : A * ρ * Aᴴ - B * ρ * Bᴴ = (A - B) * ρ * Aᴴ + B * ρ * (A - B)ᴴ := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [he]
  refine (traceNorm_add_le _ _).trans ?_
  have bound (X Y : M) : (X * ρ * Yᴴ).traceNorm ≤ ‖X‖ * ρ.traceNorm * ‖Y‖ := by
    refine (traceNorm_mul_le_traceNorm_opNorm _ _).trans ?_
    rw [adjoint_norm]
    exact mul_le_mul_of_nonneg_right (traceNorm_mul_le_opNorm_traceNorm _ _) (norm_nonneg _)
  refine (add_le_add (bound (A - B) A) (bound B (A - B))).trans ?_
  exact le_of_eq (by ring)

private theorem drift_sub_le (H K : M) (J L : κ → M) :
    ‖drift H J - drift K L‖ ≤ ‖H - K‖ +
      1 / 2 * ∑ k, (‖J k‖ + ‖L k‖) * ‖J k - L k‖ := by
  have he : drift H J - drift K L = (-Complex.I) • (H - K) -
      (1 / 2 : ℂ) • ∑ k, ((J k)ᴴ * J k - (L k)ᴴ * L k) := by
    simp only [drift, Finset.sum_sub_distrib, smul_sub]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_neg, Complex.norm_I, one_mul, norm_div, norm_one,
    Complex.norm_ofNat]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => square_sub_le _ _)

omit [DecidableEq ι] [Fintype κ] in
private theorem traceNorm_sum_le (f : κ → M) (s : Finset κ) :
    (∑ k ∈ s, f k).traceNorm ≤ ∑ k ∈ s, (f k).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (traceNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Error rate from changes in the Hamiltonian and jump amplitudes.
Each jump includes its own square root of rate. -/
def rateBound (H K : M) (J L : κ → M) : ℝ :=
  2 * (‖H - K‖ + ∑ k, (‖J k‖ + ‖L k‖) * ‖J k - L k‖)

/-- The error rate is nonnegative. -/
theorem rateBound_nonneg (H K : M) (J L : κ → M) : 0 ≤ rateBound H K J L := by
  unfold rateBound
  positivity

/-- For a fixed family of bare jump operators the bound is linear in the
absolute differences of the rates, even if one or more rates vanish. -/
theorem rateBound_of_rates (H K : M) (J : κ → M) {a b : κ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) :
    rateBound H K (fun k => (Real.sqrt (a k) : ℂ) • J k)
      (fun k => (Real.sqrt (b k) : ℂ) • J k) =
      2 * (‖H - K‖ + ∑ k, |a k - b k| * ‖J k‖ ^ 2) := by
  unfold rateBound
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sub_smul, norm_smul, norm_smul, norm_smul, ← Complex.ofReal_sub]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hd : |a k - b k| =
      (Real.sqrt (a k) + Real.sqrt (b k)) * |Real.sqrt (a k) - Real.sqrt (b k)| := by
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg (a k)) (Real.sqrt_nonneg (b k))),
      ← abs_mul, ← sq_sub_sq, Real.sq_sqrt (ha k), Real.sq_sqrt (hb k)]
  rw [hd]
  ring

/-- A uniform trace-norm bound on the difference of two generators. -/
theorem generator_sub_le {H K : M} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (J L : κ → M) (ρ : M) :
    (generator H J ρ - generator K L ρ).traceNorm ≤ rateBound H K J L * ρ.traceNorm := by
  let X := drift H J - drift K L
  let b := ∑ k, (‖J k‖ + ‖L k‖) * ‖J k - L k‖
  let R := fun k => J k * ρ * (J k)ᴴ - L k * ρ * (L k)ᴴ
  have he : generator H J ρ - generator K L ρ = X * ρ + ρ * Xᴴ + ∑ k, R k := by
    simp only [generator_eq_drift hH, generator_eq_drift hK, X, R, Matrix.sub_mul,
      conjTranspose_sub, Matrix.mul_sub, Finset.sum_sub_distrib]
    abel
  have hr : (∑ k, R k).traceNorm ≤ b * ρ.traceNorm := by
    unfold b
    rw [Finset.sum_mul]
    exact (traceNorm_sum_le R _).trans (Finset.sum_le_sum fun _ _ => jump_sub_le _ _ _)
  have hx : (X * ρ + ρ * Xᴴ).traceNorm ≤ 2 * (‖H - K‖ + 1 / 2 * b) * ρ.traceNorm := by
    refine (traceNorm_add_le _ _).trans ?_
    refine (add_le_add (traceNorm_mul_le_opNorm_traceNorm _ _)
      (traceNorm_mul_le_traceNorm_opNorm _ _)).trans ?_
    rw [adjoint_norm, mul_comm ρ.traceNorm, ← two_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (drift_sub_le H K J L)
      (by norm_num)) (traceNorm_nonneg _)
  rw [he]
  refine (traceNorm_add_le _ _).trans ((add_le_add hx hr).trans ?_)
  change _ ≤ 2 * (‖H - K‖ + b) * ρ.traceNorm
  exact le_of_eq (by ring)

/-- The state error after a finite time is bounded by the initial error
plus the duration times the error rate. Only `ρ` needs to be a state. -/
theorem evolve_sub_evolve_le [Nonempty ι] {H K : M} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (J L : κ → M) {t : ℝ} (ht : 0 ≤ t) {ρ : M} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (σ : M) :
    (evolve H J t ρ - evolve K L t σ).traceNorm ≤
      rateBound H K J L * t + (ρ - σ).traceNorm := by
  have h₁ : ρ.traceNorm = 1 := Complex.ofReal_injective (by
    rw [Complex.ofReal_one]; exact hρ.traceNorm_eq_trace.trans htr)
  have hr : ∀ s ∈ Set.Ico 0 t, (generator H J (evolve H J s ρ) -
      generator K L (evolve H J s ρ)).traceNorm ≤ rateBound H K J L := by
    intro s hs
    exact (generator_sub_le hH hK J L _).trans (mul_le_of_le_one_right
      (rateBound_nonneg _ _ _ _) ((traceNorm_evolve_le hH J hs.1 ρ).trans_eq h₁))
  simpa using traceNorm_sub_evolve_le hK L ht σ
    (fun s _ => (hasDerivAt_evolve H J ρ s).hasDerivWithinAt) hr

end

end PhyslibQuantumMechanics.Lindblad
