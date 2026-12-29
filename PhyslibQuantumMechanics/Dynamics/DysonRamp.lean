/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.Dyson
import PhyslibQuantumMechanics.States.SpinHalf
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Module

/-!
# Time ordering for a linear ramp

## Overview

Take a Hamiltonian `A + t B`. Write `X = −i A/ħ`, `Y = −i B/ħ` and
`K = t X + (t²/2) Y`. The first Dyson correction is `K x`. At second order
the ordered integral gives `K² x / 2 + (t³/12)(Y X − X Y) x`. The extra
term records that the operator applied later stands on the left.

## Key results

* `term_one` integrates the linear generator.
* `term_two` identifies the commutator and its sign.
* `second_eq_iff` characterises exact agreement with the quadratic term of
  the ordinary exponential on a given vector at nonzero time.
* `pauli_second_ne` exhibits a spin initially up along z for which the two
  quadratic terms differ at every nonzero time.

## Hypotheses

A and B are bounded operators on a complex Hilbert space. These integral
identities also hold without self-adjointness. The order counts powers of
the Hamiltonian, so a term of order two can contain four powers of time.
-/

namespace PhyslibQuantumMechanics.Dynamics.Dyson

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (ħ : ℝ) (A B : E →L[ℂ] E)

/-- Linearly varying Hamiltonian. -/
def ramp (A B : E →L[ℂ] E) (s : ℝ) : E →L[ℂ] E := A + s • B

/-- Integral of the generator from zero to time t. -/
def rampIntegral (t : ℝ) : E →L[ℂ] E := t • gen ħ A + (t ^ 2 / 2) • gen ħ B

private lemma gen_ramp (t : ℝ) (x : E) :
    gen ħ (ramp A B t) x = gen ħ A x + t • gen ħ B x := by
  simp only [gen, ramp, add_apply, smul_apply,
    smul_add, smul_comm (-(Complex.I / (ħ : ℂ))) t]

variable [CompleteSpace E]

private lemma ramp_term_of_deriv (x : E) (n : ℕ) (f : ℝ → E) (hf : f 0 = 0)
    (hd : ∀ s, HasDerivAt f (gen ħ (ramp A B s) (term ħ (ramp A B) x n s)) s)
    (t : ℝ) : term ħ (ramp A B) x (n + 1) t = f t := by
  have hc : Continuous (ramp A B) := continuous_const.add (continuous_id.smul continuous_const)
  have hz (s : ℝ) : HasDerivAt (fun u => term ħ (ramp A B) x (n + 1) u - f u) 0 s := by
    simpa using (hasDerivAt_term hc ħ x n s).fun_sub (hd s)
  have h := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
    (fun s => (hz s).deriv) t 0
  simpa [hf, term_succ, sub_eq_zero] using h

/-- The first time-ordered integral is the integral of the generator. -/
theorem term_one (x : E) (t : ℝ) :
    term ħ (ramp A B) x 1 t = rampIntegral ħ A B t x := by
  refine ramp_term_of_deriv ħ A B x 0 (fun s => rampIntegral ħ A B s x)
    (by simp [rampIntegral]) (fun s => ?_) t
  simp only [rampIntegral, add_apply, smul_apply,
    term_zero, gen_ramp]
  refine (((hasDerivAt_id' s).smul_const _).add
    (((hasDerivAt_pow 2 s).div_const 2).smul_const _)).congr_deriv ?_
  norm_num

/-- The second integral differs from the ordinary exponential coefficient by
one commutator. The sign comes from placing the latest factor on the left. -/
theorem term_two (x : E) (t : ℝ) :
    term ħ (ramp A B) x 2 t =
      (1 / 2 : ℝ) • rampIntegral ħ A B t (rampIntegral ħ A B t x) +
      (t ^ 3 / 12) • (gen ħ B (gen ħ A x) - gen ħ A (gen ħ B x)) := by
  let X := gen ħ A
  let Y := gen ħ B
  let f (s : ℝ) := (s ^ 2 / 2) • X (X x) + (s ^ 3 / 6) • X (Y x) +
    (s ^ 3 / 3) • Y (X x) + (s ^ 4 / 8) • Y (Y x)
  have hd (s : ℝ) : HasDerivAt f (gen ħ (ramp A B s) (term ħ (ramp A B) x 1 s)) s := by
    refine ((((((hasDerivAt_pow 2 s).div_const 2).smul_const (X (X x))).add
      (((hasDerivAt_pow 3 s).div_const 6).smul_const (X (Y x)))).add
      (((hasDerivAt_pow 3 s).div_const 3).smul_const (Y (X x)))).add
      (((hasDerivAt_pow 4 s).div_const 8).smul_const (Y (Y x)))).congr_deriv ?_
    rw [gen_ramp, term_one]
    simp only [rampIntegral, X, Y, add_apply, smul_apply,
      map_add, ContinuousLinearMap.map_smul_of_tower]
    norm_num
    module
  rw [ramp_term_of_deriv ħ A B x 1 f (by simp [f]) hd t]
  simp only [f, rampIntegral, X, Y, add_apply, smul_apply,
    map_add, ContinuousLinearMap.map_smul_of_tower]
  module

/-- At nonzero time the quadratic terms agree exactly on vectors annihilated by
the commutator of the two generators. -/
theorem second_eq_iff (x : E) {t : ℝ} (ht : t ≠ 0) :
    term ħ (ramp A B) x 2 t = (1 / 2 : ℝ) • rampIntegral ħ A B t (rampIntegral ħ A B t x) ↔
      gen ħ B (gen ħ A x) = gen ħ A (gen ħ B x) := by
  rw [term_two, add_eq_left, smul_eq_zero, or_iff_right (by positivity), sub_eq_zero]

/-! ## A spin in a changing field -/

/-- The spin operator in Pauli units for a field with components x, y and z. -/
def spinOp (x y z : ℝ) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (SpinHalf.axisMatrix x y z)

/-- A real field gives a self-adjoint spin operator. -/
theorem spinOp_selfAdjoint (x y z : ℝ) : IsSelfAdjoint (spinOp x y z) := by
  unfold spinOp IsSelfAdjoint
  rw [← map_star]
  exact congrArg _ (SpinHalf.axisMatrix_isHermitian x y z).eq

/-- The example satisfies the self-adjointness hypothesis of the Dyson theorem. -/
theorem pauli_selfAdjoint (t : ℝ) :
    IsSelfAdjoint (ramp (spinOp 0 0 1) (spinOp 1 0 0) t) :=
  (spinOp_selfAdjoint _ _ _).add ((IsSelfAdjoint.all t).smul (spinOp_selfAdjoint _ _ _))

/-- In units with ħ = 1 take H(t) = σ_z + t σ_x and an initial spin up along z.
Time ordering changes the second term for every nonzero time. -/
theorem pauli_second_ne {t : ℝ} (ht : t ≠ 0) :
    let A := spinOp 0 0 1
    let B := spinOp 1 0 0
    let x := WithLp.toLp 2 ![(1 : ℂ), 0]
    term 1 (ramp A B) x 2 t ≠
      (1 / 2 : ℝ) • rampIntegral 1 A B t (rampIntegral 1 A B t x) := by
  dsimp only
  rw [Ne, second_eq_iff _ _ _ _ ht]
  intro h
  have h₁ := congrArg (fun u : EuclideanSpace ℂ (Fin 2) => u 1) h
  norm_num [gen, spinOp, smul_apply, Matrix.toEuclideanCLM_toLp,
    SpinHalf.axisMatrix_mulVec, Complex.I_mul_I] at h₁

end
end PhyslibQuantumMechanics.Dynamics.Dyson
