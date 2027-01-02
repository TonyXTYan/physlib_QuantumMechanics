/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.TimeEvolution
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The finite-dimensional Lindblad equation

## Overview

A matrix `H` in angular-frequency units and a family of jump operators `J k`
specify a linear differential equation on density matrices. The jump operators
include the square roots of the rates. The positive jump term transfers
population and the anticommutator removes it at the same rate.

## Key results

* `generator_apply` gives the commutator and the contribution of each jump.
* `hasDerivAt_evolve` and `eq_evolve_of_hasDerivAt` give the solution and its
  uniqueness. `hasDerivAt_evolve_entry` gives the equation for a matrix entry.
* `trace_evolve_of_matrix` and `isHermitian_evolve` give the conserved quantities.
* `evolve_of_generator_eq_zero` turns a zero of the generator into a stationary
  solution.

## Hypotheses

The state space and jump family are finite. All coefficients are independent of
time. The equation is the Markov model assumed here. A microscopic derivation of
its rates would require additional hypotheses. The solution exists at all real
times. The channel results in `LindbladChannel` use forward times and Hermitian
`H`.
-/

namespace PhyslibQuantumMechanics.Lindblad

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

local notation "M" => Matrix ι ι ℂ

/-- The Lindblad generator. Multiply a dimensionless jump by the square root
of its rate before passing it as `J k`. -/
def generator (H : M) (J : κ → M) : M →L[ℂ] M :=
  let mul := ContinuousLinearMap.mulLeftRight ℂ M
  (-Complex.I) • (mul H 1 - mul 1 H) +
    ∑ k, (mul (J k) (J k)ᴴ - (1 / 2 : ℂ) •
      (mul ((J k)ᴴ * J k) 1 + mul 1 ((J k)ᴴ * J k)))

/-- The coherent and dissipative terms in the master equation. -/
theorem generator_apply (H : M) (J : κ → M) (ρ : M) :
    generator H J ρ = (-Complex.I) • (H * ρ - ρ * H) +
      ∑ k, (J k * ρ * (J k)ᴴ - (1 / 2 : ℂ) • ((J k)ᴴ * J k * ρ + ρ * (J k)ᴴ * J k)) := by
  simp [generator, Matrix.mul_assoc]

/-- Conservation of trace follows by cyclicity in each jump separately. -/
theorem trace_generator (H : M) (J : κ → M) (ρ : M) :
    (generator H J ρ).trace = 0 := by
  rw [generator_apply, trace_add, trace_smul, trace_sub, trace_mul_comm H ρ, sub_self,
    smul_zero, zero_add, trace_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [trace_sub, trace_smul, trace_add, trace_mul_cycle (J k) ρ (J k)ᴴ,
    trace_mul_cycle ρ (J k)ᴴ (J k), trace_mul_cycle (J k) ρ (J k)ᴴ]
  ring

/-- Taking the adjoint commutes with the generator for Hermitian `H`. -/
theorem conjTranspose_generator {H : M} (hH : H.IsHermitian) (J : κ → M) (ρ : M) :
    (generator H J ρ)ᴴ = generator H J ρᴴ := by
  simp only [generator_apply, conjTranspose_add, conjTranspose_smul, conjTranspose_sub,
    conjTranspose_mul, conjTranspose_sum, conjTranspose_conjTranspose, hH.eq, star_neg,
    star_div₀, star_one, star_ofNat, Complex.star_def, Complex.conj_I, neg_neg]
  congr 1
  · rw [neg_smul, ← smul_neg, neg_sub]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp [Matrix.mul_assoc, add_comm]

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem exp_zero_time (D : E →L[ℂ] E) :
    exp (((0 : ℝ) : ℂ) • D) = 1 := by
  simp

private theorem exp_add_time (D : E →L[ℂ] E) (s t : ℝ) :
    exp (((s + t : ℝ) : ℂ) • D) = exp ((s : ℂ) • D) * exp ((t : ℂ) • D) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  rw [Complex.ofReal_add, add_smul]
  exact exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _)

private theorem exp_deriv (D : E →L[ℂ] E) (x : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp ((s : ℂ) • D) x) (D (exp ((t : ℂ) • D) x)) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℂ) D (t : ℂ)
  have e := (ContinuousLinearMap.apply ℂ E x).hasFDerivAt.comp_hasDerivAt (t : ℂ) h
  exact Dynamics.hasDerivAt_comp_ofReal e

end Flow

/-- Linear evolution `exp(t 𝓛)` with generator `𝓛`. -/
def evolve (H : M) (J : κ → M) (t : ℝ) : M →L[ℂ] M :=
  exp ((t : ℂ) • generator H J)

/-- The channel at time zero is the identity map. -/
@[simp] theorem evolve_zero (H : M) (J : κ → M) : evolve H J 0 = 1 := by
  exact exp_zero_time (generator H J)

/-- Two consecutive intervals with the same generator combine. -/
theorem evolve_add (H : M) (J : κ → M) (s t : ℝ) :
    evolve H J (s + t) = evolve H J s * evolve H J t := by
  exact exp_add_time (generator H J) s t

/-- The exponential solves the master equation for any initial matrix. -/
theorem hasDerivAt_evolve (H : M) (J : κ → M) (ρ : M) (t : ℝ) :
    HasDerivAt (fun s : ℝ => evolve H J s ρ) (generator H J (evolve H J t ρ)) t := by
  exact exp_deriv (generator H J) ρ t

/-- An entry of the exponential solves the corresponding scalar equation. -/
theorem hasDerivAt_evolve_entry (H : M) (J : κ → M) (ρ : M) (t : ℝ) (i j : ι) :
    HasDerivAt (fun s : ℝ => evolve H J s ρ i j) (generator H J (evolve H J t ρ) i j) t := by
  let L : M →ₗ[ℂ] ℂ := ⟨⟨fun X => X i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact (L.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_evolve H J ρ t)

/-- Every differentiable solution agrees with the exponential from its initial value. -/
theorem eq_evolve_of_hasDerivAt (H : M) (J : κ → M) {f : ℝ → M}
    (hf : ∀ t, HasDerivAt f (generator H J (f t)) t) (t : ℝ) :
    f t = evolve H J t (f 0) := by
  have h := ODE_solution_unique_univ (v := fun _ => (generator H J : M → M))
    (s := fun _ => Set.univ) (K := ‖generator H J‖₊) (t₀ := 0)
    (fun _ => (generator H J).lipschitzWith.lipschitzOnWith)
    (fun t => ⟨hf t, Set.mem_univ _⟩)
    (fun t => ⟨hasDerivAt_evolve H J (f 0) t, Set.mem_univ _⟩)
    (by simp)
  exact congrFun h t

/-- Any initial matrix killed by the generator stays fixed. -/
theorem evolve_of_generator_eq_zero {H : M} {J : κ → M} {ρ : M}
    (h : generator H J ρ = 0) (t : ℝ) : evolve H J t ρ = ρ := by
  symm
  exact eq_evolve_of_hasDerivAt H J (f := fun _ => ρ)
    (fun t => by rw [h]; exact hasDerivAt_const _ _) t

/-- The trace remains constant, including for unnormalised inputs. -/
theorem trace_evolve_of_matrix (H : M) (J : κ → M) (t : ℝ) (ρ : M) :
    (evolve H J t ρ).trace = ρ.trace := by
  let L := (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap.restrictScalars ℝ
  have hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ => (evolve H J r ρ).trace) 0 s := by
    intro s
    rw [← trace_generator H J (evolve H J s ρ)]
    exact L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_evolve H J ρ s)
  simpa using is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0

/-- Taking the adjoint commutes with the evolution. -/
theorem conjTranspose_evolve {H : M} (hH : H.IsHermitian) (J : κ → M) (t : ℝ) (ρ : M) :
    (evolve H J t ρ)ᴴ = evolve H J t ρᴴ := by
  have hd : ∀ s, HasDerivAt (fun r => (evolve H J r ρ)ᴴ)
      (generator H J (evolve H J s ρ)ᴴ) s := by
    intro s
    rw [← conjTranspose_generator hH]
    exact (hasDerivAt_evolve H J ρ s).star
  simpa using eq_evolve_of_hasDerivAt H J hd t

/-- Hermitian initial data remain Hermitian at every real time. -/
theorem isHermitian_evolve {H : M} (hH : H.IsHermitian) (J : κ → M) (t : ℝ)
    {ρ : M} (hρ : ρ.IsHermitian) : (evolve H J t ρ).IsHermitian := by
  rw [IsHermitian, conjTranspose_evolve hH, hρ.eq]

end

end PhyslibQuantumMechanics.Lindblad
