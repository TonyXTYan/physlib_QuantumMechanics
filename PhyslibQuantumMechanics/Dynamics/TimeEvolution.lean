/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Time evolution for a bounded Hamiltonian

## Overview

For a bounded Hamiltonian `H` on a complex Banach space `E` (for instance any finite-dimensional
system) and `ħ ≠ 0`, the time-evolution operator is `U(t) = exp(-i t H / ħ)`.

## Key results

* `hasDerivAt_evol_apply`, `schrodinger` : `ψ(t) = U(t) ψ₀` solves `i ħ ψ' = H ψ`.
* `eq_evol_of_hasDerivAt` : **uniqueness.** Every solution of `i ħ ψ' = H ψ` is `U(t) ψ(0)`.
* `evol_add`, `evol_neg_mul` : `U(s + t) = U(s) U(t)`, `U(-t) U(t) = 1`.
* `evol_apply_eigenvector` : stationary states. If `H φ = E φ`, then `U(t) φ = e^{-iEt/ħ} φ`.

On a Hilbert space, with `H` self-adjoint:

* `evol_mem_unitary`, `norm_evol_apply` : `U(t)` is unitary, so `‖ψ(t)‖ = ‖ψ₀‖`.
* `hasDerivAt_expectation` : **Ehrenfest's theorem.**
  `d/dt ⟨ψ, A ψ⟩ = (i/ħ) ⟨ψ, [H, A] ψ⟩` for every bounded `A`.
* `expectation_hamiltonian_const` : energy is conserved.
* `norm_inner_eigenvector_evol` : the probability `|⟨φ, ψ(t)⟩|²` of finding an energy eigenstate
  does not change in time.
* `inner_heisenberg`, `hasDerivAt_heisenberg` : the Heisenberg picture `A(t) = U(t)† A U(t)` gives
  the same expectations and obeys `A'(t) = (i/ħ) [H, A(t)]`.

## Hypotheses

The Hamiltonian is a bounded operator. This covers every finite-dimensional system (spins,
qubits, two-level atoms, tight-binding chains) but not `p²/2m + V`, which needs Stone's theorem
for unbounded self-adjoint operators.
-/

namespace PhyslibQuantumMechanics.Dynamics

open Complex NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The exponential on operators needs a `ℚ`-algebra structure; it is the one restricted from
`ℂ`. -/
noncomputable local instance instNormedAlgebraRat : NormedAlgebra ℚ (E →L[ℂ] E) :=
  NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)

/-- The generator `-(i/ħ) H` of the Schrödinger flow. -/
noncomputable def gen (ħ : ℝ) (H : E →L[ℂ] E) : E →L[ℂ] E := (-(I / ħ)) • H

/-- The time-evolution operator `U(t) = exp(-i t H / ħ)`. -/
noncomputable def evol (ħ : ℝ) (H : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  exp ((t : ℂ) • gen ħ H)

/-- The restriction to real times of a complex-differentiable curve. -/
lemma hasDerivAt_comp_ofReal {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {e : ℂ → F} {e' : F} {z : ℝ} (hf : HasDerivAt e e' z) :
    HasDerivAt (fun y : ℝ => e y) e' z := by
  have := (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt z Complex.ofRealCLM.hasDerivAt
  simpa [Function.comp_def] using this

omit [CompleteSpace E] in
lemma clm_mul_apply (f g : E →L[ℂ] E) (x : E) : (f * g) x = f (g x) := rfl

variable (ħ : ℝ) (H : E →L[ℂ] E)

/-! ## A. The evolution group -/

omit [CompleteSpace E] in
@[simp] lemma evol_zero : evol ħ H 0 = 1 := by simp [evol]

lemma evol_add (s t : ℝ) : evol ħ H (s + t) = evol ħ H s * evol ħ H t := by
  rw [evol, evol, evol, Complex.ofReal_add, add_smul]
  exact exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _)

lemma evol_neg_mul (t : ℝ) : evol ħ H (-t) * evol ħ H t = 1 := by
  rw [← evol_add, neg_add_cancel, evol_zero]

lemma evol_mul_neg (t : ℝ) : evol ħ H t * evol ħ H (-t) = 1 := by
  rw [← evol_add, add_neg_cancel, evol_zero]

omit [CompleteSpace E] in
lemma commute_gen_evol (t : ℝ) : Commute (gen ħ H) (evol ħ H t) :=
  ((Commute.refl _).smul_right _).exp_right

omit [CompleteSpace E] in
lemma commute_evol (t : ℝ) : Commute H (evol ħ H t) := by
  have : Commute H ((t : ℂ) • gen ħ H) := ((Commute.refl H).smul_right _).smul_right _
  exact this.exp_right

lemma hasDerivAt_evol_apply (ψ₀ : E) (t : ℝ) :
    HasDerivAt (fun s => evol ħ H s ψ₀) (gen ħ H (evol ħ H t ψ₀)) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℂ) (gen ħ H) (t : ℂ)
  have h' := ((ContinuousLinearMap.apply ℂ E ψ₀).hasFDerivAt).comp_hasDerivAt (t : ℂ) h
  exact hasDerivAt_comp_ofReal h'

omit [CompleteSpace E] in
lemma ihbar_smul_gen (hħ : ħ ≠ 0) : (I * ħ) • gen ħ H = H := by
  rw [gen, smul_smul]
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have : I * (ħ : ℂ) * -(I / ħ) = 1 := by
    field_simp; rw [I_sq]; ring
  rw [this, one_smul]

/-- **The Schrödinger equation.** `ψ(t) = U(t) ψ₀` satisfies `i ħ ψ'(t) = H ψ(t)`. -/
theorem schrodinger (hħ : ħ ≠ 0) (ψ₀ : E) (t : ℝ) :
    HasDerivAt (fun s => evol ħ H s ψ₀) (gen ħ H (evol ħ H t ψ₀)) t ∧
      (I * ħ) • gen ħ H (evol ħ H t ψ₀) = H (evol ħ H t ψ₀) := by
  refine ⟨hasDerivAt_evol_apply ħ H ψ₀ t, ?_⟩
  rw [← smul_apply, ihbar_smul_gen ħ H hħ]

/-- **Uniqueness.** Any differentiable `φ` with `φ' = -(i/ħ) H φ` is `U(t) φ(0)`. -/
theorem eq_evol_of_hasDerivAt {φ : ℝ → E} (hφ : ∀ t, HasDerivAt φ (gen ħ H (φ t)) t)
    (t : ℝ) : φ t = evol ħ H t (φ 0) := by
  have := ODE_solution_unique_univ (v := fun _ => (gen ħ H : E → E)) (s := fun _ => Set.univ)
    (K := ‖gen ħ H‖₊) (t₀ := 0)
    (fun _ => ((gen ħ H).lipschitzWith).lipschitzOnWith)
    (fun t => ⟨hφ t, Set.mem_univ _⟩)
    (fun t => ⟨hasDerivAt_evol_apply ħ H (φ 0) t, Set.mem_univ _⟩)
    (by simp)
  exact congrFun this t

/-- **Stationary states.** If `H φ = E φ` then `U(t) φ = e^{-iEt/ħ} φ`. -/
theorem evol_apply_eigenvector {φ : E} {e : ℝ} (h : H φ = (e : ℂ) • φ) (t : ℝ) :
    evol ħ H t φ = Complex.exp (-(I * e / ħ) * t) • φ := by
  set c : ℂ := -(I * e / ħ)
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (c * s) • φ)
      (gen ħ H (Complex.exp (c * s) • φ)) s := by
    intro s
    have h1 : HasDerivAt (fun z : ℂ => Complex.exp (c * z)) (Complex.exp (c * s) * c) s := by
      simpa using ((hasDerivAt_id (s : ℂ)).const_mul c).cexp
    have h2 := (hasDerivAt_comp_ofReal h1).smul_const φ
    convert h2 using 1
    rw [gen, smul_apply, ContinuousLinearMap.map_smul, h, smul_smul,
      smul_smul]
    congr 1
    simp only [c]; ring
  have := eq_evol_of_hasDerivAt ħ H hd t
  simpa using this.symm

/-! ## B. Hilbert space: unitarity, Ehrenfest, Heisenberg -/

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (ħ : ℝ) {H : E →L[ℂ] E}

local notation "⟪" x ", " y "⟫" => inner ℂ x y

lemma gen_mem_skewAdjoint (hH : IsSelfAdjoint H) (t : ℝ) :
    (t : ℂ) • gen ħ H ∈ skewAdjoint (E →L[ℂ] E) := by
  rw [skewAdjoint.mem_iff, gen, star_smul, star_smul, hH.star_eq, smul_smul, smul_smul,
    ← neg_smul]
  congr 1
  simp [Complex.conj_ofReal]
  ring

/-- For self-adjoint `H`, `U(t)` is unitary. -/
theorem evol_mem_unitary (hH : IsSelfAdjoint H) (t : ℝ) :
    evol ħ H t ∈ unitary (E →L[ℂ] E) :=
  exp_mem_unitary_of_mem_skewAdjoint (gen_mem_skewAdjoint ħ hH t)

/-- **Conservation of probability.** `‖U(t) ψ‖ = ‖ψ‖`. -/
theorem norm_evol_apply (hH : IsSelfAdjoint H) (t : ℝ) (ψ : E) : ‖evol ħ H t ψ‖ = ‖ψ‖ :=
  (evol ħ H t).norm_map_of_mem_unitary (evol_mem_unitary ħ hH t) ψ

lemma inner_evol_evol (hH : IsSelfAdjoint H) (t : ℝ) (x y : E) :
    ⟪evol ħ H t x, evol ħ H t y⟫ = ⟪x, y⟫ :=
  (evol ħ H t).inner_map_map_of_mem_unitary (evol_mem_unitary ħ hH t) x y

lemma adjoint_evol (hH : IsSelfAdjoint H) (t : ℝ) :
    ContinuousLinearMap.adjoint (evol ħ H t) = evol ħ H (-t) := by
  have hu := evol_mem_unitary ħ hH t
  have h1 : star (evol ħ H t) * evol ħ H t = 1 := (Unitary.mem_iff.mp hu).1
  calc ContinuousLinearMap.adjoint (evol ħ H t)
      = star (evol ħ H t) * (evol ħ H t * evol ħ H (-t)) := by
        rw [evol_mul_neg, mul_one]; rfl
    _ = evol ħ H (-t) := by rw [← mul_assoc, h1, one_mul]

/-- **Ehrenfest's theorem.** For self-adjoint `H` and any bounded observable `A`,
`d/dt ⟨ψ(t), A ψ(t)⟩ = (i/ħ) ⟨ψ(t), [H, A] ψ(t)⟩`. -/
theorem hasDerivAt_expectation (hH : IsSelfAdjoint H) (A : E →L[ℂ] E) (ψ₀ : E) (t : ℝ) :
    HasDerivAt (fun s => ⟪evol ħ H s ψ₀, A (evol ħ H s ψ₀)⟫)
      ((I / ħ) * ⟪evol ħ H t ψ₀, (H * A - A * H) (evol ħ H t ψ₀)⟫) t := by
  have hψ := hasDerivAt_evol_apply ħ H ψ₀ t
  have hAψ : HasDerivAt (fun s => A (evol ħ H s ψ₀)) (A (gen ħ H (evol ħ H t ψ₀))) t :=
    (A.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hψ
  have := hψ.inner ℂ hAψ
  convert this using 1
  have hsym : ∀ x y : E, ⟪H x, y⟫ = ⟪x, H y⟫ := fun x y => by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      hH.star_eq]
  simp only [gen, smul_apply, ContinuousLinearMap.map_smul, inner_smul_left,
    inner_smul_right, hsym, sub_apply, clm_mul_apply,
    inner_sub_right, map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- **Conservation of energy.** `⟨ψ(t), H ψ(t)⟩` is constant. -/
theorem expectation_hamiltonian_const (hH : IsSelfAdjoint H) (ψ₀ : E) (t : ℝ) :
    ⟪evol ħ H t ψ₀, H (evol ħ H t ψ₀)⟫ = ⟪ψ₀, H ψ₀⟫ := by
  rw [← clm_mul_apply, (commute_evol ħ H t).eq, clm_mul_apply, inner_evol_evol ħ hH]

/-- **Stationary probabilities.** For an energy eigenvector `φ`, `|⟨φ, ψ(t)⟩|` does not depend on
`t`. -/
theorem norm_inner_eigenvector_evol (hH : IsSelfAdjoint H) {φ : E} {e : ℝ}
    (h : H φ = (e : ℂ) • φ) (ψ₀ : E) (t : ℝ) :
    ‖⟪φ, evol ħ H t ψ₀⟫‖ = ‖⟪φ, ψ₀⟫‖ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_evol ħ hH,
    evol_apply_eigenvector ħ H h, inner_smul_left, norm_mul, RCLike.norm_conj]
  have : ‖Complex.exp (-(I * e / ħ) * ((-t : ℝ) : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.div_re, Complex.mul_re]
  rw [this, one_mul]

/-- The Heisenberg-picture operator `A(t) = U(t)† A U(t)`. -/
noncomputable def heisenberg (H A : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  evol ħ H (-t) * A * evol ħ H t

/-- The Schrödinger and Heisenberg pictures give the same expectations. -/
theorem inner_heisenberg (hH : IsSelfAdjoint H) (A : E →L[ℂ] E) (ψ₀ : E) (t : ℝ) :
    ⟪ψ₀, heisenberg ħ H A t ψ₀⟫ = ⟪evol ħ H t ψ₀, A (evol ħ H t ψ₀)⟫ := by
  rw [heisenberg, clm_mul_apply, clm_mul_apply, ← adjoint_evol ħ hH,
    ContinuousLinearMap.adjoint_inner_right]

/-- **The Heisenberg equation of motion.** `A'(t) = (i/ħ) [H, A(t)]`. -/
theorem hasDerivAt_heisenberg (A : E →L[ℂ] E) (t : ℝ) :
    HasDerivAt (heisenberg ħ H A) ((I / ħ) • (H * heisenberg ħ H A t - heisenberg ħ H A t * H))
      t := by
  have hU : ∀ s, HasDerivAt (evol ħ H) (gen ħ H * evol ħ H s) s := fun s =>
    hasDerivAt_comp_ofReal (hasDerivAt_exp_smul_const' (𝕂 := ℂ) (gen ħ H) (s : ℂ))
  have hUn : HasDerivAt (fun s => evol ħ H (-s)) (-(gen ħ H * evol ħ H (-t))) t := by
    simpa [Function.comp_def] using (hU (-t)).scomp t (hasDerivAt_neg t)
  have h := (hUn.mul_const A).mul (hU t)
  refine h.congr_deriv ?_
  rw [(commute_gen_evol ħ H t).eq]
  simp only [heisenberg, gen, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul]
  module

end Hilbert

end PhyslibQuantumMechanics.Dynamics
