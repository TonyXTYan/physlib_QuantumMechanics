/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Summing a bound over an energy basis

## Overview

To estimate the norm of a vector, it can be easier to test it against
one eigenvector of the Hamiltonian at a time. Suppose each resulting
squared amplitude is bounded by a fixed linear combination of squared
amplitudes from a finite family of comparison vectors. Summing over
an orthonormal energy basis gives the same bound for the squared norms.

## Key results

* `norm_sq_le_of_eigenprojections` passes from energy projections to the full norm.

## Hypotheses

The space is a finite-dimensional complex Hilbert space and the
Hamiltonian is self-adjoint. The comparison holds for every unit
eigenvector with real energy. The coefficients are real and independent
of the eigenvector. No restriction on level multiplicities is needed.
-/

namespace PhyslibQuantumMechanics.Operators

open scoped InnerProductSpace

/-- **Comparison by energy projections.** A bound on squared amplitudes
against individual unit eigenvectors also bounds the squared norm.
The test permits any finite family of comparison vectors. -/
public theorem norm_sq_le_of_eigenprojections {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
    [Fintype ι] {H : E →L[ℂ] E} (h : IsSelfAdjoint H) (x : E) (a : ι → ℝ) (v : ι → E)
    (hp : ∀ (b : E) (s : ℝ), ‖b‖ = 1 → H b = (s : ℂ) • b →
      ‖⟪b, x⟫_ℂ‖ ^ 2 ≤ ∑ j, a j * ‖⟪b, v j⟫_ℂ‖ ^ 2) :
    ‖x‖ ^ 2 ≤ ∑ j, a j * ‖v j‖ ^ 2 := by
  let u := h.isSymmetric.eigenvectorBasis rfl
  let s := h.isSymmetric.eigenvalues rfl
  rw [← u.sum_sq_norm_inner_right x]
  refine (Finset.sum_le_sum fun i _ => hp (u i) (s i) (u.orthonormal.1 i)
    (h.isSymmetric.apply_eigenvectorBasis rfl i)).trans_eq ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, u.sum_sq_norm_inner_right]

end PhyslibQuantumMechanics.Operators
