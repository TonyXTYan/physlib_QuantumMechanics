# Summing a bound over an energy basis

Module `PhyslibQuantumMechanics.Operators.ProjectionBound`, source [`PhyslibQuantumMechanics/Operators/ProjectionBound.lean`](../../../PhyslibQuantumMechanics/Operators/ProjectionBound.lean).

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

### `PhyslibQuantumMechanics.Operators.norm_sq_le_of_eigenprojections`

**Comparison by energy projections.** A bound on squared amplitudes
against individual unit eigenvectors also bounds the squared norm.
The test permits any finite family of comparison vectors.

```lean
theorem PhyslibQuantumMechanics.Operators.norm_sq_le_of_eigenprojections.{u_1, u_2} {E : Type u_1}
  {ι : Type u_2} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E] [Fintype ι] {H : E →L[ℂ] E} (h : IsSelfAdjoint H) (x : E) (a : ι → ℝ)
  (v : ι → E)
  (hp :
    ∀ (b : E) (s : ℝ),
      ‖b‖ = 1 → H b = ↑s • b → ‖inner ℂ b x‖ ^ 2 ≤ ∑ j, a j * ‖inner ℂ b (v j)‖ ^ 2) :
  ‖x‖ ^ 2 ≤ ∑ j, a j * ‖v j‖ ^ 2
```

Hypotheses:

- `[CompleteSpace E]`
- `[FiniteDimensional ℂ E]`
- `h : IsSelfAdjoint H`
- `hp : ∀ (b : E) (s : ℝ), ‖b‖ = 1 → H b = ↑s • b → ‖inner ℂ b x‖ ^ 2 ≤ ∑ j, a j * ‖inner ℂ b (v j)‖ ^ 2`
