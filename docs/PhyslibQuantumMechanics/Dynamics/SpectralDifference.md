# Resolving the first Dyson error in the exact energy basis

Module `PhyslibQuantumMechanics.Dynamics.SpectralDifference`, source [`PhyslibQuantumMechanics/Dynamics/SpectralDifference.lean`](../../../PhyslibQuantumMechanics/Dynamics/SpectralDifference.lean).

## Overview

Let x have free energy e and write Vx as a sum of modes with free
energies e + Δⱼ. Test the error after the first Dyson correction against
a vector of energy e + y for the full Hamiltonian. The resulting amplitude
is a sum of differences φ(y) − φ(Δⱼ), where φ is the integrated phase
with the gap reversed. This evaluates the outer time integral before
taking a norm.

The difference of phases has a factor |y − Δⱼ| in its bound. Multiplying
by the overlap of the two modes turns this factor into a matrix element
of V. The argument also applies when the two energies coincide.

## Key results

* `gap_mul_inner_eq` relates an energy difference to a matrix element.
* `inner_interaction_error_eq` gives the amplitude in any exact eigenvector.
* `norm_inner_interaction_error_le` bounds it by free phase weights.

## Hypotheses

H₀ and V are bounded self-adjoint operators on a complex Hilbert space.
The eigenvalue equations use real energies. The free decomposition is
finite and need not be orthogonal. The estimate uses positive ħ and
nonnegative time. The exact eigenvector can have any norm.

### `PhyslibQuantumMechanics.Dynamics.Transitions.gap_mul_inner_eq`

**Matrix element between a free mode and an exact mode.** The
eigenvectors can belong to degenerate eigenspaces.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.gap_mul_inner_eq.{u_2} {E : Type u_2}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {H₀ V : E →L[ℂ] E} {b : E}
  {e y : ℝ} (h : IsSelfAdjoint (H₀ + V)) (hb : (H₀ + V) b = ↑(e + y) • b) {z : E} {d : ℝ}
  (hz : H₀ z = ↑(e + d) • z) : (↑y - ↑d) * inner ℂ b z = inner ℂ b (V z)
```

Hypotheses:

- `[CompleteSpace E]`
- `h : IsSelfAdjoint (H₀ + V)`
- `hb : (H₀ + V) b = ↑(e + y) • b`
- `hz : H₀ z = ↑(e + d) • z`

### `PhyslibQuantumMechanics.Dynamics.Transitions.inner_interaction_error_eq`

**Exact amplitude of the remainder.** Undo the change to the
interaction picture. After extracting the free phase of the incident
state, each summand is a difference of integrated phases times the
overlap with the exact mode.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.inner_interaction_error_eq.{u_1, u_2} {ι : Type u_1}
  [Fintype ι] {Δ : ι → ℝ} {E : Type u_2} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {H₀ V : E →L[ℂ] E} {x b : E} {e y : ℝ} {w : ι → E} (h : IsSelfAdjoint (H₀ + V))
  (hb : (H₀ + V) b = ↑(e + y) • b) (hx : H₀ x = ↑e • x)
  (hw : ∀ (j : ι), H₀ (w j) = ↑(e + Δ j) • w j) (hsum : V x = ∑ j, w j) (ħ t : ℝ) :
  inner ℂ b
      ((PhyslibQuantumMechanics.Dynamics.evol ħ H₀ t)
        (PhyslibQuantumMechanics.Dynamics.Transitions.interaction ħ H₀ V x t -
          (x +
            PhyslibQuantumMechanics.Dynamics.Dyson.term ħ
              (PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V) x 1 t))) =
    Complex.exp (-(Complex.I * ↑e / ↑ħ) * ↑t) *
      ∑ j,
        (PhyslibQuantumMechanics.Dynamics.Transitions.phaseIntegral ħ t (-y) -
            PhyslibQuantumMechanics.Dynamics.Transitions.phaseIntegral ħ t (-Δ j)) *
          inner ℂ b (w j)
```

Hypotheses:

- `[CompleteSpace E]`
- `h : IsSelfAdjoint (H₀ + V)`
- `hb : (H₀ + V) b = ↑(e + y) • b`
- `hx : H₀ x = ↑e • x`
- `hw : ∀ (j : ι), H₀ (w j) = ↑(e + Δ j) • w j`
- `hsum : V x = ∑ j, w j`

### `PhyslibQuantumMechanics.Dynamics.Transitions.norm_inner_interaction_error_le`

**Projection bound after the outer integration.** The exact gap y
enters twice, once directly and once through its differences from all
the free gaps. No division by a level separation is needed.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.norm_inner_interaction_error_le.{u_1, u_2} {ħ t : ℝ}
  {ι : Type u_1} [Fintype ι] {Δ : ι → ℝ} {E : Type u_2} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {H₀ V : E →L[ℂ] E} {x b : E} {e y : ℝ} {w : ι → E}
  (hħ : 0 < ħ) (ht : 0 ≤ t) (h : IsSelfAdjoint (H₀ + V)) (hb : (H₀ + V) b = ↑(e + y) • b)
  (hx : H₀ x = ↑e • x) (hw : ∀ (j : ι), H₀ (w j) = ↑(e + Δ j) • w j) (hsum : V x = ∑ j, w j) :
  ‖inner ℂ b
        ((PhyslibQuantumMechanics.Dynamics.evol ħ H₀ t)
          (PhyslibQuantumMechanics.Dynamics.Transitions.interaction ħ H₀ V x t -
            (x +
              PhyslibQuantumMechanics.Dynamics.Dyson.term ħ
                (PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V) x 1 t)))‖ ≤
    ∑ j,
      PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t y *
            (PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t (Δ j) +
              PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t (y - Δ j)) /
          2 *
        ‖inner ℂ b (V (w j))‖
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `ht : 0 ≤ t`
- `h : IsSelfAdjoint (H₀ + V)`
- `hb : (H₀ + V) b = ↑(e + y) • b`
- `hx : H₀ x = ↑e • x`
- `hw : ∀ (j : ι), H₀ (w j) = ↑(e + Δ j) • w j`
- `hsum : V x = ∑ j, w j`
