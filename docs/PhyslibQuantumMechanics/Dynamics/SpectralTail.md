# The first Dyson error at large exact energy gaps

Module `PhyslibQuantumMechanics.Dynamics.SpectralTail`, source [`PhyslibQuantumMechanics/Dynamics/SpectralTail.lean`](../../../PhyslibQuantumMechanics/Dynamics/SpectralTail.lean).

## Overview

Choose a time scale τ at most the observation time t. For an exact
energy gap y of magnitude at least 2ħ/τ, the integrated phase at y is
bounded by 2/|y|. The same inverse gap controls the overlap with any
free mode whose gap has magnitude at most ħ/τ. This follows from the
eigenvalue equations, since the two energies are separated by at least
|y|/2.

The remaining free modes can have energies arbitrarily close to the
exact energy. Their amplitudes form a single vector independent of y.
A second vector, obtained using the free resolvent at resolution ħ/τ,
controls the sum of the low modes and the exact amplitude. Both vectors
can be estimated before summing over the exact eigenstates.

## Key results

* `outerPhase` retains only the phases beyond the free gap cut-off.
* `norm_outerPhase_le` bounds them using the shorter time τ.
* `inner_error_high_le` controls the error projected onto any exact
  eigenvector above the threshold in gap magnitude.

## Hypotheses

The operators are bounded on a complex Hilbert space and their sum
is self-adjoint. The initial state and the finitely many components
of its image under the perturbation are free eigenvectors. The
perturbation sends each component to a multiple of the same image.
The sum of the magnitudes of these multiples weighted by the free
phase bounds at t is at most one half. Take positive ħ and 0 < τ ≤ t.
The free gaps may coincide and may have either sign.

### `PhyslibQuantumMechanics.Dynamics.Transitions.outerPhase`

The free amplitude beyond the gap cut-off ħ/τ, with the return
phase evaluated at the full observation time t.

```lean
def PhyslibQuantumMechanics.Dynamics.Transitions.outerPhase (ħ t τ d : ℝ) : ℂ
```

Definition:

```lean
noncomputable def outerPhase (ħ t τ d : ℝ) : ℂ :=
  if |d| ≤ ħ / τ then 0 else phaseIntegral ħ t (-d)
```

### `PhyslibQuantumMechanics.Dynamics.Transitions.norm_outerPhase_le`

Above the cut-off the inverse gap gives a bound independent of
the observation time. Equality at the cut-off belongs to the low modes.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.norm_outerPhase_le {ħ t τ : ℝ} (hħ : 0 < ħ)
  (hτ : 0 < τ) (ht : 0 ≤ t) (d : ℝ) :
  ‖PhyslibQuantumMechanics.Dynamics.Transitions.outerPhase ħ t τ d‖ ≤
    2 * PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ τ d
```

Hypotheses:

- `hħ : 0 < ħ`
- `hτ : 0 < τ`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Dynamics.Transitions.inner_error_high_le`

**Exact modes with large gaps.** The two vectors on the right are
formed using only free modes. In the second vector the high free modes
are kept together to allow for resonances between free and exact modes.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.inner_error_high_le.{u_1, u_2} {ħ t τ y : ℝ}
  {ι : Type u_1} [Fintype ι] {Δ : ι → ℝ} {a : ι → ℂ} {E : Type u_2} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {H₀ V : E →L[ℂ] E} {x b : E} {e : ℝ} {w : ι → E}
  (hħ : 0 < ħ) (hτ : 0 < τ) (ht : τ ≤ t) (h : IsSelfAdjoint (H₀ + V)) (hx : H₀ x = ↑e • x)
  (hw : ∀ (j : ι), H₀ (w j) = ↑(e + Δ j) • w j) (hsum : V x = ∑ j, w j)
  (ha : ∀ (j : ι), V (w j) = a j • V x)
  (hs : ∑ j, ‖a j‖ * PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t (Δ j) ≤ 1 / 2)
  (hb : (H₀ + V) b = ↑(e + y) • b) (hy : 2 * ħ / τ ≤ |y|) :
  ‖inner ℂ b
        ((PhyslibQuantumMechanics.Dynamics.evol ħ H₀ t)
          (PhyslibQuantumMechanics.Dynamics.Transitions.interaction ħ H₀ V x t -
            (x +
              PhyslibQuantumMechanics.Dynamics.Dyson.term ħ
                (PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V) x 1 t)))‖ ≤
    9 *
        ‖inner ℂ b
            (∑ j, PhyslibQuantumMechanics.Dynamics.Transitions.modeResolvent ħ τ (Δ j) • w j)‖ +
      ‖inner ℂ b (∑ j, PhyslibQuantumMechanics.Dynamics.Transitions.outerPhase ħ t τ (Δ j) • w j)‖
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `hτ : 0 < τ`
- `ht : τ ≤ t`
- `h : IsSelfAdjoint (H₀ + V)`
- `hx : H₀ x = ↑e • x`
- `hw : ∀ (j : ι), H₀ (w j) = ↑(e + Δ j) • w j`
- `hsum : V x = ∑ j, w j`
- `ha : ∀ (j : ι), V (w j) = a j • V x`
- `hs : ∑ j, ‖a j‖ * PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t (Δ j) ≤ 1 / 2`
- `hb : (H₀ + V) b = ↑(e + y) • b`
- `hy : 2 * ħ / τ ≤ |y|`
