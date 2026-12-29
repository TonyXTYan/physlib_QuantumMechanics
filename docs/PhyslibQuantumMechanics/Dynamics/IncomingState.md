# Transition bounds for an incoming energy eigenstate

Module `PhyslibQuantumMechanics.Dynamics.IncomingState`, source [`PhyslibQuantumMechanics/Dynamics/IncomingState.lean`](../../../PhyslibQuantumMechanics/Dynamics/IncomingState.lean).

## Overview

A perturbation V can act weakly on the initial state x even when its
operator norm is large. If x is a free energy eigenstate, the free motion
only changes its phase. The norm of the perturbation applied to this
reference trajectory remains ‖Vx‖.

Comparing the exact state with free evolution gives a distance at most
t‖Vx‖/ħ. Each further Dyson step integrates the preceding error bound
multiplied by ‖V‖/ħ. At every order the estimate retains one factor
of ‖Vx‖ in place of ‖V‖‖x‖.

## Key results

* `norm_heisenberg_apply_eigen` gives the constant norm of the perturbation
  applied to the initial state in the interaction picture.
* `interaction_sub_eigen_le` bounds the departure from free evolution.
* `interaction_remainder_eigen_le` gives a factorial bound at any Dyson order.
* `interaction_error_eigen_le` bounds the first-order remainder by
  t²‖V‖‖Vx‖/(2ħ²).
* `transition_error_eigen_le` inserts this bound into the squared sinc formula.

## Hypotheses

The free Hamiltonian and the constant perturbation are bounded self-adjoint
operators on a complex Hilbert space. The estimates take ħ positive and
time nonnegative. The initial state satisfies the free eigenvalue equation
with real energy and may have any norm. The transition estimate takes an
orthogonal unit final eigenstate. The usual probability interpretation
also takes a unit initial state.

### `PhyslibQuantumMechanics.Dynamics.Transitions.norm_heisenberg_apply_eigen`

On a free eigenstate, the interaction-picture perturbation has constant
output norm. Free evolution contributes only a phase before V acts.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.norm_heisenberg_apply_eigen.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {H₀ : E →L[ℂ] E} {x : E} {e : ℝ}
  (hH : IsSelfAdjoint H₀) (hx : H₀ x = ↑e • x) (V : E →L[ℂ] E) (ħ t : ℝ) :
  ‖(PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V t) x‖ = ‖V x‖
```

Hypotheses:

- `[CompleteSpace E]`
- `hH : IsSelfAdjoint H₀`
- `hx : H₀ x = ↑e • x`

### `PhyslibQuantumMechanics.Dynamics.Transitions.interaction_sub_eigen_le`

**Departure from free evolution.** The distance between the exact and
free states is at most t‖Vx‖/ħ for an initial free eigenstate x.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.interaction_sub_eigen_le.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ħ t : ℝ} {H₀ V : E →L[ℂ] E}
  {x : E} {e : ℝ} (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (hx : H₀ x = ↑e • x)
  (ht : 0 ≤ t) :
  ‖PhyslibQuantumMechanics.Dynamics.Transitions.interaction ħ H₀ V x t - x‖ ≤ t * ‖V x‖ / ħ
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `hH : IsSelfAdjoint H₀`
- `hV : IsSelfAdjoint V`
- `hx : H₀ x = ↑e • x`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Dynamics.Transitions.interaction_remainder_eigen_le`

**Remainder after any Dyson order for a free eigenstate.** One factor
in the bound measures V acting on the incoming state x. Each of the m
further factors uses the operator norm of V. The bound vanishes if Vx = 0.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.interaction_remainder_eigen_le.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ħ t : ℝ} {H₀ V : E →L[ℂ] E}
  {x : E} {e : ℝ} (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (hx : H₀ x = ↑e • x)
  (m : ℕ) (ht : 0 ≤ t) :
  ‖PhyslibQuantumMechanics.Dynamics.Transitions.interaction ħ H₀ V x t -
        PhyslibQuantumMechanics.Dynamics.Dyson.partialSum ħ
          (PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V) x m t‖ ≤
    t * ‖V x‖ / ħ * (t * ‖V‖ / ħ) ^ m / ↑(m + 1).factorial
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `hH : IsSelfAdjoint H₀`
- `hV : IsSelfAdjoint V`
- `hx : H₀ x = ↑e • x`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Dynamics.Transitions.interaction_error_eigen_le`

**First-order remainder for a free eigenstate.** The bound uses the
action of V on the incoming state once and its operator norm once.
It holds for any norm of x and includes the case Vx = 0.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.interaction_error_eigen_le.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ħ t : ℝ} {H₀ V : E →L[ℂ] E}
  {x : E} {e : ℝ} (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (hx : H₀ x = ↑e • x)
  (ht : 0 ≤ t) :
  ‖PhyslibQuantumMechanics.Dynamics.Transitions.interaction ħ H₀ V x t -
        (x +
          PhyslibQuantumMechanics.Dynamics.Dyson.term ħ
            (PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V) x 1 t)‖ ≤
    t * ‖V‖ / ħ * (t * ‖V x‖ / ħ) / 2
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `hH : IsSelfAdjoint H₀`
- `hV : IsSelfAdjoint V`
- `hx : H₀ x = ↑e • x`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Dynamics.Transitions.transition_error_eigen_le`

**Transition probability for an incoming eigenstate.** The first-order
error uses ‖Vx‖ and applies at zero energy gap as well as off resonance.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.transition_error_eigen_le.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ħ t : ℝ} {H₀ V : E →L[ℂ] E}
  {x : E} {e : ℝ} {y : E} {e' : ℝ} (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
  (hx : H₀ x = ↑e • x) (hy : H₀ y = ↑e' • y) (ny : ‖y‖ = 1) (horth : inner ℂ y x = 0) (ht : 0 ≤ t) :
  have P₁ :=
    PhyslibQuantumMechanics.Dynamics.Transitions.firstProbability ħ t (e' - e)
      (‖inner ℂ y (V x)‖ ^ 2);
  have «δ» := t * ‖V‖ / ħ * (t * ‖V x‖ / ħ) / 2;
  |‖inner ℂ y ((PhyslibQuantumMechanics.Dynamics.evol ħ (H₀ + V) t) x)‖ ^ 2 - P₁| ≤
    «δ» * (2 * √P₁ + «δ»)
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `hH : IsSelfAdjoint H₀`
- `hV : IsSelfAdjoint V`
- `hx : H₀ x = ↑e • x`
- `hy : H₀ y = ↑e' • y`
- `ny : ‖y‖ = 1`
- `horth : inner ℂ y x = 0`
- `ht : 0 ≤ t`
