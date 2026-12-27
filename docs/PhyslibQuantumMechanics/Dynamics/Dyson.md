# The Dyson series for a time-dependent Hamiltonian

Module `PhyslibQuantumMechanics.Dynamics.Dyson`, source [`PhyslibQuantumMechanics/Dynamics/Dyson.lean`](../../../PhyslibQuantumMechanics/Dynamics/Dyson.lean).

## Overview

Each term is an integral of the previous one, with the latest Hamiltonian acting on the
left. The Hamiltonians at different times need not commute. Iterating the integral
equation on the exact wave, whose norm is constant, gives a remainder bound without
an exponential factor.

## Key results

* `existsUnique_solution` gives a unique solution through every initial state.
* `inner_eq` and `norm_eq` show that the evolution preserves inner products and norms.
* `summable_norm` and `hasSum_solution` give absolute convergence to the solution for `t ≥ 0`.
* `norm_error_le` bounds the error after order `m` by `‖ψ(0)‖ A(t)^(m+1)/(m+1)!`,
  where `A(t) = ∫₀ᵗ ‖H(s)‖/ħ ds`.
* `norm_error_le_of_first` replaces `‖ψ(0)‖` by B at every order when
  `‖ψ(s) - ψ(0)‖ ≤ B A(s)` for all nonnegative s.

## Hypotheses

On a complex Hilbert space take each `H(t)` bounded and self-adjoint, with
`H` continuous in operator norm and `ħ > 0`. The operator norms may grow without
bound as time increases. The construction uses boundedness on compact intervals.
Once a bound on departure from the initial state is supplied, its propagation
to higher orders uses only norm continuity and the evolution equation.

### `PhyslibQuantumMechanics.Dynamics.Dyson.action`

Integral of the instantaneous operator norm in units of ħ.

```lean
def PhyslibQuantumMechanics.Dynamics.Dyson.action.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (ħ : ℝ) (H : ℝ → E →L[ℂ] E) (t : ℝ) : ℝ
```

Definition:

```lean
def action (ħ : ℝ) (H : ℝ → E →L[ℂ] E) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, ‖H s‖ / ħ
```

### `PhyslibQuantumMechanics.Dynamics.Dyson.term`

The term of order n. The integration limits impose the time ordering.

```lean
def PhyslibQuantumMechanics.Dynamics.Dyson.term.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (ħ : ℝ) (H : ℝ → E →L[ℂ] E) (x : E) : ℕ → ℝ → E
```

Definition:

```lean
def term (ħ : ℝ) (H : ℝ → E →L[ℂ] E) (x : E) : ℕ → ℝ → E
  | 0, _ => x
  | n + 1, t => ∫ s in (0 : ℝ)..t, gen ħ (H s) (term ħ H x n s)
```

### `PhyslibQuantumMechanics.Dynamics.Dyson.partialSum`

Keep the initial state and the first m corrections.

```lean
def PhyslibQuantumMechanics.Dynamics.Dyson.partialSum.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (ħ : ℝ) (H : ℝ → E →L[ℂ] E) (x : E) (m : ℕ) (t : ℝ) : E
```

Definition:

```lean
def partialSum (ħ : ℝ) (H : ℝ → E →L[ℂ] E) (x : E) (m : ℕ) (t : ℝ) : E :=
  ∑ n ∈ Finset.range (m + 1), term ħ H x n t
```

### `PhyslibQuantumMechanics.Dynamics.Dyson.term_zero`

The term of order zero is the initial state.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Dyson.term_zero.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (ħ : ℝ) (H : ℝ → E →L[ℂ] E) (x : E) (t : ℝ) :
  PhyslibQuantumMechanics.Dynamics.Dyson.term ħ H x 0 t = x
```

### `PhyslibQuantumMechanics.Dynamics.Dyson.term_succ`

Each new integral puts the latest generator on the left.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Dyson.term_succ.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (ħ : ℝ) (H : ℝ → E →L[ℂ] E) (x : E) (n : ℕ) (t : ℝ) :
  PhyslibQuantumMechanics.Dynamics.Dyson.term ħ H x (n + 1) t =
    ∫ (s : ℝ) in 0..t,
      (PhyslibQuantumMechanics.Dynamics.gen ħ (H s))
        (PhyslibQuantumMechanics.Dynamics.Dyson.term ħ H x n s)
```

### `PhyslibQuantumMechanics.Dynamics.Dyson.inner_eq`

Inner products of two solutions are preserved even when H changes in time.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Dyson.inner_eq.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {H : ℝ → E →L[ℂ] E} {ψ : ℝ → E} [CompleteSpace E]
  (hH : ∀ (s : ℝ), IsSelfAdjoint (H s)) {φ : ℝ → E}
  (hψ : ∀ (s : ℝ), HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (H s)) (ψ s)) s)
  (hφ : ∀ (s : ℝ), HasDerivAt φ ((PhyslibQuantumMechanics.Dynamics.gen ħ (H s)) (φ s)) s) (t : ℝ) :
  inner ℂ (ψ t) (φ t) = inner ℂ (ψ 0) (φ 0)
```

Hypotheses:

- `[CompleteSpace E]`
- `hH : ∀ (s : ℝ), IsSelfAdjoint (H s)`
- `hψ : ∀ (s : ℝ), HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (H s)) (ψ s)) s`
- `hφ : ∀ (s : ℝ), HasDerivAt φ ((PhyslibQuantumMechanics.Dynamics.gen ħ (H s)) (φ s)) s`

### `PhyslibQuantumMechanics.Dynamics.Dyson.norm_eq`

Conservation of probability.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Dyson.norm_eq.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {H : ℝ → E →L[ℂ] E} {ψ : ℝ → E} [CompleteSpace E]
  (hH : ∀ (s : ℝ), IsSelfAdjoint (H s))
  (hψ : ∀ (s : ℝ), HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (H s)) (ψ s)) s) (t : ℝ) :
  ‖ψ t‖ = ‖ψ 0‖
```

Hypotheses:

- `[CompleteSpace E]`
- `hH : ∀ (s : ℝ), IsSelfAdjoint (H s)`
- `hψ : ∀ (s : ℝ), HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (H s)) (ψ s)) s`

### `PhyslibQuantumMechanics.Dynamics.Dyson.unique`

Two solutions with the same initial state agree at every real time.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Dyson.unique.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {H : ℝ → E →L[ℂ] E} {ψ : ℝ → E} [CompleteSpace E]
  (hH : ∀ (s : ℝ), IsSelfAdjoint (H s)) {φ : ℝ → E}
  (hψ : ∀ (s : ℝ), HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (H s)) (ψ s)) s)
  (hφ : ∀ (s : ℝ), HasDerivAt φ ((PhyslibQuantumMechanics.Dynamics.gen ħ (H s)) (φ s)) s)
  (h0 : ψ 0 = φ 0) : ψ = φ
```

Hypotheses:

- `[CompleteSpace E]`
- `hH : ∀ (s : ℝ), IsSelfAdjoint (H s)`
- `hψ : ∀ (s : ℝ), HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (H s)) (ψ s)) s`
- `hφ : ∀ (s : ℝ), HasDerivAt φ ((PhyslibQuantumMechanics.Dynamics.gen ħ (H s)) (φ s)) s`
- `h0 : ψ 0 = φ 0`

### `PhyslibQuantumMechanics.Dynamics.Dyson.existsUnique_solution_of_bounded`

A uniformly bounded, norm-continuous self-adjoint Hamiltonian gives a unique global
solution through every initial state.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Dyson.existsUnique_solution_of_bounded.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ħ : ℝ} {H : ℝ → E →L[ℂ] E} [CompleteSpace E]
  (hħ : 0 < ħ) (cH : Continuous H) (hH : ∀ (s : ℝ), IsSelfAdjoint (H s)) {C : ℝ}
  (hC : ∀ (s : ℝ), ‖H s‖ ≤ C) (x : E) :
  ∃! ψ, ψ 0 = x ∧ ∀ (s : ℝ), HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (H s)) (ψ s)) s
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `cH : Continuous H`
- `hH : ∀ (s : ℝ), IsSelfAdjoint (H s)`
- `hC : ∀ (s : ℝ), ‖H s‖ ≤ C`

### `PhyslibQuantumMechanics.Dynamics.Dyson.existsUnique_solution`

**Global existence and uniqueness.** For a norm-continuous family of bounded
self-adjoint operators, solutions on overlapping time intervals agree. This gives
a unique global solution even when the operator norms grow without bound.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Dyson.existsUnique_solution.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ħ : ℝ} {H : ℝ → E →L[ℂ] E} [CompleteSpace E]
  (hħ : 0 < ħ) (cH : Continuous H) (hH : ∀ (s : ℝ), IsSelfAdjoint (H s)) (x : E) :
  ∃! ψ, ψ 0 = x ∧ ∀ (s : ℝ), HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (H s)) (ψ s)) s
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `cH : Continuous H`
- `hH : ∀ (s : ℝ), IsSelfAdjoint (H s)`

### `PhyslibQuantumMechanics.Dynamics.Dyson.solution`

The unique wave with initial state x and Hamiltonian H.

```lean
def PhyslibQuantumMechanics.Dynamics.Dyson.solution.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {H : ℝ → E →L[ℂ] E} [CompleteSpace E] (hħ : 0 < ħ)
  (cH : Continuous H) (hH : ∀ (s : ℝ), IsSelfAdjoint (H s)) (x : E) : ℝ → E
```

Definition:

```lean
def solution (hħ : 0 < ħ) (cH : Continuous H) (hH : ∀ s, IsSelfAdjoint (H s)) (x : E) :
    ℝ → E :=
  (existsUnique_solution hħ cH hH x).exists.choose
```

### `PhyslibQuantumMechanics.Dynamics.Dyson.solution_zero`

The global solution starts at the prescribed state.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Dyson.solution_zero.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {H : ℝ → E →L[ℂ] E} [CompleteSpace E] (hħ : 0 < ħ)
  (cH : Continuous H) (hH : ∀ (s : ℝ), IsSelfAdjoint (H s)) (x : E) :
  PhyslibQuantumMechanics.Dynamics.Dyson.solution hħ cH hH x 0 = x
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `cH : Continuous H`
- `hH : ∀ (s : ℝ), IsSelfAdjoint (H s)`

### `PhyslibQuantumMechanics.Dynamics.Dyson.hasDerivAt_solution`

The wave solves the time-dependent Schrödinger equation at every real time.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Dyson.hasDerivAt_solution.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ħ : ℝ} {H : ℝ → E →L[ℂ] E} [CompleteSpace E]
  (hħ : 0 < ħ) (cH : Continuous H) (hH : ∀ (s : ℝ), IsSelfAdjoint (H s)) (x : E) (t : ℝ) :
  HasDerivAt (PhyslibQuantumMechanics.Dynamics.Dyson.solution hħ cH hH x)
    ((PhyslibQuantumMechanics.Dynamics.gen ħ (H t))
      (PhyslibQuantumMechanics.Dynamics.Dyson.solution hħ cH hH x t))
    t
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `cH : Continuous H`
- `hH : ∀ (s : ℝ), IsSelfAdjoint (H s)`

### `PhyslibQuantumMechanics.Dynamics.Dyson.continuous_term`

Each time-ordered integral depends continuously on its upper endpoint.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Dyson.continuous_term.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {H : ℝ → E →L[ℂ] E} (cH : Continuous H) (ħ : ℝ) (x : E) (n : ℕ) :
  Continuous (PhyslibQuantumMechanics.Dynamics.Dyson.term ħ H x n)
```

Hypotheses:

- `cH : Continuous H`

### `PhyslibQuantumMechanics.Dynamics.Dyson.hasDerivAt_term`

The derivative adds the latest Hamiltonian on the left.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Dyson.hasDerivAt_term.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {H : ℝ → E →L[ℂ] E} [CompleteSpace E] (cH : Continuous H) (ħ : ℝ) (x : E)
  (n : ℕ) (t : ℝ) :
  HasDerivAt (PhyslibQuantumMechanics.Dynamics.Dyson.term ħ H x (n + 1))
    ((PhyslibQuantumMechanics.Dynamics.gen ħ (H t))
      (PhyslibQuantumMechanics.Dynamics.Dyson.term ħ H x n t))
    t
```

Hypotheses:

- `[CompleteSpace E]`
- `cH : Continuous H`

### `PhyslibQuantumMechanics.Dynamics.Dyson.norm_term_le`

Each term carries its own factorial bound, with no symmetry condition.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Dyson.norm_term_le.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {H : ℝ → E →L[ℂ] E} {t : ℝ} (hħ : 0 < ħ) (cH : Continuous H)
  (x : E) (n : ℕ) (ht : 0 ≤ t) :
  ‖PhyslibQuantumMechanics.Dynamics.Dyson.term ħ H x n t‖ ≤
    ‖x‖ * PhyslibQuantumMechanics.Dynamics.Dyson.action ħ H t ^ n / ↑n.factorial
```

Hypotheses:

- `hħ : 0 < ħ`
- `cH : Continuous H`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Dynamics.Dyson.summable_norm`

Absolute convergence of the time-ordered series.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Dyson.summable_norm.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {H : ℝ → E →L[ℂ] E} {t : ℝ} (hħ : 0 < ħ) (cH : Continuous H)
  (x : E) (ht : 0 ≤ t) : Summable fun n => ‖PhyslibQuantumMechanics.Dynamics.Dyson.term ħ H x n t‖
```

Hypotheses:

- `hħ : 0 < ħ`
- `cH : Continuous H`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Dynamics.Dyson.norm_error_le_of_first`

**Propagating a bound on departure from the initial state.** If the
distance to the initial state is at most B times the action at every
nonnegative time, the same B enters the factorial remainder estimate
at every order. No self-adjointness is needed for this step.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Dyson.norm_error_le_of_first.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ħ : ℝ} {H : ℝ → E →L[ℂ] E} {ψ : ℝ → E} {t : ℝ}
  [CompleteSpace E] (hħ : 0 < ħ) (cH : Continuous H)
  (hψ : ∀ (s : ℝ), HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (H s)) (ψ s)) s) {B : ℝ}
  (hfirst :
    ∀ (s : ℝ), 0 ≤ s → ‖ψ s - ψ 0‖ ≤ B * PhyslibQuantumMechanics.Dynamics.Dyson.action ħ H s)
  (m : ℕ) (ht : 0 ≤ t) :
  ‖ψ t - PhyslibQuantumMechanics.Dynamics.Dyson.partialSum ħ H (ψ 0) m t‖ ≤
    B * PhyslibQuantumMechanics.Dynamics.Dyson.action ħ H t ^ (m + 1) / ↑(m + 1).factorial
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `cH : Continuous H`
- `hψ : ∀ (s : ℝ), HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (H s)) (ψ s)) s`
- `hfirst : ∀ (s : ℝ), 0 ≤ s → ‖ψ s - ψ 0‖ ≤ B * PhyslibQuantumMechanics.Dynamics.Dyson.action ħ H s`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Dynamics.Dyson.norm_error_le`

**Dyson remainder at finite time.** After order m the error is bounded by the
same expression as the first omitted term. This holds for arbitrary coupling.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Dyson.norm_error_le.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {H : ℝ → E →L[ℂ] E} {ψ : ℝ → E} {t : ℝ} [CompleteSpace E]
  (hħ : 0 < ħ) (cH : Continuous H) (hH : ∀ (s : ℝ), IsSelfAdjoint (H s))
  (hψ : ∀ (s : ℝ), HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (H s)) (ψ s)) s) (m : ℕ)
  (ht : 0 ≤ t) :
  ‖ψ t - PhyslibQuantumMechanics.Dynamics.Dyson.partialSum ħ H (ψ 0) m t‖ ≤
    ‖ψ 0‖ * PhyslibQuantumMechanics.Dynamics.Dyson.action ħ H t ^ (m + 1) / ↑(m + 1).factorial
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `cH : Continuous H`
- `hH : ∀ (s : ℝ), IsSelfAdjoint (H s)`
- `hψ : ∀ (s : ℝ), HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (H s)) (ψ s)) s`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Dynamics.Dyson.hasSum`

**The Dyson series sums to the Schrödinger solution.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.Dyson.hasSum.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {H : ℝ → E →L[ℂ] E} {ψ : ℝ → E} {t : ℝ} [CompleteSpace E]
  (hħ : 0 < ħ) (cH : Continuous H) (hH : ∀ (s : ℝ), IsSelfAdjoint (H s))
  (hψ : ∀ (s : ℝ), HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (H s)) (ψ s)) s)
  (ht : 0 ≤ t) : HasSum (fun n => PhyslibQuantumMechanics.Dynamics.Dyson.term ħ H (ψ 0) n t) (ψ t)
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `cH : Continuous H`
- `hH : ∀ (s : ℝ), IsSelfAdjoint (H s)`
- `hψ : ∀ (s : ℝ), HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (H s)) (ψ s)) s`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Dynamics.Dyson.hasSum_solution`

**Dyson expansion for an arbitrary initial state.** The time-ordered series
converges to the unique global solution at every non-negative time.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Dyson.hasSum_solution.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {H : ℝ → E →L[ℂ] E} {t : ℝ} [CompleteSpace E] (hħ : 0 < ħ)
  (cH : Continuous H) (hH : ∀ (s : ℝ), IsSelfAdjoint (H s)) (x : E) (ht : 0 ≤ t) :
  HasSum (fun n => PhyslibQuantumMechanics.Dynamics.Dyson.term ħ H x n t)
    (PhyslibQuantumMechanics.Dynamics.Dyson.solution hħ cH hH x t)
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `cH : Continuous H`
- `hH : ∀ (s : ℝ), IsSelfAdjoint (H s)`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Dynamics.Dyson.norm_error_solution_le`

The finite-order bound in terms of the initial state alone.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Dyson.norm_error_solution_le.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ħ : ℝ} {H : ℝ → E →L[ℂ] E} {t : ℝ}
  [CompleteSpace E] (hħ : 0 < ħ) (cH : Continuous H) (hH : ∀ (s : ℝ), IsSelfAdjoint (H s)) (x : E)
  (m : ℕ) (ht : 0 ≤ t) :
  ‖PhyslibQuantumMechanics.Dynamics.Dyson.solution hħ cH hH x t -
        PhyslibQuantumMechanics.Dynamics.Dyson.partialSum ħ H x m t‖ ≤
    ‖x‖ * PhyslibQuantumMechanics.Dynamics.Dyson.action ħ H t ^ (m + 1) / ↑(m + 1).factorial
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `cH : Continuous H`
- `hH : ∀ (s : ℝ), IsSelfAdjoint (H s)`
- `ht : 0 ≤ t`
