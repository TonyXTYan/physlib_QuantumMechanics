# Transition probabilities under a constant perturbation

Module `PhyslibQuantumMechanics.Dynamics.Transitions`, source [`PhyslibQuantumMechanics/Dynamics/Transitions.lean`](../../../PhyslibQuantumMechanics/Dynamics/Transitions.lean).

## Overview

At time zero switch on a perturbation `V` of the Hamiltonian `H₀`. Removing the
free evolution leaves the interaction-picture Hamiltonian `U₀(-t) V U₀(t)`.
For an initial eigenstate `x` and an orthogonal final eigenstate `y`, the first
Dyson term gives the familiar squared sinc line shape. The remainder gives
an absolute error in the probability at any finite time.

## Key results

* `hasDerivAt_interaction` gives the interaction-picture equation for the exact state.
* `firstAmplitude_eq` evaluates the first-order amplitude, including its phase.
* `firstOrder_norm_sq` gives the probability to leading order in the perturbation.
* `transition_error_le` bounds the difference from the exact probability by
  `ε (2 √P₁ + ε)`, where `P₁` is the leading probability and `ε = (t ‖V‖ / ħ)² / 2`.

## Hypotheses

The operators `H₀` and `V` are bounded and self-adjoint on a complex
Hilbert space. Take `ħ > 0` and `t ≥ 0` for the error estimate. The eigenvalues
may coincide. The bound is useful when `t ‖V‖ / ħ` is small. No continuum or
long-time limit is assumed.

### `PhyslibQuantumMechanics.Dynamics.Transitions.firstProbability`

Leading transition probability for energy difference Δ and squared matrix element w.

```lean
def PhyslibQuantumMechanics.Dynamics.Transitions.firstProbability (ħ t Δ w : ℝ) : ℝ
```

Definition:

```lean
def firstProbability (ħ t Δ w : ℝ) : ℝ :=
  w * (t / ħ) ^ 2 * Real.sinc (Δ * t / (2 * ħ)) ^ 2
```

### `PhyslibQuantumMechanics.Dynamics.Transitions.firstProbability_zero_gap`

At equal energies the leading probability grows quadratically with time.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.firstProbability_zero_gap (ħ t w : ℝ) :
  PhyslibQuantumMechanics.Dynamics.Transitions.firstProbability ħ t 0 w = w * (t / ħ) ^ 2
```

### `PhyslibQuantumMechanics.Dynamics.Transitions.interaction`

The exact state in the interaction picture, with the free evolution removed.

```lean
def PhyslibQuantumMechanics.Dynamics.Transitions.interaction.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (ħ : ℝ) (H₀ V : E →L[ℂ] E) (x : E) (t : ℝ) : E
```

Definition:

```lean
def interaction (ħ : ℝ) (H₀ V : E →L[ℂ] E) (x : E) (t : ℝ) : E :=
  evol ħ H₀ (-t) (evol ħ (H₀ + V) t x)
```

### `PhyslibQuantumMechanics.Dynamics.Transitions.interaction_zero`

The initial state is the same in both pictures.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.interaction_zero.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] (ħ : ℝ) (H₀ V : E →L[ℂ] E) (x : E) :
  PhyslibQuantumMechanics.Dynamics.Transitions.interaction ħ H₀ V x 0 = x
```

### `PhyslibQuantumMechanics.Dynamics.Transitions.hasDerivAt_interaction`

**Interaction-picture equation.** Only the conjugated perturbation drives the state.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.hasDerivAt_interaction.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (ħ : ℝ) (H₀ V : E →L[ℂ] E)
  (x : E) (t : ℝ) :
  HasDerivAt (PhyslibQuantumMechanics.Dynamics.Transitions.interaction ħ H₀ V x)
    ((PhyslibQuantumMechanics.Dynamics.gen ħ (PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V t))
      (PhyslibQuantumMechanics.Dynamics.Transitions.interaction ħ H₀ V x t))
    t
```

Hypotheses:

- `[CompleteSpace E]`

### `PhyslibQuantumMechanics.Dynamics.Transitions.isSelfAdjoint_heisenberg`

Conjugating a self-adjoint perturbation by the free evolution preserves self-adjointness.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.isSelfAdjoint_heisenberg.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {H₀ V : E →L[ℂ] E}
  (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (ħ t : ℝ) :
  IsSelfAdjoint (PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V t)
```

Hypotheses:

- `[CompleteSpace E]`
- `hH : IsSelfAdjoint H₀`
- `hV : IsSelfAdjoint V`

### `PhyslibQuantumMechanics.Dynamics.Transitions.norm_heisenberg`

The operator norm of the perturbation is the same in both pictures.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.norm_heisenberg.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {H₀ : E →L[ℂ] E}
  (hH : IsSelfAdjoint H₀) (V : E →L[ℂ] E) (ħ t : ℝ) :
  ‖PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V t‖ = ‖V‖
```

Hypotheses:

- `[CompleteSpace E]`
- `hH : IsSelfAdjoint H₀`

### `PhyslibQuantumMechanics.Dynamics.Transitions.continuous_heisenberg`

Conjugation by free evolution varies continuously in operator norm.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.continuous_heisenberg.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (ħ : ℝ) (H₀ V : E →L[ℂ] E) :
  Continuous (PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V)
```

Hypotheses:

- `[CompleteSpace E]`

### `PhyslibQuantumMechanics.Dynamics.Transitions.firstAmplitude`

The projected first-order amplitude in the interaction picture, from x to y.

```lean
def PhyslibQuantumMechanics.Dynamics.Transitions.firstAmplitude.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] (ħ : ℝ) (H₀ V : E →L[ℂ] E) (x y : E) (t : ℝ) : ℂ
```

Definition:

```lean
def firstAmplitude (ħ : ℝ) (H₀ V : E →L[ℂ] E) (x y : E) (t : ℝ) : ℂ :=
  ⟪y, Dyson.term ħ (heisenberg ħ H₀ V) x 1 t⟫_ℂ
```

### `PhyslibQuantumMechanics.Dynamics.Transitions.integral_phase`

A constant-frequency oscillation integrates to a sinc envelope with midpoint phase.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.integral_phase (ω t : ℝ) :
  ∫ (s : ℝ) in 0..t, Complex.exp (Complex.I * ↑ω * ↑s) =
    Complex.exp (↑(ω * t / 2) * Complex.I) * ↑(t * Real.sinc (ω * t / 2))
```

### `PhyslibQuantumMechanics.Dynamics.Transitions.firstAmplitude_eq`

**First-order amplitude.** The time integral factors into the phase at the midpoint
of the interval and a real sinc factor, even when the two energies coincide.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.firstAmplitude_eq.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {H₀ : E →L[ℂ] E} {x y : E}
  {e e' : ℝ} (hH : IsSelfAdjoint H₀) (hx : H₀ x = ↑e • x) (hy : H₀ y = ↑e' • y) (V : E →L[ℂ] E)
  (ħ t : ℝ) :
  PhyslibQuantumMechanics.Dynamics.Transitions.firstAmplitude ħ H₀ V x y t =
    -(Complex.I / ↑ħ) * inner ℂ y (V x) *
      (Complex.exp (↑((e' - e) * t / (2 * ħ)) * Complex.I) *
        ↑(t * Real.sinc ((e' - e) * t / (2 * ħ))))
```

Hypotheses:

- `[CompleteSpace E]`
- `hH : IsSelfAdjoint H₀`
- `hx : H₀ x = ↑e • x`
- `hy : H₀ y = ↑e' • y`

### `PhyslibQuantumMechanics.Dynamics.Transitions.firstOrder_norm_sq`

**The finite-time line shape.** The squared amplitude is the squared matrix
element times `(t / ħ)²` and a squared sinc.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.firstOrder_norm_sq.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {H₀ : E →L[ℂ] E} {x y : E}
  {e e' : ℝ} (hH : IsSelfAdjoint H₀) (hx : H₀ x = ↑e • x) (hy : H₀ y = ↑e' • y) (V : E →L[ℂ] E)
  (ħ t : ℝ) :
  ‖PhyslibQuantumMechanics.Dynamics.Transitions.firstAmplitude ħ H₀ V x y t‖ ^ 2 =
    PhyslibQuantumMechanics.Dynamics.Transitions.firstProbability ħ t (e' - e)
      (‖inner ℂ y (V x)‖ ^ 2)
```

Hypotheses:

- `[CompleteSpace E]`
- `hH : IsSelfAdjoint H₀`
- `hx : H₀ x = ↑e • x`
- `hy : H₀ y = ↑e' • y`

### `PhyslibQuantumMechanics.Dynamics.Transitions.interaction_error_le`

Error in the state after retaining the first correction in the interaction picture.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.interaction_error_le.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ħ t : ℝ} {H₀ V : E →L[ℂ] E}
  {x : E} (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (nx : ‖x‖ = 1) (ht : 0 ≤ t) :
  ‖PhyslibQuantumMechanics.Dynamics.Transitions.interaction ħ H₀ V x t -
        (x +
          PhyslibQuantumMechanics.Dynamics.Dyson.term ħ
            (PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V) x 1 t)‖ ≤
    (t * ‖V‖ / ħ) ^ 2 / 2
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `hH : IsSelfAdjoint H₀`
- `hV : IsSelfAdjoint V`
- `nx : ‖x‖ = 1`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Dynamics.Transitions.amplitude_error_of_state`

Project a bound on the first-order state error onto an orthogonal
unit vector. The zeroth-order term then drops out.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.amplitude_error_of_state.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ħ t : ℝ} {H₀ V : E →L[ℂ] E} {x y : E}
  (ny : ‖y‖ = 1) (horth : inner ℂ y x = 0) {«δ» : ℝ}
  (hd :
    ‖PhyslibQuantumMechanics.Dynamics.Transitions.interaction ħ H₀ V x t -
          (x +
            PhyslibQuantumMechanics.Dynamics.Dyson.term ħ
              (PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V) x 1 t)‖ ≤
      «δ») :
  ‖inner ℂ y (PhyslibQuantumMechanics.Dynamics.Transitions.interaction ħ H₀ V x t) -
        PhyslibQuantumMechanics.Dynamics.Transitions.firstAmplitude ħ H₀ V x y t‖ ≤
    «δ»
```

Hypotheses:

- `ny : ‖y‖ = 1`
- `horth : inner ℂ y x = 0`
- `hd : ‖PhyslibQuantumMechanics.Dynamics.Transitions.interaction ħ H₀ V x t - (x + PhyslibQuantumMechanics.Dynamics.Dyson.term ħ (PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V) x 1 t)‖ ≤ «δ»`

### `PhyslibQuantumMechanics.Dynamics.Transitions.amplitude_error_le`

**Amplitude error.** For orthogonal unit vectors the term of order zero vanishes.
The remainder estimate depends on the norm of the perturbation alone.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.amplitude_error_le.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ħ t : ℝ} {H₀ V : E →L[ℂ] E}
  {x y : E} (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (nx : ‖x‖ = 1)
  (ny : ‖y‖ = 1) (horth : inner ℂ y x = 0) (ht : 0 ≤ t) :
  ‖inner ℂ y (PhyslibQuantumMechanics.Dynamics.Transitions.interaction ħ H₀ V x t) -
        PhyslibQuantumMechanics.Dynamics.Transitions.firstAmplitude ħ H₀ V x y t‖ ≤
    (t * ‖V‖ / ħ) ^ 2 / 2
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `hH : IsSelfAdjoint H₀`
- `hV : IsSelfAdjoint V`
- `nx : ‖x‖ = 1`
- `ny : ‖y‖ = 1`
- `horth : inner ℂ y x = 0`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Dynamics.Transitions.transition_error_of_state`

**Probability error from a state bound.** For a unit final eigenstate
orthogonal to the initial eigenstate, any bound δ on the first-order
remainder controls the error in the squared sinc formula.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.transition_error_of_state.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ħ t : ℝ} {H₀ V : E →L[ℂ] E}
  {x y : E} {e e' : ℝ} (hH : IsSelfAdjoint H₀) (hx : H₀ x = ↑e • x) (hy : H₀ y = ↑e' • y)
  (ny : ‖y‖ = 1) (horth : inner ℂ y x = 0) {«δ» : ℝ}
  (hd :
    ‖PhyslibQuantumMechanics.Dynamics.Transitions.interaction ħ H₀ V x t -
          (x +
            PhyslibQuantumMechanics.Dynamics.Dyson.term ħ
              (PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V) x 1 t)‖ ≤
      «δ») :
  have P₁ :=
    PhyslibQuantumMechanics.Dynamics.Transitions.firstProbability ħ t (e' - e)
      (‖inner ℂ y (V x)‖ ^ 2);
  |‖inner ℂ y ((PhyslibQuantumMechanics.Dynamics.evol ħ (H₀ + V) t) x)‖ ^ 2 - P₁| ≤
    «δ» * (2 * √P₁ + «δ»)
```

Hypotheses:

- `[CompleteSpace E]`
- `hH : IsSelfAdjoint H₀`
- `hx : H₀ x = ↑e • x`
- `hy : H₀ y = ↑e' • y`
- `ny : ‖y‖ = 1`
- `horth : inner ℂ y x = 0`
- `hd : ‖PhyslibQuantumMechanics.Dynamics.Transitions.interaction ħ H₀ V x t - (x + PhyslibQuantumMechanics.Dynamics.Dyson.term ħ (PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V) x 1 t)‖ ≤ «δ»`

### `PhyslibQuantumMechanics.Dynamics.Transitions.transition_error_le`

**Finite-time transition probability with error.** For orthogonal normalised
eigenstates of the free Hamiltonian the squared sinc formula controls the exact
transition probability. The estimate also holds at a degenerate energy level.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.transition_error_le.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ħ t : ℝ} {H₀ V : E →L[ℂ] E}
  {x y : E} {e e' : ℝ} (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
  (hx : H₀ x = ↑e • x) (hy : H₀ y = ↑e' • y) (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (horth : inner ℂ y x = 0)
  (ht : 0 ≤ t) :
  have P₁ :=
    PhyslibQuantumMechanics.Dynamics.Transitions.firstProbability ħ t (e' - e)
      (‖inner ℂ y (V x)‖ ^ 2);
  have ε := (t * ‖V‖ / ħ) ^ 2 / 2;
  |‖inner ℂ y ((PhyslibQuantumMechanics.Dynamics.evol ħ (H₀ + V) t) x)‖ ^ 2 - P₁| ≤
    ε * (2 * √P₁ + ε)
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `hH : IsSelfAdjoint H₀`
- `hV : IsSelfAdjoint V`
- `hx : H₀ x = ↑e • x`
- `hy : H₀ y = ↑e' • y`
- `nx : ‖x‖ = 1`
- `ny : ‖y‖ = 1`
- `horth : inner ℂ y x = 0`
- `ht : 0 ≤ t`
