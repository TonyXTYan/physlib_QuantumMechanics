# A selected Bose–Fermi collision at finite time

Module `PhyslibQuantumMechanics.ManyParticles.CollisionTransition`, source [`PhyslibQuantumMechanics/ManyParticles/CollisionTransition.lean`](../../../PhyslibQuantumMechanics/ManyParticles/CollisionTransition.lean).

## Overview

A boson changes mode from p to q and a fermion from k to l. The squared matrix
element is `w = |g|² n_p (1 + n_q) f_k (1 - f_l)`. With energy difference Δ the
leading probability is `w (t / ħ)² sinc²(Δt / (2ħ))`.

## Key results

* `firstOrder_norm_sq` and `probability_error_le` apply when the selected matrix
  element of the perturbation is the Fock matrix element.
* `twoState_error_le` gives a realisation with just the selected transition and
  its reverse. Here the error depends only on w, t and ħ.
* `twoState_blocked` gives zero exact probability for a forbidden transition in
  this two-state model. `twoState_example` gives a positive lower bound for an
  allowed transition on resonance.

## Hypotheses

The general error bound assumes bounded self-adjoint operators and orthonormal
free eigenstates. Other channels may contribute through the operator norm.
The two-state model omits all other channels. The Fock operators are used only
to evaluate the matrix element, so no boundedness on full Fock space is needed.

### `PhyslibQuantumMechanics.ManyParticles.CollisionTransition.matrixElement`

The forward matrix element, including the complex coupling and fermionic sign.

```lean
def PhyslibQuantumMechanics.ManyParticles.CollisionTransition.matrixElement.{u_1, u_2} {B : Type u_1}
  {F : Type u_2} [DecidableEq B] [LinearOrder F]
  (i : PhyslibQuantumMechanics.ManyParticles.Label B F) (p q : B) (k l : F) (g : ℂ) : ℂ
```

Definition:

```lean
def matrixElement (i : Label B F) (p q : B) (k l : F) (g : ℂ) : ℂ :=
  ⟪Fock.ket (Fock.collisionLabel i p q k l),
    g • Fock.modes.collision p q k l (Fock.ket i)⟫_ℂ
```

### `PhyslibQuantumMechanics.ManyParticles.CollisionTransition.firstOrder_norm_sq`

**Bose stimulation and Pauli blocking in the first Dyson term.** The occupation
factor multiplies the squared sinc line shape, including at equal energies.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.CollisionTransition.firstOrder_norm_sq.{u_1, u_2, u_3}
  {B : Type u_1} {F : Type u_2} [DecidableEq B] [LinearOrder F] {p q : B} {k l : F} {E : Type u_3}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {H₀ V : E →L[ℂ] E} {x y : E}
  {e e' : ℝ} (i : PhyslibQuantumMechanics.ManyParticles.Label B F) (hpq : p ≠ q) (hkl : k ≠ l)
  (g : ℂ) (hH : IsSelfAdjoint H₀) (hx : H₀ x = ↑e • x) (hy : H₀ y = ↑e' • y)
  (hm :
    inner ℂ y (V x) =
      PhyslibQuantumMechanics.ManyParticles.CollisionTransition.matrixElement i p q k l g)
  (ħ t : ℝ) :
  ‖PhyslibQuantumMechanics.Dynamics.Transitions.firstAmplitude ħ H₀ V x y t‖ ^ 2 =
    PhyslibQuantumMechanics.Dynamics.Transitions.firstProbability ħ t (e' - e)
      (‖g‖ ^ 2 *
        PhyslibQuantumMechanics.ManyParticles.MixedModes.collisionFactor (⇑i.2) i.1 p q k l)
```

Hypotheses:

- `[CompleteSpace E]`
- `hpq : p ≠ q`
- `hkl : k ≠ l`
- `hH : IsSelfAdjoint H₀`
- `hx : H₀ x = ↑e • x`
- `hy : H₀ y = ↑e' • y`
- `hm : inner ℂ y (V x) = PhyslibQuantumMechanics.ManyParticles.CollisionTransition.matrixElement i p q k l g`

### `PhyslibQuantumMechanics.ManyParticles.CollisionTransition.probability_error_le`

For a selected transition, other matrix elements can affect the exact probability.
The error bound uses the norm of the entire perturbation.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.CollisionTransition.probability_error_le.{u_1, u_2, u_3}
  {B : Type u_1} {F : Type u_2} [DecidableEq B] [LinearOrder F] {p q : B} {k l : F} {ħ t : ℝ}
  {E : Type u_3} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {H₀ V : E →L[ℂ] E}
  {x y : E} {e e' : ℝ} (i : PhyslibQuantumMechanics.ManyParticles.Label B F) (hpq : p ≠ q)
  (hkl : k ≠ l) (g : ℂ) (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
  (hx : H₀ x = ↑e • x) (hy : H₀ y = ↑e' • y) (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (horth : inner ℂ y x = 0)
  (hm :
    inner ℂ y (V x) =
      PhyslibQuantumMechanics.ManyParticles.CollisionTransition.matrixElement i p q k l g)
  (ht : 0 ≤ t) :
  have P₁ :=
    PhyslibQuantumMechanics.Dynamics.Transitions.firstProbability ħ t (e' - e)
      (‖g‖ ^ 2 *
        PhyslibQuantumMechanics.ManyParticles.MixedModes.collisionFactor (⇑i.2) i.1 p q k l);
  have ε := (t * ‖V‖ / ħ) ^ 2 / 2;
  |‖inner ℂ y ((PhyslibQuantumMechanics.Dynamics.evol ħ (H₀ + V) t) x)‖ ^ 2 - P₁| ≤
    ε * (2 * √P₁ + ε)
```

Hypotheses:

- `[CompleteSpace E]`
- `hpq : p ≠ q`
- `hkl : k ≠ l`
- `hħ : 0 < ħ`
- `hH : IsSelfAdjoint H₀`
- `hV : IsSelfAdjoint V`
- `hx : H₀ x = ↑e • x`
- `hy : H₀ y = ↑e' • y`
- `nx : ‖x‖ = 1`
- `ny : ‖y‖ = 1`
- `horth : inner ℂ y x = 0`
- `hm : inner ℂ y (V x) = PhyslibQuantumMechanics.ManyParticles.CollisionTransition.matrixElement i p q k l g`
- `ht : 0 ≤ t`

## A closed two-state model

### `PhyslibQuantumMechanics.ManyParticles.CollisionTransition.twoStateProbability`

Exact transition probability for two states of energies `-Δ/2` and `Δ/2`.
The perturbation has zero diagonal, forward element z and reverse element z*.

```lean
def PhyslibQuantumMechanics.ManyParticles.CollisionTransition.twoStateProbability (ħ t Δ : ℝ) (z : ℂ) :
  ℝ
```

Definition:

```lean
def twoStateProbability (ħ t Δ : ℝ) (z : ℂ) : ℝ :=
  let H₀ := Dyson.spinOp 0 0 (-(Δ / 2))
  let V := Dyson.spinOp z.re z.im 0
  ‖⟪EuclideanSpace.single 1 (1 : ℂ),
      evol ħ (H₀ + V) t (EuclideanSpace.single 0 1)⟫_ℂ‖ ^ 2
```

### `PhyslibQuantumMechanics.ManyParticles.CollisionTransition.twoState_error_le`

**One channel and its reverse.** The squared operator norm is precisely the
occupation weight w. This yields a probability bound with no further dynamical inputs.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.CollisionTransition.twoState_error_le.{u_1, u_2}
  {B : Type u_1} {F : Type u_2} [DecidableEq B] [LinearOrder F] {p q : B} {k l : F} {ħ t : ℝ}
  (i : PhyslibQuantumMechanics.ManyParticles.Label B F) (hpq : p ≠ q) (hkl : k ≠ l) (g : ℂ) (Δ : ℝ)
  (hħ : 0 < ħ) (ht : 0 ≤ t) :
  have w :=
    ‖g‖ ^ 2 * PhyslibQuantumMechanics.ManyParticles.MixedModes.collisionFactor (⇑i.2) i.1 p q k l;
  have P₁ := PhyslibQuantumMechanics.Dynamics.Transitions.firstProbability ħ t Δ w;
  have ε := w * (t / ħ) ^ 2 / 2;
  |PhyslibQuantumMechanics.ManyParticles.CollisionTransition.twoStateProbability ħ t Δ
          (PhyslibQuantumMechanics.ManyParticles.CollisionTransition.matrixElement i p q k l g) -
        P₁| ≤
    ε * (2 * √P₁ + ε)
```

Hypotheses:

- `hpq : p ≠ q`
- `hkl : k ≠ l`
- `hħ : 0 < ħ`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.ManyParticles.CollisionTransition.twoState_blocked`

In the two-state model, an empty incoming mode or a filled fermion destination
forbids a transition at every non-negative time.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.CollisionTransition.twoState_blocked.{u_1, u_2} {B : Type u_1}
  {F : Type u_2} [DecidableEq B] [LinearOrder F] {p q : B} {k l : F} {ħ t : ℝ}
  (i : PhyslibQuantumMechanics.ManyParticles.Label B F) (hpq : p ≠ q) (hkl : k ≠ l) (g : ℂ) (Δ : ℝ)
  (hħ : 0 < ħ) (ht : 0 ≤ t) (hb : i.2 p = 0 ∨ k ∉ i.1 ∨ l ∈ i.1) :
  PhyslibQuantumMechanics.ManyParticles.CollisionTransition.twoStateProbability ħ t Δ
      (PhyslibQuantumMechanics.ManyParticles.CollisionTransition.matrixElement i p q k l g) =
    0
```

Hypotheses:

- `hpq : p ≠ q`
- `hkl : k ≠ l`
- `hħ : 0 < ħ`
- `ht : 0 ≤ t`
- `hb : i.2 p = 0 ∨ k ∉ i.1 ∨ l ∈ i.1`

### `PhyslibQuantumMechanics.ManyParticles.CollisionTransition.twoState_example`

One particle of each species starts in mode zero. For a resonant transition
to mode one with unit coupling and ħ = 1, the leading probability at t = 1/2 is
1/4 and the error is at most 9/64.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.CollisionTransition.twoState_example :
  have i := ({0}, Finsupp.single 0 1);
  7 / 64 ≤
    PhyslibQuantumMechanics.ManyParticles.CollisionTransition.twoStateProbability 1 (1 / 2) 0
      (PhyslibQuantumMechanics.ManyParticles.CollisionTransition.matrixElement i 0 1 0 1 1)
```
