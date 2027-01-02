# Field operators of two species

Module `PhyslibQuantumMechanics.QuantumFields.Fields`, source [`PhyslibQuantumMechanics/QuantumFields/Fields.lean`](../../../PhyslibQuantumMechanics/QuantumFields/Fields.lean).

## Overview

The field `ψ(x) = ∑ u_p(x) a_p` removes a particle at `x`. The `u_p` are the wave functions of the
modes. This file has the boson field `ψ` and the fermion field `χ` of one system.

## Key results

* `boson_commutator`, `fermion_anticommutator` : `[ψ(x), ψ†(y)] = ∑ u_p(x) ū_p(y)` and
  `{χ(x), χ†(y)} = ∑ v_k(x) v̄_k(y)`. For a complete set of modes the sum is the delta function. At
  two different times it is the propagator of one free particle.
* `twoField_pairState` : `⟨0|χ(y) ψ(x)|φ⟩ = ∑ φ(p,k) u_p(x) v_k(y)`, the Schrödinger wave function of
  the two particles.

## Hypotheses

There are finitely many modes. The mode functions are any complex functions on any two sets, so `x`
can be a position, a momentum or a position and a time.

### `PhyslibQuantumMechanics.QuantumFields.bosonField`

The boson field `ψ(x) = ∑ u_p(x) b_p`.

```lean
def PhyslibQuantumMechanics.QuantumFields.bosonField.{u_1, u_2, u_3, u_4} {B : Type u_1} {F : Type u_2}
  {E : Type u_3} {X : Type u_4} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [Fintype B] (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E)
  (u : B → X → ℂ) (x : X) : Module.End ℂ E
```

Definition:

```lean
def bosonField (u : B → X → ℂ) (x : X) : Module.End ℂ E := ∑ p, u p x • M.bose.ann p
```

### `PhyslibQuantumMechanics.QuantumFields.bosonFieldCre`

Its adjoint `ψ†(x) = ∑ ū_p(x) b†_p`.

```lean
def PhyslibQuantumMechanics.QuantumFields.bosonFieldCre.{u_1, u_2, u_3, u_4} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} {X : Type u_4} [DecidableEq B] [DecidableEq F]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype B]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) (u : B → X → ℂ) (x : X) :
  Module.End ℂ E
```

Definition:

```lean
def bosonFieldCre (u : B → X → ℂ) (x : X) : Module.End ℂ E := ∑ p, conj (u p x) • M.bose.cre p
```

### `PhyslibQuantumMechanics.QuantumFields.fermionField`

The fermion field `χ(y) = ∑ v_k(y) c_k`.

```lean
def PhyslibQuantumMechanics.QuantumFields.fermionField.{u_1, u_2, u_3, u_5} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} {Y : Type u_5} [DecidableEq B] [DecidableEq F]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype F]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) (v : F → Y → ℂ) (y : Y) :
  Module.End ℂ E
```

Definition:

```lean
def fermionField (v : F → Y → ℂ) (y : Y) : Module.End ℂ E := ∑ k, v k y • M.fermi.ann k
```

### `PhyslibQuantumMechanics.QuantumFields.fermionFieldCre`

Its adjoint `χ†(y) = ∑ v̄_k(y) c†_k`.

```lean
def PhyslibQuantumMechanics.QuantumFields.fermionFieldCre.{u_1, u_2, u_3, u_5} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} {Y : Type u_5} [DecidableEq B] [DecidableEq F]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype F]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) (v : F → Y → ℂ) (y : Y) :
  Module.End ℂ E
```

Definition:

```lean
def fermionFieldCre (v : F → Y → ℂ) (y : Y) : Module.End ℂ E :=
  ∑ k, conj (v k y) • M.fermi.cre k
```

### `PhyslibQuantumMechanics.QuantumFields.inner_bosonFieldCre`

`ψ†(x)` is the adjoint of `ψ(x)`.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.inner_bosonFieldCre.{u_1, u_2, u_3, u_4} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} {X : Type u_4} [DecidableEq B] [DecidableEq F]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype B]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) (u : B → X → ℂ) (x : X) (a b : E) :
  inner ℂ ((PhyslibQuantumMechanics.QuantumFields.bosonFieldCre M u x) a) b =
    inner ℂ a ((PhyslibQuantumMechanics.QuantumFields.bosonField M u x) b)
```

### `PhyslibQuantumMechanics.QuantumFields.inner_fermionFieldCre`

`χ†(y)` is the adjoint of `χ(y)`.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.inner_fermionFieldCre.{u_1, u_2, u_3, u_5} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} {Y : Type u_5} [DecidableEq B] [DecidableEq F]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype F]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) (v : F → Y → ℂ) (y : Y) (a b : E) :
  inner ℂ ((PhyslibQuantumMechanics.QuantumFields.fermionFieldCre M v y) a) b =
    inner ℂ a ((PhyslibQuantumMechanics.QuantumFields.fermionField M v y) b)
```

### `PhyslibQuantumMechanics.QuantumFields.boson_commutator`

**The commutator of a boson field is a number.**

```lean
theorem PhyslibQuantumMechanics.QuantumFields.boson_commutator.{u_1, u_2, u_3, u_4} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} {X : Type u_4} [DecidableEq B] [DecidableEq F]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype B]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) (u : B → X → ℂ) (x y : X) :
  PhyslibQuantumMechanics.QuantumFields.bosonField M u x *
        PhyslibQuantumMechanics.QuantumFields.bosonFieldCre M u y -
      PhyslibQuantumMechanics.QuantumFields.bosonFieldCre M u y *
        PhyslibQuantumMechanics.QuantumFields.bosonField M u x =
    (∑ p, u p x * (starRingEnd ℂ) (u p y)) • 1
```

### `PhyslibQuantumMechanics.QuantumFields.fermion_anticommutator`

**The anticommutator of a fermion field is a number.**

```lean
theorem PhyslibQuantumMechanics.QuantumFields.fermion_anticommutator.{u_1, u_2, u_3, u_5} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} {Y : Type u_5} [DecidableEq B] [DecidableEq F]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype F]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) (v : F → Y → ℂ) (x y : Y) :
  PhyslibQuantumMechanics.QuantumFields.fermionField M v x *
        PhyslibQuantumMechanics.QuantumFields.fermionFieldCre M v y +
      PhyslibQuantumMechanics.QuantumFields.fermionFieldCre M v y *
        PhyslibQuantumMechanics.QuantumFields.fermionField M v x =
    (∑ k, v k x * (starRingEnd ℂ) (v k y)) • 1
```

### `PhyslibQuantumMechanics.QuantumFields.twoField_pairState`

**The wave function of two particles** is the amplitude for both fields to find one.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.twoField_pairState.{u_1, u_2, u_3, u_4, u_5} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} {X : Type u_4} {Y : Type u_5} [DecidableEq B] [DecidableEq F]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype B] [Fintype F]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {Ω : E}
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω) (u : B → X → ℂ) (v : F → Y → ℂ)
  (φ : B × F → ℂ) (x : X) (y : Y) :
  inner ℂ Ω
      ((PhyslibQuantumMechanics.QuantumFields.fermionField M v y)
        ((PhyslibQuantumMechanics.QuantumFields.bosonField M u x)
          (PhyslibQuantumMechanics.QuantumFields.pairState M Ω φ))) =
    ∑ a, φ a * (u a.1 x * v a.2 y)
```

Hypotheses:

- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`
