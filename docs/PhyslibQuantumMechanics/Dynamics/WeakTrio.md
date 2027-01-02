# Three particles with weak forces always fly apart

Module `PhyslibQuantumMechanics.Dynamics.WeakTrio`, source [`PhyslibQuantumMechanics/Dynamics/WeakTrio.lean`](../../../PhyslibQuantumMechanics/Dynamics/WeakTrio.lean).

## Overview

With strong forces three particles can stay together, or two of them can. This file shows that with
weak forces none of this happens. Every motion of the three turns into free motion long before and
long after the collision, and each collision has exactly one outcome.

Two of the forces always share a particle. While that particle moves freely between two collisions,
it spreads out, so the chance that it meets the third one falls off like `1/t³`. The sum of all
repeated collisions is then finite. This is where the proof needs that there are only three
particles: with four, two separate pairs don't share one.

## Key results

* `free` : three particles that move freely, each at its own rate.
* `turnRound` : naming the three particles in a different order.
* `small_same`, `small_share` : how much of a state comes back into reach of the same force, and of
  a force that shares a particle.
* `exists_strength` : **three particles with weak forces always fly apart freely**, and each
  collision has one outcome.

## Hypotheses

Three dimensions, three positive rates `τ = 2π²ħ/m`, and a measurable potential for each two of the
particles of at most `c/(1 + r²)ˢ` over `ħ`, for one power `2s > 3` and a small enough `c > 0`. The
file shows that there is such a `c`. It depends on the masses and on `s`. The places of all three
particles are included, so the centre of mass is free to move.

### A force is weak if its reach comes back with a small share

### `PhyslibQuantumMechanics.Dynamics.Collision.exists_isWeak_of_le`

A force is weak if what it reaches comes back into reach with a share that is small and falls
off like `1/t^(3/2)`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.exists_isWeak_of_le.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (C : PhyslibQuantumMechanics.Dynamics.Collision H) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
  (hab : a + 2 * b < 1) (h0 : ∀ (x : H), C.reach x = 0 → x = 0)
  (h1 : ∀ (t : ℝ) (x : H), ‖C.reach ((C.free t) (C.reach x))‖ ≤ a * ‖x‖)
  (h2 :
    ∀ (t : ℝ), t ≠ 0 → ∀ (x : H), ‖C.reach ((C.free t) (C.reach x))‖ ≤ b * |t| ^ (-(3 / 2)) * ‖x‖) :
  ∃ k, C.IsWeak k (Set.range ⇑C.reach)
```

Hypotheses:

- `[CompleteSpace H]`
- `ha : 0 ≤ a`
- `hb : 0 ≤ b`
- `hab : a + 2 * b < 1`
- `h0 : ∀ (x : H), C.reach x = 0 → x = 0`
- `h1 : ∀ (t : ℝ) (x : H), ‖C.reach ((C.free t) (C.reach x))‖ ≤ a * ‖x‖`
- `h2 : ∀ (t : ℝ), t ≠ 0 → ∀ (x : H), ‖C.reach ((C.free t) (C.reach x))‖ ≤ b * |t| ^ (-(3 / 2)) * ‖x‖`

### Three particles that move freely

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.places`

The size of a region of three positions.

```lean
abbrev PhyslibQuantumMechanics.Dynamics.WeakTrio.places.{u_1} (V : Type u_1) [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
  MeasureTheory.Measure (V × V × V)
```

Definition:

```lean
abbrev places : Measure (V × V × V) := (volume : Measure V).prod (both V)
```

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple`

The wave functions of three particles.

```lean
abbrev PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple.{u_1} (V : Type u_1) [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
  AddSubgroup (V × V × V →ₘ[PhyslibQuantumMechanics.Dynamics.WeakTrio.places V] ℂ)
```

Definition:

```lean
abbrev Triple := Lp ℂ 2 (places V)
```

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.inFirst`

The functions of three positions as copies of the waves of the first particle.

```lean
def PhyslibQuantumMechanics.Dynamics.WeakTrio.inFirst.{u_1, u_2} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {B : Type u_2}
  [Countable B] (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  PhyslibQuantumMechanics.Dynamics.Copies (B × B)
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
    ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)
```

Definition:

```lean
def inFirst : Copies (B × B) (Wave V) (Triple V) := first u (productBasis u u)
```

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.inRest`

And as copies of the functions of the positions of the other two.

```lean
def PhyslibQuantumMechanics.Dynamics.WeakTrio.inRest.{u_1, u_2} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {B : Type u_2}
  [Countable B] (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  PhyslibQuantumMechanics.Dynamics.Copies B ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)
    ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)
```

Definition:

```lean
def inRest : Copies B (Pair V) (Triple V) := second u (productBasis u u)
```

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.inFirst_lift`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.inFirst_lift.{u_1, u_2} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} [Countable B]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (A :
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (f : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  ((PhyslibQuantumMechanics.Dynamics.WeakTrio.inFirst u).lift A)
      (PhyslibQuantumMechanics.QuantumFields.product f x) =
    PhyslibQuantumMechanics.QuantumFields.product (A f) x
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable B]`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.inRest_lift`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.inRest_lift.{u_1, u_2} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} [Countable B]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (A :
    ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V) →L[ℂ]
      ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V))
  (f : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  ((PhyslibQuantumMechanics.Dynamics.WeakTrio.inRest u).lift A)
      (PhyslibQuantumMechanics.QuantumFields.product f x) =
    PhyslibQuantumMechanics.QuantumFields.product f (A x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable B]`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.first_rest`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.first_rest.{u_1, u_2} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} [Countable B]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (A :
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (A' :
    ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V) →L[ℂ]
      ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V))
  (x : ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)) :
  ((PhyslibQuantumMechanics.Dynamics.WeakTrio.inFirst u).lift A)
      (((PhyslibQuantumMechanics.Dynamics.WeakTrio.inRest u).lift A') x) =
    ((PhyslibQuantumMechanics.Dynamics.WeakTrio.inRest u).lift A')
      (((PhyslibQuantumMechanics.Dynamics.WeakTrio.inFirst u).lift A) x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable B]`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.ext_three`

Two maps are the same if they agree on products of three waves.

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.ext_three.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} [Countable B]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {G : Type u_3}
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {A A' : ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V) →L[ℂ] G}
  (h :
    ∀ (f g k : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)),
      A
          (PhyslibQuantumMechanics.QuantumFields.product f
            (PhyslibQuantumMechanics.QuantumFields.product g k)) =
        A'
          (PhyslibQuantumMechanics.QuantumFields.product f
            (PhyslibQuantumMechanics.QuantumFields.product g k))) :
  A = A'
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable B]`
- `h : ∀ (f g k : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)), A (PhyslibQuantumMechanics.QuantumFields.product f (PhyslibQuantumMechanics.QuantumFields.product g k)) = A' (PhyslibQuantumMechanics.QuantumFields.product f (PhyslibQuantumMechanics.QuantumFields.product g k))`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.free`

**Three particles that move freely**, each at its own rate.

```lean
def PhyslibQuantumMechanics.Dynamics.WeakTrio.free.{u_1, u_2} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {B : Type u_2}
  [Countable B] (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (τ : Fin 3 → ℝ) (t : ℝ) :
  ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V) ≃ₗᵢ[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)
```

Definition:

```lean
def free (τ : Fin 3 → ℝ) (t : ℝ) : Triple V ≃ₗᵢ[ℂ] Triple V :=
  ((inFirst u).liftEquiv (drift (τ 0 * t))).trans
    ((inRest u).liftEquiv (pairFree u u (τ 1) (τ 2) t))
```

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.free_apply`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.free_apply.{u_1, u_2} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} [Countable B]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (τ : Fin 3 → ℝ)
  (t : ℝ) (x : ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)) :
  (PhyslibQuantumMechanics.Dynamics.WeakTrio.free u τ t) x =
    ((PhyslibQuantumMechanics.Dynamics.WeakTrio.inRest u).lift
        (PhyslibQuantumMechanics.Dynamics.Copies.asMap
          (PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree u u (τ 1) (τ 2) t)))
      (((PhyslibQuantumMechanics.Dynamics.WeakTrio.inFirst u).lift
          (PhyslibQuantumMechanics.Dynamics.Copies.asMap
            (PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (τ 0 * t))))
        x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable B]`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.free_product`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.free_product.{u_1, u_2} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} [Countable B]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (τ : Fin 3 → ℝ)
  (t : ℝ) (f g k : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  (PhyslibQuantumMechanics.Dynamics.WeakTrio.free u τ t)
      (PhyslibQuantumMechanics.QuantumFields.product f
        (PhyslibQuantumMechanics.QuantumFields.product g k)) =
    PhyslibQuantumMechanics.QuantumFields.product
      ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (τ 0 * t)) f)
      (PhyslibQuantumMechanics.QuantumFields.product
        ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (τ 1 * t)) g)
        ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (τ 2 * t)) k))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable B]`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.free_add`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.free_add.{u_1, u_2} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {B : Type u_2}
  [Countable B] (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (τ : Fin 3 → ℝ) (s t : ℝ) (x : ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)) :
  (PhyslibQuantumMechanics.Dynamics.WeakTrio.free u τ (s + t)) x =
    (PhyslibQuantumMechanics.Dynamics.WeakTrio.free u τ s)
      ((PhyslibQuantumMechanics.Dynamics.WeakTrio.free u τ t) x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable B]`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.continuous_free`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.continuous_free.{u_1, u_2} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} [Countable B]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (τ : Fin 3 → ℝ)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)) :
  Continuous fun t => (PhyslibQuantumMechanics.Dynamics.WeakTrio.free u τ t) x
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable B]`

### Naming the particles in a different order

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.turnPlaces`

The places of the particles, with the first one named last.

```lean
def PhyslibQuantumMechanics.Dynamics.WeakTrio.turnPlaces.{u_1} {V : Type u_1} [MeasurableSpace V] :
  V × V × V ≃ᵐ V × V × V
```

Definition:

```lean
def turnPlaces : V × V × V ≃ᵐ V × V × V :=
  (MeasurableEquiv.prodComm (α := V) (β := V × V)).trans MeasurableEquiv.prodAssoc
```

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.measurePreserving_turnPlaces`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.measurePreserving_turnPlaces.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] :
  MeasureTheory.MeasurePreserving (⇑PhyslibQuantumMechanics.Dynamics.WeakTrio.turnPlaces)
    (PhyslibQuantumMechanics.Dynamics.WeakTrio.places V)
    (PhyslibQuantumMechanics.Dynamics.WeakTrio.places V)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.turnRound`

**Naming the particles in a different order.**

```lean
def PhyslibQuantumMechanics.Dynamics.WeakTrio.turnRound.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
  ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V) ≃ₗᵢ[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)
```

Definition:

```lean
def turnRound : Triple V ≃ₗᵢ[ℂ] Triple V := transport turnPlaces measurePreserving_turnPlaces
```

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.turnRound_ae`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.turnRound_ae.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (x : ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)) :
  ↑↑(PhyslibQuantumMechanics.Dynamics.WeakTrio.turnRound
          x) =ᵐ[PhyslibQuantumMechanics.Dynamics.WeakTrio.places V]
    fun q => ↑↑x (q.2.2, q.1, q.2.1)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.product_three_ae`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.product_three_ae.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (f g k : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  ↑↑(PhyslibQuantumMechanics.QuantumFields.product f
          (PhyslibQuantumMechanics.QuantumFields.product g
            k)) =ᵐ[PhyslibQuantumMechanics.Dynamics.WeakTrio.places V]
    fun q => ↑↑f q.1 * (↑↑g q.2.1 * ↑↑k q.2.2)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.turnRound_product`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.turnRound_product.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (f g k : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  PhyslibQuantumMechanics.Dynamics.WeakTrio.turnRound
      (PhyslibQuantumMechanics.QuantumFields.product f
        (PhyslibQuantumMechanics.QuantumFields.product g k)) =
    PhyslibQuantumMechanics.QuantumFields.product g
      (PhyslibQuantumMechanics.QuantumFields.product k f)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.turnRound_free`

Each particle keeps its rate.

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.turnRound_free.{u_1, u_2} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} [Countable B]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (τ : Fin 3 → ℝ)
  (t : ℝ) (x : ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)) :
  PhyslibQuantumMechanics.Dynamics.WeakTrio.turnRound
      ((PhyslibQuantumMechanics.Dynamics.WeakTrio.free u τ t) x) =
    (PhyslibQuantumMechanics.Dynamics.WeakTrio.free u (fun i => τ (i + 1)) t)
      (PhyslibQuantumMechanics.Dynamics.WeakTrio.turnRound x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable B]`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.rest_one`

A map on the second particle.

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.rest_one.{u_1, u_2} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {B : Type u_2}
  [Countable B] (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (A :
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (x : ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)) :
  PhyslibQuantumMechanics.Dynamics.WeakTrio.turnRound
      (((PhyslibQuantumMechanics.Dynamics.WeakTrio.inRest u).lift
          ((PhyslibQuantumMechanics.Dynamics.PairMotion.one u u).lift A))
        x) =
    ((PhyslibQuantumMechanics.Dynamics.WeakTrio.inFirst u).lift A)
      (PhyslibQuantumMechanics.Dynamics.WeakTrio.turnRound x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable B]`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.rest_two`

A map on the third particle.

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.rest_two.{u_1, u_2} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {B : Type u_2}
  [Countable B] (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (A :
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (x : ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)) :
  ((PhyslibQuantumMechanics.Dynamics.WeakTrio.inRest u).lift
        ((PhyslibQuantumMechanics.Dynamics.PairMotion.two u u).lift A))
      (PhyslibQuantumMechanics.Dynamics.WeakTrio.turnRound x) =
    PhyslibQuantumMechanics.Dynamics.WeakTrio.turnRound
      (((PhyslibQuantumMechanics.Dynamics.WeakTrio.inFirst u).lift A) x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable B]`

### The distances

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.between`

The vector between two of the particles. Number `i` leaves particle `i` out.

```lean
def PhyslibQuantumMechanics.Dynamics.WeakTrio.between.{u_1} {V : Type u_1} [NormedAddCommGroup V] :
  Fin 3 → V × V × V → V
```

Definition:

```lean
def between : Fin 3 → V × V × V → V
  | 0, q => q.2.1 - q.2.2
  | 1, q => q.2.2 - q.1
  | 2, q => q.1 - q.2.1
```

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.continuous_between`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.continuous_between.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] (i : Fin 3) :
  Continuous (PhyslibQuantumMechanics.Dynamics.WeakTrio.between i)
```

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.between_turn`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.between_turn.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  (i : Fin 3) (q : V × V × V) :
  PhyslibQuantumMechanics.Dynamics.WeakTrio.between i (q.2.2, q.1, q.2.1) =
    PhyslibQuantumMechanics.Dynamics.WeakTrio.between (i + 2) q
```

### The reach of each force

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.envelope_pos`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.envelope_pos.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  (s : ℝ) (x : V) : 0 < PhyslibQuantumMechanics.Dynamics.ShortRange.envelope V s x
```

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.envelope_sq`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.envelope_sq.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  (s : ℝ) (x : V) :
  PhyslibQuantumMechanics.Dynamics.ShortRange.envelope V s x ^ 2 = (1 + ‖x‖ ^ 2) ^ (-s)
```

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.continuous_envelope`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.continuous_envelope.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (s : ℝ) :
  Continuous (PhyslibQuantumMechanics.Dynamics.ShortRange.envelope V s)
```

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.integrable_envelope`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.integrable_envelope.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {s : ℝ} (hs : 3 / 2 < s) (hV : Module.finrank ℝ V = 3) :
  MeasureTheory.Integrable (fun x => PhyslibQuantumMechanics.Dynamics.ShortRange.envelope V s x ^ 2)
    MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hs : 3 / 2 < s`
- `hV : Module.finrank ℝ V = 3`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.norm_envelope_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.norm_envelope_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] {s : ℝ} (hs : 3 / 2 < s) (x : V) :
  ‖↑(PhyslibQuantumMechanics.Dynamics.ShortRange.envelope V s x)‖ ≤ 1
```

Hypotheses:

- `hs : 3 / 2 < s`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.continuous_ofReal_envelope`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.continuous_ofReal_envelope.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {s : ℝ} :
  Continuous fun x => ↑(PhyslibQuantumMechanics.Dynamics.ShortRange.envelope V s x)
```

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.continuous_shareAt`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.continuous_shareAt.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {s : ℝ} (i : Fin 3) :
  Continuous fun q =>
    ↑(PhyslibQuantumMechanics.Dynamics.ShortRange.envelope V s
        (PhyslibQuantumMechanics.Dynamics.WeakTrio.between i q))
```

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.share`

What is in reach of the force number `i`.

```lean
def PhyslibQuantumMechanics.Dynamics.WeakTrio.share.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {s : ℝ}
  (hs : 3 / 2 < s) (i : Fin 3) :
  ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V) →L[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)
```

Definition:

```lean
def share (i : Fin 3) : Triple V →L[ℂ] Triple V :=
  mult (fun q : V × V × V => (ShortRange.envelope V s (between i q) : ℂ)) 1
    (continuous_shareAt i).measurable.aestronglyMeasurable fun _ => norm_envelope_le hs _
```

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.share_ae`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.share_ae.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {s : ℝ}
  (hs : 3 / 2 < s) (i : Fin 3) (x : ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)) :
  ↑↑((PhyslibQuantumMechanics.Dynamics.WeakTrio.share hs i)
          x) =ᵐ[PhyslibQuantumMechanics.Dynamics.WeakTrio.places V]
    fun q =>
    ↑(PhyslibQuantumMechanics.Dynamics.ShortRange.envelope V s
          (PhyslibQuantumMechanics.Dynamics.WeakTrio.between i q)) *
      ↑↑x q
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hs : 3 / 2 < s`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.norm_share_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.norm_share_le.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {s : ℝ}
  (hs : 3 / 2 < s) (i : Fin 3) (x : ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)) :
  ‖(PhyslibQuantumMechanics.Dynamics.WeakTrio.share hs i) x‖ ≤ ‖x‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hs : 3 / 2 < s`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.turnRound_share`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.turnRound_share.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {s : ℝ} (hs : 3 / 2 < s) (i : Fin 3)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)) :
  PhyslibQuantumMechanics.Dynamics.WeakTrio.turnRound
      ((PhyslibQuantumMechanics.Dynamics.WeakTrio.share hs i) x) =
    (PhyslibQuantumMechanics.Dynamics.WeakTrio.share hs (i + 2))
      (PhyslibQuantumMechanics.Dynamics.WeakTrio.turnRound x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hs : 3 / 2 < s`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.share_zero_first`

The first particle doesn't feel the force between the other two.

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.share_zero_first.{u_1, u_2} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} [Countable B]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {s : ℝ}
  (hs : 3 / 2 < s)
  (A :
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (x : ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)) :
  (PhyslibQuantumMechanics.Dynamics.WeakTrio.share hs 0)
      (((PhyslibQuantumMechanics.Dynamics.WeakTrio.inFirst u).lift A) x) =
    ((PhyslibQuantumMechanics.Dynamics.WeakTrio.inFirst u).lift A)
      ((PhyslibQuantumMechanics.Dynamics.WeakTrio.share hs 0) x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable B]`
- `hs : 3 / 2 < s`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.share_one_second`

The second particle doesn't feel the force between the other two.

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.share_one_second.{u_1, u_2} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} [Countable B]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {s : ℝ}
  (hs : 3 / 2 < s)
  (A :
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (x : ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)) :
  (PhyslibQuantumMechanics.Dynamics.WeakTrio.share hs 1)
      (((PhyslibQuantumMechanics.Dynamics.WeakTrio.inRest u).lift
          ((PhyslibQuantumMechanics.Dynamics.PairMotion.one u u).lift A))
        x) =
    ((PhyslibQuantumMechanics.Dynamics.WeakTrio.inRest u).lift
        ((PhyslibQuantumMechanics.Dynamics.PairMotion.one u u).lift A))
      ((PhyslibQuantumMechanics.Dynamics.WeakTrio.share hs 1) x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable B]`
- `hs : 3 / 2 < s`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.share_two_third`

The third particle doesn't feel the force between the other two.

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.share_two_third.{u_1, u_2} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} [Countable B]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {s : ℝ}
  (hs : 3 / 2 < s)
  (A :
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (x : ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)) :
  (PhyslibQuantumMechanics.Dynamics.WeakTrio.share hs 2)
      (((PhyslibQuantumMechanics.Dynamics.WeakTrio.inRest u).lift
          ((PhyslibQuantumMechanics.Dynamics.PairMotion.two u u).lift A))
        x) =
    ((PhyslibQuantumMechanics.Dynamics.WeakTrio.inRest u).lift
        ((PhyslibQuantumMechanics.Dynamics.PairMotion.two u u).lift A))
      ((PhyslibQuantumMechanics.Dynamics.WeakTrio.share hs 2) x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable B]`
- `hs : 3 / 2 < s`

### How much comes back into reach

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.Small`

What was in reach of the force `j` comes into reach of the force `i` with a share that falls off
like `1/t^(3/2)`.

```lean
def PhyslibQuantumMechanics.Dynamics.WeakTrio.Small.{u_1, u_2} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {B : Type u_2}
  [Countable B] (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {s : ℝ}
  (hs : 3 / 2 < s) (τ : Fin 3 → ℝ) (i j : Fin 3) : Prop
```

Definition:

```lean
def Small (τ : Fin 3 → ℝ) (i j : Fin 3) : Prop := ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, t ≠ 0 → ∀ x : Triple V,
  ‖share hs i (free u τ t (share hs j x))‖ ≤ K * |t| ^ (-(3 / 2) : ℝ) * ‖x‖
```

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.Small.turn`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.Small.turn.{u_1, u_2} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} [Countable B]
  {u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)} {s : ℝ}
  {hs : 3 / 2 < s} {τ : Fin 3 → ℝ} {i j : Fin 3}
  (h : PhyslibQuantumMechanics.Dynamics.WeakTrio.Small u hs (fun i => τ (i + 1)) (i + 2) (j + 2)) :
  PhyslibQuantumMechanics.Dynamics.WeakTrio.Small u hs τ i j
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable B]`
- `hs : 3 / 2 < s`
- `h : PhyslibQuantumMechanics.Dynamics.WeakTrio.Small u hs (fun i => τ (i + 1)) (i + 2) (j + 2)`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.forceAt`

The force of a particle that stands still at `z`.

```lean
def PhyslibQuantumMechanics.Dynamics.WeakTrio.forceAt.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {s : ℝ}
  (hs : 3 / 2 < s) (hV : Module.finrank ℝ V = 3) (z : V) :
  PhyslibQuantumMechanics.Dynamics.ShortRange.Force V
```

Definition:

```lean
def forceAt (hV : Module.finrank ℝ V = 3) (z : V) : ShortRange.Force V where
  w x := ShortRange.envelope V s (x - z)
  j _ := 0
  M := 1
  N := (∫ x : V, ShortRange.envelope V s x ^ 2) + 1
  smooth := by
    have h1 : (fun x : V => (ShortRange.envelope V s x : ℂ)).HasTemperateGrowth :=
      Complex.ofRealCLM.hasTemperateGrowth.comp
        (Function.hasTemperateGrowth_one_add_norm_sq_rpow V (-s / 2))
    exact h1.comp (Function.HasTemperateGrowth.id.sub (Function.HasTemperateGrowth.const z))
  measurable_j := measurable_const
  abs_j_le _ := by simp
  abs_w_le x := by
    have h := norm_envelope_le hs (x - z)
    rwa [Complex.norm_real, Real.norm_eq_abs] at h
  M_pos := one_pos
  integrable_sq := (integrable_envelope hs hV).comp_sub_right z
  integral_sq_le := by
    rw [integral_sub_right_eq_self (fun x : V => ShortRange.envelope V s x ^ 2) z]
    linarith
  N_pos := by
    have : 0 ≤ ∫ x : V, ShortRange.envelope V s x ^ 2 := integral_nonneg fun x => sq_nonneg _
    linarith
```

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.reach_cross`

A wave that was in reach of one force comes into reach of another one with a small share.

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.reach_cross.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (F G : PhyslibQuantumMechanics.Dynamics.ShortRange.Force V) {θ : ℝ} (hθ : θ ≠ 0)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  ‖F.reach ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift θ) (G.reach x))‖ ≤
    PhyslibQuantumMechanics.Dynamics.ShortRange.Force.spread V θ * (√F.N * √G.N) * ‖x‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hθ : θ ≠ 0`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.size`

The bound in `small_same` and `small_share`, for the rate `τ` of what spreads.

```lean
def PhyslibQuantumMechanics.Dynamics.WeakTrio.size.{u_3} (V : Type u_3) [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (s τ : ℝ) : ℝ
```

Definition:

```lean
def size (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (s τ : ℝ) : ℝ :=
  ShortRange.Force.pace τ * ((∫ x : V, ShortRange.envelope V s x ^ 2) + 1)
```

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.size_nonneg`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.size_nonneg.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {s τ : ℝ}
  (hτ : 0 < τ) : 0 ≤ PhyslibQuantumMechanics.Dynamics.WeakTrio.size V s τ
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hτ : 0 < τ`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.forceAt_cross`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.forceAt_cross.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {s : ℝ}
  (hs : 3 / 2 < s) (hV : Module.finrank ℝ V = 3) (z z' : V) {τ : ℝ} (hτ : 0 < τ) {t : ℝ}
  (ht : t ≠ 0) (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  ‖(PhyslibQuantumMechanics.Dynamics.WeakTrio.forceAt hs hV z).reach
        ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (τ * t))
          ((PhyslibQuantumMechanics.Dynamics.WeakTrio.forceAt hs hV z').reach x))‖ ≤
    PhyslibQuantumMechanics.Dynamics.WeakTrio.size V s τ * |t| ^ (-(3 / 2)) * ‖x‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hs : 3 / 2 < s`
- `hV : Module.finrank ℝ V = 3`
- `hτ : 0 < τ`
- `ht : t ≠ 0`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.small_same`

**The same force again.** The two particles have to come together once more.

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.small_same.{u_1, u_2} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} [Countable B]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {s : ℝ}
  (hs : 3 / 2 < s) (hV : Module.finrank ℝ V = 3) {τ : Fin 3 → ℝ} (h : 0 < τ 1 + τ 2) :
  PhyslibQuantumMechanics.Dynamics.WeakTrio.Small u hs τ 0 0
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable B]`
- `hs : 3 / 2 < s`
- `hV : Module.finrank ℝ V = 3`
- `h : 0 < τ 1 + τ 2`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.fibre_three`

A bound for each place of the other two particles is one for all three.

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.fibre_three.{u_1, u_2} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} [Countable B]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {W W' : V × V × V → ℂ}
  (mW : Measurable W) (mW' : Measurable W') (hW : ∀ (q : V × V × V), ‖W q‖ ≤ 1)
  (hW' : ∀ (q : V × V × V), ‖W' q‖ ≤ 1)
  (A :
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  {C : ℝ} (hC : 0 ≤ C) (cW : ∀ (x : V), Continuous fun y => W (x, y))
  (cW' : ∀ (x : V), Continuous fun y => W' (x, y))
  (h :
    ∀ (y : V × V) (f : ↥(MeasureTheory.Lp ℂ 2 MeasureTheory.volume)),
      ‖(PhyslibQuantumMechanics.Dynamics.PairMotion.mult (fun x => W (x, y)) 1 ⋯ ⋯)
            (A ((PhyslibQuantumMechanics.Dynamics.PairMotion.mult (fun x => W' (x, y)) 1 ⋯ ⋯) f))‖ ≤
        C * ‖f‖)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)) :
  ‖(PhyslibQuantumMechanics.Dynamics.PairMotion.mult W 1 ⋯ hW)
        (((PhyslibQuantumMechanics.Dynamics.WeakTrio.inFirst u).lift A)
          ((PhyslibQuantumMechanics.Dynamics.PairMotion.mult W' 1 ⋯ hW') x))‖ ≤
    C * ‖x‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable B]`
- `mW : Measurable W`
- `mW' : Measurable W'`
- `hW : ∀ (q : V × V × V), ‖W q‖ ≤ 1`
- `hW' : ∀ (q : V × V × V), ‖W' q‖ ≤ 1`
- `hC : 0 ≤ C`
- `cW : ∀ (x : V), Continuous fun y => W (x, y)`
- `cW' : ∀ (x : V), Continuous fun y => W' (x, y)`
- `h : ∀ (y : V × V) (f : ↥(MeasureTheory.Lp ℂ 2 MeasureTheory.volume)), ‖(PhyslibQuantumMechanics.Dynamics.PairMotion.mult (fun x => W (x, y)) 1 ⋯ ⋯) (A ((PhyslibQuantumMechanics.Dynamics.PairMotion.mult (fun x => W' (x, y)) 1 ⋯ ⋯) f))‖ ≤ C * ‖f‖`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.exists_forceAt`

With the other two particles at fixed places, a force on the first one is that of a particle
that stands still.

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.exists_forceAt.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {s : ℝ}
  (hs : 3 / 2 < s) (hV : Module.finrank ℝ V = 3) {i : Fin 3} (hi : i ≠ 0) (y : V × V) :
  ∃ z,
    ∀ (f : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)),
      (PhyslibQuantumMechanics.Dynamics.PairMotion.mult
            (fun x =>
              ↑(PhyslibQuantumMechanics.Dynamics.ShortRange.envelope V s
                  (PhyslibQuantumMechanics.Dynamics.WeakTrio.between i (x, y))))
            1 ⋯ ⋯)
          f =
        (PhyslibQuantumMechanics.Dynamics.WeakTrio.forceAt hs hV z).reach f
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hs : 3 / 2 < s`
- `hV : Module.finrank ℝ V = 3`
- `hi : i ≠ 0`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.share_drift_share`

The bound when only the shared particle moves.

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.share_drift_share.{u_1, u_2} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} [Countable B]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {s : ℝ}
  (hs : 3 / 2 < s) (hV : Module.finrank ℝ V = 3) {τ : ℝ} (hτ : 0 < τ) {t : ℝ} (ht : t ≠ 0)
  {i j : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)) :
  ‖(PhyslibQuantumMechanics.Dynamics.WeakTrio.share hs i)
        (((PhyslibQuantumMechanics.Dynamics.WeakTrio.inFirst u).lift
            (PhyslibQuantumMechanics.Dynamics.Copies.asMap
              (PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (τ * t))))
          ((PhyslibQuantumMechanics.Dynamics.WeakTrio.share hs j) x))‖ ≤
    PhyslibQuantumMechanics.Dynamics.WeakTrio.size V s τ * |t| ^ (-(3 / 2)) * ‖x‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable B]`
- `hs : 3 / 2 < s`
- `hV : Module.finrank ℝ V = 3`
- `hτ : 0 < τ`
- `ht : t ≠ 0`
- `hi : i ≠ 0`
- `hj : j ≠ 0`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.second_third`

A map on the second and one on the third particle don't disturb each other.

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.second_third.{u_1, u_2} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} [Countable B]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (A A' :
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (x : ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)) :
  ((PhyslibQuantumMechanics.Dynamics.WeakTrio.inRest u).lift
        ((PhyslibQuantumMechanics.Dynamics.PairMotion.two u u).lift A))
      (((PhyslibQuantumMechanics.Dynamics.WeakTrio.inRest u).lift
          ((PhyslibQuantumMechanics.Dynamics.PairMotion.one u u).lift A'))
        x) =
    ((PhyslibQuantumMechanics.Dynamics.WeakTrio.inRest u).lift
        ((PhyslibQuantumMechanics.Dynamics.PairMotion.one u u).lift A'))
      (((PhyslibQuantumMechanics.Dynamics.WeakTrio.inRest u).lift
          ((PhyslibQuantumMechanics.Dynamics.PairMotion.two u u).lift A))
        x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable B]`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.free_split`

The free motion, one particle after the other.

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.free_split.{u_1, u_2} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} [Countable B]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (τ : Fin 3 → ℝ)
  (t : ℝ) (x : ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)) :
  (PhyslibQuantumMechanics.Dynamics.WeakTrio.free u τ t) x =
    ((PhyslibQuantumMechanics.Dynamics.WeakTrio.inRest u).lift
        ((PhyslibQuantumMechanics.Dynamics.PairMotion.two u u).lift
          (PhyslibQuantumMechanics.Dynamics.Copies.asMap
            (PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (τ 2 * t)))))
      (((PhyslibQuantumMechanics.Dynamics.WeakTrio.inRest u).lift
          ((PhyslibQuantumMechanics.Dynamics.PairMotion.one u u).lift
            (PhyslibQuantumMechanics.Dynamics.Copies.asMap
              (PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (τ 1 * t)))))
        (((PhyslibQuantumMechanics.Dynamics.WeakTrio.inFirst u).lift
            (PhyslibQuantumMechanics.Dynamics.Copies.asMap
              (PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (τ 0 * t))))
          x))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable B]`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.norm_second`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.norm_second.{u_1, u_2} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} [Countable B]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (θ : ℝ)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)) :
  ‖((PhyslibQuantumMechanics.Dynamics.WeakTrio.inRest u).lift
          ((PhyslibQuantumMechanics.Dynamics.PairMotion.one u u).lift
            (PhyslibQuantumMechanics.Dynamics.Copies.asMap
              (PhyslibQuantumMechanics.Dynamics.FreeWaves.drift θ))))
        x‖ =
    ‖x‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable B]`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.norm_third`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.norm_third.{u_1, u_2} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} [Countable B]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (θ : ℝ)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)) :
  ‖((PhyslibQuantumMechanics.Dynamics.WeakTrio.inRest u).lift
          ((PhyslibQuantumMechanics.Dynamics.PairMotion.two u u).lift
            (PhyslibQuantumMechanics.Dynamics.Copies.asMap
              (PhyslibQuantumMechanics.Dynamics.FreeWaves.drift θ))))
        x‖ =
    ‖x‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable B]`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.small_share`

**The next force shares the first particle with the last one.** This particle has spread out
in between.

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.small_share.{u_1, u_2} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} [Countable B]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {s : ℝ}
  (hs : 3 / 2 < s) (hV : Module.finrank ℝ V = 3) {τ : Fin 3 → ℝ} (h : 0 < τ 0) :
  PhyslibQuantumMechanics.Dynamics.WeakTrio.Small u hs τ 1 2 ∧
    PhyslibQuantumMechanics.Dynamics.WeakTrio.Small u hs τ 2 1
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable B]`
- `hs : 3 / 2 < s`
- `hV : Module.finrank ℝ V = 3`
- `h : 0 < τ 0`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.small`

**All of them.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.small.{u_1, u_2} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {B : Type u_2}
  [Countable B] (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {s : ℝ}
  (hs : 3 / 2 < s) (hV : Module.finrank ℝ V = 3) {τ : Fin 3 → ℝ} :
  (∀ (i : Fin 3), 0 < τ i) →
    ∀ (i j : Fin 3), PhyslibQuantumMechanics.Dynamics.WeakTrio.Small u hs τ i j
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable B]`
- `hs : 3 / 2 < s`
- `hV : Module.finrank ℝ V = 3`
- `∀ (i : Fin 3), 0 < τ i`

### All three forces at once

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.nearness`

How near the three particles are to each other, in all.

```lean
def PhyslibQuantumMechanics.Dynamics.WeakTrio.nearness.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  (s : ℝ) (q : V × V × V) : ℝ
```

Definition:

```lean
def nearness (q : V × V × V) : ℝ := √(∑ i, ShortRange.envelope V s (between i q) ^ 2)
```

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.sum_sq_pos`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.sum_sq_pos.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  {s : ℝ} (q : V × V × V) :
  0 <
    ∑ i,
      PhyslibQuantumMechanics.Dynamics.ShortRange.envelope V s
          (PhyslibQuantumMechanics.Dynamics.WeakTrio.between i q) ^
        2
```

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.nearness_pos`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.nearness_pos.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  {s : ℝ} (q : V × V × V) : 0 < PhyslibQuantumMechanics.Dynamics.WeakTrio.nearness s q
```

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.nearness_sq`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.nearness_sq.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  {s : ℝ} (q : V × V × V) :
  PhyslibQuantumMechanics.Dynamics.WeakTrio.nearness s q ^ 2 =
    ∑ i,
      PhyslibQuantumMechanics.Dynamics.ShortRange.envelope V s
          (PhyslibQuantumMechanics.Dynamics.WeakTrio.between i q) ^
        2
```

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.norm_nearness_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.norm_nearness_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] {s : ℝ} (hs : 3 / 2 < s) (q : V × V × V) :
  ‖↑(PhyslibQuantumMechanics.Dynamics.WeakTrio.nearness s q)‖ ≤ 2
```

Hypotheses:

- `hs : 3 / 2 < s`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.continuous_nearness`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.continuous_nearness.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {s : ℝ} :
  Continuous fun q => ↑(PhyslibQuantumMechanics.Dynamics.WeakTrio.nearness s q)
```

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.whole`

What is in reach of any of the three forces.

```lean
def PhyslibQuantumMechanics.Dynamics.WeakTrio.whole.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {s : ℝ}
  (hs : 3 / 2 < s) :
  ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V) →L[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)
```

Definition:

```lean
def whole : Triple V →L[ℂ] Triple V :=
  mult (fun q : V × V × V => (nearness s q : ℂ)) 2
    continuous_nearness.measurable.aestronglyMeasurable fun _ => norm_nearness_le hs _
```

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.whole_ae`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.whole_ae.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {s : ℝ}
  (hs : 3 / 2 < s) (x : ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)) :
  ↑↑((PhyslibQuantumMechanics.Dynamics.WeakTrio.whole hs)
          x) =ᵐ[PhyslibQuantumMechanics.Dynamics.WeakTrio.places V]
    fun q => ↑(PhyslibQuantumMechanics.Dynamics.WeakTrio.nearness s q) * ↑↑x q
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hs : 3 / 2 < s`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.continuous_partOf`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.continuous_partOf.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {s : ℝ} (i : Fin 3) :
  Continuous fun q =>
    ↑(PhyslibQuantumMechanics.Dynamics.ShortRange.envelope V s
          (PhyslibQuantumMechanics.Dynamics.WeakTrio.between i q)) /
      ↑(PhyslibQuantumMechanics.Dynamics.WeakTrio.nearness s q)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.norm_partOf_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.norm_partOf_le.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  {s : ℝ} (i : Fin 3) (q : V × V × V) :
  ‖↑(PhyslibQuantumMechanics.Dynamics.ShortRange.envelope V s
            (PhyslibQuantumMechanics.Dynamics.WeakTrio.between i q)) /
        ↑(PhyslibQuantumMechanics.Dynamics.WeakTrio.nearness s q)‖ ≤
    1
```

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.partOf`

The part of the reach that comes from the force number `i`.

```lean
def PhyslibQuantumMechanics.Dynamics.WeakTrio.partOf.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (s : ℝ)
  (i : Fin 3) :
  ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V) →L[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)
```

Definition:

```lean
def partOf (i : Fin 3) : Triple V →L[ℂ] Triple V :=
  mult (fun q : V × V × V => (ShortRange.envelope V s (between i q) : ℂ) / nearness s q) 1
    (continuous_partOf i).measurable.aestronglyMeasurable fun _ => norm_partOf_le _ _
```

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.partOf_ae`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.partOf_ae.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {s : ℝ}
  (i : Fin 3) (x : ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)) :
  ↑↑((PhyslibQuantumMechanics.Dynamics.WeakTrio.partOf s i)
          x) =ᵐ[PhyslibQuantumMechanics.Dynamics.WeakTrio.places V]
    fun q =>
    ↑(PhyslibQuantumMechanics.Dynamics.ShortRange.envelope V s
            (PhyslibQuantumMechanics.Dynamics.WeakTrio.between i q)) /
        ↑(PhyslibQuantumMechanics.Dynamics.WeakTrio.nearness s q) *
      ↑↑x q
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.norm_partOf_apply_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.norm_partOf_apply_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {s : ℝ} (i : Fin 3) (x : ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)) :
  ‖(PhyslibQuantumMechanics.Dynamics.WeakTrio.partOf s i) x‖ ≤ ‖x‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.nearness_eq`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.nearness_eq.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  {s : ℝ} (q : V × V × V) :
  ↑(PhyslibQuantumMechanics.Dynamics.WeakTrio.nearness s q) =
    ∑ i,
      ↑(PhyslibQuantumMechanics.Dynamics.ShortRange.envelope V s
            (PhyslibQuantumMechanics.Dynamics.WeakTrio.between i q)) *
        (↑(PhyslibQuantumMechanics.Dynamics.ShortRange.envelope V s
              (PhyslibQuantumMechanics.Dynamics.WeakTrio.between i q)) /
          ↑(PhyslibQuantumMechanics.Dynamics.WeakTrio.nearness s q))
```

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.whole_eq`

The whole reach, first the parts.

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.whole_eq.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {s : ℝ}
  (hs : 3 / 2 < s) (x : ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)) :
  (PhyslibQuantumMechanics.Dynamics.WeakTrio.whole hs) x =
    ∑ i,
      (PhyslibQuantumMechanics.Dynamics.WeakTrio.share hs i)
        ((PhyslibQuantumMechanics.Dynamics.WeakTrio.partOf s i) x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hs : 3 / 2 < s`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.whole_eq'`

The whole reach, first the forces.

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.whole_eq'.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {s : ℝ}
  (hs : 3 / 2 < s) (x : ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)) :
  (PhyslibQuantumMechanics.Dynamics.WeakTrio.whole hs) x =
    ∑ i,
      (PhyslibQuantumMechanics.Dynamics.WeakTrio.partOf s i)
        ((PhyslibQuantumMechanics.Dynamics.WeakTrio.share hs i) x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hs : 3 / 2 < s`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.exists_whole_le`

**Of what was in reach of any force, a small share comes back into reach of any force.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.exists_whole_le.{u_1, u_2} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} [Countable B]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {s : ℝ}
  (hs : 3 / 2 < s) (hV : Module.finrank ℝ V = 3) {τ : Fin 3 → ℝ} (h : ∀ (i : Fin 3), 0 < τ i) :
  ∃ K,
    0 ≤ K ∧
      ∀ (t : ℝ),
        t ≠ 0 →
          ∀ (x : ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)),
            ‖(PhyslibQuantumMechanics.Dynamics.WeakTrio.whole hs)
                  ((PhyslibQuantumMechanics.Dynamics.WeakTrio.free u τ t)
                    ((PhyslibQuantumMechanics.Dynamics.WeakTrio.whole hs) x))‖ ≤
              K * |t| ^ (-(3 / 2)) * ‖x‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable B]`
- `hs : 3 / 2 < s`
- `hV : Module.finrank ℝ V = 3`
- `h : ∀ (i : Fin 3), 0 < τ i`

### The collision

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.signAt`

The total potential, over what the reach allows.

```lean
def PhyslibQuantumMechanics.Dynamics.WeakTrio.signAt.{u_1} {V : Type u_1} [NormedAddCommGroup V] (c : ℝ)
  (U : Fin 3 → V → ℝ) (s : ℝ) (q : V × V × V) : ℝ
```

Definition:

```lean
def signAt (s : ℝ) (q : V × V × V) : ℝ := (∑ i, U i (between i q)) / (c * nearness s q ^ 2)
```

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.measurable_signAt`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.measurable_signAt.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {s c : ℝ} {U : Fin 3 → V → ℝ} (mU : ∀ (i : Fin 3), Measurable (U i)) :
  Measurable fun q => ↑(PhyslibQuantumMechanics.Dynamics.WeakTrio.signAt c U s q)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `mU : ∀ (i : Fin 3), Measurable (U i)`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.norm_signAt_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.norm_signAt_le.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  {s c : ℝ} (hc : 0 < c) {U : Fin 3 → V → ℝ}
  (hU : ∀ (i : Fin 3) (x : V), |U i x| ≤ c * (1 + ‖x‖ ^ 2) ^ (-s)) (q : V × V × V) :
  ‖↑(PhyslibQuantumMechanics.Dynamics.WeakTrio.signAt c U s q)‖ ≤ 1
```

Hypotheses:

- `hc : 0 < c`
- `hU : ∀ (i : Fin 3) (x : V), |U i x| ≤ c * (1 + ‖x‖ ^ 2) ^ (-s)`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.collision`

**The collision of three particles**, with a potential for each two of them. Potential number
`i` is between the two particles other than `i`.

```lean
def PhyslibQuantumMechanics.Dynamics.WeakTrio.collision.{u_1, u_2} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {B : Type u_2}
  [Countable B] (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {s : ℝ}
  (hs : 3 / 2 < s) {c : ℝ} (hc : 0 < c) {U : Fin 3 → V → ℝ} (mU : ∀ (i : Fin 3), Measurable (U i))
  (hU : ∀ (i : Fin 3) (x : V), |U i x| ≤ c * (1 + ‖x‖ ^ 2) ^ (-s)) (τ : Fin 3 → ℝ) :
  PhyslibQuantumMechanics.Dynamics.Collision ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)
```

Definition:

```lean
def collision (τ : Fin 3 → ℝ) : Collision (Triple V) where
  free := free u τ
  free_add := free_add u τ
  continuous_free := continuous_free u τ
  reach := (√c : ℂ) • whole hs
  sign := mult (fun q : V × V × V => (signAt c U s q : ℂ)) 1
    (measurable_signAt mU).aestronglyMeasurable (norm_signAt_le hc hU)
  inner_reach x y := by
    rw [smul_apply, smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    congr 1
    exact inner_mult _ _ (fun _ => Complex.conj_ofReal _) x y
  inner_sign := inner_mult _ _ fun _ => Complex.conj_ofReal _
  norm_sign_le x := (norm_mult_apply_le _ _ x).trans_eq (one_mul _)
```

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.force_ae`

**The force multiplies the wave by the sum of the three potentials.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.force_ae.{u_1, u_2} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {B : Type u_2}
  [Countable B] (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {s : ℝ}
  (hs : 3 / 2 < s) {c : ℝ} (hc : 0 < c) {U : Fin 3 → V → ℝ} (mU : ∀ (i : Fin 3), Measurable (U i))
  (hU : ∀ (i : Fin 3) (x : V), |U i x| ≤ c * (1 + ‖x‖ ^ 2) ^ (-s)) (τ : Fin 3 → ℝ)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)) :
  ↑↑((PhyslibQuantumMechanics.Dynamics.WeakTrio.collision u hs hc mU hU τ).force
          x) =ᵐ[PhyslibQuantumMechanics.Dynamics.WeakTrio.places V]
    fun q => ↑(∑ i, U i (PhyslibQuantumMechanics.Dynamics.WeakTrio.between i q)) * ↑↑x q
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable B]`
- `hs : 3 / 2 < s`
- `hc : 0 < c`
- `mU : ∀ (i : Fin 3), Measurable (U i)`
- `hU : ∀ (i : Fin 3) (x : V), |U i x| ≤ c * (1 + ‖x‖ ^ 2) ^ (-s)`

### `PhyslibQuantumMechanics.Dynamics.WeakTrio.exists_strength`

**Three particles with weak forces always fly apart freely.** For each power `2s > 3` and any
masses there is a strength `c` such that this holds for all measurable potentials of at most
`c/(1 + r²)ˢ`. Every motion of the three turns into a free motion long before and long after the
collision. The map `S` between the two keeps all overlaps and reaches every state, so each collision
has exactly one outcome.

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakTrio.exists_strength.{u_1, u_2} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} [Countable B]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {s : ℝ}
  (hs : 3 / 2 < s) (hV : Module.finrank ℝ V = 3) {τ : Fin 3 → ℝ} (hτ : ∀ (i : Fin 3), 0 < τ i) :
  ∃ c,
    0 < c ∧
      ∀ (U : Fin 3 → V → ℝ),
        (∀ (i : Fin 3), Measurable (U i)) →
          (∀ (i : Fin 3) (x : V), |U i x| ≤ c * (1 + ‖x‖ ^ 2) ^ (-s)) →
            ∃ C,
              (∀ (t : ℝ), C.free t = PhyslibQuantumMechanics.Dynamics.WeakTrio.free u τ t) ∧
                (∀ (x : ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)),
                    ↑↑(C.force x) =ᵐ[PhyslibQuantumMechanics.Dynamics.WeakTrio.places V] fun q =>
                      ↑(∑ i, U i (PhyslibQuantumMechanics.Dynamics.WeakTrio.between i q)) * ↑↑x q) ∧
                  ∃ S,
                    ∀ (χ : ℝ → ↥(PhyslibQuantumMechanics.Dynamics.WeakTrio.Triple V)),
                      C.IsMotion χ →
                        ∃ φ,
                          Filter.Tendsto χ Filter.atBot (nhds φ) ∧
                            Filter.Tendsto χ Filter.atTop (nhds (S φ))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable B]`
- `hs : 3 / 2 < s`
- `hV : Module.finrank ℝ V = 3`
- `hτ : ∀ (i : Fin 3), 0 < τ i`
