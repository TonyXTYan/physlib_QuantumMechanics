# Particles that fly apart freely after a collision

Module `PhyslibQuantumMechanics.Dynamics.FreeFlight`, source [`PhyslibQuantumMechanics/Dynamics/FreeFlight.lean`](../../../PhyslibQuantumMechanics/Dynamics/FreeFlight.lean).

## Overview

After a collision two atoms should move as if the force between them weren't there. This file says
when that is true. The force is `W J W`, where `W` says how far it reaches and `J` has the norm `1`
at most. In the time `t` the free motion spreads a state that is in reach of the force, and only a
share `k t` comes back into reach. If these shares add up to less than `1`, the atoms can't stay
together, and every motion turns into a free one.

## Key results

* `Collision` : a free motion and a force.
* `Collision.exists_motion`, `Collision.IsMotion.norm_eq`, `Collision.IsMotion.unique` : each state
  has one motion, and it keeps the norm.
* `Collision.exists_motion_tendsto`, `Collision.exists_motion_tendsto_of_strength` : a free motion
  that leaves the reach of the force is the end of some collision, for a force of any strength.
* `Collision.IsWeak.exists_tendsto` : **with a weak force every motion ends as a free one.**
* `Collision.IsWeak.exists_scattering` : **each collision has one outcome**, and the map from the
  state before to the state after keeps all overlaps and reaches every state.

## Hypotheses

The force is bounded. `IsWeak` asks for the shares `k`, their sum below `1`, and a dense set of
states that stay in reach only for a limited time. A strong attraction can hold the atoms together,
so without `IsWeak` the last two results are false in general.

### `PhyslibQuantumMechanics.Dynamics.Collision`

A free motion and a force `W J W`.

```lean
structure PhyslibQuantumMechanics.Dynamics.Collision.{u_1} (H : Type u_1) [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] : Type u_1
```

Definition:

```lean
structure Collision where
  /-- the free motion over the time `t` -/
  free : ℝ → H ≃ₗᵢ[ℂ] H
  /-- the free motion adds up in time -/
  free_add : ∀ s t x, free (s + t) x = free s (free t x)
  /-- it is continuous in time -/
  continuous_free : ∀ x, Continuous fun t => free t x
  /-- the reach of the force -/
  reach : H →L[ℂ] H
  /-- the sign and strength of the force, at most `1` -/
  sign : H →L[ℂ] H
  /-- the reach is a real quantity -/
  inner_reach : ∀ x y, ⟪reach x, y⟫_ℂ = ⟪x, reach y⟫_ℂ
  /-- so is the sign -/
  inner_sign : ∀ x y, ⟪sign x, y⟫_ℂ = ⟪x, sign y⟫_ℂ
  /-- the strength is in the reach -/
  norm_sign_le : ∀ x, ‖sign x‖ ≤ ‖x‖
```

### `PhyslibQuantumMechanics.Dynamics.Collision.free_zero`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.free_zero.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) (x : H) :
  (C.free 0) x = x
```

### `PhyslibQuantumMechanics.Dynamics.Collision.free_neg_free`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.free_neg_free.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) (t : ℝ) (x : H) :
  (C.free (-t)) ((C.free t) x) = x
```

### `PhyslibQuantumMechanics.Dynamics.Collision.free_free_neg`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.free_free_neg.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) (t : ℝ) (x : H) :
  (C.free t) ((C.free (-t)) x) = x
```

### `PhyslibQuantumMechanics.Dynamics.Collision.force`

The force.

```lean
def PhyslibQuantumMechanics.Dynamics.Collision.force.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) : H →L[ℂ] H
```

Definition:

```lean
def force : H →L[ℂ] H := C.reach ∘L C.sign ∘L C.reach
```

### `PhyslibQuantumMechanics.Dynamics.Collision.inner_force`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.inner_force.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) (x y : H) :
  inner ℂ (C.force x) y = inner ℂ x (C.force y)
```

### `PhyslibQuantumMechanics.Dynamics.Collision.rate`

What the force does in the time `dt`, seen from a frame that follows the free motion.

```lean
def PhyslibQuantumMechanics.Dynamics.Collision.rate.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) (t : ℝ) : H →L[ℂ] H
```

Definition:

```lean
def rate (t : ℝ) : H →L[ℂ] H :=
  (-Complex.I) • ((C.free (-t)).toContinuousLinearEquiv.toContinuousLinearMap ∘L C.force ∘L
    (C.free t).toContinuousLinearEquiv.toContinuousLinearMap)
```

### `PhyslibQuantumMechanics.Dynamics.Collision.rate_apply`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.rate_apply.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) (t : ℝ) (x : H) :
  (C.rate t) x = -Complex.I • (C.free (-t)) (C.force ((C.free t) x))
```

### `PhyslibQuantumMechanics.Dynamics.Collision.IsMotion`

A motion of the particles, seen from a frame that follows the free motion. The state itself is
`free t (χ t)`. Without a force `χ` stands still.

```lean
def PhyslibQuantumMechanics.Dynamics.Collision.IsMotion.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) (χ : ℝ → H) : Prop
```

Definition:

```lean
def IsMotion (χ : ℝ → H) : Prop := ∀ t, HasDerivAt χ (C.rate t (χ t)) t
```

### `PhyslibQuantumMechanics.Dynamics.Collision.continuous_free_apply`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.continuous_free_apply.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H)
  {x : ℝ → H} (hx : Continuous x) : Continuous fun t => (C.free t) (x t)
```

Hypotheses:

- `hx : Continuous x`

### `PhyslibQuantumMechanics.Dynamics.Collision.continuous_rate_apply`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.continuous_rate_apply.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H)
  {x : ℝ → H} (hx : Continuous x) : Continuous fun t => (C.rate t) (x t)
```

Hypotheses:

- `hx : Continuous x`

### `PhyslibQuantumMechanics.Dynamics.Collision.norm_force_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.norm_force_le.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) (x : H) :
  ‖C.force x‖ ≤ ‖C.reach‖ * ‖C.reach x‖
```

### `PhyslibQuantumMechanics.Dynamics.Collision.norm_rate_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.norm_rate_le.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) (t : ℝ) (x : H) :
  ‖(C.rate t) x‖ ≤ ‖C.reach‖ * ‖C.reach ((C.free t) x)‖
```

### `PhyslibQuantumMechanics.Dynamics.Collision.inner_rate`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.inner_rate.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) (t : ℝ) (x y : H) :
  inner ℂ ((C.rate t) x) y = -inner ℂ x ((C.rate t) y)
```

### `PhyslibQuantumMechanics.Dynamics.Collision.IsMotion.continuous`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.IsMotion.continuous.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  {χ : ℝ → H} (h : C.IsMotion χ) : Continuous χ
```

Hypotheses:

- `h : C.IsMotion χ`

### `PhyslibQuantumMechanics.Dynamics.Collision.IsMotion.sub`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.IsMotion.sub.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H} {χ η : ℝ → H}
  (h : C.IsMotion χ) (h' : C.IsMotion η) : C.IsMotion fun t => χ t - η t
```

Hypotheses:

- `h : C.IsMotion χ`
- `h' : C.IsMotion η`

### `PhyslibQuantumMechanics.Dynamics.Collision.IsMotion.hasDerivAt_inner`

Overlaps with a fixed state change only by the force on that state.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.IsMotion.hasDerivAt_inner.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  {χ : ℝ → H} (h : C.IsMotion χ) (φ : H) (t : ℝ) :
  HasDerivAt (fun s => inner ℂ (χ s) φ) (-inner ℂ (χ t) ((C.rate t) φ)) t
```

Hypotheses:

- `h : C.IsMotion χ`

### `PhyslibQuantumMechanics.Dynamics.Collision.IsMotion.norm_eq`

**Motions keep the norm.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.IsMotion.norm_eq.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  {χ : ℝ → H} (h : C.IsMotion χ) (s t : ℝ) : ‖χ s‖ = ‖χ t‖
```

Hypotheses:

- `h : C.IsMotion χ`

### `PhyslibQuantumMechanics.Dynamics.Collision.IsMotion.norm_sub_eq`

The distance between two motions doesn't change.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.IsMotion.norm_sub_eq.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  {χ η : ℝ → H} (h : C.IsMotion χ) (h' : C.IsMotion η) (s t : ℝ) : ‖χ s - η s‖ = ‖χ t - η t‖
```

Hypotheses:

- `h : C.IsMotion χ`
- `h' : C.IsMotion η`

### `PhyslibQuantumMechanics.Dynamics.Collision.IsMotion.unique`

There is one motion through a given state at a given time.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.IsMotion.unique.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  {χ η : ℝ → H} (h : C.IsMotion χ) (h' : C.IsMotion η) {s : ℝ} (hs : χ s = η s) : χ = η
```

Hypotheses:

- `h : C.IsMotion χ`
- `h' : C.IsMotion η`
- `hs : χ s = η s`

### `PhyslibQuantumMechanics.Dynamics.Collision.exists_motion`

**There is a motion through every state at every time.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.exists_motion.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) [CompleteSpace H]
  (s : ℝ) (x : H) : ∃ χ, C.IsMotion χ ∧ χ s = x
```

Hypotheses:

- `[CompleteSpace H]`

### A collision that ends in a given free motion

### `PhyslibQuantumMechanics.Dynamics.Collision.strength`

The rate at which the force changes the free motion of `φ`.

```lean
def PhyslibQuantumMechanics.Dynamics.Collision.strength.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) (φ : H) (t : ℝ) : ℝ
```

Definition:

```lean
def strength (φ : H) (t : ℝ) : ℝ := ‖C.rate t φ‖
```

### `PhyslibQuantumMechanics.Dynamics.Collision.continuous_strength`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.continuous_strength.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H)
  (φ : H) : Continuous (C.strength φ)
```

### `PhyslibQuantumMechanics.Dynamics.Collision.IsMotion.norm_sub_sq_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.IsMotion.norm_sub_sq_le.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H)
  {χ : ℝ → H} (h : C.IsMotion χ) {φ : H} {s t : ℝ} (hs : χ s = φ) (hts : t ≤ s) :
  ‖χ t - φ‖ ^ 2 ≤ 2 * ‖φ‖ * ∫ (r : ℝ) in t..s, C.strength φ r
```

Hypotheses:

- `h : C.IsMotion χ`
- `hs : χ s = φ`
- `hts : t ≤ s`

### `PhyslibQuantumMechanics.Dynamics.Collision.exists_motion_tendsto_of_strength`

**Every free motion that the force changes only by a limited amount is the end of a collision.**
There is a motion that comes ever closer to it, and its state at the time `0` is close to `φ` if the
force does little to `φ`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.exists_motion_tendsto_of_strength.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H)
  [CompleteSpace H] {φ : H}
  (hg : MeasureTheory.IntegrableOn (C.strength φ) (Set.Ioi 0) MeasureTheory.volume) :
  ∃ χ,
    C.IsMotion χ ∧
      Filter.Tendsto χ Filter.atTop (nhds φ) ∧
        ‖χ 0 - φ‖ ^ 2 ≤ 2 * ‖φ‖ * ∫ (t : ℝ) in Set.Ioi 0, C.strength φ t
```

Hypotheses:

- `[CompleteSpace H]`
- `hg : MeasureTheory.IntegrableOn (C.strength φ) (Set.Ioi 0) MeasureTheory.volume`

### `PhyslibQuantumMechanics.Dynamics.Collision.exists_motion_tendsto`

**Every free motion on which the force acts only for a limited time is the end of a collision.**
There is a motion that comes ever closer to it.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.exists_motion_tendsto.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H)
  [CompleteSpace H] {φ : H}
  (hφ :
    MeasureTheory.IntegrableOn (fun t => ‖C.reach ((C.free t) φ)‖) (Set.Ioi 0)
      MeasureTheory.volume) :
  ∃ χ, C.IsMotion χ ∧ Filter.Tendsto χ Filter.atTop (nhds φ)
```

Hypotheses:

- `[CompleteSpace H]`
- `hφ : MeasureTheory.IntegrableOn (fun t => ‖C.reach ((C.free t) φ)‖) (Set.Ioi 0) MeasureTheory.volume`

### A weak force lets every motion fly apart

### `PhyslibQuantumMechanics.Dynamics.Collision.integrableOn_of_feedback`

A quantity that feeds back on itself with a total weight below `1` has a finite total.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.integrableOn_of_feedback {a a₀ k : ℝ → ℝ}
  (ca : Continuous a) (ha : ∀ (t : ℝ), 0 ≤ a t) (ha₀ : ∀ (t : ℝ), 0 ≤ a₀ t)
  (hi : MeasureTheory.IntegrableOn a₀ (Set.Ioi 0) MeasureTheory.volume) (mk : Measurable k)
  (hk : ∀ (t : ℝ), 0 ≤ k t) (hki : MeasureTheory.IntegrableOn k (Set.Ioi 0) MeasureTheory.volume)
  (hκ : ∫ (t : ℝ) in Set.Ioi 0, k t < 1)
  (h : ∀ (t : ℝ), 0 < t → a t ≤ a₀ t + ∫ (s : ℝ) in 0..t, k (t - s) * a s) :
  MeasureTheory.IntegrableOn a (Set.Ioi 0) MeasureTheory.volume
```

Hypotheses:

- `ca : Continuous a`
- `ha : ∀ (t : ℝ), 0 ≤ a t`
- `ha₀ : ∀ (t : ℝ), 0 ≤ a₀ t`
- `hi : MeasureTheory.IntegrableOn a₀ (Set.Ioi 0) MeasureTheory.volume`
- `mk : Measurable k`
- `hk : ∀ (t : ℝ), 0 ≤ k t`
- `hki : MeasureTheory.IntegrableOn k (Set.Ioi 0) MeasureTheory.volume`
- `hκ : ∫ (t : ℝ) in Set.Ioi 0, k t < 1`
- `h : ∀ (t : ℝ), 0 < t → a t ≤ a₀ t + ∫ (s : ℝ) in 0..t, k (t - s) * a s`

### `PhyslibQuantumMechanics.Dynamics.Collision.reverse`

The same collision watched backwards in time.

```lean
def PhyslibQuantumMechanics.Dynamics.Collision.reverse.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) :
  PhyslibQuantumMechanics.Dynamics.Collision H
```

Definition:

```lean
def reverse : Collision H where
  free t := C.free (-t)
  free_add s t x := by rw [neg_add, C.free_add]
  continuous_free x := (C.continuous_free x).comp continuous_neg
  reach := C.reach
  sign := -C.sign
  inner_reach := C.inner_reach
  inner_sign x y := by simp [C.inner_sign]
  norm_sign_le x := by simpa using C.norm_sign_le x
```

### `PhyslibQuantumMechanics.Dynamics.Collision.reverse_rate`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.reverse_rate.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) (t : ℝ) (x : H) :
  (C.reverse.rate t) x = -(C.rate (-t)) x
```

### `PhyslibQuantumMechanics.Dynamics.Collision.reverse_reverse_isMotion`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.reverse_reverse_isMotion.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H)
  {χ : ℝ → H} (h : C.reverse.IsMotion fun t => χ (-t)) : C.IsMotion χ
```

Hypotheses:

- `h : C.reverse.IsMotion fun t => χ (-t)`

### `PhyslibQuantumMechanics.Dynamics.Collision.IsMotion.reverse`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.IsMotion.reverse.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  {χ : ℝ → H} (h : C.IsMotion χ) : C.reverse.IsMotion fun t => χ (-t)
```

Hypotheses:

- `h : C.IsMotion χ`

### `PhyslibQuantumMechanics.Dynamics.Collision.IsMotion.reach_le`

The state at a later time is the free motion of the first one plus what the force has added.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.IsMotion.reach_le.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  [CompleteSpace H] {χ : ℝ → H} (h : C.IsMotion χ) {k : ℝ → ℝ}
  (hk : ∀ (t : ℝ), t ≠ 0 → ∀ (y : H), ‖C.reach ((C.free t) (C.reach y))‖ ≤ k t * ‖y‖) {t : ℝ}
  (ht : 0 < t)
  (hki : MeasureTheory.IntegrableOn (fun s => k (t - s)) (Set.Ioc 0 t) MeasureTheory.volume) :
  ‖C.reach ((C.free t) (χ t))‖ ≤
    ‖C.reach ((C.free t) (χ 0))‖ + ∫ (s : ℝ) in 0..t, k (t - s) * ‖C.reach ((C.free s) (χ s))‖
```

Hypotheses:

- `[CompleteSpace H]`
- `h : C.IsMotion χ`
- `hk : ∀ (t : ℝ), t ≠ 0 → ∀ (y : H), ‖C.reach ((C.free t) (C.reach y))‖ ≤ k t * ‖y‖`
- `ht : 0 < t`
- `hki : MeasureTheory.IntegrableOn (fun s => k (t - s)) (Set.Ioc 0 t) MeasureTheory.volume`

### `PhyslibQuantumMechanics.Dynamics.Collision.IsWeak`

**A weak force of short range.** In the time `t` the free motion spreads the particles so far
that a state in reach of the force is in reach again with at most the share `k t`, and these shares
add up to less than `1`. A dense set of states stays in reach only for a limited time.

```lean
structure PhyslibQuantumMechanics.Dynamics.Collision.IsWeak.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) (k : ℝ → ℝ)
  (D : Set H) : Prop
```

Definition:

```lean
structure IsWeak (k : ℝ → ℝ) (D : Set H) : Prop where
  /-- the shares can be added up -/
  measurable : Measurable k
  /-- they aren't negative -/
  nonneg : ∀ t, 0 ≤ k t
  /-- they have a finite sum -/
  integrable : IntegrableOn k (Ioi 0)
  /-- and it is below `1` -/
  lt_one : ∫ t in Ioi (0 : ℝ), k t < 1
  /-- the share after the time `|t|`, before or after -/
  le : ∀ t, t ≠ 0 → ∀ y, ‖C.reach (C.free t (C.reach y))‖ ≤ k |t| * ‖y‖
  /-- these states are dense -/
  dense : Dense D
  /-- and leave the reach of the force -/
  leaves : ∀ φ ∈ D, Integrable fun t => ‖C.reach (C.free t φ)‖
```

### `PhyslibQuantumMechanics.Dynamics.Collision.IsWeak.reverse`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.IsWeak.reverse.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  {k : ℝ → ℝ} {D : Set H} (h : C.IsWeak k D) : C.reverse.IsWeak k D
```

Hypotheses:

- `h : C.IsWeak k D`

### `PhyslibQuantumMechanics.Dynamics.Collision.IsWeak.integrableOn_reach`

A motion that starts in a state of `D` is in reach of the force for a limited time.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.IsWeak.integrableOn_reach.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  {k : ℝ → ℝ} {D : Set H} [CompleteSpace H] (h : C.IsWeak k D) {χ : ℝ → H} (hχ : C.IsMotion χ)
  (h0 : χ 0 ∈ D) :
  MeasureTheory.IntegrableOn (fun t => ‖C.reach ((C.free t) (χ t))‖) (Set.Ioi 0)
    MeasureTheory.volume
```

Hypotheses:

- `[CompleteSpace H]`
- `h : C.IsWeak k D`
- `hχ : C.IsMotion χ`
- `h0 : χ 0 ∈ D`

### `PhyslibQuantumMechanics.Dynamics.Collision.IsWeak.exists_tendsto`

**After a collision with a weak force of short range the particles always fly apart freely.**
Seen from a frame that follows the free motion, every motion comes to rest.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.IsWeak.exists_tendsto.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  {k : ℝ → ℝ} {D : Set H} [CompleteSpace H] (h : C.IsWeak k D) {χ : ℝ → H} (hχ : C.IsMotion χ) :
  ∃ φ, Filter.Tendsto χ Filter.atTop (nhds φ)
```

Hypotheses:

- `[CompleteSpace H]`
- `h : C.IsWeak k D`
- `hχ : C.IsMotion χ`

### `PhyslibQuantumMechanics.Dynamics.Collision.IsWeak.existsUnique_tendsto`

For every free motion at late times there is one motion that turns into it.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.IsWeak.existsUnique_tendsto.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  {k : ℝ → ℝ} {D : Set H} [CompleteSpace H] (h : C.IsWeak k D) (φ : H) :
  ∃! χ, C.IsMotion χ ∧ Filter.Tendsto χ Filter.atTop (nhds φ)
```

Hypotheses:

- `[CompleteSpace H]`
- `h : C.IsWeak k D`

### `PhyslibQuantumMechanics.Dynamics.Collision.IsWeak.exists_scattering`

**Every collision has one outcome, and every outcome comes from one collision.** The free motion
`φ` long before the collision fixes the free motion `S φ` long after it. The map `S` is linear,
keeps every overlap and reaches every state, so no atoms are lost and none stay together.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.IsWeak.exists_scattering.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  {k : ℝ → ℝ} {D : Set H} [CompleteSpace H] (h : C.IsWeak k D) :
  ∃ S,
    ∀ (χ : ℝ → H),
      C.IsMotion χ →
        ∃ φ, Filter.Tendsto χ Filter.atBot (nhds φ) ∧ Filter.Tendsto χ Filter.atTop (nhds (S φ))
```

Hypotheses:

- `[CompleteSpace H]`
- `h : C.IsWeak k D`
