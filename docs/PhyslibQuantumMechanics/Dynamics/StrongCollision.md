# After a collision, whatever isn't bound flies apart

Module `PhyslibQuantumMechanics.Dynamics.StrongCollision`, source [`PhyslibQuantumMechanics/Dynamics/StrongCollision.lean`](../../../PhyslibQuantumMechanics/Dynamics/StrongCollision.lean).

## Overview

A strong force can hold particles together. This file shows that nothing else can happen: a state at
right angles to all bound states ends as a free motion, and began as one. The proof is Enss's. Wait
until the particles are far apart. Then split the state into a part that moves out and a part that
moves in. The force can hardly change the part that moves out, so it moves on freely. The part that
moves in would have been far out and moving in even earlier, where the state never was.

## Key results

* `HasOutgoing`, `HasOutgoing.existsUnique_tendsto` : if waves that only move out are dense, every
  free motion is the end of exactly one collision.
* `Band`, `IsSplit` : what the argument needs to know about the free motion and the force.
* `IsSplit.exists_tendsto` : **a state with no bound part flies apart freely.**
* `IsSplit.orthogonal_of_tendsto` : a state that flies apart has no bound part.
* `IsSplit.exists_scattering` : **every free motion before the collision ends as one free motion
  after it, and all of them are reached.** So nothing is captured.
* `IsSplit.exists_add` : every state is the sum of a bound part and one that flies apart.

## Hypotheses

A bounded force of any strength and a separable space. `IsSplit` asks that the free motion takes
every state away from every other one, that it can be split into parts that move in and out, and
that the force reaches only finitely far for a limited energy. `StrongForce` checks all this for a
potential that falls off at least like `1/r²`.

### `PhyslibQuantumMechanics.Dynamics.IsFading`

A bounded sequence of states whose overlap with every fixed state goes to zero.

```lean
structure PhyslibQuantumMechanics.Dynamics.IsFading.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (x : ℕ → H) : Prop
```

Definition:

```lean
structure IsFading (x : ℕ → H) : Prop where
  bounded : ∃ R, ∀ j, ‖x j‖ ≤ R
  fade : ∀ f, Tendsto (fun j => ⟪f, x j⟫_ℂ) atTop (𝓝 0)
```

### `PhyslibQuantumMechanics.Dynamics.IsLocal`

A map after which fading states are small. Compact maps do this.

```lean
def PhyslibQuantumMechanics.Dynamics.IsLocal.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (A : H → H) : Prop
```

Definition:

```lean
def IsLocal (A : H → H) : Prop := ∀ x : ℕ → H, IsFading x → Tendsto (fun j => A (x j)) atTop (𝓝 0)
```

### `PhyslibQuantumMechanics.Dynamics.IsFading.map`

A bounded map keeps a sequence fading.

```lean
theorem PhyslibQuantumMechanics.Dynamics.IsFading.map.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {x : ℕ → H}
  (h : PhyslibQuantumMechanics.Dynamics.IsFading x) (A : H →L[ℂ] H) :
  PhyslibQuantumMechanics.Dynamics.IsFading fun j => A (x j)
```

Hypotheses:

- `[CompleteSpace H]`
- `h : PhyslibQuantumMechanics.Dynamics.IsFading x`

### `PhyslibQuantumMechanics.Dynamics.Collision.Band`

**Parts of a wave that move out and in**, for a limited band of energies. The force has a
limited
effect on the part `out` from now on, and on the part `inn` up to now.

```lean
structure PhyslibQuantumMechanics.Dynamics.Collision.Band.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) : Type u_1
```

Definition:

```lean
structure Band where
  /-- the part that moves out -/
  out : H →L[ℂ] H
  /-- the part that moves in -/
  inn : H →L[ℂ] H
  /-- the part that moves out is a real quantity -/
  inner_out : ∀ x y, ⟪out x, y⟫_ℂ = ⟪x, out y⟫_ℂ
  /-- so is the part that moves in -/
  inner_inn : ∀ x y, ⟪inn x, y⟫_ℂ = ⟪x, inn y⟫_ℂ
  /-- a bound for the effect of the force after the time `t` -/
  k : ℝ → ℝ
  /-- it has a finite sum -/
  integrable : IntegrableOn k (Ioi 0)
  /-- the force on the part that moves out, later -/
  out_le : ∀ t, 0 < t → ∀ x, ‖C.force (C.free t (out x))‖ ≤ k t * ‖x‖
  /-- the force on the part that moves in, earlier -/
  inn_le : ∀ t, 0 < t → ∀ x, ‖C.force (C.free (-t) (inn x))‖ ≤ k t * ‖x‖
  /-- it reaches only finitely far -/
  out_local : ∀ t, 0 < t → IsLocal fun x => C.force (C.free t (out x))
  /-- in both directions of time -/
  inn_local : ∀ t, 0 < t → IsLocal fun x => C.force (C.free (-t) (inn x))
  /-- after a long time nothing moves in -/
  inn_leaves : ∀ x, Tendsto (fun t => inn (C.free t x)) atTop (𝓝 0)
  /-- a long time ago nothing moved out -/
  out_leaves : ∀ x, Tendsto (fun t => out (C.free (-t) x)) atTop (𝓝 0)
```

### `PhyslibQuantumMechanics.Dynamics.Collision.IsSplit`

**What the argument needs to know.** The free motion leaves every state behind. For a limited
energy the force reaches only finitely far. And all but the lowest and highest energies can be split
into a part that moves out and one that moves in.

```lean
structure PhyslibQuantumMechanics.Dynamics.Collision.IsSplit.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) : Prop
```

Definition:

```lean
structure IsSplit : Prop where
  /-- the free motion leaves every state behind -/
  leaves : ∀ x y, Tendsto (fun t => ⟪x, C.free t y⟫_ℂ) atTop (𝓝 0)
  /-- the force reaches only finitely far -/
  isLocal : ∀ δ : ℝ, δ ≠ 0 → IsLocal fun x => C.force (blur C.free δ x)
  /-- parts that move out and in -/
  exists_band : ∀ δ Δ : ℝ, δ ≠ 0 → Δ ≠ 0 → ∃ B : C.Band, ∀ x,
    ‖x - B.out x - B.inn x‖ ≤ 2 * ‖x - blur C.free δ x‖ + 2 * ‖blur C.free Δ x‖
```

### `PhyslibQuantumMechanics.Dynamics.Collision.reverse_force`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.reverse_force.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H} (x : H) :
  C.reverse.force x = -C.force x
```

### `PhyslibQuantumMechanics.Dynamics.Collision.Band.reverse`

A band seen backwards in time.

```lean
def PhyslibQuantumMechanics.Dynamics.Collision.Band.reverse.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H} (B : C.Band) :
  C.reverse.Band
```

Definition:

```lean
def Band.reverse (B : C.Band) : C.reverse.Band where
  out := B.inn
  inn := B.out
  inner_out := B.inner_inn
  inner_inn := B.inner_out
  k := B.k
  integrable := B.integrable
  out_le t ht x := by rw [reverse_force, norm_neg]; exact B.inn_le t ht x
  inn_le t ht x := by
    rw [reverse_force, norm_neg]
    change ‖C.force (C.free (- -t) (B.out x))‖ ≤ _
    rw [neg_neg]; exact B.out_le t ht x
  out_local t ht x hx := by
    have := (B.inn_local t ht x hx).neg
    rw [neg_zero] at this
    exact this.congr fun j => (reverse_force _).symm
  inn_local t ht x hx := by
    have := (B.out_local t ht x hx).neg
    rw [neg_zero] at this
    refine this.congr fun j => ?_
    change _ = C.reverse.force (C.free (- -t) (B.out (x j)))
    rw [reverse_force, neg_neg]
  inn_leaves := B.out_leaves
  out_leaves x := by
    refine (B.inn_leaves x).congr fun t => ?_
    change _ = B.inn (C.free (- -t) x)
    rw [neg_neg]
```

### `PhyslibQuantumMechanics.Dynamics.Collision.blur_reverse`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.blur_reverse.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H} («δ» : ℝ) (x : H) :
  PhyslibQuantumMechanics.Dynamics.blur C.reverse.free «δ» x =
    PhyslibQuantumMechanics.Dynamics.blur C.free (-«δ») x
```

### `PhyslibQuantumMechanics.Dynamics.Collision.IsSplit.reverse`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.IsSplit.reverse.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  (h : C.IsSplit) : C.reverse.IsSplit
```

Hypotheses:

- `h : C.IsSplit`

### Free motions before and after

### `PhyslibQuantumMechanics.Dynamics.Collision.norm_rate`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.norm_rate.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H} (t : ℝ) (x : H) :
  ‖(C.rate t) x‖ = ‖C.force ((C.free t) x)‖
```

### `PhyslibQuantumMechanics.Dynamics.Collision.Band.integrable_strength`

The force has a limited effect on a wave that moves out.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.Band.integrable_strength.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  (B : C.Band) (x : H) :
  MeasureTheory.IntegrableOn (C.strength (B.out x)) (Set.Ioi 0) MeasureTheory.volume
```

### `PhyslibQuantumMechanics.Dynamics.Collision.Band.integrable_strength_shift`

The same when the wave is followed from an earlier time on.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.Band.integrable_strength_shift.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  (B : C.Band) (x : H) {T : ℝ} (hT : 0 ≤ T) :
  MeasureTheory.IntegrableOn (C.strength ((C.free (-T)) (B.out x))) (Set.Ioi 0) MeasureTheory.volume
```

Hypotheses:

- `hT : 0 ≤ T`

### `PhyslibQuantumMechanics.Dynamics.Collision.HasOutgoing`

**Waves that only move out are dense**: the force has a limited effect on them from now on.

```lean
def PhyslibQuantumMechanics.Dynamics.Collision.HasOutgoing.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) : Prop
```

Definition:

```lean
def HasOutgoing (C : Collision H) : Prop := Dense {z | IntegrableOn (C.strength z) (Ioi 0)}
```

### `PhyslibQuantumMechanics.Dynamics.Collision.IsSplit.eq_zero_of_fixed`

Nothing stands still in the free motion.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.IsSplit.eq_zero_of_fixed.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  (h : C.IsSplit) {v : H} (hv : ∀ (t : ℝ), (C.free t) v = v) : v = 0
```

Hypotheses:

- `h : C.IsSplit`
- `hv : ∀ (t : ℝ), (C.free t) v = v`

### `PhyslibQuantumMechanics.Dynamics.Collision.IsSplit.exists_out_near`

**Waves that only move out from some time on are dense.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.IsSplit.exists_out_near.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  [CompleteSpace H] (h : C.IsSplit) (y : H) {ε : ℝ} (hε : 0 < ε) :
  ∃ z, ‖y - z‖ < ε ∧ MeasureTheory.IntegrableOn (C.strength z) (Set.Ioi 0) MeasureTheory.volume
```

Hypotheses:

- `[CompleteSpace H]`
- `h : C.IsSplit`
- `hε : 0 < ε`

### `PhyslibQuantumMechanics.Dynamics.Collision.IsSplit.hasOutgoing`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.IsSplit.hasOutgoing.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  [CompleteSpace H] (h : C.IsSplit) : C.HasOutgoing
```

Hypotheses:

- `[CompleteSpace H]`
- `h : C.IsSplit`

### `PhyslibQuantumMechanics.Dynamics.Collision.IsMotion.norm_sub_of_tendsto`

Two motions stay as far apart as the free motions in which they end.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.IsMotion.norm_sub_of_tendsto.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  {χ η : ℝ → H} {a b : H} {l : Filter ℝ} [l.NeBot] (h1 : C.IsMotion χ) (h2 : C.IsMotion η)
  (h3 : Filter.Tendsto χ l (nhds a)) (h4 : Filter.Tendsto η l (nhds b)) (t : ℝ) :
  ‖χ t - η t‖ = ‖a - b‖
```

Hypotheses:

- `[l.NeBot]`
- `h1 : C.IsMotion χ`
- `h2 : C.IsMotion η`
- `h3 : Filter.Tendsto χ l (nhds a)`
- `h4 : Filter.Tendsto η l (nhds b)`

### `PhyslibQuantumMechanics.Dynamics.Collision.HasOutgoing.existsUnique_tendsto`

**Every free motion is the end of exactly one collision**, for a force of any strength.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.HasOutgoing.existsUnique_tendsto.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  [CompleteSpace H] (h : C.HasOutgoing) (φ : H) :
  ∃! χ, C.IsMotion χ ∧ Filter.Tendsto χ Filter.atTop (nhds φ)
```

Hypotheses:

- `[CompleteSpace H]`
- `h : C.HasOutgoing`

### `PhyslibQuantumMechanics.Dynamics.Collision.HasOutgoing.start`

The state now of the collision that ends in the free motion `φ`.

```lean
def PhyslibQuantumMechanics.Dynamics.Collision.HasOutgoing.start.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  [CompleteSpace H] (h : C.HasOutgoing) (φ : H) : H
```

Definition:

```lean
def HasOutgoing.start (h : C.HasOutgoing) (φ : H) : H := (h.existsUnique_tendsto φ).choose 0
```

### `PhyslibQuantumMechanics.Dynamics.Collision.HasOutgoing.tendsto_start`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.HasOutgoing.tendsto_start.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  [CompleteSpace H] (h : C.HasOutgoing) (φ : H) :
  Filter.Tendsto (C.path (h.start φ)) Filter.atTop (nhds φ)
```

Hypotheses:

- `[CompleteSpace H]`
- `h : C.HasOutgoing`

### `PhyslibQuantumMechanics.Dynamics.Collision.HasOutgoing.start_eq`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.HasOutgoing.start_eq.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  [CompleteSpace H] (h : C.HasOutgoing) {x φ : H}
  (hx : Filter.Tendsto (C.path x) Filter.atTop (nhds φ)) : h.start φ = x
```

Hypotheses:

- `[CompleteSpace H]`
- `h : C.HasOutgoing`
- `hx : Filter.Tendsto (C.path x) Filter.atTop (nhds φ)`

### `PhyslibQuantumMechanics.Dynamics.Collision.HasOutgoing.starts`

The start of a collision for each free motion at its end, as a map. It keeps all overlaps.

```lean
def PhyslibQuantumMechanics.Dynamics.Collision.HasOutgoing.starts.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  [CompleteSpace H] (h : C.HasOutgoing) : H →ₗᵢ[ℂ] H
```

Definition:

```lean
def HasOutgoing.starts (h : C.HasOutgoing) : H →ₗᵢ[ℂ] H where
  toFun := h.start
  map_add' a b := h.start_eq (((h.tendsto_start a).add (h.tendsto_start b)).congr fun t =>
    (C.path_add _ _ t).symm)
  map_smul' c a := h.start_eq (((h.tendsto_start a).const_smul c).congr fun t =>
    (C.path_smul c _ t).symm)
  norm_map' a := by
    refine tendsto_nhds_unique ?_ (h.tendsto_start a).norm
    simp only [(C.path_isMotion _).norm_eq _ 0, C.path_zero]
    exact tendsto_const_nhds
```

### `PhyslibQuantumMechanics.Dynamics.Collision.HasOutgoing.starts_apply`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.HasOutgoing.starts_apply.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  [CompleteSpace H] (h : C.HasOutgoing) (φ : H) : h.starts φ = h.start φ
```

Hypotheses:

- `[CompleteSpace H]`
- `h : C.HasOutgoing`

### `PhyslibQuantumMechanics.Dynamics.Collision.tendsto_path_evolve`

The end of a collision that starts later.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.tendsto_path_evolve.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  [CompleteSpace H] {x φ : H} (h : Filter.Tendsto (C.path x) Filter.atTop (nhds φ)) (s : ℝ) :
  Filter.Tendsto (C.path ((C.evolve s) x)) Filter.atTop (nhds ((C.free s) φ))
```

Hypotheses:

- `[CompleteSpace H]`
- `h : Filter.Tendsto (C.path x) Filter.atTop (nhds φ)`

### `PhyslibQuantumMechanics.Dynamics.Collision.HasOutgoing.evolve_start`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.HasOutgoing.evolve_start.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  [CompleteSpace H] (h : C.HasOutgoing) (s : ℝ) (φ : H) :
  (C.evolve s) (h.start φ) = h.start ((C.free s) φ)
```

Hypotheses:

- `[CompleteSpace H]`
- `h : C.HasOutgoing`

### Bound states stay behind

### `PhyslibQuantumMechanics.Dynamics.Collision.IsSplit.orthogonal_of_tendsto`

**A state that flies apart has no bound part.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.IsSplit.orthogonal_of_tendsto.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  [CompleteSpace H] (h : C.IsSplit) {x φ : H} (hx : Filter.Tendsto (C.path x) Filter.atTop (nhds φ))
  {v : H} (hv : C.IsBound v) : inner ℂ v x = 0
```

Hypotheses:

- `[CompleteSpace H]`
- `h : C.IsSplit`
- `hx : Filter.Tendsto (C.path x) Filter.atTop (nhds φ)`
- `hv : C.IsBound v`

### Enss's argument

### `PhyslibQuantumMechanics.Dynamics.Collision.Band.tendsto_strength`

The force does less and less to the part of a fading wave that moves out.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.Band.tendsto_strength.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  (B : C.Band) {x : ℕ → H} (hx : PhyslibQuantumMechanics.Dynamics.IsFading x) :
  Filter.Tendsto (fun j => ∫ (t : ℝ) in Set.Ioi 0, C.strength (B.out (x j)) t) Filter.atTop (nhds 0)
```

Hypotheses:

- `hx : PhyslibQuantumMechanics.Dynamics.IsFading x`

### `PhyslibQuantumMechanics.Dynamics.Collision.IsSplit.tendsto_start_sub`

The part of a fading wave that moves out is almost the start of a collision.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.IsSplit.tendsto_start_sub.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  [CompleteSpace H] (h : C.IsSplit) (B : C.Band) {x : ℕ → H}
  (hx : PhyslibQuantumMechanics.Dynamics.IsFading x) :
  Filter.Tendsto (fun j => ⋯.start (B.out (x j)) - B.out (x j)) Filter.atTop (nhds 0)
```

Hypotheses:

- `[CompleteSpace H]`
- `h : C.IsSplit`
- `hx : PhyslibQuantumMechanics.Dynamics.IsFading x`

### `PhyslibQuantumMechanics.Dynamics.Collision.path_reverse`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.path_reverse.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H} [CompleteSpace H]
  (x : H) (t : ℝ) : C.reverse.path x t = C.path x (-t)
```

Hypotheses:

- `[CompleteSpace H]`

### `PhyslibQuantumMechanics.Dynamics.Collision.evolve_reverse`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.evolve_reverse.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  [CompleteSpace H] (x : H) (t : ℝ) : (C.reverse.evolve t) x = (C.evolve (-t)) x
```

Hypotheses:

- `[CompleteSpace H]`

### `PhyslibQuantumMechanics.Dynamics.Collision.isBound_reverse`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.isBound_reverse.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  [CompleteSpace H] {v : H} (h : C.reverse.IsBound v) : C.IsBound v
```

Hypotheses:

- `[CompleteSpace H]`
- `h : C.reverse.IsBound v`

### `PhyslibQuantumMechanics.Dynamics.Collision.IsSplit.eq_zero`

**A state with no bound part that never ends as a free motion is zero.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.IsSplit.eq_zero.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (h : C.IsSplit) {ψ : H}
  (hb : ∀ (v : H), C.IsBound v → inner ℂ v ψ = 0) (ho : ∀ (φ : H), inner ℂ (⋯.start φ) ψ = 0) :
  ψ = 0
```

Hypotheses:

- `[CompleteSpace H]`
- `[TopologicalSpace.SeparableSpace H]`
- `h : C.IsSplit`
- `hb : ∀ (v : H), C.IsBound v → inner ℂ v ψ = 0`
- `ho : ∀ (φ : H), inner ℂ (⋯.start φ) ψ = 0`

### What becomes of each state

### `PhyslibQuantumMechanics.Dynamics.Collision.IsSplit.exists_tendsto`

**A state with no bound part flies apart freely**, for a force of any strength.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.IsSplit.exists_tendsto.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (h : C.IsSplit) {x : H}
  (hb : ∀ (v : H), C.IsBound v → inner ℂ v x = 0) :
  ∃ φ, Filter.Tendsto (C.path x) Filter.atTop (nhds φ)
```

Hypotheses:

- `[CompleteSpace H]`
- `[TopologicalSpace.SeparableSpace H]`
- `h : C.IsSplit`
- `hb : ∀ (v : H), C.IsBound v → inner ℂ v x = 0`

### `PhyslibQuantumMechanics.Dynamics.Collision.IsSplit.exists_tendsto_atBot`

It also came in freely.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.IsSplit.exists_tendsto_atBot.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (h : C.IsSplit) {x : H}
  (hb : ∀ (v : H), C.IsBound v → inner ℂ v x = 0) :
  ∃ φ, Filter.Tendsto (C.path x) Filter.atBot (nhds φ)
```

Hypotheses:

- `[CompleteSpace H]`
- `[TopologicalSpace.SeparableSpace H]`
- `h : C.IsSplit`
- `hb : ∀ (v : H), C.IsBound v → inner ℂ v x = 0`

### `PhyslibQuantumMechanics.Dynamics.Collision.isBound_reverse'`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.isBound_reverse'.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  [CompleteSpace H] {v : H} (h : C.IsBound v) : C.reverse.IsBound v
```

Hypotheses:

- `[CompleteSpace H]`
- `h : C.IsBound v`

### `PhyslibQuantumMechanics.Dynamics.Collision.IsSplit.orthogonal_of_tendsto_atBot`

A state that came in freely has no bound part.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.IsSplit.orthogonal_of_tendsto_atBot.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  [CompleteSpace H] (h : C.IsSplit) {x φ : H} (hx : Filter.Tendsto (C.path x) Filter.atBot (nhds φ))
  {v : H} (hv : C.IsBound v) : inner ℂ v x = 0
```

Hypotheses:

- `[CompleteSpace H]`
- `h : C.IsSplit`
- `hx : Filter.Tendsto (C.path x) Filter.atBot (nhds φ)`
- `hv : C.IsBound v`

### `PhyslibQuantumMechanics.Dynamics.Collision.IsSplit.exists_scattering`

**Every collision with a force of any strength has one outcome, and every outcome comes from one
collision.** The free motion `φ` long before fixes the free motion `S φ` long after. The map `S`
keeps every overlap and reaches every state. So particles that come in freely always go out freely,
and a strong force doesn't capture them.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.IsSplit.exists_scattering.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (h : C.IsSplit) :
  ∃ S,
    (∀ (φ : H),
        ∃ χ,
          C.IsMotion χ ∧
            Filter.Tendsto χ Filter.atBot (nhds φ) ∧ Filter.Tendsto χ Filter.atTop (nhds (S φ))) ∧
      ∀ (χ : ℝ → H) (φ : H),
        C.IsMotion χ →
          (Filter.Tendsto χ Filter.atBot (nhds φ) ↔ Filter.Tendsto χ Filter.atTop (nhds (S φ)))
```

Hypotheses:

- `[CompleteSpace H]`
- `[TopologicalSpace.SeparableSpace H]`
- `h : C.IsSplit`

### `PhyslibQuantumMechanics.Dynamics.Collision.boundPart`

The states that are sums and limits of bound states.

```lean
def PhyslibQuantumMechanics.Dynamics.Collision.boundPart.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) :
  Submodule ℂ H
```

Definition:

```lean
def boundPart (C : Collision H) : Submodule ℂ H :=
  (Submodule.span ℂ {v | C.IsBound v}).topologicalClosure
```

### `PhyslibQuantumMechanics.Dynamics.Collision.IsSplit.exists_add`

**Every state is the sum of a bound part and a part that comes in and flies apart freely.** The
two are at right angles to each other.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.IsSplit.exists_add.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (h : C.IsSplit) (x : H) :
  ∃ b y φ φ',
    x = b + y ∧
      b ∈ C.boundPart ∧
        inner ℂ b y = 0 ∧
          Filter.Tendsto (C.path y) Filter.atBot (nhds φ) ∧
            Filter.Tendsto (C.path y) Filter.atTop (nhds φ')
```

Hypotheses:

- `[CompleteSpace H]`
- `[TopologicalSpace.SeparableSpace H]`
- `h : C.IsSplit`
