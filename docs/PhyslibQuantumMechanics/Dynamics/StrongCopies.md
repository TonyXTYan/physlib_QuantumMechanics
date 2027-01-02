# A strong force in every copy of a space

Module `PhyslibQuantumMechanics.Dynamics.StrongCopies`, source [`PhyslibQuantumMechanics/Dynamics/StrongCopies.lean`](../../../PhyslibQuantumMechanics/Dynamics/StrongCopies.lean).

## Overview

`StrongForce` treats the relative position of two atoms. The space of two atoms is made of copies of
that space, one for each state of the centre of mass. This file shows that what holds for a
collision holds for the same collision in every copy at once.

## Key results

* `Strong.path_copy` : each copy has its own motion.
* `Strong.exists_scattering` : **what comes in freely goes out freely, in every copy and so for the
  whole.**
* `Strong.exists_add` : **every state is a part that is bound in each copy and a part that flies
  apart freely.**
* `Strong.evolve_bound` : a bound state moves as the copies do and turns its phase.

## Hypotheses

A collision `C` with the property `IsSplit` of `StrongCollision`, for instance a potential of any
strength that falls off at least like `1/r²`. In the whole space the force is that of `C` in each
copy, and the free motion is that of `C` followed by a motion `G` that leaves each `S.lift A` alone.

### A collision in every copy of a space

### `PhyslibQuantumMechanics.Dynamics.Strong.frame`

The motion seen from the free frame, as a map.

```lean
def PhyslibQuantumMechanics.Dynamics.Strong.frame.{u_2} {H : Type u_2} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (C : PhyslibQuantumMechanics.Dynamics.Collision H)
  (t : ℝ) : H →L[ℂ] H
```

Definition:

```lean
def frame (C : Collision H) (t : ℝ) : H →L[ℂ] H :=
  asMap (C.free (-t)) ∘L asMap (C.evolve t)
```

### `PhyslibQuantumMechanics.Dynamics.Strong.frame_apply`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Strong.frame_apply.{u_2} {H : Type u_2} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (C : PhyslibQuantumMechanics.Dynamics.Collision H)
  (t : ℝ) (x : H) : (PhyslibQuantumMechanics.Dynamics.Strong.frame C t) x = C.path x t
```

Hypotheses:

- `[CompleteSpace H]`

### `PhyslibQuantumMechanics.Dynamics.Strong.norm_frame`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Strong.norm_frame.{u_2} {H : Type u_2} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (C : PhyslibQuantumMechanics.Dynamics.Collision H)
  (t : ℝ) (x : H) : ‖(PhyslibQuantumMechanics.Dynamics.Strong.frame C t) x‖ = ‖x‖
```

Hypotheses:

- `[CompleteSpace H]`

### `PhyslibQuantumMechanics.Dynamics.Strong.rate_copy`

The force does the same in each copy.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Strong.rate_copy.{u_1, u_2, u_3} {ι : Type u_1} {H : Type u_2}
  {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  {C' : PhyslibQuantumMechanics.Dynamics.Collision K}
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) {G : ℝ → K ≃ₗᵢ[ℂ] K}
  (hG : ∀ (t : ℝ) (A : H →L[ℂ] H) (x : K), (G t) ((S.lift A) x) = (S.lift A) ((G t) x))
  (hf :
    ∀ (t : ℝ) (x : K),
      (C'.free t) x = (G t) ((S.lift (PhyslibQuantumMechanics.Dynamics.Copies.asMap (C.free t))) x))
  (hF : ∀ (x : K), C'.force x = (S.lift C.force) x) (t : ℝ) (i : ι) (f : H) :
  (C'.rate t) ((S.J i) f) = (S.J i) ((C.rate t) f)
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`
- `hG : ∀ (t : ℝ) (A : H →L[ℂ] H) (x : K), (G t) ((S.lift A) x) = (S.lift A) ((G t) x)`
- `hf : ∀ (t : ℝ) (x : K), (C'.free t) x = (G t) ((S.lift (PhyslibQuantumMechanics.Dynamics.Copies.asMap (C.free t))) x)`
- `hF : ∀ (x : K), C'.force x = (S.lift C.force) x`

### `PhyslibQuantumMechanics.Dynamics.Strong.path_copy`

**Each copy has its own motion.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.Strong.path_copy.{u_1, u_2, u_3} {ι : Type u_1} {H : Type u_2}
  {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  {C' : PhyslibQuantumMechanics.Dynamics.Collision K}
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) {G : ℝ → K ≃ₗᵢ[ℂ] K}
  (hG : ∀ (t : ℝ) (A : H →L[ℂ] H) (x : K), (G t) ((S.lift A) x) = (S.lift A) ((G t) x))
  (hf :
    ∀ (t : ℝ) (x : K),
      (C'.free t) x = (G t) ((S.lift (PhyslibQuantumMechanics.Dynamics.Copies.asMap (C.free t))) x))
  (hF : ∀ (x : K), C'.force x = (S.lift C.force) x) (t : ℝ) (i : ι) (f : H) :
  C'.path ((S.J i) f) t = (S.J i) (C.path f t)
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`
- `hG : ∀ (t : ℝ) (A : H →L[ℂ] H) (x : K), (G t) ((S.lift A) x) = (S.lift A) ((G t) x)`
- `hf : ∀ (t : ℝ) (x : K), (C'.free t) x = (G t) ((S.lift (PhyslibQuantumMechanics.Dynamics.Copies.asMap (C.free t))) x)`
- `hF : ∀ (x : K), C'.force x = (S.lift C.force) x`

### `PhyslibQuantumMechanics.Dynamics.Strong.frame_lift`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Strong.frame_lift.{u_1, u_2, u_3} {ι : Type u_1} {H : Type u_2}
  {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  {C' : PhyslibQuantumMechanics.Dynamics.Collision K}
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) {G : ℝ → K ≃ₗᵢ[ℂ] K}
  (hG : ∀ (t : ℝ) (A : H →L[ℂ] H) (x : K), (G t) ((S.lift A) x) = (S.lift A) ((G t) x))
  (hf :
    ∀ (t : ℝ) (x : K),
      (C'.free t) x = (G t) ((S.lift (PhyslibQuantumMechanics.Dynamics.Copies.asMap (C.free t))) x))
  (hF : ∀ (x : K), C'.force x = (S.lift C.force) x) (t : ℝ) (x : K) :
  C'.path x t = (S.lift (PhyslibQuantumMechanics.Dynamics.Strong.frame C t)) x
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`
- `hG : ∀ (t : ℝ) (A : H →L[ℂ] H) (x : K), (G t) ((S.lift A) x) = (S.lift A) ((G t) x)`
- `hf : ∀ (t : ℝ) (x : K), (C'.free t) x = (G t) ((S.lift (PhyslibQuantumMechanics.Dynamics.Copies.asMap (C.free t))) x)`
- `hF : ∀ (x : K), C'.force x = (S.lift C.force) x`

### `PhyslibQuantumMechanics.Dynamics.Strong.exists_scattering`

**What comes in freely goes out freely, in every copy and so for the whole.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.Strong.exists_scattering.{u_1, u_2, u_3} {ι : Type u_1}
  {H : Type u_2} {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  {C' : PhyslibQuantumMechanics.Dynamics.Collision K}
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) {G : ℝ → K ≃ₗᵢ[ℂ] K}
  (hG : ∀ (t : ℝ) (A : H →L[ℂ] H) (x : K), (G t) ((S.lift A) x) = (S.lift A) ((G t) x))
  (hf :
    ∀ (t : ℝ) (x : K),
      (C'.free t) x = (G t) ((S.lift (PhyslibQuantumMechanics.Dynamics.Copies.asMap (C.free t))) x))
  (hF : ∀ (x : K), C'.force x = (S.lift C.force) x) (h : C.IsSplit) {T : H ≃ₗᵢ[ℂ] H}
  (hT :
    ∀ (χ : ℝ → H) (φ : H),
      C.IsMotion χ →
        (Filter.Tendsto χ Filter.atBot (nhds φ) ↔ Filter.Tendsto χ Filter.atTop (nhds (T φ))))
  (φ : K) :
  ∃ χ,
    C'.IsMotion χ ∧
      Filter.Tendsto χ Filter.atBot (nhds φ) ∧
        Filter.Tendsto χ Filter.atTop
          (nhds ((S.lift (PhyslibQuantumMechanics.Dynamics.Copies.asMap T)) φ))
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`
- `hG : ∀ (t : ℝ) (A : H →L[ℂ] H) (x : K), (G t) ((S.lift A) x) = (S.lift A) ((G t) x)`
- `hf : ∀ (t : ℝ) (x : K), (C'.free t) x = (G t) ((S.lift (PhyslibQuantumMechanics.Dynamics.Copies.asMap (C.free t))) x)`
- `hF : ∀ (x : K), C'.force x = (S.lift C.force) x`
- `h : C.IsSplit`
- `hT : ∀ (χ : ℝ → H) (φ : H), C.IsMotion χ → (Filter.Tendsto χ Filter.atBot (nhds φ) ↔ Filter.Tendsto χ Filter.atTop (nhds (T φ)))`

### `PhyslibQuantumMechanics.Dynamics.Strong.boundPart`

The states that are bound in each copy.

```lean
def PhyslibQuantumMechanics.Dynamics.Strong.boundPart.{u_1, u_2, u_3} {ι : Type u_1} {H : Type u_2}
  {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] (C : PhyslibQuantumMechanics.Dynamics.Collision H)
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) : Submodule ℂ K
```

Definition:

```lean
def boundPart (C : Collision H) (S : Copies ι H K) : Submodule ℂ K :=
  (Submodule.span ℂ {y | ∃ i v, C.IsBound v ∧ y = S.J i v}).topologicalClosure
```

### `PhyslibQuantumMechanics.Dynamics.Strong.completeSpace_boundPart`

```lean
instance PhyslibQuantumMechanics.Dynamics.Strong.completeSpace_boundPart.{u_2} {H : Type u_2}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (C : PhyslibQuantumMechanics.Dynamics.Collision H) : CompleteSpace ↥C.boundPart
```

Hypotheses:

- `[CompleteSpace H]`

### `PhyslibQuantumMechanics.Dynamics.Strong.completeSpace_boundPart_copies`

```lean
instance PhyslibQuantumMechanics.Dynamics.Strong.completeSpace_boundPart_copies.{u_1, u_2, u_3}
  {ι : Type u_1} {H : Type u_2} {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (C : PhyslibQuantumMechanics.Dynamics.Collision H)
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) :
  CompleteSpace ↥(PhyslibQuantumMechanics.Dynamics.Strong.boundPart C S)
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`

### `PhyslibQuantumMechanics.Dynamics.Strong.rest`

What is left of a state without its bound part.

```lean
def PhyslibQuantumMechanics.Dynamics.Strong.rest.{u_2} {H : Type u_2} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) :
  H →L[ℂ] H
```

Definition:

```lean
def rest (C : Collision H) : H →L[ℂ] H :=
  ContinuousLinearMap.id ℂ H - C.boundPart.starProjection
```

### `PhyslibQuantumMechanics.Dynamics.Strong.J_mem_boundPart`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Strong.J_mem_boundPart.{u_1, u_2, u_3} {ι : Type u_1}
  {H : Type u_2} {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) (i : ι) {v : H} (hv : v ∈ C.boundPart) :
  (S.J i) v ∈ PhyslibQuantumMechanics.Dynamics.Strong.boundPart C S
```

Hypotheses:

- `[CompleteSpace H]`
- `hv : v ∈ C.boundPart`

### `PhyslibQuantumMechanics.Dynamics.Strong.lift_projection`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Strong.lift_projection.{u_1, u_2, u_3} {ι : Type u_1}
  {H : Type u_2} {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) {y : K}
  (hy : y ∈ (PhyslibQuantumMechanics.Dynamics.Strong.boundPart C S)ᗮ) :
  (S.lift C.boundPart.starProjection) y = 0
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`
- `hy : y ∈ (PhyslibQuantumMechanics.Dynamics.Strong.boundPart C S)ᗮ`

### `PhyslibQuantumMechanics.Dynamics.Strong.lift_rest`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Strong.lift_rest.{u_1, u_2, u_3} {ι : Type u_1} {H : Type u_2}
  {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) {y : K}
  (hy : y ∈ (PhyslibQuantumMechanics.Dynamics.Strong.boundPart C S)ᗮ) :
  (S.lift (PhyslibQuantumMechanics.Dynamics.Strong.rest C)) y = y
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`
- `hy : y ∈ (PhyslibQuantumMechanics.Dynamics.Strong.boundPart C S)ᗮ`

### `PhyslibQuantumMechanics.Dynamics.Strong.inner_rest`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Strong.inner_rest.{u_2} {H : Type u_2} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  (f : H) {v : H} (hv : C.IsBound v) :
  inner ℂ v ((PhyslibQuantumMechanics.Dynamics.Strong.rest C) f) = 0
```

Hypotheses:

- `[CompleteSpace H]`
- `hv : C.IsBound v`

### `PhyslibQuantumMechanics.Dynamics.Strong.exists_tendsto_path`

If the rest of each state becomes free, so does a state at right angles to all bound ones.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Strong.exists_tendsto_path.{u_1, u_2, u_3} {ι : Type u_1}
  {H : Type u_2} {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  {C' : PhyslibQuantumMechanics.Dynamics.Collision K}
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) {G : ℝ → K ≃ₗᵢ[ℂ] K}
  (hG : ∀ (t : ℝ) (A : H →L[ℂ] H) (x : K), (G t) ((S.lift A) x) = (S.lift A) ((G t) x))
  (hf :
    ∀ (t : ℝ) (x : K),
      (C'.free t) x = (G t) ((S.lift (PhyslibQuantumMechanics.Dynamics.Copies.asMap (C.free t))) x))
  (hF : ∀ (x : K), C'.force x = (S.lift C.force) x) {y : K}
  (hy : y ∈ (PhyslibQuantumMechanics.Dynamics.Strong.boundPart C S)ᗮ) {l : Filter ℝ}
  (A : H →ₗᵢ[ℂ] H)
  (hA :
    ∀ (f : H),
      ∃ φ,
        A φ = (PhyslibQuantumMechanics.Dynamics.Strong.rest C) f ∧
          Filter.Tendsto (C.path ((PhyslibQuantumMechanics.Dynamics.Strong.rest C) f)) l (nhds φ)) :
  ∃ φ, Filter.Tendsto (C'.path y) l (nhds φ)
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`
- `hG : ∀ (t : ℝ) (A : H →L[ℂ] H) (x : K), (G t) ((S.lift A) x) = (S.lift A) ((G t) x)`
- `hf : ∀ (t : ℝ) (x : K), (C'.free t) x = (G t) ((S.lift (PhyslibQuantumMechanics.Dynamics.Copies.asMap (C.free t))) x)`
- `hF : ∀ (x : K), C'.force x = (S.lift C.force) x`
- `hy : y ∈ (PhyslibQuantumMechanics.Dynamics.Strong.boundPart C S)ᗮ`
- `hA : ∀ (f : H), ∃ φ, A φ = (PhyslibQuantumMechanics.Dynamics.Strong.rest C) f ∧ Filter.Tendsto (C.path ((PhyslibQuantumMechanics.Dynamics.Strong.rest C) f)) l (nhds φ)`

### `PhyslibQuantumMechanics.Dynamics.Strong.exists_add`

**Every state is a part that is bound in each copy and a part that flies apart freely.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.Strong.exists_add.{u_1, u_2, u_3} {ι : Type u_1} {H : Type u_2}
  {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  {C' : PhyslibQuantumMechanics.Dynamics.Collision K}
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) {G : ℝ → K ≃ₗᵢ[ℂ] K}
  (hG : ∀ (t : ℝ) (A : H →L[ℂ] H) (x : K), (G t) ((S.lift A) x) = (S.lift A) ((G t) x))
  (hf :
    ∀ (t : ℝ) (x : K),
      (C'.free t) x = (G t) ((S.lift (PhyslibQuantumMechanics.Dynamics.Copies.asMap (C.free t))) x))
  (hF : ∀ (x : K), C'.force x = (S.lift C.force) x) [TopologicalSpace.SeparableSpace H]
  (h : C.IsSplit) (x : K) :
  ∃ b y φ φ',
    x = b + y ∧
      b ∈ PhyslibQuantumMechanics.Dynamics.Strong.boundPart C S ∧
        inner ℂ b y = 0 ∧
          Filter.Tendsto (C'.path y) Filter.atBot (nhds φ) ∧
            Filter.Tendsto (C'.path y) Filter.atTop (nhds φ')
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`
- `hG : ∀ (t : ℝ) (A : H →L[ℂ] H) (x : K), (G t) ((S.lift A) x) = (S.lift A) ((G t) x)`
- `hf : ∀ (t : ℝ) (x : K), (C'.free t) x = (G t) ((S.lift (PhyslibQuantumMechanics.Dynamics.Copies.asMap (C.free t))) x)`
- `hF : ∀ (x : K), C'.force x = (S.lift C.force) x`
- `[TopologicalSpace.SeparableSpace H]`
- `h : C.IsSplit`

### `PhyslibQuantumMechanics.Dynamics.Strong.evolve_bound`

**A state that is bound in a copy moves as the copy does**, and turns its phase.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Strong.evolve_bound.{u_1, u_2, u_3} {ι : Type u_1} {H : Type u_2}
  {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  {C' : PhyslibQuantumMechanics.Dynamics.Collision K}
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) {G : ℝ → K ≃ₗᵢ[ℂ] K}
  (hG : ∀ (t : ℝ) (A : H →L[ℂ] H) (x : K), (G t) ((S.lift A) x) = (S.lift A) ((G t) x))
  (hf :
    ∀ (t : ℝ) (x : K),
      (C'.free t) x = (G t) ((S.lift (PhyslibQuantumMechanics.Dynamics.Copies.asMap (C.free t))) x))
  (hF : ∀ (x : K), C'.force x = (S.lift C.force) x) {v : H} {E : ℝ}
  (hv : ∀ (t : ℝ), (C.evolve t) v = Complex.exp (-↑(E * t) * Complex.I) • v) (i : ι) (t : ℝ) :
  (C'.evolve t) ((S.J i) v) = Complex.exp (-↑(E * t) * Complex.I) • (G t) ((S.J i) v)
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`
- `hG : ∀ (t : ℝ) (A : H →L[ℂ] H) (x : K), (G t) ((S.lift A) x) = (S.lift A) ((G t) x)`
- `hf : ∀ (t : ℝ) (x : K), (C'.free t) x = (G t) ((S.lift (PhyslibQuantumMechanics.Dynamics.Copies.asMap (C.free t))) x)`
- `hF : ∀ (x : K), C'.force x = (S.lift C.force) x`
- `hv : ∀ (t : ℝ), (C.evolve t) v = Complex.exp (-↑(E * t) * Complex.I) • v`
