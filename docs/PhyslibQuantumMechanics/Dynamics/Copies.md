# A motion that happens in many copies of a space at once

Module `PhyslibQuantumMechanics.Dynamics.Copies`, source [`PhyslibQuantumMechanics/Dynamics/Copies.lean`](../../../PhyslibQuantumMechanics/Dynamics/Copies.lean).

## Overview

The wave functions of two particles are made of many copies of the wave functions of one: one copy
for each state of the other particle. What is known about one particle then holds in every copy at
once. This file shows that for maps, for limits, for motions in time and for collisions.

## Key results

* `Copies` : copies of `H` that fill `K`.
* `Copies.lift` : a map of `H` in every copy.
* `Copies.isFlow_lift` : a motion in time takes place in every copy.
* `Copies.isWeak` : **a force that is weak in each copy is weak for the whole**, also if a second
  free motion moves the copies among each other.
* `Copies.scattering_eq` : and each collision has the outcome that it has in the copies.

## Hypotheses

The copies are orthogonal to each other and together come close to every state. The second free
motion has to commute with everything that happens within the copies.

### `PhyslibQuantumMechanics.Dynamics.Copies`

The space `K` is made of copies `J i` of the space `H`, at right angles to each other.

```lean
structure PhyslibQuantumMechanics.Dynamics.Copies.{u_1, u_2, u_3} (ι : Type u_1) (H : Type u_2) (K : Type u_3)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
  Type (max (max u_1 u_2) u_3)
```

Definition:

```lean
structure Copies where
  /-- the copy number `i` of a state -/
  J : ι → H →ₗᵢ[ℂ] K
  /-- different copies are at right angles -/
  orthogonal : OrthogonalFamily ℂ (fun _ : ι => H) J
  /-- and together they come close to every state -/
  total : ⊤ ≤ (⨆ i, LinearMap.range (J i).toLinearMap).topologicalClosure
```

### `PhyslibQuantumMechanics.Dynamics.Copies.induction`

What holds for the copies, for sums and for limits holds for every state.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.induction.{u_1, u_2, u_3} {ι : Type u_1} {H : Type u_2}
  {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) {p : K → Prop}
  (hc : IsClosed {x | p x}) (h0 : p 0) (ha : ∀ (x y : K), p x → p y → p (x + y))
  (hJ : ∀ (i : ι) (f : H), p ((S.J i) f)) (x : K) : p x
```

Hypotheses:

- `hc : IsClosed {x | p x}`
- `h0 : p 0`
- `ha : ∀ (x y : K), p x → p y → p (x + y)`
- `hJ : ∀ (i : ι) (f : H), p ((S.J i) f)`

### `PhyslibQuantumMechanics.Dynamics.Copies.ext`

Two maps that agree on the copies are the same.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.ext.{u_1, u_2, u_3, u_4} {ι : Type u_1} {H : Type u_2}
  {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) {G : Type u_4}
  [NormedAddCommGroup G] [NormedSpace ℂ G] {A B : K →L[ℂ] G}
  (h : ∀ (i : ι) (f : H), A ((S.J i) f) = B ((S.J i) f)) : A = B
```

Hypotheses:

- `h : ∀ (i : ι) (f : H), A ((S.J i) f) = B ((S.J i) f)`

### A map in every copy

### `PhyslibQuantumMechanics.Dynamics.Copies.sum_sq`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.sum_sq.{u_1, u_2} {ι : Type u_1} {H : Type u_2}
  [NormedAddCommGroup H] {x : ↥(lp (fun x => H) 2)} : HasSum (fun i => ‖↑x i‖ ^ 2) (‖x‖ ^ 2)
```

### `PhyslibQuantumMechanics.Dynamics.Copies.summable_map`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.summable_map.{u_1, u_2} {ι : Type u_1} {H : Type u_2}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : H →L[ℂ] H) (x : ↥(lp (fun x => H) 2)) :
  Summable fun i => ‖A (↑x i)‖ ^ 2
```

### `PhyslibQuantumMechanics.Dynamics.Copies.memℓp_map`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.memℓp_map.{u_1, u_2} {ι : Type u_1} {H : Type u_2}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : H →L[ℂ] H) (x : ↥(lp (fun x => H) 2)) :
  Memℓp (fun i => A (↑x i)) 2
```

### `PhyslibQuantumMechanics.Dynamics.Copies.each`

The map `A` at each place of a sequence.

```lean
def PhyslibQuantumMechanics.Dynamics.Copies.each.{u_1, u_2} {ι : Type u_1} {H : Type u_2}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : H →L[ℂ] H) :
  ↥(lp (fun x => H) 2) →ₗ[ℂ] ↥(lp (fun x => H) 2)
```

Definition:

```lean
def each (A : H →L[ℂ] H) : lp (fun _ : ι => H) 2 →ₗ[ℂ] lp (fun _ : ι => H) 2 where
  toFun x := ⟨fun i => A (x i), memℓp_map A x⟩
  map_add' x y := by ext i; exact map_add A (x i) (y i)
  map_smul' c x := by ext i; exact map_smul A c (x i)
```

### `PhyslibQuantumMechanics.Dynamics.Copies.norm_each_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.norm_each_le.{u_1, u_2} {ι : Type u_1} {H : Type u_2}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {A : H →L[ℂ] H} {M : ℝ} (hM : 0 ≤ M)
  (h : ∀ (f : H), ‖A f‖ ≤ M * ‖f‖) (x : ↥(lp (fun x => H) 2)) :
  ‖(PhyslibQuantumMechanics.Dynamics.Copies.each A) x‖ ≤ M * ‖x‖
```

Hypotheses:

- `hM : 0 ≤ M`
- `h : ∀ (f : H), ‖A f‖ ≤ M * ‖f‖`

### `PhyslibQuantumMechanics.Dynamics.Copies.isHilbertSum`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.isHilbertSum.{u_1, u_2, u_3} {ι : Type u_1} {H : Type u_2}
  {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) : IsHilbertSum ℂ (fun x => H) S.J
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`

### `PhyslibQuantumMechanics.Dynamics.Copies.lift`

The map `A` in every copy.

```lean
def PhyslibQuantumMechanics.Dynamics.Copies.lift.{u_1, u_2, u_3} {ι : Type u_1} {H : Type u_2}
  {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) (A : H →L[ℂ] H) : K →L[ℂ] K
```

Definition:

```lean
def lift (A : H →L[ℂ] H) : K →L[ℂ] K :=
  LinearMap.mkContinuous
    (S.isHilbertSum.linearIsometryEquiv.symm.toLinearEquiv.toLinearMap ∘ₗ each A ∘ₗ
      S.isHilbertSum.linearIsometryEquiv.toLinearEquiv.toLinearMap) ‖A‖ fun x => by
    change ‖S.isHilbertSum.linearIsometryEquiv.symm (each A (S.isHilbertSum.linearIsometryEquiv x))‖
      ≤ _
    rw [LinearIsometryEquiv.norm_map]
    refine (norm_each_le (norm_nonneg A) A.le_opNorm _).trans_eq ?_
    rw [LinearIsometryEquiv.norm_map]
```

### `PhyslibQuantumMechanics.Dynamics.Copies.norm_lift_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.norm_lift_le.{u_1, u_2, u_3} {ι : Type u_1} {H : Type u_2}
  {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) {A : H →L[ℂ] H} {M : ℝ} (hM : 0 ≤ M)
  (h : ∀ (f : H), ‖A f‖ ≤ M * ‖f‖) (x : K) : ‖(S.lift A) x‖ ≤ M * ‖x‖
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`
- `hM : 0 ≤ M`
- `h : ∀ (f : H), ‖A f‖ ≤ M * ‖f‖`

### `PhyslibQuantumMechanics.Dynamics.Copies.lift_J`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.lift_J.{u_1, u_2, u_3} {ι : Type u_1} {H : Type u_2}
  {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) (A : H →L[ℂ] H) (i : ι) (f : H) :
  (S.lift A) ((S.J i) f) = (S.J i) (A f)
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`

### `PhyslibQuantumMechanics.Dynamics.Copies.lift_comp`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.lift_comp.{u_1, u_2, u_3} {ι : Type u_1} {H : Type u_2}
  {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) (A B : H →L[ℂ] H) (x : K) :
  (S.lift A) ((S.lift B) x) = (S.lift (A ∘SL B)) x
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`

### `PhyslibQuantumMechanics.Dynamics.Copies.lift_id`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.lift_id.{u_1, u_2, u_3} {ι : Type u_1} {H : Type u_2}
  {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) (x : K) :
  (S.lift (ContinuousLinearMap.id ℂ H)) x = x
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`

### `PhyslibQuantumMechanics.Dynamics.Copies.lift_sub`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.lift_sub.{u_1, u_2, u_3} {ι : Type u_1} {H : Type u_2}
  {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) (A B : H →L[ℂ] H) :
  S.lift (A - B) = S.lift A - S.lift B
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`

### `PhyslibQuantumMechanics.Dynamics.Copies.lift_add`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.lift_add.{u_1, u_2, u_3} {ι : Type u_1} {H : Type u_2}
  {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) (A B : H →L[ℂ] H) :
  S.lift (A + B) = S.lift A + S.lift B
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`

### `PhyslibQuantumMechanics.Dynamics.Copies.lift_smul`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.lift_smul.{u_1, u_2, u_3} {ι : Type u_1} {H : Type u_2}
  {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) (c : ℂ) (A : H →L[ℂ] H) :
  S.lift (c • A) = c • S.lift A
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`

### `PhyslibQuantumMechanics.Dynamics.Copies.norm_lift_opNorm_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.norm_lift_opNorm_le.{u_1, u_2, u_3} {ι : Type u_1}
  {H : Type u_2} {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) (A : H →L[ℂ] H) : ‖S.lift A‖ ≤ ‖A‖
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`

### `PhyslibQuantumMechanics.Dynamics.Copies.inner_J_J`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.inner_J_J.{u_1, u_2, u_3} {ι : Type u_1} {H : Type u_2}
  {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) [DecidableEq ι]
  (i j : ι) (f g : H) : inner ℂ ((S.J i) f) ((S.J j) g) = if i = j then inner ℂ f g else 0
```

### `PhyslibQuantumMechanics.Dynamics.Copies.inner_lift`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.inner_lift.{u_1, u_2, u_3} {ι : Type u_1} {H : Type u_2}
  {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) {A B : H →L[ℂ] H}
  (h : ∀ (f g : H), inner ℂ (A f) g = inner ℂ f (B g)) (x y : K) :
  inner ℂ ((S.lift A) x) y = inner ℂ x ((S.lift B) y)
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`
- `h : ∀ (f g : H), inner ℂ (A f) g = inner ℂ f (B g)`

### Limits

### `PhyslibQuantumMechanics.Dynamics.Copies.tendsto_of_J`

Maps with a common bound that converge on the copies converge everywhere.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.tendsto_of_J.{u_1, u_2, u_3, u_4} {ι : Type u_1}
  {H : Type u_2} {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K)
  {α : Type u_4} {l : Filter α} {A : α → K →L[ℂ] K} {B : K →L[ℂ] K} {C : ℝ}
  (hA : ∀ᶠ (a : α) in l, ∀ (x : K), ‖(A a) x‖ ≤ C * ‖x‖)
  (h : ∀ (i : ι) (f : H), Filter.Tendsto (fun a => (A a) ((S.J i) f)) l (nhds (B ((S.J i) f))))
  (x : K) : Filter.Tendsto (fun a => (A a) x) l (nhds (B x))
```

Hypotheses:

- `hA : ∀ᶠ (a : α) in l, ∀ (x : K), ‖(A a) x‖ ≤ C * ‖x‖`
- `h : ∀ (i : ι) (f : H), Filter.Tendsto (fun a => (A a) ((S.J i) f)) l (nhds (B ((S.J i) f)))`

### `PhyslibQuantumMechanics.Dynamics.Copies.tendsto_lift`

Maps that converge on `H` converge in every copy.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.tendsto_lift.{u_1, u_2, u_3, u_4} {ι : Type u_1}
  {H : Type u_2} {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) {α : Type u_4} {l : Filter α}
  {A : α → H →L[ℂ] H} {B : H →L[ℂ] H} {C : ℝ} (hC : 0 ≤ C)
  (hA : ∀ᶠ (a : α) in l, ∀ (f : H), ‖(A a) f‖ ≤ C * ‖f‖)
  (h : ∀ (f : H), Filter.Tendsto (fun a => (A a) f) l (nhds (B f))) (x : K) :
  Filter.Tendsto (fun a => (S.lift (A a)) x) l (nhds ((S.lift B) x))
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`
- `hC : 0 ≤ C`
- `hA : ∀ᶠ (a : α) in l, ∀ (f : H), ‖(A a) f‖ ≤ C * ‖f‖`
- `h : ∀ (f : H), Filter.Tendsto (fun a => (A a) f) l (nhds (B f))`

### `PhyslibQuantumMechanics.Dynamics.Copies.continuous_lift`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.continuous_lift.{u_1, u_2, u_3} {ι : Type u_1}
  {H : Type u_2} {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) {U : ℝ → H →L[ℂ] H}
  (hU : ∀ (t : ℝ) (f : H), ‖(U t) f‖ = ‖f‖) (h : ∀ (f : H), Continuous fun t => (U t) f) (x : K) :
  Continuous fun t => (S.lift (U t)) x
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`
- `hU : ∀ (t : ℝ) (f : H), ‖(U t) f‖ = ‖f‖`
- `h : ∀ (f : H), Continuous fun t => (U t) f`

### `PhyslibQuantumMechanics.Dynamics.Copies.continuous_moving`

Symmetries that are continuous in time act continuously on a moving state.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.continuous_moving.{u_4} {H : Type u_4}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {A : ℝ → H ≃ₗᵢ[ℂ] H}
  (hA : ∀ (x : H), Continuous fun t => (A t) x) {x : ℝ → H} (hx : Continuous x) :
  Continuous fun t => (A t) (x t)
```

Hypotheses:

- `hA : ∀ (x : H), Continuous fun t => (A t) x`
- `hx : Continuous x`

### `PhyslibQuantumMechanics.Dynamics.Copies.norm_lift`

A map that keeps the norm keeps it in every copy.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.norm_lift.{u_1, u_2, u_3} {ι : Type u_1} {H : Type u_2}
  {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) {A B : H →L[ℂ] H}
  (hA : ∀ (f : H), ‖A f‖ = ‖f‖) (hB : ∀ (f : H), ‖B f‖ = ‖f‖) (h : ∀ (f : H), B (A f) = f) (x : K) :
  ‖(S.lift A) x‖ = ‖x‖
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`
- `hA : ∀ (f : H), ‖A f‖ = ‖f‖`
- `hB : ∀ (f : H), ‖B f‖ = ‖f‖`
- `h : ∀ (f : H), B (A f) = f`

### `PhyslibQuantumMechanics.Dynamics.Copies.asMap`

A symmetry as a map.

```lean
def PhyslibQuantumMechanics.Dynamics.Copies.asMap.{u_2} {H : Type u_2} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (A : H ≃ₗᵢ[ℂ] H) : H →L[ℂ] H
```

Definition:

```lean
def asMap (A : H ≃ₗᵢ[ℂ] H) : H →L[ℂ] H := A.toContinuousLinearEquiv.toContinuousLinearMap
```

### `PhyslibQuantumMechanics.Dynamics.Copies.asMap_apply`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.asMap_apply.{u_2} {H : Type u_2} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (A : H ≃ₗᵢ[ℂ] H) (f : H) :
  (PhyslibQuantumMechanics.Dynamics.Copies.asMap A) f = A f
```

### `PhyslibQuantumMechanics.Dynamics.Copies.lift_lift_symm`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.lift_lift_symm.{u_1, u_2, u_3} {ι : Type u_1} {H : Type u_2}
  {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) (A : H ≃ₗᵢ[ℂ] H) (x : K) :
  (S.lift (PhyslibQuantumMechanics.Dynamics.Copies.asMap A))
      ((S.lift (PhyslibQuantumMechanics.Dynamics.Copies.asMap A.symm)) x) =
    x
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`

### `PhyslibQuantumMechanics.Dynamics.Copies.lift_symm_lift`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.lift_symm_lift.{u_1, u_2, u_3} {ι : Type u_1} {H : Type u_2}
  {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) (A : H ≃ₗᵢ[ℂ] H) (x : K) :
  (S.lift (PhyslibQuantumMechanics.Dynamics.Copies.asMap A.symm))
      ((S.lift (PhyslibQuantumMechanics.Dynamics.Copies.asMap A)) x) =
    x
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`

### `PhyslibQuantumMechanics.Dynamics.Copies.liftEquiv`

A symmetry in every copy.

```lean
def PhyslibQuantumMechanics.Dynamics.Copies.liftEquiv.{u_1, u_2, u_3} {ι : Type u_1} {H : Type u_2}
  {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) (A : H ≃ₗᵢ[ℂ] H) : K ≃ₗᵢ[ℂ] K
```

Definition:

```lean
def liftEquiv (A : H ≃ₗᵢ[ℂ] H) : K ≃ₗᵢ[ℂ] K where
  toLinearEquiv := LinearEquiv.ofLinearMap (S.lift (asMap A)).toLinearMap
    (S.lift (asMap A.symm)).toLinearMap (LinearMap.ext (S.lift_lift_symm A))
    (LinearMap.ext (S.lift_symm_lift A))
  norm_map' := S.norm_lift (A := asMap A) (B := asMap A.symm) A.norm_map A.symm.norm_map
    A.symm_apply_apply
```

### `PhyslibQuantumMechanics.Dynamics.Copies.liftEquiv_apply`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.liftEquiv_apply.{u_1, u_2, u_3} {ι : Type u_1}
  {H : Type u_2} {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) (A : H ≃ₗᵢ[ℂ] H) (x : K) :
  (S.liftEquiv A) x = (S.lift (PhyslibQuantumMechanics.Dynamics.Copies.asMap A)) x
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`

### `PhyslibQuantumMechanics.Dynamics.Copies.continuous_liftEquiv`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.continuous_liftEquiv.{u_1, u_2, u_3} {ι : Type u_1}
  {H : Type u_2} {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) {A : ℝ → H ≃ₗᵢ[ℂ] H}
  (h : ∀ (f : H), Continuous fun t => (A t) f) (x : K) : Continuous fun t => (S.liftEquiv (A t)) x
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`
- `h : ∀ (f : H), Continuous fun t => (A t) f`

### `PhyslibQuantumMechanics.Dynamics.Copies.liftEquiv_symm`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.liftEquiv_symm.{u_1, u_2, u_3} {ι : Type u_1} {H : Type u_2}
  {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) (A : H ≃ₗᵢ[ℂ] H) (x : K) :
  (S.liftEquiv A).symm x = (S.liftEquiv A.symm) x
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`

### `PhyslibQuantumMechanics.Dynamics.Copies.move`

The same copies, seen after a symmetry of the whole space.

```lean
def PhyslibQuantumMechanics.Dynamics.Copies.move.{u_1, u_2, u_3} {ι : Type u_1} {H : Type u_2}
  {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) (W : K ≃ₗᵢ[ℂ] K) :
  PhyslibQuantumMechanics.Dynamics.Copies ι H K
```

Definition:

```lean
def move (W : K ≃ₗᵢ[ℂ] K) : Copies ι H K where
  J i := W.toLinearIsometry.comp (S.J i)
  orthogonal i j h f g := by
    change ⟪W (S.J i f), W (S.J j g)⟫_ℂ = 0
    rw [W.inner_map_map]; exact S.orthogonal h f g
  total := by
    intro x _
    have h1 := S.total (x := W.symm x) trivial
    have h2 := map_mem_closure W.continuous h1
      (t := ((⨆ i, LinearMap.range (W.toLinearIsometry.comp (S.J i)).toLinearMap : Submodule ℂ K) :
        Set K)) fun y hy => by
        refine Submodule.iSup_induction _ (motive := fun y => W y ∈ _) hy (fun i z hz => ?_)
          (by rw [map_zero]; exact Submodule.zero_mem _)
          (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
        obtain ⟨f, rfl⟩ := hz
        exact Submodule.mem_iSup_of_mem i ⟨f, rfl⟩
    rwa [W.apply_symm_apply] at h2
```

### `PhyslibQuantumMechanics.Dynamics.Copies.move_lift`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.move_lift.{u_1, u_2, u_3} {ι : Type u_1} {H : Type u_2}
  {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) (W : K ≃ₗᵢ[ℂ] K) (A : H →L[ℂ] H) (x : K) :
  ((S.move W).lift A) x = W ((S.lift A) (W.symm x))
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`

### `PhyslibQuantumMechanics.Dynamics.Copies.isFlow_lift`

**A motion in time takes place in every copy at once.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.isFlow_lift.{u_1, u_2, u_3} {ι : Type u_1} {H : Type u_2}
  {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K) {R : H →L[ℂ] H} {U : ℝ → H →L[ℂ] H}
  (h : PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow R U) :
  PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow (S.lift R) fun t => S.lift (U t)
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`
- `h : PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow R U`

### A weak force in every copy

### `PhyslibQuantumMechanics.Dynamics.Copies.isWeak`

**If a weak force acts in every copy, and the free motion also moves the copies among each
other, then the force is weak for the whole.** The second motion `G` may be any that commutes with
what happens within the copies.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.isWeak.{u_1, u_2, u_3} {ι : Type u_1} {H : Type u_2}
  {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K)
  {C : PhyslibQuantumMechanics.Dynamics.Collision H} {k : ℝ → ℝ} {D : Set H} (h : C.IsWeak k D)
  (C' : PhyslibQuantumMechanics.Dynamics.Collision K) (G : ℝ → K ≃ₗᵢ[ℂ] K)
  (hG : ∀ (t : ℝ) (A : H →L[ℂ] H) (x : K), (G t) ((S.lift A) x) = (S.lift A) ((G t) x))
  (hf :
    ∀ (t : ℝ) (x : K),
      (C'.free t) x = (G t) ((S.lift (PhyslibQuantumMechanics.Dynamics.Copies.asMap (C.free t))) x))
  (hr : ∀ (x : K), C'.reach x = (S.lift C.reach) x) :
  C'.IsWeak k
    {x | MeasureTheory.Integrable (fun t => ‖C'.reach ((C'.free t) x)‖) MeasureTheory.volume}
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`
- `h : C.IsWeak k D`
- `hG : ∀ (t : ℝ) (A : H →L[ℂ] H) (x : K), (G t) ((S.lift A) x) = (S.lift A) ((G t) x)`
- `hf : ∀ (t : ℝ) (x : K), (C'.free t) x = (G t) ((S.lift (PhyslibQuantumMechanics.Dynamics.Copies.asMap (C.free t))) x)`
- `hr : ∀ (x : K), C'.reach x = (S.lift C.reach) x`

### `PhyslibQuantumMechanics.Dynamics.Copies.scattering_eq`

**The outcome of a collision is that of each copy.** Nothing passes from one copy to another.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Copies.scattering_eq.{u_1, u_2, u_3} {ι : Type u_1} {H : Type u_2}
  {K : Type u_3} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (S : PhyslibQuantumMechanics.Dynamics.Copies ι H K)
  {C : PhyslibQuantumMechanics.Dynamics.Collision H} {k : ℝ → ℝ} {D : Set H} (h : C.IsWeak k D)
  (C' : PhyslibQuantumMechanics.Dynamics.Collision K) (G : ℝ → K ≃ₗᵢ[ℂ] K)
  (hG : ∀ (t : ℝ) (A : H →L[ℂ] H) (x : K), (G t) ((S.lift A) x) = (S.lift A) ((G t) x))
  (hf :
    ∀ (t : ℝ) (x : K),
      (C'.free t) x = (G t) ((S.lift (PhyslibQuantumMechanics.Dynamics.Copies.asMap (C.free t))) x))
  (hr : ∀ (x : K), C'.reach x = (S.lift C.reach) x) (hs : ∀ (x : K), C'.sign x = (S.lift C.sign) x)
  {T : H ≃ₗᵢ[ℂ] H}
  (hT :
    ∀ (χ : ℝ → H),
      C.IsMotion χ →
        ∃ φ, Filter.Tendsto χ Filter.atBot (nhds φ) ∧ Filter.Tendsto χ Filter.atTop (nhds (T φ)))
  {T' : K ≃ₗᵢ[ℂ] K}
  (hT' :
    ∀ (χ : ℝ → K),
      C'.IsMotion χ →
        ∃ φ, Filter.Tendsto χ Filter.atBot (nhds φ) ∧ Filter.Tendsto χ Filter.atTop (nhds (T' φ)))
  (x : K) : T' x = (S.lift (PhyslibQuantumMechanics.Dynamics.Copies.asMap T)) x
```

Hypotheses:

- `[CompleteSpace H]`
- `[CompleteSpace K]`
- `h : C.IsWeak k D`
- `hG : ∀ (t : ℝ) (A : H →L[ℂ] H) (x : K), (G t) ((S.lift A) x) = (S.lift A) ((G t) x)`
- `hf : ∀ (t : ℝ) (x : K), (C'.free t) x = (G t) ((S.lift (PhyslibQuantumMechanics.Dynamics.Copies.asMap (C.free t))) x)`
- `hr : ∀ (x : K), C'.reach x = (S.lift C.reach) x`
- `hs : ∀ (x : K), C'.sign x = (S.lift C.sign) x`
- `hT : ∀ (χ : ℝ → H), C.IsMotion χ → ∃ φ, Filter.Tendsto χ Filter.atBot (nhds φ) ∧ Filter.Tendsto χ Filter.atTop (nhds (T φ))`
- `hT' : ∀ (χ : ℝ → K), C'.IsMotion χ → ∃ φ, Filter.Tendsto χ Filter.atBot (nhds φ) ∧ Filter.Tendsto χ Filter.atTop (nhds (T' φ))`
