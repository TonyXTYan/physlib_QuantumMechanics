# Wick's theorem for thermal and paired states

Module `PhyslibQuantumMechanics.ManyParticles.Wick`, source [`PhyslibQuantumMechanics/ManyParticles/Wick.lean`](../../../PhyslibQuantumMechanics/ManyParticles/Wick.lean).

## Overview

In a thermal state of free particles, and in the paired state that a squeezing or pairing
Hamiltonian makes, the mean of any product of field operators is a sum over all ways of pairing the
operators up, each pair giving its own mean. This file proves it for bosons (`ε = 1`) and fermions
(`ε = -1`) together, by the argument of Gaudin.

The operators live in any complex algebra `A` and the state is a linear functional `ω` with
`ω 1 = 1`. Two facts about a set `G` of operators (the ladder operators) are used:

* `x y - ε y x` is a number for `x`, `y` in `G`;
* each `x` in `G` can be carried round the mean: `p ω(x X) = q ω(X x)` for every `X`, with numbers
  `q ≠ ε p`.

A thermal state has `ω(a† X) = e^{-β(E-μ)} ω(X a†)`, because `ρ a† = e^{-β(E-μ)} a† ρ` and a trace is
cyclic. If an operator `b` kills the state, then `ω(X b) = 0` and `ω(b† X) = 0`, so the paired states,
which are killed by operators such as `u a - v b†`, are included with `p = 0` or `q = 0`.

## Key results

* `IsWickState.wick` : **Wick's theorem**, `ω(x₁ x₂ ⋯ xₙ) = ∑ over pairings`, for all `xᵢ` in the
  span of `G`, so for fields `ψ(r) = ∑ u_p(r) a_p` as well.
* `pairSum` : the sum over pairings, with the sign of the exchange for fermions.
  `pairSum_one_of_even` : there are `(2m - 1)!!` pairings of `2m` operators.
* `IsWickState.four` : `⟨x₁x₂x₃x₄⟩ = ⟨x₁x₂⟩⟨x₃x₄⟩ + ε⟨x₁x₃⟩⟨x₂x₄⟩ + ⟨x₁x₄⟩⟨x₂x₃⟩`.
* `IsWickState.normal_order_boson`, `normal_order_fermion` : if creation operators have no mean
  among themselves, then `⟨f₁ ⋯ f_m g_m ⋯ g₁⟩` is the permanent (bosons) or the determinant
  (fermions) of the matrix `⟨fᵢ gⱼ⟩`.
* `IsWickState.of_bosons` : for bosons the means of odd products are zero by themselves.

## Hypotheses

The two facts above, and for fermions that odd products have mean zero.
`PhyslibQuantumMechanics.ManyParticles.ThermalState` and `PairedState` show that they hold for
the thermal state and for the paired states, so `IsWickState` is not empty.

Physlib proves Wick's theorem for time-ordered products in the vacuum of a quantum field theory.
Thermal and paired states are not covered there, which is why the proof here starts again.

## A. The sum over pairings

### `PhyslibQuantumMechanics.ManyParticles.pairSum`

**The sum over all pairings** of the operators in a list, each pair `x`, `y` (in the order of the
list) with weight `C x y`. The first operator is paired with the one at position `j` of the rest, and
`ε ^ j` is the sign of moving that one to the front.

```lean
def PhyslibQuantumMechanics.ManyParticles.pairSum.{u_2} {α : Type u_2} (ε : ℂ) (C : α → α → ℂ) :
  List α → ℂ
```

Definition:

```lean
noncomputable def pairSum {α : Type*} (ε : ℂ) (C : α → α → ℂ) : List α → ℂ
  | [] => 1
  | x :: l => ∑ j : Fin l.length, ε ^ (j : ℕ) * C x l[j] * pairSum ε C (l.eraseIdx j)
termination_by l => l.length
decreasing_by
  have := j.2
  simp only [List.length_eraseIdx, List.length_cons]
  split_ifs; omega
```

### `PhyslibQuantumMechanics.ManyParticles.pairSum_nil`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.pairSum_nil.{u_2} {α : Type u_2} (ε : ℂ) (C : α → α → ℂ) :
  PhyslibQuantumMechanics.ManyParticles.pairSum ε C [] = 1
```

### `PhyslibQuantumMechanics.ManyParticles.pairSum_cons`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.pairSum_cons.{u_2} {α : Type u_2} (ε : ℂ) (C : α → α → ℂ)
  (x : α) (l : List α) :
  PhyslibQuantumMechanics.ManyParticles.pairSum ε C (x :: l) =
    ∑ j, ε ^ ↑j * C x l[j] * PhyslibQuantumMechanics.ManyParticles.pairSum ε C (l.eraseIdx ↑j)
```

### `PhyslibQuantumMechanics.ManyParticles.pairSum_map`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.pairSum_map.{u_2, u_3} {α : Type u_2} {β : Type u_3} (ε : ℂ)
  (C : β → β → ℂ) (f : α → β) (l : List α) :
  PhyslibQuantumMechanics.ManyParticles.pairSum ε C (List.map f l) =
    PhyslibQuantumMechanics.ManyParticles.pairSum ε (fun x y => C (f x) (f y)) l
```

### `PhyslibQuantumMechanics.ManyParticles.length_eraseIdx_fin`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.length_eraseIdx_fin.{u_2} {α : Type u_2} (l : List α)
  (j : Fin l.length) : (l.eraseIdx ↑j).length + 1 = l.length
```

### `PhyslibQuantumMechanics.ManyParticles.mem_of_mem_eraseIdx`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.mem_of_mem_eraseIdx.{u_2} {α : Type u_2} {l : List α} {i : ℕ}
  {x : α} (h : x ∈ l.eraseIdx i) : x ∈ l
```

Hypotheses:

- `h : x ∈ l.eraseIdx i`

### `PhyslibQuantumMechanics.ManyParticles.pairSum_of_odd`

An odd number of operators can't be paired up.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.pairSum_of_odd.{u_2} {α : Type u_2} (ε : ℂ) (C : α → α → ℂ)
  (n : ℕ) (l : List α) :
  l.length = n → Odd n → PhyslibQuantumMechanics.ManyParticles.pairSum ε C l = 0
```

Hypotheses:

- `l.length = n`
- `Odd n`

### `PhyslibQuantumMechanics.ManyParticles.pairSum_one_of_even`

**There are `(2m - 1)!! = 1·3·5⋯(2m-1)` pairings** of `2m` operators.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.pairSum_one_of_even.{u_2} {α : Type u_2} (m : ℕ)
  (l : List α) :
  l.length = 2 * m →
    PhyslibQuantumMechanics.ManyParticles.pairSum 1 (fun x x_1 => 1) l =
      ↑(2 * m - 1).doubleFactorial
```

Hypotheses:

- `l.length = 2 * m`

## B. The states

### `PhyslibQuantumMechanics.ManyParticles.IsWickState`

A state `ω` of free bosons (`ε = 1`) or fermions (`ε = -1`) with ladder operators `G`: the
(anti)commutators are numbers, and each ladder operator can be carried round the mean at the cost of a
factor. Thermal states and paired states are of this kind.

```lean
structure PhyslibQuantumMechanics.ManyParticles.IsWickState.{u_1} {A : Type u_1} [Ring A] [Algebra ℂ A]
  (ε : ℂ) (G : Set A) (ω : A →ₗ[ℂ] ℂ) : Prop
```

Definition:

```lean
structure IsWickState (ε : ℂ) (G : Set A) (ω : A →ₗ[ℂ] ℂ) : Prop where
  /-- `ε` is a sign -/
  sq : ε * ε = 1
  /-- the state is normalised -/
  one : ω 1 = 1
  /-- `x y - ε y x` is a number -/
  comm : ∀ x ∈ G, ∀ y ∈ G, ∃ c : ℂ, x * y = ε • (y * x) + c • (1 : A)
  /-- `x` can be carried round the mean -/
  turn : ∀ x ∈ G, ∃ p q : ℂ, q ≠ ε * p ∧ ∀ X, p * ω (x * X) = q * ω (X * x)
  /-- a product of an odd number of ladder operators has mean zero -/
  odd : ∀ l : List A, (∀ x ∈ l, x ∈ G) → Odd l.length → ω l.prod = 0
```

### `PhyslibQuantumMechanics.ManyParticles.mul_prod_eq`

Moving `x` through a product leaves one term for each operator it passes.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.mul_prod_eq.{u_1} {A : Type u_1} [Ring A] [Algebra ℂ A]
  {ε : ℂ} {x : A} {c : A → ℂ} (S : Set A) (hc : ∀ y ∈ S, x * y = ε • (y * x) + c y • 1)
  (l : List A) :
  (∀ y ∈ l, y ∈ S) →
    x * l.prod = ε ^ l.length • (l.prod * x) + ∑ j, (ε ^ ↑j * c l[j]) • (l.eraseIdx ↑j).prod
```

Hypotheses:

- `hc : ∀ y ∈ S, x * y = ε • (y * x) + c y • 1`
- `∀ y ∈ l, y ∈ S`

### `PhyslibQuantumMechanics.ManyParticles.IsWickState.pow_odd`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsWickState.pow_odd {ε : ℂ} (hε : ε * ε = 1) {n : ℕ}
  (hn : Odd n) : ε ^ n = ε
```

Hypotheses:

- `hε : ε * ε = 1`
- `hn : Odd n`

### `PhyslibQuantumMechanics.ManyParticles.IsWickState.pow_even`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsWickState.pow_even {ε : ℂ} (hε : ε * ε = 1) {n : ℕ}
  (hn : Even n) : ε ^ n = 1
```

Hypotheses:

- `hε : ε * ε = 1`
- `hn : Even n`

### `PhyslibQuantumMechanics.ManyParticles.IsWickState.exists_comm`

The (anti)commutator of a ladder operator with any field is a number.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsWickState.exists_comm.{u_1} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {ε : ℂ} {G : Set A} (hG : ∀ x ∈ G, ∀ y ∈ G, ∃ c, x * y = ε • (y * x) + c • 1)
  {x : A} (hx : x ∈ G) {y : A} (hy : y ∈ Submodule.span ℂ G) : ∃ c, x * y = ε • (y * x) + c • 1
```

Hypotheses:

- `hG : ∀ x ∈ G, ∀ y ∈ G, ∃ c, x * y = ε • (y * x) + c • 1`
- `hx : x ∈ G`
- `hy : y ∈ Submodule.span ℂ G`

### `PhyslibQuantumMechanics.ManyParticles.IsWickState.odd_of_turn`

If each ladder operator can be carried round with `q ≠ p`, odd products have mean zero. For
bosons this is always so.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsWickState.odd_of_turn.{u_1} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {ε : ℂ} {G : Set A} {ω : A →ₗ[ℂ] ℂ} (hε : ε * ε = 1)
  (comm : ∀ x ∈ G, ∀ y ∈ G, ∃ c, x * y = ε • (y * x) + c • 1)
  (turn : ∀ x ∈ G, ∃ p q, q ≠ p ∧ ∀ (X : A), p * ω (x * X) = q * ω (X * x)) (l : List A)
  (hlG : ∀ x ∈ l, x ∈ G) (hl : Odd l.length) : ω l.prod = 0
```

Hypotheses:

- `hε : ε * ε = 1`
- `comm : ∀ x ∈ G, ∀ y ∈ G, ∃ c, x * y = ε • (y * x) + c • 1`
- `turn : ∀ x ∈ G, ∃ p q, q ≠ p ∧ ∀ (X : A), p * ω (x * X) = q * ω (X * x)`
- `hlG : ∀ x ∈ l, x ∈ G`
- `hl : Odd l.length`

### `PhyslibQuantumMechanics.ManyParticles.IsWickState.of_bosons`

For bosons the mean of an odd product of ladder operators is zero, so it need not be assumed.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsWickState.of_bosons.{u_1} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {G : Set A} {ω : A →ₗ[ℂ] ℂ} (one : ω 1 = 1)
  (comm : ∀ x ∈ G, ∀ y ∈ G, ∃ c, x * y = y * x + c • 1)
  (turn : ∀ x ∈ G, ∃ p q, q ≠ p ∧ ∀ (X : A), p * ω (x * X) = q * ω (X * x)) :
  PhyslibQuantumMechanics.ManyParticles.IsWickState 1 G ω
```

Hypotheses:

- `one : ω 1 = 1`
- `comm : ∀ x ∈ G, ∀ y ∈ G, ∃ c, x * y = y * x + c • 1`
- `turn : ∀ x ∈ G, ∃ p q, q ≠ p ∧ ∀ (X : A), p * ω (x * X) = q * ω (X * x)`

### `PhyslibQuantumMechanics.ManyParticles.IsWickState.odd_span`

Odd products of fields have mean zero.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsWickState.odd_span.{u_1} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {ε : ℂ} {G : Set A} {ω : A →ₗ[ℂ] ℂ}
  (h : PhyslibQuantumMechanics.ManyParticles.IsWickState ε G ω) (l a : List A) :
  (∀ x ∈ l, x ∈ Submodule.span ℂ G) →
    (∀ x ∈ a, x ∈ G) → Odd (a.length + l.length) → ω (a.prod * l.prod) = 0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsWickState ε G ω`
- `∀ x ∈ l, x ∈ Submodule.span ℂ G`
- `∀ x ∈ a, x ∈ G`
- `Odd (a.length + l.length)`

### `PhyslibQuantumMechanics.ManyParticles.IsWickState.step`

**One step of Wick's theorem**: the first field is paired with each of the others in turn.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsWickState.step.{u_1} {A : Type u_1} [Ring A] [Algebra ℂ A]
  {ε : ℂ} {G : Set A} {ω : A →ₗ[ℂ] ℂ} (h : PhyslibQuantumMechanics.ManyParticles.IsWickState ε G ω)
  {x : A} (hx : x ∈ Submodule.span ℂ G) {l : List A} (hl : ∀ y ∈ l, y ∈ Submodule.span ℂ G) :
  ω (x * l.prod) = ∑ j, ε ^ ↑j * ω (x * l[j]) * ω (l.eraseIdx ↑j).prod
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsWickState ε G ω`
- `hx : x ∈ Submodule.span ℂ G`
- `hl : ∀ y ∈ l, y ∈ Submodule.span ℂ G`

### `PhyslibQuantumMechanics.ManyParticles.IsWickState.wick`

**Wick's theorem** for thermal and paired states: the mean of a product of fields is the sum over
all pairings of the means of the pairs.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsWickState.wick.{u_1} {A : Type u_1} [Ring A] [Algebra ℂ A]
  {ε : ℂ} {G : Set A} {ω : A →ₗ[ℂ] ℂ} (h : PhyslibQuantumMechanics.ManyParticles.IsWickState ε G ω)
  {l : List A} (hl : ∀ y ∈ l, y ∈ Submodule.span ℂ G) :
  ω l.prod = PhyslibQuantumMechanics.ManyParticles.pairSum ε (fun x y => ω (x * y)) l
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsWickState ε G ω`
- `hl : ∀ y ∈ l, y ∈ Submodule.span ℂ G`

### `PhyslibQuantumMechanics.ManyParticles.IsWickState.four`

**Wick's theorem for four fields.**

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsWickState.four.{u_1} {A : Type u_1} [Ring A] [Algebra ℂ A]
  {ε : ℂ} {G : Set A} {ω : A →ₗ[ℂ] ℂ} (h : PhyslibQuantumMechanics.ManyParticles.IsWickState ε G ω)
  {x₁ x₂ x₃ x₄ : A} (h₁ : x₁ ∈ Submodule.span ℂ G) (h₂ : x₂ ∈ Submodule.span ℂ G)
  (h₃ : x₃ ∈ Submodule.span ℂ G) (h₄ : x₄ ∈ Submodule.span ℂ G) :
  ω (x₁ * x₂ * x₃ * x₄) =
    ω (x₁ * x₂) * ω (x₃ * x₄) + ε * ω (x₁ * x₃) * ω (x₂ * x₄) + ω (x₁ * x₄) * ω (x₂ * x₃)
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsWickState ε G ω`
- `h₁ : x₁ ∈ Submodule.span ℂ G`
- `h₂ : x₂ ∈ Submodule.span ℂ G`
- `h₃ : x₃ ∈ Submodule.span ℂ G`
- `h₄ : x₄ ∈ Submodule.span ℂ G`

## C. Normal order: permanents and determinants

### `PhyslibQuantumMechanics.ManyParticles.permanent_succ_row_zero`

Expansion of a permanent along its first row.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.permanent_succ_row_zero {n : ℕ}
  (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
  M.permanent = ∑ j, M 0 j * (M.submatrix Fin.succ j.succAbove).permanent
```

### `PhyslibQuantumMechanics.ManyParticles.eraseIdx_reverse_ofFn`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.eraseIdx_reverse_ofFn.{u_2} {α : Type u_2} {m : ℕ}
  (g : Fin (m + 1) → α) (i : Fin (m + 1)) :
  (List.ofFn g).reverse.eraseIdx (m - ↑i) = (List.ofFn (g ∘ i.succAbove)).reverse
```

### `PhyslibQuantumMechanics.ManyParticles.pairSum_normal_succ`

The sum over pairings of `f₁ ⋯ f_m g_m ⋯ g₁` when the `f`s have no pairs among themselves,
expanded in the partner of `f₁`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.pairSum_normal_succ.{u_2} {α : Type u_2} {ε : ℂ}
  (hε : ε * ε = 1) {C : α → α → ℂ} {m : ℕ} (f g : Fin (m + 1) → α)
  (hf : ∀ (i j : Fin (m + 1)), C (f i) (f j) = 0) :
  PhyslibQuantumMechanics.ManyParticles.pairSum ε C (List.ofFn f ++ (List.ofFn g).reverse) =
    ∑ j,
      ε ^ ↑j * C (f 0) (g j) *
        PhyslibQuantumMechanics.ManyParticles.pairSum ε C
          (List.ofFn (f ∘ Fin.succ) ++ (List.ofFn (g ∘ j.succAbove)).reverse)
```

Hypotheses:

- `hε : ε * ε = 1`
- `hf : ∀ (i j : Fin (m + 1)), C (f i) (f j) = 0`

### `PhyslibQuantumMechanics.ManyParticles.pairSum_normal_boson`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.pairSum_normal_boson.{u_2} {α : Type u_2} {C : α → α → ℂ}
  {m : ℕ} (f g : Fin m → α) :
  (∀ (i j : Fin m), C (f i) (f j) = 0) →
    PhyslibQuantumMechanics.ManyParticles.pairSum 1 C (List.ofFn f ++ (List.ofFn g).reverse) =
      (Matrix.of fun i j => C (f i) (g j)).permanent
```

Hypotheses:

- `∀ (i j : Fin m), C (f i) (f j) = 0`

### `PhyslibQuantumMechanics.ManyParticles.pairSum_normal_fermion`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.pairSum_normal_fermion.{u_2} {α : Type u_2} {C : α → α → ℂ}
  {m : ℕ} (f g : Fin m → α) :
  (∀ (i j : Fin m), C (f i) (f j) = 0) →
    PhyslibQuantumMechanics.ManyParticles.pairSum (-1) C (List.ofFn f ++ (List.ofFn g).reverse) =
      (Matrix.of fun i j => C (f i) (g j)).det
```

Hypotheses:

- `∀ (i j : Fin m), C (f i) (f j) = 0`

### `PhyslibQuantumMechanics.ManyParticles.IsWickState.normal_order_boson`

**Correlations of every order, bosons**: `⟨f₁ ⋯ f_m g_m ⋯ g₁⟩` is the permanent of the matrix
`⟨fᵢ gⱼ⟩`, when `⟨fᵢ fⱼ⟩ = 0`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsWickState.normal_order_boson.{u_1} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {G : Set A} {ω : A →ₗ[ℂ] ℂ} {m : ℕ} {f g : Fin m → A}
  (h : PhyslibQuantumMechanics.ManyParticles.IsWickState 1 G ω)
  (hf : ∀ (i : Fin m), f i ∈ Submodule.span ℂ G) (hg : ∀ (i : Fin m), g i ∈ Submodule.span ℂ G)
  (h0 : ∀ (i j : Fin m), ω (f i * f j) = 0) :
  ω ((List.ofFn f).prod * (List.ofFn g).reverse.prod) =
    (Matrix.of fun i j => ω (f i * g j)).permanent
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsWickState 1 G ω`
- `hf : ∀ (i : Fin m), f i ∈ Submodule.span ℂ G`
- `hg : ∀ (i : Fin m), g i ∈ Submodule.span ℂ G`
- `h0 : ∀ (i j : Fin m), ω (f i * f j) = 0`

### `PhyslibQuantumMechanics.ManyParticles.IsWickState.normal_order_fermion`

**Correlations of every order, fermions**: `⟨f₁ ⋯ f_m g_m ⋯ g₁⟩` is the determinant of the matrix
`⟨fᵢ gⱼ⟩`, when `⟨fᵢ fⱼ⟩ = 0`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsWickState.normal_order_fermion.{u_1} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {G : Set A} {ω : A →ₗ[ℂ] ℂ} {m : ℕ} {f g : Fin m → A}
  (h : PhyslibQuantumMechanics.ManyParticles.IsWickState (-1) G ω)
  (hf : ∀ (i : Fin m), f i ∈ Submodule.span ℂ G) (hg : ∀ (i : Fin m), g i ∈ Submodule.span ℂ G)
  (h0 : ∀ (i j : Fin m), ω (f i * f j) = 0) :
  ω ((List.ofFn f).prod * (List.ofFn g).reverse.prod) = (Matrix.of fun i j => ω (f i * g j)).det
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsWickState (-1) G ω`
- `hf : ∀ (i : Fin m), f i ∈ Submodule.span ℂ G`
- `hg : ∀ (i : Fin m), g i ∈ Submodule.span ℂ G`
- `h0 : ∀ (i j : Fin m), ω (f i * f j) = 0`
