# Thermal and paired states of many modes

Module `PhyslibQuantumMechanics.ManyParticles.GaussianStates`, source [`PhyslibQuantumMechanics/ManyParticles/GaussianStates.lean`](../../../PhyslibQuantumMechanics/ManyParticles/GaussianStates.lean).

## Overview

`Wick` proves that means of products are sums over pairings. This file says which states it applies to
and works out the mean of each pair, for bosons (`ε = 1`) and fermions (`ε = -1`) at once.

* **Thermal state** (`IsThermal`): mode `p` has the Boltzmann factor `x_p = e^{-β(E_p - μ)}` and
  `⟨a_p† X⟩ = x_p ⟨X a_p†⟩`.
* **Paired state** (`IsPaired`): modes `a_k` and `b_k` are filled in pairs, with
  `a_k Ω = t_k b_k† Ω` and `b_k Ω = ε t_k a_k† Ω`. For bosons this is the two-mode squeezed vacuum
  `∝ exp(∑ t_k a_k† b_k†)|0⟩`, for fermions the paired state `∝ ∏ (1 + t_k a_k† b_k†)|0⟩`.

## Key results

* `IsThermal.isWickState`, `IsPaired.isWickState` : both satisfy the hypotheses of Wick's theorem.
* `IsThermal.cre_ann` : `⟨a_p† a_q⟩ = δ_pq x_p/(1 - ε x_p)`, the Bose-Einstein or Fermi-Dirac
  occupation; `IsThermal.ann_ann`, `cre_cre` : `⟨a a⟩ = ⟨a† a†⟩ = 0`.
* `IsPaired.creA_annA`, `creB_annB` : `⟨a_k† a_l⟩ = δ_kl |t_k|²/(1 - ε|t_k|²)`: each side alone looks
  thermal; `IsPaired.annA_annB` : `⟨a_k b_l⟩ = δ_kl ε t_k/(1 - ε|t_k|²)`: the two sides are correlated;
  `creA_annB`, `annA_annA`, ... : all other pairs have mean zero.
* `normSq_pair_mean` : `|⟨a b⟩|² = n(1 + ε n)` for a pair of modes with `n` particles each. For bosons
  this is more than `n²`, the most that classical waves allow.

## Hypotheses

The turning rules are the fields of the structures. `ThermalState` and `PairedState` build the states
on a Fock space.

## A. Ladder operators

### `PhyslibQuantumMechanics.ManyParticles.IsLadder`

Annihilation operators `a p` and creation operators `ad p` of boson (`ε = 1`) or fermion
(`ε = -1`) modes in an algebra.

```lean
structure PhyslibQuantumMechanics.ManyParticles.IsLadder.{u_1, u_2} {A : Type u_1} [Ring A] [Algebra ℂ A]
  {B : Type u_2} [DecidableEq B] (ε : ℂ) (a ad : B → A) : Prop
```

Definition:

```lean
structure IsLadder (ε : ℂ) (a ad : B → A) : Prop where
  /-- `ε` is a sign -/
  sq : ε * ε = 1
  /-- `a_p a_q† - ε a_q† a_p = δ_pq` -/
  ann_cre : ∀ p q, a p * ad q = ε • (ad q * a p) + if p = q then 1 else 0
  /-- `a_p a_q = ε a_q a_p` -/
  ann_ann : ∀ p q, a p * a q = ε • (a q * a p)
  /-- `a_p† a_q† = ε a_q† a_p†` -/
  cre_cre : ∀ p q, ad p * ad q = ε • (ad q * ad p)
```

### `PhyslibQuantumMechanics.ManyParticles.one_add_div`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.one_add_div {ε s : ℂ} (h : 1 - ε * s ≠ 0) :
  1 + ε * (s / (1 - ε * s)) = 1 / (1 - ε * s)
```

Hypotheses:

- `h : 1 - ε * s ≠ 0`

### `PhyslibQuantumMechanics.ManyParticles.exists_comm_span`

If the (anti)commutators of the operators in `G` are numbers, so are those of their
combinations.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.exists_comm_span.{u_1} {A : Type u_1} [Ring A] [Algebra ℂ A]
  {ε : ℂ} {G : Set A} (hG : ∀ x ∈ G, ∀ y ∈ G, ∃ c, x * y = ε • (y * x) + c • 1) {x y : A}
  (hx : x ∈ Submodule.span ℂ G) (hy : y ∈ Submodule.span ℂ G) : ∃ c, x * y = ε • (y * x) + c • 1
```

Hypotheses:

- `hG : ∀ x ∈ G, ∀ y ∈ G, ∃ c, x * y = ε • (y * x) + c • 1`
- `hx : x ∈ Submodule.span ℂ G`
- `hy : y ∈ Submodule.span ℂ G`

### `PhyslibQuantumMechanics.ManyParticles.IsLadder.smul_smul_self`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsLadder.smul_smul_self.{u_1, u_2} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {B : Type u_2} [DecidableEq B] {ε : ℂ} {a ad : B → A}
  (h : PhyslibQuantumMechanics.ManyParticles.IsLadder ε a ad) (x : A) : ε • ε • x = x
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsLadder ε a ad`

### `PhyslibQuantumMechanics.ManyParticles.IsLadder.cre_ann`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsLadder.cre_ann.{u_1, u_2} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {B : Type u_2} [DecidableEq B] {ε : ℂ} {a ad : B → A}
  (h : PhyslibQuantumMechanics.ManyParticles.IsLadder ε a ad) (p q : B) :
  ad p * a q = ε • (a q * ad p) - if p = q then ε • 1 else 0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsLadder ε a ad`

### `PhyslibQuantumMechanics.ManyParticles.IsLadder.comm`

The (anti)commutators of all the ladder operators are numbers.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsLadder.comm.{u_1, u_2} {A : Type u_1} [Ring A] [Algebra ℂ A]
  {B : Type u_2} [DecidableEq B] {ε : ℂ} {a ad : B → A}
  (h : PhyslibQuantumMechanics.ManyParticles.IsLadder ε a ad) (x : A) :
  x ∈ Set.range a ∪ Set.range ad →
    ∀ y ∈ Set.range a ∪ Set.range ad, ∃ c, x * y = ε • (y * x) + c • 1
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsLadder ε a ad`
- `x ∈ Set.range a ∪ Set.range ad`
- `y ∈ Set.range a ∪ Set.range ad`

## B. The thermal state

### `PhyslibQuantumMechanics.ManyParticles.IsThermal`

The thermal state of free modes with Boltzmann factors `x p = e^{-β(E_p - μ)}`: a ladder operator
is carried round the mean at the cost of the factor `x p`.

```lean
structure PhyslibQuantumMechanics.ManyParticles.IsThermal.{u_1, u_2} {A : Type u_1} [Ring A] [Algebra ℂ A]
  {B : Type u_2} [DecidableEq B] (ε : ℂ) (a ad : B → A) (x : B → ℂ) (ω : A →ₗ[ℂ] ℂ) : Prop
```

Definition:

```lean
structure IsThermal (ε : ℂ) (a ad : B → A) (x : B → ℂ) (ω : A →ₗ[ℂ] ℂ) : Prop where
  /-- the operators are ladder operators -/
  ladder : IsLadder ε a ad
  /-- the state is normalised -/
  one : ω 1 = 1
  /-- `⟨a_p† X⟩ = x_p ⟨X a_p†⟩` -/
  cre_turn : ∀ p X, ω (ad p * X) = x p * ω (X * ad p)
  /-- `x_p ⟨a_p X⟩ = ⟨X a_p⟩` -/
  ann_turn : ∀ p X, x p * ω (a p * X) = ω (X * a p)
  /-- for bosons `x_p ≠ 1`: no mode is condensed -/
  ne : ∀ p, x p ≠ ε
  /-- an odd number of ladder operators has mean zero -/
  odd : ∀ l : List A, (∀ y ∈ l, y ∈ Set.range a ∪ Set.range ad) → Odd l.length → ω l.prod = 0
```

### `PhyslibQuantumMechanics.ManyParticles.IsThermal.eps_ne_zero`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsThermal.eps_ne_zero.{u_1, u_2} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {B : Type u_2} [DecidableEq B] {ε : ℂ} {a ad : B → A}
  (h : PhyslibQuantumMechanics.ManyParticles.IsLadder ε a ad) : ε ≠ 0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsLadder ε a ad`

### `PhyslibQuantumMechanics.ManyParticles.IsThermal.one_sub_ne`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsThermal.one_sub_ne.{u_1, u_2} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {B : Type u_2} [DecidableEq B] {ε : ℂ} {a ad : B → A} {x : B → ℂ} {ω : A →ₗ[ℂ] ℂ}
  (h : PhyslibQuantumMechanics.ManyParticles.IsThermal ε a ad x ω) (p : B) : 1 - ε * x p ≠ 0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsThermal ε a ad x ω`

### `PhyslibQuantumMechanics.ManyParticles.IsThermal.isWickState`

**Wick's theorem holds in a thermal state.**

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsThermal.isWickState.{u_1, u_2} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {B : Type u_2} [DecidableEq B] {ε : ℂ} {a ad : B → A} {x : B → ℂ} {ω : A →ₗ[ℂ] ℂ}
  (h : PhyslibQuantumMechanics.ManyParticles.IsThermal ε a ad x ω) :
  PhyslibQuantumMechanics.ManyParticles.IsWickState ε (Set.range a ∪ Set.range ad) ω
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsThermal ε a ad x ω`

### `PhyslibQuantumMechanics.ManyParticles.IsThermal.of_bosons`

For bosons the mean of an odd product need not be assumed to vanish.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsThermal.of_bosons.{u_1, u_2} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {B : Type u_2} [DecidableEq B] {a ad : B → A} {x : B → ℂ} {ω : A →ₗ[ℂ] ℂ}
  (ladder : PhyslibQuantumMechanics.ManyParticles.IsLadder 1 a ad) (one : ω 1 = 1)
  (cre_turn : ∀ (p : B) (X : A), ω (ad p * X) = x p * ω (X * ad p))
  (ann_turn : ∀ (p : B) (X : A), x p * ω (a p * X) = ω (X * a p)) (ne : ∀ (p : B), x p ≠ 1) :
  PhyslibQuantumMechanics.ManyParticles.IsThermal 1 a ad x ω
```

Hypotheses:

- `ladder : PhyslibQuantumMechanics.ManyParticles.IsLadder 1 a ad`
- `one : ω 1 = 1`
- `cre_turn : ∀ (p : B) (X : A), ω (ad p * X) = x p * ω (X * ad p)`
- `ann_turn : ∀ (p : B) (X : A), x p * ω (a p * X) = ω (X * a p)`
- `ne : ∀ (p : B), x p ≠ 1`

### `PhyslibQuantumMechanics.ManyParticles.IsThermal.cre_ann`

**The occupations**: `⟨a_p† a_q⟩ = δ_pq x_p/(1 - ε x_p)`, that is `1/(e^{β(E-μ)} - 1)` for bosons
and `1/(e^{β(E-μ)} + 1)` for fermions.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsThermal.cre_ann.{u_1, u_2} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {B : Type u_2} [DecidableEq B] {ε : ℂ} {a ad : B → A} {x : B → ℂ} {ω : A →ₗ[ℂ] ℂ}
  (h : PhyslibQuantumMechanics.ManyParticles.IsThermal ε a ad x ω) (p q : B) :
  ω (ad p * a q) = if p = q then x p / (1 - ε * x p) else 0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsThermal ε a ad x ω`

### `PhyslibQuantumMechanics.ManyParticles.IsThermal.ann_ann`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsThermal.ann_ann.{u_1, u_2} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {B : Type u_2} [DecidableEq B] {ε : ℂ} {a ad : B → A} {x : B → ℂ} {ω : A →ₗ[ℂ] ℂ}
  (h : PhyslibQuantumMechanics.ManyParticles.IsThermal ε a ad x ω) (p q : B) : ω (a p * a q) = 0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsThermal ε a ad x ω`

### `PhyslibQuantumMechanics.ManyParticles.IsThermal.cre_cre`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsThermal.cre_cre.{u_1, u_2} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {B : Type u_2} [DecidableEq B] {ε : ℂ} {a ad : B → A} {x : B → ℂ} {ω : A →ₗ[ℂ] ℂ}
  (h : PhyslibQuantumMechanics.ManyParticles.IsThermal ε a ad x ω) (p q : B) : ω (ad p * ad q) = 0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsThermal ε a ad x ω`

## C. Paired states

### `PhyslibQuantumMechanics.ManyParticles.IsPaired`

The paired state of modes `a k` and `b k` with pair amplitude `t k`: in the state,
`a_k` acts like `t_k b_k†` and `b_k` like `ε t_k a_k†`.

```lean
structure PhyslibQuantumMechanics.ManyParticles.IsPaired.{u_1, u_3} {A : Type u_1} [Ring A] [Algebra ℂ A]
  {K : Type u_3} [DecidableEq K] (ε : ℂ) (a ad b bd : K → A) (t : K → ℂ) (ω : A →ₗ[ℂ] ℂ) : Prop
```

Definition:

```lean
structure IsPaired (ε : ℂ) (a ad b bd : K → A) (t : K → ℂ) (ω : A →ₗ[ℂ] ℂ) : Prop where
  /-- all the modes together: `inl k` is `a_k`, `inr k` is `b_k` -/
  ladder : IsLadder ε (Sum.elim a b) (Sum.elim ad bd)
  /-- the state is normalised -/
  one : ω 1 = 1
  annA : ∀ k X, ω (X * a k) = t k * ω (X * bd k)
  annB : ∀ k X, ω (X * b k) = ε * t k * ω (X * ad k)
  creA : ∀ k X, ω (ad k * X) = conj (t k) * ω (b k * X)
  creB : ∀ k X, ω (bd k * X) = ε * conj (t k) * ω (a k * X)
  /-- for bosons `|t_k| ≠ 1` -/
  ne : ∀ k, t k * conj (t k) ≠ ε
```

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.quasi`

The operators that kill a paired state, and their adjoints.

```lean
def PhyslibQuantumMechanics.ManyParticles.IsPaired.quasi.{u_1, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {K : Type u_3} (ε : ℂ) (a ad b bd : K → A) (t : K → ℂ) : Set A
```

Definition:

```lean
def quasi (ε : ℂ) (a ad b bd : K → A) (t : K → ℂ) : Set A :=
  (Set.range (fun k => a k - t k • bd k) ∪ Set.range (fun k => b k - (ε * t k) • ad k)) ∪
    (Set.range (fun k => ad k - conj (t k) • b k) ∪
      Set.range (fun k => bd k - (ε * conj (t k)) • a k))
```

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.quasi_subset`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.quasi_subset.{u_1, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {K : Type u_3} {ε : ℂ} {a ad b bd : K → A} {t : K → ℂ} :
  PhyslibQuantumMechanics.ManyParticles.IsPaired.quasi ε a ad b bd t ⊆
    ↑(Submodule.span ℂ (Set.range (Sum.elim a b) ∪ Set.range (Sum.elim ad bd)))
```

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.one_sub_ne`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.one_sub_ne.{u_1, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {K : Type u_3} [DecidableEq K] {ε : ℂ} {a ad b bd : K → A} {t : K → ℂ}
  {ω : A →ₗ[ℂ] ℂ} (h : PhyslibQuantumMechanics.ManyParticles.IsPaired ε a ad b bd t ω) (k : K) :
  1 - ε * (t k * (starRingEnd ℂ) (t k)) ≠ 0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsPaired ε a ad b bd t ω`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.mem_of_two`

If `u = α + s v` and `v = β + s' u`, then `u` is a combination of `α` and `β`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.mem_of_two.{u_1} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {S : Submodule ℂ A} {u v : A} {s s' : ℂ} (h1 : u - s • v ∈ S) (h2 : v - s' • u ∈ S)
  (hs : 1 - s * s' ≠ 0) : u ∈ S
```

Hypotheses:

- `h1 : u - s • v ∈ S`
- `h2 : v - s' • u ∈ S`
- `hs : 1 - s * s' ≠ 0`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.subset_span_quasi`

The ladder operators are combinations of the operators that kill the state and their adjoints.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.subset_span_quasi.{u_1, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {K : Type u_3} [DecidableEq K] {ε : ℂ} {a ad b bd : K → A} {t : K → ℂ}
  {ω : A →ₗ[ℂ] ℂ} (h : PhyslibQuantumMechanics.ManyParticles.IsPaired ε a ad b bd t ω) :
  Set.range (Sum.elim a b) ∪ Set.range (Sum.elim ad bd) ⊆
    ↑(Submodule.span ℂ (PhyslibQuantumMechanics.ManyParticles.IsPaired.quasi ε a ad b bd t))
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsPaired ε a ad b bd t ω`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.span_quasi`

The fields of a paired state: combinations of all the ladder operators.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.span_quasi.{u_1, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {K : Type u_3} [DecidableEq K] {ε : ℂ} {a ad b bd : K → A} {t : K → ℂ}
  {ω : A →ₗ[ℂ] ℂ} (h : PhyslibQuantumMechanics.ManyParticles.IsPaired ε a ad b bd t ω) :
  Submodule.span ℂ (PhyslibQuantumMechanics.ManyParticles.IsPaired.quasi ε a ad b bd t) =
    Submodule.span ℂ (Set.range (Sum.elim a b) ∪ Set.range (Sum.elim ad bd))
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsPaired ε a ad b bd t ω`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.isWickState`

**Wick's theorem holds in a paired state.** Its fields are all combinations of the ladder
operators, see `span_quasi`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.isWickState.{u_1, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {K : Type u_3} [DecidableEq K] {ε : ℂ} {a ad b bd : K → A} {t : K → ℂ}
  {ω : A →ₗ[ℂ] ℂ} (h : PhyslibQuantumMechanics.ManyParticles.IsPaired ε a ad b bd t ω) :
  PhyslibQuantumMechanics.ManyParticles.IsWickState ε
    (PhyslibQuantumMechanics.ManyParticles.IsPaired.quasi ε a ad b bd t) ω
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsPaired ε a ad b bd t ω`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.creA_annA`

**Each side alone looks thermal**: `⟨a_k† a_l⟩ = δ_kl |t_k|²/(1 - ε|t_k|²)`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.creA_annA.{u_1, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {K : Type u_3} [DecidableEq K] {ε : ℂ} {a ad b bd : K → A} {t : K → ℂ}
  {ω : A →ₗ[ℂ] ℂ} (h : PhyslibQuantumMechanics.ManyParticles.IsPaired ε a ad b bd t ω) (k l : K) :
  ω (ad k * a l) =
    if k = l then t k * (starRingEnd ℂ) (t k) / (1 - ε * (t k * (starRingEnd ℂ) (t k))) else 0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsPaired ε a ad b bd t ω`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.creB_annB`

`⟨b_k† b_l⟩ = δ_kl |t_k|²/(1 - ε|t_k|²)`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.creB_annB.{u_1, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {K : Type u_3} [DecidableEq K] {ε : ℂ} {a ad b bd : K → A} {t : K → ℂ}
  {ω : A →ₗ[ℂ] ℂ} (h : PhyslibQuantumMechanics.ManyParticles.IsPaired ε a ad b bd t ω) (k l : K) :
  ω (bd k * b l) =
    if k = l then t k * (starRingEnd ℂ) (t k) / (1 - ε * (t k * (starRingEnd ℂ) (t k))) else 0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsPaired ε a ad b bd t ω`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.annA_annB`

**The two sides are correlated**: `⟨a_k b_l⟩ = δ_kl ε t_k/(1 - ε|t_k|²)`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.annA_annB.{u_1, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {K : Type u_3} [DecidableEq K] {ε : ℂ} {a ad b bd : K → A} {t : K → ℂ}
  {ω : A →ₗ[ℂ] ℂ} (h : PhyslibQuantumMechanics.ManyParticles.IsPaired ε a ad b bd t ω) (k l : K) :
  ω (a k * b l) = if k = l then ε * t k / (1 - ε * (t k * (starRingEnd ℂ) (t k))) else 0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsPaired ε a ad b bd t ω`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.annB_annA`

`⟨b_k a_l⟩ = δ_kl t_k/(1 - ε|t_k|²)`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.annB_annA.{u_1, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {K : Type u_3} [DecidableEq K] {ε : ℂ} {a ad b bd : K → A} {t : K → ℂ}
  {ω : A →ₗ[ℂ] ℂ} (h : PhyslibQuantumMechanics.ManyParticles.IsPaired ε a ad b bd t ω) (k l : K) :
  ω (b k * a l) = if k = l then t k / (1 - ε * (t k * (starRingEnd ℂ) (t k))) else 0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsPaired ε a ad b bd t ω`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.annA_annA`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.annA_annA.{u_1, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {K : Type u_3} [DecidableEq K] {ε : ℂ} {a ad b bd : K → A} {t : K → ℂ}
  {ω : A →ₗ[ℂ] ℂ} (h : PhyslibQuantumMechanics.ManyParticles.IsPaired ε a ad b bd t ω) (k l : K) :
  ω (a k * a l) = 0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsPaired ε a ad b bd t ω`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.annB_annB`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.annB_annB.{u_1, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {K : Type u_3} [DecidableEq K] {ε : ℂ} {a ad b bd : K → A} {t : K → ℂ}
  {ω : A →ₗ[ℂ] ℂ} (h : PhyslibQuantumMechanics.ManyParticles.IsPaired ε a ad b bd t ω) (k l : K) :
  ω (b k * b l) = 0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsPaired ε a ad b bd t ω`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.creA_annB`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.creA_annB.{u_1, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {K : Type u_3} [DecidableEq K] {ε : ℂ} {a ad b bd : K → A} {t : K → ℂ}
  {ω : A →ₗ[ℂ] ℂ} (h : PhyslibQuantumMechanics.ManyParticles.IsPaired ε a ad b bd t ω) (k l : K) :
  ω (ad k * b l) = 0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsPaired ε a ad b bd t ω`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.creB_annA`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.creB_annA.{u_1, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {K : Type u_3} [DecidableEq K] {ε : ℂ} {a ad b bd : K → A} {t : K → ℂ}
  {ω : A →ₗ[ℂ] ℂ} (h : PhyslibQuantumMechanics.ManyParticles.IsPaired ε a ad b bd t ω) (k l : K) :
  ω (bd k * a l) = 0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsPaired ε a ad b bd t ω`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.creA_creA`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.creA_creA.{u_1, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {K : Type u_3} [DecidableEq K] {ε : ℂ} {a ad b bd : K → A} {t : K → ℂ}
  {ω : A →ₗ[ℂ] ℂ} (h : PhyslibQuantumMechanics.ManyParticles.IsPaired ε a ad b bd t ω) (k l : K) :
  ω (ad k * ad l) = 0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsPaired ε a ad b bd t ω`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.creB_creB`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.creB_creB.{u_1, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {K : Type u_3} [DecidableEq K] {ε : ℂ} {a ad b bd : K → A} {t : K → ℂ}
  {ω : A →ₗ[ℂ] ℂ} (h : PhyslibQuantumMechanics.ManyParticles.IsPaired ε a ad b bd t ω) (k l : K) :
  ω (bd k * bd l) = 0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsPaired ε a ad b bd t ω`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.creA_creB`

`⟨a_k† b_l†⟩ = δ_kl t̄_k/(1 - ε|t_k|²)`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.creA_creB.{u_1, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {K : Type u_3} [DecidableEq K] {ε : ℂ} {a ad b bd : K → A} {t : K → ℂ}
  {ω : A →ₗ[ℂ] ℂ} (h : PhyslibQuantumMechanics.ManyParticles.IsPaired ε a ad b bd t ω) (k l : K) :
  ω (ad k * bd l) =
    if k = l then (starRingEnd ℂ) (t k) / (1 - ε * (t k * (starRingEnd ℂ) (t k))) else 0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsPaired ε a ad b bd t ω`

### `PhyslibQuantumMechanics.ManyParticles.normSq_pair_mean`

**The pair correlation is as strong as quantum mechanics allows**: with `n = |t|²/(1 - ε|t|²)`
particles in each mode, `|t/(1 - ε|t|²)|² = n (1 + ε n)`. For bosons this is `n² + n`, more than the
`n²` of classical waves.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.normSq_pair_mean {ε s : ℝ} (h : 1 - ε * s ≠ 0) :
  s / (1 - ε * s) ^ 2 = s / (1 - ε * s) * (1 + ε * (s / (1 - ε * s)))
```

Hypotheses:

- `h : 1 - ε * s ≠ 0`
