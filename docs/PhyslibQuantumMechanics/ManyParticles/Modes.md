# Boson and fermion modes

Module `PhyslibQuantumMechanics.ManyParticles.Modes`, source [`PhyslibQuantumMechanics/ManyParticles/Modes.lean`](../../../PhyslibQuantumMechanics/ManyParticles/Modes.lean).

## Overview

In second quantisation a mode `p` has an operator `ann p` that takes one particle out and its
adjoint `cre p` that puts one in. All statistics follow from two sets of rules:

* bosons: `[a_p, a_q†] = δ_pq`, `[a_p, a_q] = 0` (`BosonModes`);
* fermions: `{c_k, c_l†} = δ_kl`, `{c_k, c_l} = 0` (`FermionModes`).

`MixedModes` is a system with both kinds, whose operators commute with each other. This file derives
the usual consequences on any inner product space, for any set of mode labels.

## Key results

* `BosonModes.HasNumbers.normSq_ann`, `normSq_cre` : `‖a v‖² = n ‖v‖²`, `‖a† v‖² = (n + 1) ‖v‖²`.
* `BosonModes.HasNumbers.normSq_ann_pow` : `‖aᵐ v‖² = n(n-1)⋯(n-m+1) ‖v‖²`, the `m`-th factorial
  moment of a number state; `g2_number` : its `g⁽²⁾ = 1 - 1/n`.
* `BosonModes.HasNumbers.normSq_cre_pow` : `‖(a†)ᵐ v‖² = (n+1)⋯(n+m) ‖v‖²`, which is `m!` on the
  vacuum.
* `FermionModes.ann_self`, `cre_self` : Pauli's principle, `c² = 0` and `(c†)² = 0`.
* `inner_eq_zero_of_ne`, `inner_eq_zero_of_mem` : states with different numbers are orthogonal.

## Hypotheses

The rules are the fields of the structures. `PhyslibQuantumMechanics.ManyParticles.FockSpace` builds
a space where all of them hold. The operators are defined everywhere on the space, so for bosons it
can't be complete: think of the finite combinations of number states.

### `PhyslibQuantumMechanics.ManyParticles.normSq_eq_of_inner_eq`

Real squared norms from complex inner products.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.normSq_eq_of_inner_eq.{u_3} {E : Type u_3}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {x y : E} {r : ℝ}
  (h : inner ℂ x x = ↑r * inner ℂ y y) : ‖x‖ ^ 2 = r * ‖y‖ ^ 2
```

Hypotheses:

- `h : inner ℂ x x = ↑r * inner ℂ y y`

### `PhyslibQuantumMechanics.ManyParticles.pow_succ_apply`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.pow_succ_apply.{u_3} {E : Type u_3} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (T : Module.End ℂ E) (m : ℕ) (x : E) : (T ^ (m + 1)) x = T ((T ^ m) x)
```

## A. Bosons

### `PhyslibQuantumMechanics.ManyParticles.BosonModes`

Boson modes labelled by `B` on an inner product space `E`: `ann p` removes a particle from mode
`p`, its adjoint `cre p` adds one.

```lean
structure PhyslibQuantumMechanics.ManyParticles.BosonModes.{u_4, u_5} (B : Type u_4) (E : Type u_5)
  [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E] : Type (max u_4 u_5)
```

Definition:

```lean
structure BosonModes (B E : Type*) [DecidableEq B] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] where
  /-- the annihilation operator `a_p` -/
  ann : B → Module.End ℂ E
  /-- the creation operator `a_p†` -/
  cre : B → Module.End ℂ E
  /-- `cre p` is the adjoint of `ann p` -/
  inner_cre : ∀ p x y, ⟪cre p x, y⟫_ℂ = ⟪x, ann p y⟫_ℂ
  /-- `[a_p, a_q†] = δ_pq` -/
  ann_cre : ∀ p q, ann p * cre q = cre q * ann p + if p = q then 1 else 0
  /-- `[a_p, a_q] = 0` -/
  ann_ann : ∀ p q, ann p * ann q = ann q * ann p
```

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.inner_ann`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.inner_ann.{u_1, u_3} {B : Type u_1} {E : Type u_3}
  [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (p : B) (x y : E) :
  inner ℂ ((M.ann p) x) y = inner ℂ x ((M.cre p) y)
```

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.cre_cre`

`[a_p†, a_q†] = 0`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.cre_cre.{u_1, u_3} {B : Type u_1} {E : Type u_3}
  [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (p q : B) :
  M.cre p * M.cre q = M.cre q * M.cre p
```

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.ann_cre_apply`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.ann_cre_apply.{u_1, u_3} {B : Type u_1}
  {E : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (p q : B) (x : E) :
  (M.ann p) ((M.cre q) x) = (M.cre q) ((M.ann p) x) + if p = q then x else 0
```

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.ann_ann_apply`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.ann_ann_apply.{u_1, u_3} {B : Type u_1}
  {E : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (p q : B) (x : E) :
  (M.ann p) ((M.ann q) x) = (M.ann q) ((M.ann p) x)
```

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.cre_cre_apply`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.cre_cre_apply.{u_1, u_3} {B : Type u_1}
  {E : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (p q : B) (x : E) :
  (M.cre p) ((M.cre q) x) = (M.cre q) ((M.cre p) x)
```

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.inner_number`

The mean particle number of a mode is `⟨a†a⟩ = ‖a x‖²`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.inner_number.{u_1, u_3} {B : Type u_1}
  {E : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (p : B) (x : E) :
  inner ℂ x ((M.cre p) ((M.ann p) x)) = ↑(‖(M.ann p) x‖ ^ 2)
```

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers`

In the state `v`, mode `p` holds exactly `n p` particles: `a_p† a_p v = n_p v` for every
mode.

```lean
def PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.{u_1, u_3} {B : Type u_1} {E : Type u_3}
  [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (v : E) (n : B → ℕ) : Prop
```

Definition:

```lean
def HasNumbers (v : E) (n : B → ℕ) : Prop := ∀ p, M.cre p (M.ann p v) = (n p : ℂ) • v
```

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.smul`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.smul.{u_1, u_3} {B : Type u_1}
  {E : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E} {v : E} {n : B → ℕ}
  (h : M.HasNumbers v n) (c : ℂ) : M.HasNumbers (c • v) n
```

Hypotheses:

- `h : M.HasNumbers v n`

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.normSq_ann`

Taking one particle out lowers the squared norm by the factor `n`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.normSq_ann.{u_1, u_3} {B : Type u_1}
  {E : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E} {v : E} {n : B → ℕ}
  (h : M.HasNumbers v n) (p : B) : ‖(M.ann p) v‖ ^ 2 = ↑(n p) * ‖v‖ ^ 2
```

Hypotheses:

- `h : M.HasNumbers v n`

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.normSq_cre`

Adding one particle gives the factor `n + 1` (bosonic enhancement).

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.normSq_cre.{u_1, u_3} {B : Type u_1}
  {E : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E} {v : E} {n : B → ℕ}
  (h : M.HasNumbers v n) (p : B) : ‖(M.cre p) v‖ ^ 2 = (↑(n p) + 1) * ‖v‖ ^ 2
```

Hypotheses:

- `h : M.HasNumbers v n`

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.ann_eq_zero`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.ann_eq_zero.{u_1, u_3} {B : Type u_1}
  {E : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E} {v : E} {n : B → ℕ}
  (h : M.HasNumbers v n) {p : B} (hp : n p = 0) : (M.ann p) v = 0
```

Hypotheses:

- `h : M.HasNumbers v n`
- `hp : n p = 0`

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.ann`

One particle fewer in mode `p`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.ann.{u_1, u_3} {B : Type u_1}
  {E : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E} {v : E} {n : B → ℕ}
  (h : M.HasNumbers v n) (p : B) : M.HasNumbers ((M.ann p) v) (n - Pi.single p 1)
```

Hypotheses:

- `h : M.HasNumbers v n`

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.cre`

One particle more in mode `p`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.cre.{u_1, u_3} {B : Type u_1}
  {E : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E} {v : E} {n : B → ℕ}
  (h : M.HasNumbers v n) (p : B) : M.HasNumbers ((M.cre p) v) (n + Pi.single p 1)
```

Hypotheses:

- `h : M.HasNumbers v n`

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.ann_pow`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.ann_pow.{u_1, u_3} {B : Type u_1}
  {E : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E} {v : E} {n : B → ℕ}
  (h : M.HasNumbers v n) (p : B) (m : ℕ) : M.HasNumbers ((M.ann p ^ m) v) (n - Pi.single p m)
```

Hypotheses:

- `h : M.HasNumbers v n`

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.cre_pow`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.cre_pow.{u_1, u_3} {B : Type u_1}
  {E : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E} {v : E} {n : B → ℕ}
  (h : M.HasNumbers v n) (p : B) (m : ℕ) : M.HasNumbers ((M.cre p ^ m) v) (n + Pi.single p m)
```

Hypotheses:

- `h : M.HasNumbers v n`

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.normSq_ann_pow`

**Factorial moments of a number state**: `⟨(a†)ᵐ aᵐ⟩ = n(n-1)⋯(n-m+1)`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.normSq_ann_pow.{u_1, u_3} {B : Type u_1}
  {E : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E} {v : E} {n : B → ℕ}
  (h : M.HasNumbers v n) (p : B) (m : ℕ) :
  ‖(M.ann p ^ m) v‖ ^ 2 = ↑((n p).descFactorial m) * ‖v‖ ^ 2
```

Hypotheses:

- `h : M.HasNumbers v n`

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.normSq_cre_pow`

`‖(a†)ᵐ v‖² = (n+1)(n+2)⋯(n+m) ‖v‖²`. On the vacuum this is `m!`, the normalisation of the
number state `(a†)ᵐ|0⟩/√m!`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.normSq_cre_pow.{u_1, u_3} {B : Type u_1}
  {E : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E} {v : E} {n : B → ℕ}
  (h : M.HasNumbers v n) (p : B) (m : ℕ) :
  ‖(M.cre p ^ m) v‖ ^ 2 = ↑((n p + 1).ascFactorial m) * ‖v‖ ^ 2
```

Hypotheses:

- `h : M.HasNumbers v n`

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.g2_number`

**A number state is antibunched**: `g⁽²⁾ = ⟨a†a†aa⟩/⟨a†a⟩² = 1 - 1/n`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.g2_number.{u_1, u_3} {B : Type u_1}
  {E : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E} {v : E} {n : B → ℕ}
  (h : M.HasNumbers v n) (hv : ‖v‖ = 1) {p : B} (hp : n p ≠ 0) :
  ‖(M.ann p ^ 2) v‖ ^ 2 / (‖(M.ann p) v‖ ^ 2) ^ 2 = 1 - 1 / ↑(n p)
```

Hypotheses:

- `h : M.HasNumbers v n`
- `hv : ‖v‖ = 1`
- `hp : n p ≠ 0`

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.inner_eq_zero_of_ne`

States with different particle numbers are orthogonal.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.inner_eq_zero_of_ne.{u_1, u_3}
  {B : Type u_1} {E : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E} {v w : E} {n m : B → ℕ}
  (h : M.HasNumbers v n) (h' : M.HasNumbers w m) {p : B} (hp : n p ≠ m p) : inner ℂ v w = 0
```

Hypotheses:

- `h : M.HasNumbers v n`
- `h' : M.HasNumbers w m`
- `hp : n p ≠ m p`

## B. Fermions

### `PhyslibQuantumMechanics.ManyParticles.FermionModes`

Fermion modes labelled by `F` on an inner product space `E`: `ann k` empties mode `k`, its
adjoint `cre k` fills it.

```lean
structure PhyslibQuantumMechanics.ManyParticles.FermionModes.{u_4, u_5} (F : Type u_4) (E : Type u_5)
  [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E] : Type (max u_4 u_5)
```

Definition:

```lean
structure FermionModes (F E : Type*) [DecidableEq F] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] where
  /-- the annihilation operator `c_k` -/
  ann : F → Module.End ℂ E
  /-- the creation operator `c_k†` -/
  cre : F → Module.End ℂ E
  /-- `cre k` is the adjoint of `ann k` -/
  inner_cre : ∀ k x y, ⟪cre k x, y⟫_ℂ = ⟪x, ann k y⟫_ℂ
  /-- `{c_k, c_l†} = δ_kl` -/
  ann_cre : ∀ k l, ann k * cre l = (if k = l then 1 else 0) - cre l * ann k
  /-- `{c_k, c_l} = 0` -/
  ann_ann : ∀ k l, ann k * ann l = -(ann l * ann k)
```

### `PhyslibQuantumMechanics.ManyParticles.FermionModes.inner_ann`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.FermionModes.inner_ann.{u_2, u_3} {F : Type u_2}
  {E : Type u_3} [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E) (k : F) (x y : E) :
  inner ℂ ((M.ann k) x) y = inner ℂ x ((M.cre k) y)
```

### `PhyslibQuantumMechanics.ManyParticles.FermionModes.cre_cre`

`{c_k†, c_l†} = 0`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.FermionModes.cre_cre.{u_2, u_3} {F : Type u_2} {E : Type u_3}
  [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E) (k l : F) :
  M.cre k * M.cre l = -(M.cre l * M.cre k)
```

### `PhyslibQuantumMechanics.ManyParticles.FermionModes.cre_ann`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.FermionModes.cre_ann.{u_2, u_3} {F : Type u_2} {E : Type u_3}
  [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E) (k l : F) :
  M.cre k * M.ann l = (if k = l then 1 else 0) - M.ann l * M.cre k
```

### `PhyslibQuantumMechanics.ManyParticles.FermionModes.ann_self`

**Pauli's principle**: a fermion mode can't be emptied twice.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.FermionModes.ann_self.{u_2, u_3} {F : Type u_2} {E : Type u_3}
  [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E) (k : F) : M.ann k * M.ann k = 0
```

### `PhyslibQuantumMechanics.ManyParticles.FermionModes.cre_self`

**Pauli's principle**: a fermion mode can't be filled twice.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.FermionModes.cre_self.{u_2, u_3} {F : Type u_2} {E : Type u_3}
  [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E) (k : F) : M.cre k * M.cre k = 0
```

### `PhyslibQuantumMechanics.ManyParticles.FermionModes.ann_cre_apply`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.FermionModes.ann_cre_apply.{u_2, u_3} {F : Type u_2}
  {E : Type u_3} [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E) (k l : F) (x : E) :
  (M.ann k) ((M.cre l) x) = (if k = l then x else 0) - (M.cre l) ((M.ann k) x)
```

### `PhyslibQuantumMechanics.ManyParticles.FermionModes.cre_ann_apply`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.FermionModes.cre_ann_apply.{u_2, u_3} {F : Type u_2}
  {E : Type u_3} [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E) (k l : F) (x : E) :
  (M.cre k) ((M.ann l) x) = (if k = l then x else 0) - (M.ann l) ((M.cre k) x)
```

### `PhyslibQuantumMechanics.ManyParticles.FermionModes.ann_ann_apply`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.FermionModes.ann_ann_apply.{u_2, u_3} {F : Type u_2}
  {E : Type u_3} [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E) (k l : F) (x : E) :
  (M.ann k) ((M.ann l) x) = -(M.ann l) ((M.ann k) x)
```

### `PhyslibQuantumMechanics.ManyParticles.FermionModes.cre_cre_apply`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.FermionModes.cre_cre_apply.{u_2, u_3} {F : Type u_2}
  {E : Type u_3} [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E) (k l : F) (x : E) :
  (M.cre k) ((M.cre l) x) = -(M.cre l) ((M.cre k) x)
```

### `PhyslibQuantumMechanics.ManyParticles.FermionModes.ann_self_apply`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.FermionModes.ann_self_apply.{u_2, u_3} {F : Type u_2}
  {E : Type u_3} [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E) (k : F) (x : E) :
  (M.ann k) ((M.ann k) x) = 0
```

### `PhyslibQuantumMechanics.ManyParticles.FermionModes.cre_self_apply`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.FermionModes.cre_self_apply.{u_2, u_3} {F : Type u_2}
  {E : Type u_3} [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E) (k : F) (x : E) :
  (M.cre k) ((M.cre k) x) = 0
```

### `PhyslibQuantumMechanics.ManyParticles.FermionModes.IsFilled`

In the state `v` the modes in `s` are filled and all others are empty.

```lean
structure PhyslibQuantumMechanics.ManyParticles.FermionModes.IsFilled.{u_2, u_3} {F : Type u_2} {E : Type u_3}
  [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E) (v : E) (s : Finset F) : Prop
```

Definition:

```lean
structure IsFilled (v : E) (s : Finset F) : Prop where
  /-- an empty mode can't be emptied -/
  ann_eq_zero : ∀ k ∉ s, M.ann k v = 0
  /-- a filled mode can't be filled -/
  cre_eq_zero : ∀ k ∈ s, M.cre k v = 0
```

### `PhyslibQuantumMechanics.ManyParticles.FermionModes.IsFilled.smul`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.FermionModes.IsFilled.smul.{u_2, u_3} {F : Type u_2}
  {E : Type u_3} [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E} {v : E} {s : Finset F}
  (h : M.IsFilled v s) (c : ℂ) : M.IsFilled (c • v) s
```

Hypotheses:

- `h : M.IsFilled v s`

### `PhyslibQuantumMechanics.ManyParticles.FermionModes.IsFilled.number_of_mem`

The number operator `c_k† c_k` is `1` on a filled mode.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.FermionModes.IsFilled.number_of_mem.{u_2, u_3} {F : Type u_2}
  {E : Type u_3} [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E} {v : E} {s : Finset F}
  (h : M.IsFilled v s) {k : F} (hk : k ∈ s) : (M.cre k) ((M.ann k) v) = v
```

Hypotheses:

- `h : M.IsFilled v s`
- `hk : k ∈ s`

### `PhyslibQuantumMechanics.ManyParticles.FermionModes.IsFilled.cre`

Filling an empty mode.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.FermionModes.IsFilled.cre.{u_2, u_3} {F : Type u_2}
  {E : Type u_3} [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E} {v : E} {s : Finset F}
  (h : M.IsFilled v s) {k : F} (hk : k ∉ s) : M.IsFilled ((M.cre k) v) (insert k s)
```

Hypotheses:

- `h : M.IsFilled v s`
- `hk : k ∉ s`

### `PhyslibQuantumMechanics.ManyParticles.FermionModes.IsFilled.ann`

Emptying a mode.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.FermionModes.IsFilled.ann.{u_2, u_3} {F : Type u_2}
  {E : Type u_3} [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E} {v : E} {s : Finset F}
  (h : M.IsFilled v s) (k : F) : M.IsFilled ((M.ann k) v) (s.erase k)
```

Hypotheses:

- `h : M.IsFilled v s`

### `PhyslibQuantumMechanics.ManyParticles.FermionModes.IsFilled.normSq_cre`

Filling an empty mode keeps the norm.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.FermionModes.IsFilled.normSq_cre.{u_2, u_3} {F : Type u_2}
  {E : Type u_3} [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E} {v : E} {s : Finset F}
  (h : M.IsFilled v s) {k : F} (hk : k ∉ s) : ‖(M.cre k) v‖ ^ 2 = ‖v‖ ^ 2
```

Hypotheses:

- `h : M.IsFilled v s`
- `hk : k ∉ s`

### `PhyslibQuantumMechanics.ManyParticles.FermionModes.IsFilled.normSq_ann`

Emptying a filled mode keeps the norm.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.FermionModes.IsFilled.normSq_ann.{u_2, u_3} {F : Type u_2}
  {E : Type u_3} [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E} {v : E} {s : Finset F}
  (h : M.IsFilled v s) {k : F} (hk : k ∈ s) : ‖(M.ann k) v‖ ^ 2 = ‖v‖ ^ 2
```

Hypotheses:

- `h : M.IsFilled v s`
- `hk : k ∈ s`

### `PhyslibQuantumMechanics.ManyParticles.FermionModes.IsFilled.inner_eq_zero_of_mem`

States that differ in a filled mode are orthogonal.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.FermionModes.IsFilled.inner_eq_zero_of_mem.{u_2, u_3}
  {F : Type u_2} {E : Type u_3} [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E} {v w : E} {s t : Finset F}
  (h : M.IsFilled v s) (h' : M.IsFilled w t) {k : F} (hk : k ∈ s) (hk' : k ∉ t) : inner ℂ v w = 0
```

Hypotheses:

- `h : M.IsFilled v s`
- `h' : M.IsFilled w t`
- `hk : k ∈ s`
- `hk' : k ∉ t`

## C. Both kinds together

### `PhyslibQuantumMechanics.ManyParticles.MixedModes`

Boson modes and fermion modes of one system. Operators of different kinds commute.

```lean
structure PhyslibQuantumMechanics.ManyParticles.MixedModes.{u_4, u_5, u_6} (B : Type u_4) (F : Type u_5)
  (E : Type u_6) [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
  Type (max (max u_4 u_5) u_6)
```

Definition:

```lean
structure MixedModes (B F E : Type*) [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] where
  /-- the boson modes -/
  bose : BosonModes B E
  /-- the fermion modes -/
  fermi : FermionModes F E
  /-- `[a_p, c_k] = 0` -/
  ann_ann : ∀ p k, bose.ann p * fermi.ann k = fermi.ann k * bose.ann p
  /-- `[a_p, c_k†] = 0` -/
  ann_cre : ∀ p k, bose.ann p * fermi.cre k = fermi.cre k * bose.ann p
```

### `PhyslibQuantumMechanics.ManyParticles.MixedModes.cre_ann`

`[a_p†, c_k] = 0`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.MixedModes.cre_ann.{u_1, u_2, u_3} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) (p : B)
  (k : F) : M.bose.cre p * M.fermi.ann k = M.fermi.ann k * M.bose.cre p
```

### `PhyslibQuantumMechanics.ManyParticles.MixedModes.cre_cre`

`[a_p†, c_k†] = 0`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.MixedModes.cre_cre.{u_1, u_2, u_3} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) (p : B)
  (k : F) : M.bose.cre p * M.fermi.cre k = M.fermi.cre k * M.bose.cre p
```

### `PhyslibQuantumMechanics.ManyParticles.MixedModes.hasNumbers_ann`

Removing a fermion leaves the boson numbers alone.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.MixedModes.hasNumbers_ann.{u_1, u_2, u_3} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E} {v : E}
  {n : B → ℕ} (h : M.bose.HasNumbers v n) (k : F) : M.bose.HasNumbers ((M.fermi.ann k) v) n
```

Hypotheses:

- `h : M.bose.HasNumbers v n`

### `PhyslibQuantumMechanics.ManyParticles.MixedModes.hasNumbers_cre`

Adding a fermion leaves the boson numbers alone.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.MixedModes.hasNumbers_cre.{u_1, u_2, u_3} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E} {v : E}
  {n : B → ℕ} (h : M.bose.HasNumbers v n) (k : F) : M.bose.HasNumbers ((M.fermi.cre k) v) n
```

Hypotheses:

- `h : M.bose.HasNumbers v n`

### `PhyslibQuantumMechanics.ManyParticles.MixedModes.isFilled_ann`

Removing a boson leaves the filled fermion modes alone.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.MixedModes.isFilled_ann.{u_1, u_2, u_3} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E} {v : E}
  {s : Finset F} (h : M.fermi.IsFilled v s) (p : B) : M.fermi.IsFilled ((M.bose.ann p) v) s
```

Hypotheses:

- `h : M.fermi.IsFilled v s`

### `PhyslibQuantumMechanics.ManyParticles.MixedModes.isFilled_cre`

Adding a boson leaves the filled fermion modes alone.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.MixedModes.isFilled_cre.{u_1, u_2, u_3} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E} {v : E}
  {s : Finset F} (h : M.fermi.IsFilled v s) (p : B) : M.fermi.IsFilled ((M.bose.cre p) v) s
```

Hypotheses:

- `h : M.fermi.IsFilled v s`
