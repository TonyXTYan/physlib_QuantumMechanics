# Fock space for bosons and fermions

Module `PhyslibQuantumMechanics.ManyParticles.FockSpace`, source [`PhyslibQuantumMechanics/ManyParticles/FockSpace.lean`](../../../PhyslibQuantumMechanics/ManyParticles/FockSpace.lean).

## Overview

A concrete space on which the rules of `PhyslibQuantumMechanics.ManyParticles.Modes` hold. A basis
state `ket (s, n)` has the fermion modes in the finite set `s` filled and `n p` bosons in mode `p`.
A state is a finite combination of these, and the basis states are orthonormal. The boson operators
carry the factors `√n` and `√(n+1)`. A fermion operator carries the usual sign, one factor `-1` for
every filled mode below it in a chosen order of the modes.

## Key results

* `modes` : the boson and fermion operators satisfy all commutation and anticommutation rules, so
  the structures in `Modes` are not empty.
* `inner_ket` : the basis states are orthonormal.
* `hasNumbers_ket`, `isFilled_ket`, `norm_ket` : `ket (s, n)` is a normalised state with exactly
  these numbers.

## Scope

The space is not completed: it holds finite combinations only, where the unbounded boson operators
are defined everywhere. For bosons alone take `F = Empty`, for fermions alone `B = Empty`.

### `PhyslibQuantumMechanics.ManyParticles.Label`

Labels of basis states: the set of filled fermion modes, and the number of bosons in
every mode.

```lean
abbrev PhyslibQuantumMechanics.ManyParticles.Label.{u_3, u_4} (B : Type u_3) (F : Type u_4) :
  Type (max u_4 u_3)
```

Definition:

```lean
abbrev Label (B F : Type*) := Finset F × (B →₀ ℕ)
```

### `PhyslibQuantumMechanics.ManyParticles.Fock`

Finite combinations of basis states.

```lean
def PhyslibQuantumMechanics.ManyParticles.Fock.{u_3, u_4} (B : Type u_3) (F : Type u_4) :
  Type (max u_4 u_3)
```

Definition:

```lean
def Fock (B F : Type*) := Label B F →₀ ℂ
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.instAddCommGroup`

```lean
instance PhyslibQuantumMechanics.ManyParticles.Fock.instAddCommGroup.{u_1, u_2} {B : Type u_1}
  {F : Type u_2} : AddCommGroup (PhyslibQuantumMechanics.ManyParticles.Fock B F)
```

Definition:

```lean
noncomputable instance : AddCommGroup (Fock B F) := inferInstanceAs (AddCommGroup (Label B F →₀ ℂ))
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.instModuleComplex`

```lean
instance PhyslibQuantumMechanics.ManyParticles.Fock.instModuleComplex.{u_1, u_2} {B : Type u_1}
  {F : Type u_2} : Module ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F)
```

Definition:

```lean
noncomputable instance : Module ℂ (Fock B F) := inferInstanceAs (Module ℂ (Label B F →₀ ℂ))
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.ket`

The basis state with label `i`.

```lean
def PhyslibQuantumMechanics.ManyParticles.Fock.ket.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  (i : PhyslibQuantumMechanics.ManyParticles.Label B F) :
  PhyslibQuantumMechanics.ManyParticles.Fock B F
```

Definition:

```lean
noncomputable def ket (i : Label B F) : Fock B F := Finsupp.single i (1 : ℂ)
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.ext_ket`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.ext_ket.{u_1, u_2, u_3} {B : Type u_1} {F : Type u_2}
  {V : Type u_3} [AddCommMonoid V] [Module ℂ V]
  {S T : PhyslibQuantumMechanics.ManyParticles.Fock B F →ₗ[ℂ] V}
  (h :
    ∀ (i : PhyslibQuantumMechanics.ManyParticles.Label B F),
      S (PhyslibQuantumMechanics.ManyParticles.Fock.ket i) =
        T (PhyslibQuantumMechanics.ManyParticles.Fock.ket i)) :
  S = T
```

Hypotheses:

- `h : ∀ (i : PhyslibQuantumMechanics.ManyParticles.Label B F), S (PhyslibQuantumMechanics.ManyParticles.Fock.ket i) = T (PhyslibQuantumMechanics.ManyParticles.Fock.ket i)`

### `PhyslibQuantumMechanics.ManyParticles.Fock.coef`

The coefficient of a basis state.

```lean
def PhyslibQuantumMechanics.ManyParticles.Fock.coef.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  (x : PhyslibQuantumMechanics.ManyParticles.Fock B F)
  (i : PhyslibQuantumMechanics.ManyParticles.Label B F) : ℂ
```

Definition:

```lean
def coef (x : Fock B F) (i : Label B F) : ℂ := (show Label B F →₀ ℂ from x) i
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.supp`

The basis states that occur in `x`.

```lean
def PhyslibQuantumMechanics.ManyParticles.Fock.supp.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  (x : PhyslibQuantumMechanics.ManyParticles.Fock B F) :
  Finset (PhyslibQuantumMechanics.ManyParticles.Label B F)
```

Definition:

```lean
def supp (x : Fock B F) : Finset (Label B F) := (show Label B F →₀ ℂ from x).support
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.coef_add`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.coef_add.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  (x y : PhyslibQuantumMechanics.ManyParticles.Fock B F)
  (i : PhyslibQuantumMechanics.ManyParticles.Label B F) : (x + y).coef i = x.coef i + y.coef i
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.coef_smul`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.coef_smul.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  (c : ℂ) (x : PhyslibQuantumMechanics.ManyParticles.Fock B F)
  (i : PhyslibQuantumMechanics.ManyParticles.Label B F) : (c • x).coef i = c * x.coef i
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.coef_eq_zero`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.coef_eq_zero.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  {x : PhyslibQuantumMechanics.ManyParticles.Fock B F}
  {i : PhyslibQuantumMechanics.ManyParticles.Label B F} (h : i ∉ x.supp) : x.coef i = 0
```

Hypotheses:

- `h : i ∉ x.supp`

### `PhyslibQuantumMechanics.ManyParticles.Fock.ip`

The inner product.

```lean
def PhyslibQuantumMechanics.ManyParticles.Fock.ip.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  (x y : PhyslibQuantumMechanics.ManyParticles.Fock B F) : ℂ
```

Definition:

```lean
noncomputable def ip (x y : Fock B F) : ℂ := ∑ i ∈ supp x, conj (coef x i) * coef y i
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.ip_eq`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.ip_eq.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  (x y : PhyslibQuantumMechanics.ManyParticles.Fock B F)
  {s : Finset (PhyslibQuantumMechanics.ManyParticles.Label B F)} (hs : x.supp ⊆ s) :
  x.ip y = ∑ i ∈ s, (starRingEnd ℂ) (x.coef i) * y.coef i
```

Hypotheses:

- `hs : x.supp ⊆ s`

### `PhyslibQuantumMechanics.ManyParticles.Fock.ip_conj`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.ip_conj.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  (x y : PhyslibQuantumMechanics.ManyParticles.Fock B F) : (starRingEnd ℂ) (y.ip x) = x.ip y
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.ip_add_left`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.ip_add_left.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  (x y z : PhyslibQuantumMechanics.ManyParticles.Fock B F) : (x + y).ip z = x.ip z + y.ip z
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.ip_smul_left`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.ip_smul_left.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  (c : ℂ) (x y : PhyslibQuantumMechanics.ManyParticles.Fock B F) :
  (c • x).ip y = (starRingEnd ℂ) c * x.ip y
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.ip_self`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.ip_self.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  (x : PhyslibQuantumMechanics.ManyParticles.Fock B F) : x.ip x = ↑(∑ i ∈ x.supp, ‖x.coef i‖ ^ 2)
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.core`

```lean
instance PhyslibQuantumMechanics.ManyParticles.Fock.core.{u_1, u_2} {B : Type u_1} {F : Type u_2} :
  InnerProductSpace.Core ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F)
```

Definition:

```lean
noncomputable instance core : InnerProductSpace.Core ℂ (Fock B F) where
  inner := ip
  conj_inner_symm x y := ip_conj x y
  re_inner_nonneg x := by
    rw [ip_self]
    exact Finset.sum_nonneg fun _ _ => by positivity
  add_left := ip_add_left
  smul_left x y c := ip_smul_left c x y
  definite x h := by
    change ip x x = 0 at h
    rw [ip_self] at h
    have h' : (∑ i ∈ supp x, ‖coef x i‖ ^ 2 : ℝ) = 0 := by exact_mod_cast h
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at h'
    have : supp x = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
      (Finsupp.mem_support_iff.1 hi) (by
        have h1 : coef x i = 0 := by simpa using h' i hi
        exact h1)
    exact Finsupp.support_eq_empty.1 this
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.instNormedAddCommGroup`

```lean
instance PhyslibQuantumMechanics.ManyParticles.Fock.instNormedAddCommGroup.{u_1, u_2} {B : Type u_1}
  {F : Type u_2} : NormedAddCommGroup (PhyslibQuantumMechanics.ManyParticles.Fock B F)
```

Definition:

```lean
noncomputable instance : NormedAddCommGroup (Fock B F) := core.toNormedAddCommGroup
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.instInnerProductSpaceComplex`

```lean
instance PhyslibQuantumMechanics.ManyParticles.Fock.instInnerProductSpaceComplex.{u_1, u_2} {B : Type u_1}
  {F : Type u_2} : InnerProductSpace ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F)
```

Definition:

```lean
noncomputable instance : InnerProductSpace ℂ (Fock B F) := InnerProductSpace.ofCore core.toCore
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.inner_def`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.inner_def.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  (x y : PhyslibQuantumMechanics.ManyParticles.Fock B F) : inner ℂ x y = x.ip y
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.inner_ket`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.inner_ket.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [DecidableEq F] (i j : PhyslibQuantumMechanics.ManyParticles.Label B F) :
  inner ℂ (PhyslibQuantumMechanics.ManyParticles.Fock.ket i)
      (PhyslibQuantumMechanics.ManyParticles.Fock.ket j) =
    if i = j then 1 else 0
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.adjoint_of_ket`

Two operators are adjoint when they are adjoint on basis states.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.adjoint_of_ket.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  {S T : Module.End ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F)}
  (h :
    ∀ (i j : PhyslibQuantumMechanics.ManyParticles.Label B F),
      inner ℂ (S (PhyslibQuantumMechanics.ManyParticles.Fock.ket i))
          (PhyslibQuantumMechanics.ManyParticles.Fock.ket j) =
        inner ℂ (PhyslibQuantumMechanics.ManyParticles.Fock.ket i)
          (T (PhyslibQuantumMechanics.ManyParticles.Fock.ket j)))
  (x y : PhyslibQuantumMechanics.ManyParticles.Fock B F) : inner ℂ (S x) y = inner ℂ x (T y)
```

Hypotheses:

- `h : ∀ (i j : PhyslibQuantumMechanics.ManyParticles.Label B F), inner ℂ (S (PhyslibQuantumMechanics.ManyParticles.Fock.ket i)) (PhyslibQuantumMechanics.ManyParticles.Fock.ket j) = inner ℂ (PhyslibQuantumMechanics.ManyParticles.Fock.ket i) (T (PhyslibQuantumMechanics.ManyParticles.Fock.ket j))`

### The operators

### `PhyslibQuantumMechanics.ManyParticles.Fock.sgn`

The sign of a fermion operator: `-1` for every filled mode below `k`.

```lean
def PhyslibQuantumMechanics.ManyParticles.Fock.sgn.{u_2} {F : Type u_2} [LinearOrder F] (k : F)
  (s : Finset F) : ℂ
```

Definition:

```lean
def sgn (k : F) (s : Finset F) : ℂ := (-1) ^ (s.filter (· < k)).card
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.sgn_mul_self`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.sgn_mul_self.{u_2} {F : Type u_2} [LinearOrder F] (k : F)
  (s : Finset F) :
  PhyslibQuantumMechanics.ManyParticles.Fock.sgn k s *
      PhyslibQuantumMechanics.ManyParticles.Fock.sgn k s =
    1
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.conj_sgn`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.conj_sgn.{u_2} {F : Type u_2} [LinearOrder F] (k : F)
  (s : Finset F) :
  (starRingEnd ℂ) (PhyslibQuantumMechanics.ManyParticles.Fock.sgn k s) =
    PhyslibQuantumMechanics.ManyParticles.Fock.sgn k s
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.sgn_insert`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.sgn_insert.{u_2} {F : Type u_2} [LinearOrder F] {k l : F}
  {s : Finset F} (hl : l ∉ s) :
  PhyslibQuantumMechanics.ManyParticles.Fock.sgn k (insert l s) =
    if l < k then -PhyslibQuantumMechanics.ManyParticles.Fock.sgn k s
    else PhyslibQuantumMechanics.ManyParticles.Fock.sgn k s
```

Hypotheses:

- `hl : l ∉ s`

### `PhyslibQuantumMechanics.ManyParticles.Fock.sgn_erase`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.sgn_erase.{u_2} {F : Type u_2} [LinearOrder F] {k l : F}
  {s : Finset F} (hl : l ∈ s) :
  PhyslibQuantumMechanics.ManyParticles.Fock.sgn k (s.erase l) =
    if l < k then -PhyslibQuantumMechanics.ManyParticles.Fock.sgn k s
    else PhyslibQuantumMechanics.ManyParticles.Fock.sgn k s
```

Hypotheses:

- `hl : l ∈ s`

### `PhyslibQuantumMechanics.ManyParticles.Fock.op`

An operator given by its action on basis states.

```lean
def PhyslibQuantumMechanics.ManyParticles.Fock.op.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  (g :
    PhyslibQuantumMechanics.ManyParticles.Label B F →
      PhyslibQuantumMechanics.ManyParticles.Fock B F) :
  Module.End ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F)
```

Definition:

```lean
noncomputable def op (g : Label B F → Fock B F) : Module.End ℂ (Fock B F) :=
  Finsupp.linearCombination ℂ g
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.op_ket`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.op_ket.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  (g :
    PhyslibQuantumMechanics.ManyParticles.Label B F →
      PhyslibQuantumMechanics.ManyParticles.Fock B F)
  (i : PhyslibQuantumMechanics.ManyParticles.Label B F) :
  (PhyslibQuantumMechanics.ManyParticles.Fock.op g)
      (PhyslibQuantumMechanics.ManyParticles.Fock.ket i) =
    g i
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.lower`

Removes a boson.

```lean
def PhyslibQuantumMechanics.ManyParticles.Fock.lower.{u_1, u_2} {B : Type u_1} {F : Type u_2} (q : B) :
  Module.End ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F)
```

Definition:

```lean
noncomputable def lower (q : B) : Module.End ℂ (Fock B F) :=
  op fun i => ((√(i.2 q) : ℝ) : ℂ) • ket (i.1, i.2 - Finsupp.single q 1)
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.raise`

Adds a boson.

```lean
def PhyslibQuantumMechanics.ManyParticles.Fock.raise.{u_1, u_2} {B : Type u_1} {F : Type u_2} (q : B) :
  Module.End ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F)
```

Definition:

```lean
noncomputable def raise (q : B) : Module.End ℂ (Fock B F) :=
  op fun i => ((√(i.2 q + 1) : ℝ) : ℂ) • ket (i.1, i.2 + Finsupp.single q 1)
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.empty`

Removes a fermion.

```lean
def PhyslibQuantumMechanics.ManyParticles.Fock.empty.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [LinearOrder F] (k : F) : Module.End ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F)
```

Definition:

```lean
noncomputable def empty (k : F) : Module.End ℂ (Fock B F) :=
  op fun i => if k ∈ i.1 then sgn k i.1 • ket (i.1.erase k, i.2) else 0
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.fill`

Adds a fermion.

```lean
def PhyslibQuantumMechanics.ManyParticles.Fock.fill.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [LinearOrder F] (k : F) : Module.End ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F)
```

Definition:

```lean
noncomputable def fill (k : F) : Module.End ℂ (Fock B F) :=
  op fun i => if k ∈ i.1 then 0 else sgn k i.1 • ket (insert k i.1, i.2)
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.inner_raise`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.inner_raise.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [LinearOrder F] (q : B) (x y : PhyslibQuantumMechanics.ManyParticles.Fock B F) :
  inner ℂ ((PhyslibQuantumMechanics.ManyParticles.Fock.raise q) x) y =
    inner ℂ x ((PhyslibQuantumMechanics.ManyParticles.Fock.lower q) y)
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.inner_fill`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.inner_fill.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [LinearOrder F] (k : F) (x y : PhyslibQuantumMechanics.ManyParticles.Fock B F) :
  inner ℂ ((PhyslibQuantumMechanics.ManyParticles.Fock.fill k) x) y =
    inner ℂ x ((PhyslibQuantumMechanics.ManyParticles.Fock.empty k) y)
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.ccr`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.ccr.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] (p q : B) :
  PhyslibQuantumMechanics.ManyParticles.Fock.lower p *
      PhyslibQuantumMechanics.ManyParticles.Fock.raise q =
    PhyslibQuantumMechanics.ManyParticles.Fock.raise q *
        PhyslibQuantumMechanics.ManyParticles.Fock.lower p +
      if p = q then 1 else 0
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.lower_lower`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.lower_lower.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] (p q : B) :
  PhyslibQuantumMechanics.ManyParticles.Fock.lower p *
      PhyslibQuantumMechanics.ManyParticles.Fock.lower q =
    PhyslibQuantumMechanics.ManyParticles.Fock.lower q *
      PhyslibQuantumMechanics.ManyParticles.Fock.lower p
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.car`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.car.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [LinearOrder F] (k l : F) :
  PhyslibQuantumMechanics.ManyParticles.Fock.empty k *
      PhyslibQuantumMechanics.ManyParticles.Fock.fill l =
    (if k = l then 1 else 0) -
      PhyslibQuantumMechanics.ManyParticles.Fock.fill l *
        PhyslibQuantumMechanics.ManyParticles.Fock.empty k
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.empty_empty`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.empty_empty.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [LinearOrder F] (k l : F) :
  PhyslibQuantumMechanics.ManyParticles.Fock.empty k *
      PhyslibQuantumMechanics.ManyParticles.Fock.empty l =
    -(PhyslibQuantumMechanics.ManyParticles.Fock.empty l *
        PhyslibQuantumMechanics.ManyParticles.Fock.empty k)
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.lower_empty`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.lower_empty.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [LinearOrder F] (p : B) (k : F) :
  PhyslibQuantumMechanics.ManyParticles.Fock.lower p *
      PhyslibQuantumMechanics.ManyParticles.Fock.empty k =
    PhyslibQuantumMechanics.ManyParticles.Fock.empty k *
      PhyslibQuantumMechanics.ManyParticles.Fock.lower p
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.lower_fill`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.lower_fill.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [LinearOrder F] (p : B) (k : F) :
  PhyslibQuantumMechanics.ManyParticles.Fock.lower p *
      PhyslibQuantumMechanics.ManyParticles.Fock.fill k =
    PhyslibQuantumMechanics.ManyParticles.Fock.fill k *
      PhyslibQuantumMechanics.ManyParticles.Fock.lower p
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.modes`

**The rules hold**: the operators of this space are boson and fermion modes that commute with
each other.

```lean
def PhyslibQuantumMechanics.ManyParticles.Fock.modes.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [LinearOrder F] :
  PhyslibQuantumMechanics.ManyParticles.MixedModes B F
    (PhyslibQuantumMechanics.ManyParticles.Fock B F)
```

Definition:

```lean
noncomputable def modes : MixedModes B F (Fock B F) where
  bose :=
    { ann := lower
      cre := raise
      inner_cre := inner_raise
      ann_cre := ccr
      ann_ann := lower_lower }
  fermi :=
    { ann := empty
      cre := fill
      inner_cre := inner_fill
      ann_cre := car
      ann_ann := empty_empty }
  ann_ann := lower_empty
  ann_cre := lower_fill
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.hasNumbers_ket`

A basis state has a definite number of bosons in every mode.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.hasNumbers_ket.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [LinearOrder F] (i : PhyslibQuantumMechanics.ManyParticles.Label B F) :
  PhyslibQuantumMechanics.ManyParticles.Fock.modes.bose.HasNumbers
    (PhyslibQuantumMechanics.ManyParticles.Fock.ket i) ⇑i.2
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.isFilled_ket`

In a basis state exactly the fermion modes of its label are filled.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.isFilled_ket.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [LinearOrder F] (i : PhyslibQuantumMechanics.ManyParticles.Label B F) :
  PhyslibQuantumMechanics.ManyParticles.Fock.modes.fermi.IsFilled
    (PhyslibQuantumMechanics.ManyParticles.Fock.ket i) i.1
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.norm_ket`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.norm_ket.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [LinearOrder F] (i : PhyslibQuantumMechanics.ManyParticles.Label B F) :
  ‖PhyslibQuantumMechanics.ManyParticles.Fock.ket i‖ = 1
```
