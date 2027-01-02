# A free relativistic field of spin ½ on a lattice, and why it needs antiparticles

Module `PhyslibQuantumMechanics.QuantumFields.RelativisticSpinor`, source [`PhyslibQuantumMechanics/QuantumFields/RelativisticSpinor.lean`](../../../PhyslibQuantumMechanics/QuantumFields/RelativisticSpinor.lean).

## Overview

The relativistic equation for one particle of spin ½ has solutions of positive and of negative
energy. The field `ψ(x) = ∑ f_n(x) b_n + ∑ f_n(x) d_n†` removes a particle from each mode of
positive energy and adds an antiparticle to each mode of negative energy. A point of `X` holds a
place and a spin index.

This file shows what that choice does. No energy is negative any more. Fields at different places
anticommute, and measurements at different places commute. With the particles alone this fails.

## Key results

* `anticomm_adj`, `anticomm` : `{ψ(x), ψ†(y)} = ∑ f_n(x) f̄_n(y)` and `{ψ(x), ψ(y)} = 0`, whichever
  modes are called antiparticles.
* `observable_commute` : an observable made of two fields at one place commutes with one at another
  place, if that sum over modes vanishes between the two places.
* `energy_eq` : `∑ λ_n f†f = ∑ |λ_n| N_n + ∑_{λ_n < 0} λ_n`. Adding a particle or an antiparticle to
  the mode `n` costs `|λ_n|`.
* `lattice_local` : **for every one-particle Hamiltonian on a finite lattice, measurements at
  different places at the same time don't disturb each other.**
* `particles_not_local` : on two places, the modes of positive energy alone give a field whose
  anticommutator doesn't vanish between them.

## Hypotheses

The lattice is finite, and the one-particle Hamiltonian `h` is any Hermitian matrix on it, such as a
lattice form of the Dirac operator. That operator is not written down here. The results hold at
equal times. Other spacelike separations are not covered: on a lattice signals have small tails
outside the light cone.

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.lower`

What the field does to the mode `n`: it removes a particle if `P n` holds and adds an
antiparticle otherwise.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.lower.{u_1, u_2} {F : Type u_1} {E : Type u_2}
  [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E) (P : F → Prop) [DecidablePred P]
  (n : F) : Module.End ℂ E
```

Definition:

```lean
def lower (n : F) : Module.End ℂ E := if P n then M.ann n else M.cre n
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.raise`

The adjoint of `lower`.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.raise.{u_1, u_2} {F : Type u_1} {E : Type u_2}
  [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E) (P : F → Prop) [DecidablePred P]
  (n : F) : Module.End ℂ E
```

Definition:

```lean
def raise (n : F) : Module.End ℂ E := if P n then M.cre n else M.ann n
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.lower_raise`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.lower_raise.{u_1, u_2} {F : Type u_1}
  {E : Type u_2} [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E) (P : F → Prop) [DecidablePred P]
  (n k : F) :
  PhyslibQuantumMechanics.QuantumFields.Relativistic.lower M P n *
        PhyslibQuantumMechanics.QuantumFields.Relativistic.raise M P k +
      PhyslibQuantumMechanics.QuantumFields.Relativistic.raise M P k *
        PhyslibQuantumMechanics.QuantumFields.Relativistic.lower M P n =
    if n = k then 1 else 0
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.lower_lower`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.lower_lower.{u_1, u_2} {F : Type u_1}
  {E : Type u_2} [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E) (P : F → Prop) [DecidablePred P]
  (n k : F) :
  PhyslibQuantumMechanics.QuantumFields.Relativistic.lower M P n *
        PhyslibQuantumMechanics.QuantumFields.Relativistic.lower M P k +
      PhyslibQuantumMechanics.QuantumFields.Relativistic.lower M P k *
        PhyslibQuantumMechanics.QuantumFields.Relativistic.lower M P n =
    0
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.inner_raise`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.inner_raise.{u_1, u_2} {F : Type u_1}
  {E : Type u_2} [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E) (P : F → Prop) [DecidablePred P]
  (n : F) (a b : E) :
  inner ℂ ((PhyslibQuantumMechanics.QuantumFields.Relativistic.raise M P n) a) b =
    inner ℂ a ((PhyslibQuantumMechanics.QuantumFields.Relativistic.lower M P n) b)
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.spinor`

The field of spin ½.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.spinor.{u_1, u_2, u_3} {F : Type u_1}
  {E : Type u_2} {X : Type u_3} [DecidableEq F] [Fintype F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E)
  (P : F → Prop) [DecidablePred P] (f : F → X → ℂ) (x : X) : Module.End ℂ E
```

Definition:

```lean
def spinor (f : F → X → ℂ) (x : X) : Module.End ℂ E := ∑ n, f n x • lower M P n
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.spinorAdj`

Its adjoint.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.spinorAdj.{u_1, u_2, u_3} {F : Type u_1}
  {E : Type u_2} {X : Type u_3} [DecidableEq F] [Fintype F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E)
  (P : F → Prop) [DecidablePred P] (f : F → X → ℂ) (x : X) : Module.End ℂ E
```

Definition:

```lean
def spinorAdj (f : F → X → ℂ) (x : X) : Module.End ℂ E := ∑ n, conj (f n x) • raise M P n
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.inner_spinorAdj`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.inner_spinorAdj.{u_1, u_2, u_3} {F : Type u_1}
  {E : Type u_2} {X : Type u_3} [DecidableEq F] [Fintype F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E)
  (P : F → Prop) [DecidablePred P] (f : F → X → ℂ) (x : X) (a b : E) :
  inner ℂ ((PhyslibQuantumMechanics.QuantumFields.Relativistic.spinorAdj M P f x) a) b =
    inner ℂ a ((PhyslibQuantumMechanics.QuantumFields.Relativistic.spinor M P f x) b)
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.anticomm_adj`

**The anticommutator sums over particles and antiparticles alike.**

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.anticomm_adj.{u_1, u_2, u_3} {F : Type u_1}
  {E : Type u_2} {X : Type u_3} [DecidableEq F] [Fintype F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E)
  (P : F → Prop) [DecidablePred P] (f : F → X → ℂ) (x y : X) :
  PhyslibQuantumMechanics.QuantumFields.Relativistic.spinor M P f x *
        PhyslibQuantumMechanics.QuantumFields.Relativistic.spinorAdj M P f y +
      PhyslibQuantumMechanics.QuantumFields.Relativistic.spinorAdj M P f y *
        PhyslibQuantumMechanics.QuantumFields.Relativistic.spinor M P f x =
    PhyslibQuantumMechanics.QuantumFields.Relativistic.twoPoint f x y • 1
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.anticomm`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.anticomm.{u_1, u_2, u_3} {F : Type u_1}
  {E : Type u_2} {X : Type u_3} [DecidableEq F] [Fintype F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E)
  (P : F → Prop) [DecidablePred P] (f : F → X → ℂ) (x y : X) :
  PhyslibQuantumMechanics.QuantumFields.Relativistic.spinor M P f x *
        PhyslibQuantumMechanics.QuantumFields.Relativistic.spinor M P f y +
      PhyslibQuantumMechanics.QuantumFields.Relativistic.spinor M P f y *
        PhyslibQuantumMechanics.QuantumFields.Relativistic.spinor M P f x =
    0
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.anticomm_adj_adj`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.anticomm_adj_adj.{u_1, u_2, u_3} {F : Type u_1}
  {E : Type u_2} {X : Type u_3} [DecidableEq F] [Fintype F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E)
  (P : F → Prop) [DecidablePred P] (f : F → X → ℂ) (x y : X) :
  PhyslibQuantumMechanics.QuantumFields.Relativistic.spinorAdj M P f x *
        PhyslibQuantumMechanics.QuantumFields.Relativistic.spinorAdj M P f y +
      PhyslibQuantumMechanics.QuantumFields.Relativistic.spinorAdj M P f y *
        PhyslibQuantumMechanics.QuantumFields.Relativistic.spinorAdj M P f x =
    0
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.pair_commute`

Pairs of fields commute when the fields in them anticommute.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.pair_commute.{u_4} {R : Type u_4} [Ring R]
  {a b c d : R} (h1 : b * c + c * b = 0) (h2 : a * c + c * a = 0) (h3 : b * d + d * b = 0)
  (h4 : a * d + d * a = 0) : Commute (a * b) (c * d)
```

Hypotheses:

- `h1 : b * c + c * b = 0`
- `h2 : a * c + c * a = 0`
- `h3 : b * d + d * b = 0`
- `h4 : a * d + d * a = 0`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.observable`

An observable made of two fields at the place `x`, such as the charge or the spin there. `A`
acts on the spin index.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.observable.{u_1, u_2, u_4, u_5} {F : Type u_1}
  {E : Type u_2} [DecidableEq F] [Fintype F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E) (P : F → Prop) [DecidablePred P]
  {L : Type u_4} {S : Type u_5} [Fintype S] (f : F → L × S → ℂ) (A : S → S → ℂ) (x : L) :
  Module.End ℂ E
```

Definition:

```lean
def observable {L S : Type*} [Fintype S] (f : F → L × S → ℂ) (A : S → S → ℂ) (x : L) :
    Module.End ℂ E :=
  ∑ a, ∑ b, A a b • (spinorAdj M P f (x, a) * spinor M P f (x, b))
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.observable_commute`

**Measurements at two places commute** if the sum over modes vanishes between them.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.observable_commute.{u_1, u_2, u_4, u_5}
  {F : Type u_1} {E : Type u_2} [DecidableEq F] [Fintype F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E)
  (P : F → Prop) [DecidablePred P] {L : Type u_4} {S : Type u_5} [Fintype S] (f : F → L × S → ℂ)
  (A B : S → S → ℂ) {x y : L}
  (h :
    ∀ (a b : S), PhyslibQuantumMechanics.QuantumFields.Relativistic.twoPoint f (x, a) (y, b) = 0) :
  Commute (PhyslibQuantumMechanics.QuantumFields.Relativistic.observable M P f A x)
    (PhyslibQuantumMechanics.QuantumFields.Relativistic.observable M P f B y)
```

Hypotheses:

- `h : ∀ (a b : S), PhyslibQuantumMechanics.QuantumFields.Relativistic.twoPoint f (x, a) (y, b) = 0`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.energy_eq`

**No particle or antiparticle has a negative energy.** What is left is a number, the
energy of the filled modes of negative energy.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.energy_eq.{u_1, u_2} {F : Type u_1}
  {E : Type u_2} [DecidableEq F] [Fintype F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E) (l : F → ℝ) :
  ∑ n,
      ↑(l n) •
        (PhyslibQuantumMechanics.QuantumFields.Relativistic.raise M (fun n => 0 < l n) n *
          PhyslibQuantumMechanics.QuantumFields.Relativistic.lower M (fun n => 0 < l n) n) =
    ∑ n, ↑|l n| • (M.cre n * M.ann n) + (∑ n with ¬0 < l n, ↑(l n)) • 1
```

### Any one-particle Hamiltonian on a lattice

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.latticeModes`

The modes of a one-particle Hamiltonian: its eigenvectors.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.latticeModes.{u_4, u_5} {L : Type u_4}
  {S : Type u_5} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
  {h : Matrix (L × S) (L × S) ℂ} (hh : h.IsHermitian) (n x : L × S) : ℂ
```

Definition:

```lean
def latticeModes {h : Matrix (L × S) (L × S) ℂ} (hh : h.IsHermitian) (n x : L × S) : ℂ :=
  (hh.eigenvectorUnitary : Matrix (L × S) (L × S) ℂ) x n
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.twoPoint_latticeModes`

All modes together resolve every point of the lattice.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.twoPoint_latticeModes.{u_4, u_5} {L : Type u_4}
  {S : Type u_5} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
  {h : Matrix (L × S) (L × S) ℂ} (hh : h.IsHermitian) (x y : L × S) :
  PhyslibQuantumMechanics.QuantumFields.Relativistic.twoPoint
      (PhyslibQuantumMechanics.QuantumFields.Relativistic.latticeModes hh) x y =
    if x = y then 1 else 0
```

Hypotheses:

- `hh : h.IsHermitian`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.lattice_local`

**Measurements at different places at the same time don't disturb each other**, for every
one-particle Hamiltonian on the lattice. The modes of positive energy are the particles.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.lattice_local.{u_2, u_4, u_5} {E : Type u_2}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {L : Type u_4} {S : Type u_5} [Fintype L]
  [DecidableEq L] [Fintype S] [DecidableEq S] {h : Matrix (L × S) (L × S) ℂ} (hh : h.IsHermitian)
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes (L × S) E) (A B : S → S → ℂ) {x y : L}
  (hxy : x ≠ y) :
  Commute
    (PhyslibQuantumMechanics.QuantumFields.Relativistic.observable M (fun n => 0 < hh.eigenvalues n)
      (PhyslibQuantumMechanics.QuantumFields.Relativistic.latticeModes hh) A x)
    (PhyslibQuantumMechanics.QuantumFields.Relativistic.observable M (fun n => 0 < hh.eigenvalues n)
      (PhyslibQuantumMechanics.QuantumFields.Relativistic.latticeModes hh) B y)
```

Hypotheses:

- `hh : h.IsHermitian`
- `hxy : x ≠ y`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.particles_not_local`

**Particles alone are not local.** Take two places and the two modes `(1, 1)/√2` and
`(1, -1)/√2`. Both together have no anticommutator between the places. The first alone has `1/2`.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.particles_not_local :
  have f := fun n x => ↑(√2)⁻¹ * if (n && x) = true then -1 else 1;
  PhyslibQuantumMechanics.QuantumFields.Relativistic.twoPoint f false true = 0 ∧
    PhyslibQuantumMechanics.QuantumFields.Relativistic.twoPoint (fun x => f false) false true =
      1 / 2
```
