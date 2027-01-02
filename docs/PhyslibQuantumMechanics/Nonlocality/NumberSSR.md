# Local particle-number superselection

Module `PhyslibQuantumMechanics.Nonlocality.NumberSSR`, source [`PhyslibQuantumMechanics/Nonlocality/NumberSSR.lean`](../../../PhyslibQuantumMechanics/Nonlocality/NumberSSR.lean).

A finite occupation basis may carry several labels with the same particle
number. Each binary POVM has two settings and respects the number operator
at its own station. The stations have no external phase reference.

* `commute_iff` permits arbitrary matrix elements within a number sector.
* `table_dephase` removes coherences between distinct *pairs* of local
  numbers without changing a single joint probability.
* `local_of_injective` (in `NumberLocal`) gives a local hidden variable when Alice has just
  one basis vector per occupied number, as for a single mode. Bob may
  have degeneracies. This covers mixed states and arbitrary superpositions
  of occupations with fixed total number.

The tensor factors are local modes. There is no particle labelling,
fixed-particle postselection or assumption of projective readout.

### `PhyslibQuantumMechanics.NumberSSR.number`

Number operator in an occupation basis, allowing degenerate eigenvalues.

```lean
def PhyslibQuantumMechanics.NumberSSR.number.{u_1} {ι : Type u_1} [DecidableEq ι] (n : ι → ℕ) :
  Matrix ι ι ℂ
```

Definition:

```lean
def number (n : ι → ℕ) : Matrix ι ι ℂ := diagonal (fun i => ↑(n i))
```

### `PhyslibQuantumMechanics.NumberSSR.commute_iff`

Superselection forbids exactly the matrix elements across different
local particle numbers.

```lean
theorem PhyslibQuantumMechanics.NumberSSR.commute_iff.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {n : ι → ℕ} {X : Matrix ι ι ℂ} :
  Commute (PhyslibQuantumMechanics.NumberSSR.number n) X ↔ ∀ (i j : ι), n i ≠ n j → X i j = 0
```

### `PhyslibQuantumMechanics.NumberSSR.Test`

Two binary POVMs with a common local number operator.

```lean
structure PhyslibQuantumMechanics.NumberSSR.Test.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (n : ι → ℕ) : Type u_1
```

Definition:

```lean
structure Test (n : ι → ℕ) where
  /-- Effect at setting x for answer a. -/
  effect : Bool → Bool → Matrix ι ι ℂ
  positive : ∀ x a, (effect x a).PosSemidef
  complete : ∀ x, ∑ a, effect x a = 1
  conserves : ∀ x a, Commute (number n) (effect x a)
```

### `PhyslibQuantumMechanics.NumberSSR.Test.constant`

A legal deterministic readout, useful for checking sharpness.

```lean
def PhyslibQuantumMechanics.NumberSSR.Test.constant.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (n : ι → ℕ) : PhyslibQuantumMechanics.NumberSSR.Test n
```

Definition:

```lean
def Test.constant (n : ι → ℕ) : Test n where
  effect _ a := if a then 0 else 1
  positive _ a := by cases a; exact .one; exact .zero
  complete _ := by simp
  conserves _ a := by cases a; exact .one_right _; exact .zero_right _
```

### `PhyslibQuantumMechanics.NumberSSR.Test.off_block`

```lean
theorem PhyslibQuantumMechanics.NumberSSR.Test.off_block.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {n : ι → ℕ} (A : PhyslibQuantumMechanics.NumberSSR.Test n) (x a : Bool) {i j : ι}
  (h : n i ≠ n j) : A.effect x a i j = 0
```

Hypotheses:

- `h : n i ≠ n j`

### `PhyslibQuantumMechanics.NumberSSR.table`

Joint probabilities of local readouts on a bipartite density matrix,
in Alice then Bob order.

```lean
def PhyslibQuantumMechanics.NumberSSR.table.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [Fintype κ] [DecidableEq ι] [DecidableEq κ] {n : ι → ℕ} {m : κ → ℕ} (ρ : Matrix (ι × κ) (ι × κ) ℂ)
  (A : PhyslibQuantumMechanics.NumberSSR.Test n) (B : PhyslibQuantumMechanics.NumberSSR.Test m) :
  PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def table (ρ : Matrix (ι × κ) (ι × κ) ℂ) (A : Test n) (B : Test m) : Fine.Table :=
  fun x y a b => (ρ * (A.effect x a ⊗ₖ B.effect y b)).trace.re
```

### `PhyslibQuantumMechanics.NumberSSR.dephase`

Discard coherence between distinct local occupation sectors.
Equal total particle number by itself does not preserve a matrix element.

```lean
def PhyslibQuantumMechanics.NumberSSR.dephase.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} (n : ι → ℕ)
  (m : κ → ℕ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) : Matrix (ι × κ) (ι × κ) ℂ
```

Definition:

```lean
def dephase (n : ι → ℕ) (m : κ → ℕ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    Matrix (ι × κ) (ι × κ) ℂ :=
  of fun i j => if n i.1 = n j.1 ∧ m i.2 = m j.2 then ρ i j else 0
```

### `PhyslibQuantumMechanics.NumberSSR.dephase_idempotent`

```lean
theorem PhyslibQuantumMechanics.NumberSSR.dephase_idempotent.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  (n : ι → ℕ) (m : κ → ℕ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
  PhyslibQuantumMechanics.NumberSSR.dephase n m (PhyslibQuantumMechanics.NumberSSR.dephase n m ρ) =
    PhyslibQuantumMechanics.NumberSSR.dephase n m ρ
```

### `PhyslibQuantumMechanics.NumberSSR.dephase_trace`

```lean
theorem PhyslibQuantumMechanics.NumberSSR.dephase_trace.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [Fintype κ] (n : ι → ℕ) (m : κ → ℕ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
  (PhyslibQuantumMechanics.NumberSSR.dephase n m ρ).trace = ρ.trace
```

### `PhyslibQuantumMechanics.NumberSSR.dephase_positive`

Dephasing preserves positivity by the Schur product theorem.

```lean
theorem PhyslibQuantumMechanics.NumberSSR.dephase_positive.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  {ρ : Matrix (ι × κ) (ι × κ) ℂ} (n : ι → ℕ) (m : κ → ℕ) (hρ : ρ.PosSemidef) :
  (PhyslibQuantumMechanics.NumberSSR.dephase n m ρ).PosSemidef
```

Hypotheses:

- `hρ : ρ.PosSemidef`

### `PhyslibQuantumMechanics.NumberSSR.table_dephase`

Equality of every cell, including biased marginals, for all pairs of
number-conserving local tests.

```lean
theorem PhyslibQuantumMechanics.NumberSSR.table_dephase.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [Fintype κ] [DecidableEq ι] [DecidableEq κ] {n : ι → ℕ} {m : κ → ℕ} (ρ : Matrix (ι × κ) (ι × κ) ℂ)
  (A : PhyslibQuantumMechanics.NumberSSR.Test n) (B : PhyslibQuantumMechanics.NumberSSR.Test m) :
  PhyslibQuantumMechanics.NumberSSR.table (PhyslibQuantumMechanics.NumberSSR.dephase n m ρ) A B =
    PhyslibQuantumMechanics.NumberSSR.table ρ A B
```

### `PhyslibQuantumMechanics.NumberSSR.constant_score`

The local bound is attained even on an arbitrary state by returning
the same bit at both stations and all settings.

```lean
theorem PhyslibQuantumMechanics.NumberSSR.constant_score.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {ρ : Matrix (ι × κ) (ι × κ) ℂ} (n : ι → ℕ)
  (m : κ → ℕ) (ht : ρ.trace = 1) :
  PhyslibQuantumMechanics.Fine.score
      (PhyslibQuantumMechanics.NumberSSR.table ρ (PhyslibQuantumMechanics.NumberSSR.Test.constant n)
        (PhyslibQuantumMechanics.NumberSSR.Test.constant m))
      false false =
    2
```

Hypotheses:

- `ht : ρ.trace = 1`

### `PhyslibQuantumMechanics.NumberSSR.trace_mul_nonneg`

Nonnegative Born weights, also for subnormalised states.

```lean
theorem PhyslibQuantumMechanics.NumberSSR.trace_mul_nonneg.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {X Y : Matrix ι ι ℂ} (hx : X.PosSemidef) (hy : Y.PosSemidef) : 0 ≤ (X * Y).trace.re
```

Hypotheses:

- `hx : X.PosSemidef`
- `hy : Y.PosSemidef`
