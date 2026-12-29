# Born probabilities with local number sectors

Module `PhyslibQuantumMechanics.Nonlocality.NumberTable`, source [`PhyslibQuantumMechanics/Nonlocality/NumberTable.lean`](../../../PhyslibQuantumMechanics/Nonlocality/NumberTable.lean).

The binary POVMs need only be positive and complete for normalisation
and no signalling. Number conservation then makes every joint probability
a sum of contributions from the pairs of local occupations. Each sector
retains its original weight, including sectors of weight zero.

### `PhyslibQuantumMechanics.NumberSSR.marginal_left`

```lean
theorem PhyslibQuantumMechanics.NumberSSR.marginal_left.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [Fintype κ] [DecidableEq ι] [DecidableEq κ] {n : ι → ℕ} {m : κ → ℕ} (ρ : Matrix (ι × κ) (ι × κ) ℂ)
  (A : PhyslibQuantumMechanics.NumberSSR.Test n) (B : PhyslibQuantumMechanics.NumberSSR.Test m)
  (x y a : Bool) :
  ∑ b, PhyslibQuantumMechanics.NumberSSR.table ρ A B x y a b =
    (ρ * Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (A.effect x a) 1).trace.re
```

### `PhyslibQuantumMechanics.NumberSSR.marginal_right`

```lean
theorem PhyslibQuantumMechanics.NumberSSR.marginal_right.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {n : ι → ℕ} {m : κ → ℕ}
  (ρ : Matrix (ι × κ) (ι × κ) ℂ) (A : PhyslibQuantumMechanics.NumberSSR.Test n)
  (B : PhyslibQuantumMechanics.NumberSSR.Test m) (x y b : Bool) :
  ∑ a, PhyslibQuantumMechanics.NumberSSR.table ρ A B x y a b =
    (ρ * Matrix.kroneckerMap (fun x1 x2 => x1 * x2) 1 (B.effect y b)).trace.re
```

### `PhyslibQuantumMechanics.NumberSSR.table_noSignalling`

No dependence on the distant setting, before or after local dephasing.

```lean
theorem PhyslibQuantumMechanics.NumberSSR.table_noSignalling.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {n : ι → ℕ} {m : κ → ℕ}
  (ρ : Matrix (ι × κ) (ι × κ) ℂ) (A : PhyslibQuantumMechanics.NumberSSR.Test n)
  (B : PhyslibQuantumMechanics.NumberSSR.Test m) :
  PhyslibQuantumMechanics.Fine.NoSignalling (PhyslibQuantumMechanics.NumberSSR.table ρ A B)
```

### `PhyslibQuantumMechanics.NumberSSR.table_valid`

Nonnegative, normalised outcome probabilities for each setting pair.

```lean
theorem PhyslibQuantumMechanics.NumberSSR.table_valid.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [Fintype κ] [DecidableEq ι] [DecidableEq κ] {n : ι → ℕ} {m : κ → ℕ} {ρ : Matrix (ι × κ) (ι × κ) ℂ}
  (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (A : PhyslibQuantumMechanics.NumberSSR.Test n)
  (B : PhyslibQuantumMechanics.NumberSSR.Test m) :
  PhyslibQuantumMechanics.Fine.Valid (PhyslibQuantumMechanics.NumberSSR.table ρ A B)
```

Hypotheses:

- `hρ : ρ.PosSemidef`
- `ht : ρ.trace = 1`

### `PhyslibQuantumMechanics.NumberSSR.sectors`

Joint number sectors represented by the chosen finite bases.

```lean
def PhyslibQuantumMechanics.NumberSSR.sectors.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [Fintype κ] (n : ι → ℕ) (m : κ → ℕ) : Finset (ℕ × ℕ)
```

Definition:

```lean
def sectors (n : ι → ℕ) (m : κ → ℕ) : Finset (ℕ × ℕ) :=
  Finset.univ.image (Prod.map n m)
```

### `PhyslibQuantumMechanics.NumberSSR.sector`

The subnormalised matrix on one sector, extended by zero elsewhere.

```lean
def PhyslibQuantumMechanics.NumberSSR.sector.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} (n : ι → ℕ)
  (m : κ → ℕ) (c : ℕ × ℕ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) : Matrix (ι × κ) (ι × κ) ℂ
```

Definition:

```lean
def sector (n : ι → ℕ) (m : κ → ℕ) (c : ℕ × ℕ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    Matrix (ι × κ) (ι × κ) ℂ :=
  of fun i j => if Prod.map n m i = c ∧ Prod.map n m j = c then ρ i j else 0
```

### `PhyslibQuantumMechanics.NumberSSR.sum_sectors`

```lean
theorem PhyslibQuantumMechanics.NumberSSR.sum_sectors.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [Fintype κ] (n : ι → ℕ) (m : κ → ℕ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
  ∑ c ∈ PhyslibQuantumMechanics.NumberSSR.sectors n m,
      PhyslibQuantumMechanics.NumberSSR.sector n m c ρ =
    PhyslibQuantumMechanics.NumberSSR.dephase n m ρ
```

### `PhyslibQuantumMechanics.NumberSSR.table_sectors`

Full table as an unconditional sum over number sectors.

```lean
theorem PhyslibQuantumMechanics.NumberSSR.table_sectors.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [Fintype κ] [DecidableEq ι] [DecidableEq κ] {n : ι → ℕ} {m : κ → ℕ} (ρ : Matrix (ι × κ) (ι × κ) ℂ)
  (A : PhyslibQuantumMechanics.NumberSSR.Test n) (B : PhyslibQuantumMechanics.NumberSSR.Test m) :
  PhyslibQuantumMechanics.NumberSSR.table ρ A B =
    ∑ c ∈ PhyslibQuantumMechanics.NumberSSR.sectors n m,
      PhyslibQuantumMechanics.NumberSSR.table (PhyslibQuantumMechanics.NumberSSR.sector n m c ρ) A B
```
