# When a local particle number supplies a hidden variable

Module `PhyslibQuantumMechanics.Nonlocality.NumberLocal`, source [`PhyslibQuantumMechanics/Nonlocality/NumberLocal.lean`](../../../PhyslibQuantumMechanics/Nonlocality/NumberLocal.lean).

If Alice's basis label is classical after local dephasing, its distribution
is independent of both settings. Alice's response is the diagonal of her
effect. Bob's response is the Born rule in his conditional state, which
may retain arbitrary coherence. Zero-probability labels can be assigned
any normalised response.

This gives a local plan even for mixed states and degenerate number sectors
at Bob. With one mode at Alice it applies in particular to every
superposition ∑ cₖ |k,N−k⟩ and every mixture of these states.

### `PhyslibQuantumMechanics.NumberSSR.block`

Bob's subnormalised state at Alice's basis label i.

```lean
def PhyslibQuantumMechanics.NumberSSR.block.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  (ρ : Matrix (ι × κ) (ι × κ) ℂ) (i : ι) : Matrix κ κ ℂ
```

Definition:

```lean
def block (ρ : Matrix (ι × κ) (ι × κ) ℂ) (i : ι) : Matrix κ κ ℂ :=
  ρ.submatrix (Prod.mk i) (Prod.mk i)
```

### `PhyslibQuantumMechanics.NumberSSR.sum_block_trace`

```lean
theorem PhyslibQuantumMechanics.NumberSSR.sum_block_trace.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [Fintype κ] (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
  ∑ i, (PhyslibQuantumMechanics.NumberSSR.block ρ i).trace.re = ρ.trace.re
```

### `PhyslibQuantumMechanics.NumberSSR.table_of_classical_left`

Explicit decomposition into Alice's diagonal response and Bob's
subnormalised conditional probabilities.

```lean
theorem PhyslibQuantumMechanics.NumberSSR.table_of_classical_left.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {n : ι → ℕ} {m : κ → ℕ}
  {ρ : Matrix (ι × κ) (ι × κ) ℂ} (A : PhyslibQuantumMechanics.NumberSSR.Test n)
  (B : PhyslibQuantumMechanics.NumberSSR.Test m) (hc : ∀ (i j : ι × κ), i.1 ≠ j.1 → ρ i j = 0)
  (x y a b : Bool) :
  PhyslibQuantumMechanics.NumberSSR.table ρ A B x y a b =
    ∑ i,
      (A.effect x a i i).re * (PhyslibQuantumMechanics.NumberSSR.block ρ i * B.effect y b).trace.re
```

Hypotheses:

- `hc : ∀ (i j : ι × κ), i.1 ≠ j.1 → ρ i j = 0`

### `PhyslibQuantumMechanics.NumberSSR.local_of_dephase_classical_left`

A classical label on Alice's side after local dephasing suffices
for locality. Bob's conditional state need not be diagonal.

```lean
theorem PhyslibQuantumMechanics.NumberSSR.local_of_dephase_classical_left.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {n : ι → ℕ} {m : κ → ℕ}
  {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
  (A : PhyslibQuantumMechanics.NumberSSR.Test n) (B : PhyslibQuantumMechanics.NumberSSR.Test m)
  (hc : ∀ (i j : ι × κ), i.1 ≠ j.1 → PhyslibQuantumMechanics.NumberSSR.dephase n m ρ i j = 0) :
  PhyslibQuantumMechanics.NumberSSR.table ρ A B ∈ PhyslibQuantumMechanics.Fine.localPolytope
```

Hypotheses:

- `hρ : ρ.PosSemidef`
- `ht : ρ.trace = 1`
- `hc : ∀ (i j : ι × κ), i.1 ≠ j.1 → PhyslibQuantumMechanics.NumberSSR.dephase n m ρ i j = 0`

### `PhyslibQuantumMechanics.NumberSSR.local_of_dephase_diagonal`

Locality when every coherence between distinct joint basis states is
removed by the superselection rule.

```lean
theorem PhyslibQuantumMechanics.NumberSSR.local_of_dephase_diagonal.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {n : ι → ℕ} {m : κ → ℕ}
  {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
  (A : PhyslibQuantumMechanics.NumberSSR.Test n) (B : PhyslibQuantumMechanics.NumberSSR.Test m)
  (hd : ∀ (i j : ι × κ), i ≠ j → PhyslibQuantumMechanics.NumberSSR.dephase n m ρ i j = 0) :
  PhyslibQuantumMechanics.NumberSSR.table ρ A B ∈ PhyslibQuantumMechanics.Fine.localPolytope
```

Hypotheses:

- `hρ : ρ.PosSemidef`
- `ht : ρ.trace = 1`
- `hd : ∀ (i j : ι × κ), i ≠ j → PhyslibQuantumMechanics.NumberSSR.dephase n m ρ i j = 0`

### `PhyslibQuantumMechanics.NumberSSR.local_of_injective`

A single mode at Alice suffices for locality. No hypothesis is needed on
total number, purity or Bob's number degeneracy.

```lean
theorem PhyslibQuantumMechanics.NumberSSR.local_of_injective.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {n : ι → ℕ} {m : κ → ℕ}
  {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
  (A : PhyslibQuantumMechanics.NumberSSR.Test n) (B : PhyslibQuantumMechanics.NumberSSR.Test m)
  (hn : Function.Injective n) :
  PhyslibQuantumMechanics.NumberSSR.table ρ A B ∈ PhyslibQuantumMechanics.Fine.localPolytope
```

Hypotheses:

- `hρ : ρ.PosSemidef`
- `ht : ρ.trace = 1`
- `hn : Function.Injective n`

### `PhyslibQuantumMechanics.NumberSSR.maximum`

Exact maximum over all such binary POVMs, including deterministic ones.

```lean
theorem PhyslibQuantumMechanics.NumberSSR.maximum.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [Fintype κ] [DecidableEq ι] [DecidableEq κ] {n : ι → ℕ} {ρ : Matrix (ι × κ) (ι × κ) ℂ}
  (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (hn : Function.Injective n) (m : κ → ℕ) :
  IsGreatest
    {s |
      ∃ A B,
        s =
          |PhyslibQuantumMechanics.Fine.score (PhyslibQuantumMechanics.NumberSSR.table ρ A B) false
              false|}
    2
```

Hypotheses:

- `hρ : ρ.PosSemidef`
- `ht : ρ.trace = 1`
- `hn : Function.Injective n`
