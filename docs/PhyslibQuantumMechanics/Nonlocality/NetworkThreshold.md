# Exact dependence cost of the full swapping table

Module `PhyslibQuantumMechanics.Nonlocality.NetworkThreshold`, source [`PhyslibQuantumMechanics/Nonlocality/NetworkThreshold.lean`](../../../PhyslibQuantumMechanics/Nonlocality/NetworkThreshold.lean).

With probability t the two sources share their mode bit. Otherwise
they choose modes independently. The two signs are always independent.
The resulting dependence is t/2 and both source marginals stay uniform.

For the symmetric swapping table of visibility v in [0,1], the minimum
total variation from independence among finite local source models is
max(0, v − 1/2). This statement uses all middle outcomes, without
conditioning on a herald or applying feedforward.

### `PhyslibQuantumMechanics.Network.Within`

A finite common-source simulation within d of the product of its
source marginals. The stations use local stochastic responses.

```lean
def PhyslibQuantumMechanics.Network.Within (d : ℝ) (P : PhyslibQuantumMechanics.Network.Table) : Prop
```

Definition:

```lean
def Within (d : ℝ) (P : Table) : Prop :=
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (M : Model ι κ)
    (p : Weights (ι × κ)), M.Marginals p ∧ M.dependence p ≤ d ∧ M.coupled p = P
```

### `PhyslibQuantumMechanics.Network.IsBilocal.within`

```lean
theorem PhyslibQuantumMechanics.Network.IsBilocal.within {d : ℝ} (hd : 0 ≤ d)
  {P : PhyslibQuantumMechanics.Network.Table} (h : PhyslibQuantumMechanics.Network.IsBilocal P) :
  PhyslibQuantumMechanics.Network.Within d P
```

Hypotheses:

- `hd : 0 ≤ d`
- `h : PhyslibQuantumMechanics.Network.IsBilocal P`

### `PhyslibQuantumMechanics.Network.Within.bound`

Necessary dependence for any complete table.

```lean
theorem PhyslibQuantumMechanics.Network.Within.bound {P : PhyslibQuantumMechanics.Network.Table} {d : ℝ}
  (h : PhyslibQuantumMechanics.Network.Within d P) :
  2 * min |PhyslibQuantumMechanics.Network.score P 0| |PhyslibQuantumMechanics.Network.score P 1| ≤
    1 / 2 + d
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Network.Within d P`

### `PhyslibQuantumMechanics.Network.Simulation.stations`

Full central bias with the response laws of the independent model.

```lean
def PhyslibQuantumMechanics.Network.Simulation.stations :
  PhyslibQuantumMechanics.Network.Model PhyslibQuantumMechanics.Network.Bits
    PhyslibQuantumMechanics.Network.Bits
```

Definition:

```lean
def stations := independent 1 ⟨zero_le_one, le_rfl⟩
```

### `PhyslibQuantumMechanics.Network.Simulation.partialLock`

Lock just the modes with probability t.

```lean
def PhyslibQuantumMechanics.Network.Simulation.partialLock (t : ↑(Set.Icc 0 1)) :
  PhyslibQuantumMechanics.Network.Weights
    (PhyslibQuantumMechanics.Network.Bits × PhyslibQuantumMechanics.Network.Bits)
```

Definition:

```lean
def partialLock : Weights (Bits × Bits) where
  mass ij := (1-t.val) * (source.product source).mass ij + t.val * locked.mass ij
  nonneg ij := add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2)
    ((source.product source).nonneg _)) (mul_nonneg t.property.1 (locked.nonneg _))
  total := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, total, total]; ring
```

### `PhyslibQuantumMechanics.Network.Simulation.partial_marginals`

Both individual source distributions are unchanged.

```lean
theorem PhyslibQuantumMechanics.Network.Simulation.partial_marginals (t : ↑(Set.Icc 0 1)) :
  PhyslibQuantumMechanics.Network.Simulation.stations.Marginals
    (PhyslibQuantumMechanics.Network.Simulation.partialLock t)
```

### `PhyslibQuantumMechanics.Network.Simulation.partial_cost`

Each of the sixteen hidden cells has absolute deviation t/16.

```lean
theorem PhyslibQuantumMechanics.Network.Simulation.partial_cost (t : ↑(Set.Icc 0 1)) :
  PhyslibQuantumMechanics.Network.Simulation.stations.dependence
      (PhyslibQuantumMechanics.Network.Simulation.partialLock t) =
    ↑t / 2
```

### `PhyslibQuantumMechanics.Network.Simulation.partial_table`

The mixture simulates every cell, not only the witness value.

```lean
theorem PhyslibQuantumMechanics.Network.Simulation.partial_table (t : ↑(Set.Icc 0 1)) :
  PhyslibQuantumMechanics.Network.Simulation.stations.coupled
      (PhyslibQuantumMechanics.Network.Simulation.partialLock t) =
    PhyslibQuantumMechanics.Network.family ((1 + ↑t) / 2)
```

### `PhyslibQuantumMechanics.Network.within_family`

A simulation with at most d dependence exists exactly up to
visibility 1/2 + d, for this family and finite hidden spaces.

```lean
theorem PhyslibQuantumMechanics.Network.within_family {v d : ℝ} (hv : v ∈ Set.Icc 0 1) (hd : 0 ≤ d) :
  PhyslibQuantumMechanics.Network.Within d (PhyslibQuantumMechanics.Network.family v) ↔
    v ≤ 1 / 2 + d
```

Hypotheses:

- `hv : v ∈ Set.Icc 0 1`
- `hd : 0 ≤ d`

### `PhyslibQuantumMechanics.Network.minimum_dependence`

Least amount of dependence needed to explain all output probabilities.

```lean
theorem PhyslibQuantumMechanics.Network.minimum_dependence {v : ℝ} (hv : v ∈ Set.Icc 0 1) :
  IsLeast
    {d |
      0 ≤ d ∧ PhyslibQuantumMechanics.Network.Within d (PhyslibQuantumMechanics.Network.family v)}
    (max 0 (v - 1 / 2))
```

Hypotheses:

- `hv : v ∈ Set.Icc 0 1`

### `PhyslibQuantumMechanics.Network.Swap.coupled_iff`

Separate random-replacement channels on the two edge outputs.

```lean
theorem PhyslibQuantumMechanics.Network.Swap.coupled_iff {r t d : ℝ} (hr : r ∈ Set.Icc 0 1)
  (ht : t ∈ Set.Icc 0 1) (hd : 0 ≤ d) :
  PhyslibQuantumMechanics.Network.Within d
      (PhyslibQuantumMechanics.Network.noisy r t PhyslibQuantumMechanics.Network.Swap.born) ↔
    r * t ≤ 1 / 2 + d
```

Hypotheses:

- `hr : r ∈ Set.Icc 0 1`
- `ht : t ∈ Set.Icc 0 1`
- `hd : 0 ≤ d`
