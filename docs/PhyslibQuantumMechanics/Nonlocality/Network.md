# Sharp visibility threshold for the swapping experiment

Module `PhyslibQuantumMechanics.Nonlocality.Network`, source [`PhyslibQuantumMechanics/Nonlocality/Network.lean`](../../../PhyslibQuantumMechanics/Nonlocality/Network.lean).

A bilocal witness violation rules out independent local sources. The
converse need not hold for arbitrary data. For this particular family we
can construct the matching model at *every* visibility up to one half.

Each source sends a mode and a random sign, independently. Mode zero
uses the sign as it stands. Mode one flips it at the second setting.
When the two modes agree, the middle station uses the product of the
two signs to bias the corresponding middle bit. When they disagree,
it reports two fair bits. This reproduces visibility `r/2` for a central
bias `r`.

Finally keep both source marginals and every station response unchanged,
but lock the two modes together. At full bias this local model reproduces
the entire pure quantum table. Thus the violation depends on source
independence, even when each source in isolation looks exactly right.

### `PhyslibQuantumMechanics.Network.Model.coupled`

Average the same three response laws against an arbitrary joint
source distribution, allowing dependence between the sources.

```lean
def PhyslibQuantumMechanics.Network.Model.coupled.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [Fintype κ] (M : PhyslibQuantumMechanics.Network.Model ι κ)
  (p : PhyslibQuantumMechanics.Network.Weights (ι × κ)) : PhyslibQuantumMechanics.Network.Table
```

Definition:

```lean
def Model.coupled {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Model ι κ) (p : Weights (ι × κ)) : Table := fun x z a b c =>
  p.mean fun ij => (M.alice x ij.1).mass a * (M.bob ij.1 ij.2).mass b *
    (M.charlie z ij.2).mass c
```

### `PhyslibQuantumMechanics.Network.Model.coupled_product`

Independent joint weights recover the original bilocal model.

```lean
theorem PhyslibQuantumMechanics.Network.Model.coupled_product.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [Fintype κ] (M : PhyslibQuantumMechanics.Network.Model ι κ)
  (p : PhyslibQuantumMechanics.Network.Weights (ι × κ))
  (h : ∀ (i : ι) (j : κ), p.mass (i, j) = M.left.mass i * M.right.mass j) : M.coupled p = M.table
```

Hypotheses:

- `h : ∀ (i : ι) (j : κ), p.mass (i, j) = M.left.mass i * M.right.mass j`

### `PhyslibQuantumMechanics.Network.Simulation.source`

A uniformly random mode and sign.

```lean
def PhyslibQuantumMechanics.Network.Simulation.source :
  PhyslibQuantumMechanics.Network.Weights PhyslibQuantumMechanics.Network.Bits
```

Definition:

```lean
def source : Weights Bits where
  mass _ := 1 / 4
  nonneg _ := by norm_num
  total := by norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]
```

### `PhyslibQuantumMechanics.Network.Simulation.phase`

Mode one flips the sign on the second setting.

```lean
def PhyslibQuantumMechanics.Network.Simulation.phase (m x : PhyslibQuantumMechanics.Network.Bit) : ℝ
```

Definition:

```lean
def phase (m x : Bit) : ℝ := if m = 0 then 1 else sign x
```

### `PhyslibQuantumMechanics.Network.Simulation.edge`

The mode controls whether to use the incoming sign or its opposite.

```lean
def PhyslibQuantumMechanics.Network.Simulation.edge (x : PhyslibQuantumMechanics.Network.Bit)
  (i : PhyslibQuantumMechanics.Network.Bits) :
  PhyslibQuantumMechanics.Network.Weights PhyslibQuantumMechanics.Network.Bit
```

Definition:

```lean
def edge (x : Bit) (i : Bits) : Weights Bit where
  mass a := (1 + sign a * sign i.2 * phase i.1 x) / 2
  nonneg a := by
    have h : |sign a * sign i.2 * phase i.1 x| = 1 := by
      simp only [abs_mul, abs_sign, phase]
      split <;> simp
    exact div_nonneg (by linarith only [(abs_le.mp h.le).1]) (by norm_num)
  total := by simp [Fin.sum_univ_two]; ring
```

### `PhyslibQuantumMechanics.Network.Simulation.centre`

The centre correlates bit `m` with the incoming signs with bias `r`.
The other bit is independent and fair.

```lean
def PhyslibQuantumMechanics.Network.Simulation.centre (r : ℝ) (hr : r ∈ Set.Icc 0 1)
  (m p q : PhyslibQuantumMechanics.Network.Bit) :
  PhyslibQuantumMechanics.Network.Weights PhyslibQuantumMechanics.Network.Bits
```

Definition:

```lean
def centre (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (m p q : Bit) : Weights Bits where
  mass b := (1 + r * sign p * sign q * sign (middle b m)) / 4
  nonneg b := by
    have h : |r * sign p * sign q * sign (middle b m)| ≤ 1 := by
      simp only [abs_mul, abs_sign, abs_of_nonneg hr.1, mul_one]
      exact hr.2
    exact div_nonneg (by linarith only [(abs_le.mp h).1]) (by norm_num)
  total := by
    fin_cases m <;> simp [middle, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring
```

### `PhyslibQuantumMechanics.Network.Simulation.independent`

The two independent sources each need only four hidden states.
The middle station uses the biased response exactly when the modes match.

```lean
def PhyslibQuantumMechanics.Network.Simulation.independent (r : ℝ) (hr : r ∈ Set.Icc 0 1) :
  PhyslibQuantumMechanics.Network.Model PhyslibQuantumMechanics.Network.Bits
    PhyslibQuantumMechanics.Network.Bits
```

Definition:

```lean
def independent (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) : Model Bits Bits where
  left := source
  right := source
  alice := edge
  charlie := edge
  bob i j := centre (strength r i.1 j.1) (strength_mem hr i.1 j.1) i.1 i.2 j.2
```

### `PhyslibQuantumMechanics.Network.Simulation.independent_table`

The model with independent sources exactly reproduces every one
of the sixteen cells, for each of the four setting pairs.

```lean
theorem PhyslibQuantumMechanics.Network.Simulation.independent_table (r : ℝ) (hr : r ∈ Set.Icc 0 1) :
  (PhyslibQuantumMechanics.Network.Simulation.independent r hr).table =
    PhyslibQuantumMechanics.Network.family (r / 2)
```

Hypotheses:

- `hr : r ∈ Set.Icc 0 1`

### `PhyslibQuantumMechanics.Network.Simulation.locked`

Keep each bit pair uniform but correlate the two mode bits perfectly.

```lean
def PhyslibQuantumMechanics.Network.Simulation.locked :
  PhyslibQuantumMechanics.Network.Weights
    (PhyslibQuantumMechanics.Network.Bits × PhyslibQuantumMechanics.Network.Bits)
```

Definition:

```lean
def locked : Weights (Bits × Bits) where
  mass ij := if ij.1.1 = ij.2.1 then 1 / 8 else 0
  nonneg ij := by split <;> norm_num
  total := by norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]
```

### `PhyslibQuantumMechanics.Network.Simulation.locked_marginals`

Both source marginals look just like those of the independent model.

```lean
theorem PhyslibQuantumMechanics.Network.Simulation.locked_marginals
  (i : PhyslibQuantumMechanics.Network.Bits) :
  ∑ j, PhyslibQuantumMechanics.Network.Simulation.locked.mass (i, j) =
      PhyslibQuantumMechanics.Network.Simulation.source.mass i ∧
    ∑ j, PhyslibQuantumMechanics.Network.Simulation.locked.mass (j, i) =
      PhyslibQuantumMechanics.Network.Simulation.source.mass i
```

### `PhyslibQuantumMechanics.Network.Simulation.locked_dependent`

A single two-source cell distinguishes the coupling from independence.

```lean
theorem PhyslibQuantumMechanics.Network.Simulation.locked_dependent :
  PhyslibQuantumMechanics.Network.Simulation.locked.mass ((0, 0), 1, 0) ≠
    PhyslibQuantumMechanics.Network.Simulation.source.mass (0, 0) *
      PhyslibQuantumMechanics.Network.Simulation.source.mass (1, 0)
```

### `PhyslibQuantumMechanics.Network.Simulation.locked_table`

With shared modes the very same local responses attain twice the visibility.

```lean
theorem PhyslibQuantumMechanics.Network.Simulation.locked_table (r : ℝ) (hr : r ∈ Set.Icc 0 1) :
  (PhyslibQuantumMechanics.Network.Simulation.independent r hr).coupled
      PhyslibQuantumMechanics.Network.Simulation.locked =
    PhyslibQuantumMechanics.Network.family r
```

Hypotheses:

- `hr : r ∈ Set.Icc 0 1`

### `PhyslibQuantumMechanics.Network.Simulation.locked_quantum`

With perfectly shared modes a local common-cause model simulates
the *full* quantum experiment, including all middle outcomes.

```lean
theorem PhyslibQuantumMechanics.Network.Simulation.locked_quantum :
  (PhyslibQuantumMechanics.Network.Simulation.independent 1 ⋯).coupled
      PhyslibQuantumMechanics.Network.Simulation.locked =
    PhyslibQuantumMechanics.Network.Swap.born
```

### `PhyslibQuantumMechanics.Network.Simulation.saturates`

At full central bias the finite independent model attains the bilocal bound.

```lean
theorem PhyslibQuantumMechanics.Network.Simulation.saturates :
  PhyslibQuantumMechanics.Network.witness
      (PhyslibQuantumMechanics.Network.Simulation.independent 1 ⋯).table =
    1
```

### `PhyslibQuantumMechanics.Network.family_bilocal_iff`

**Exact bilocality threshold.** This equivalence is specific to
the visibility family. The constructive direction uses four states per source.

```lean
theorem PhyslibQuantumMechanics.Network.family_bilocal_iff {v : ℝ} (h : 0 ≤ v) :
  PhyslibQuantumMechanics.Network.IsBilocal (PhyslibQuantumMechanics.Network.family v) ↔ v ≤ 1 / 2
```

Hypotheses:

- `h : 0 ≤ v`

### `PhyslibQuantumMechanics.Network.Swap.noisy_bilocal_iff`

Independent random replacement of the two edge outputs has an exact
product threshold. No trials or central outcomes are discarded.

```lean
theorem PhyslibQuantumMechanics.Network.Swap.noisy_bilocal_iff {r t : ℝ} (hr : r ∈ Set.Icc 0 1)
  (ht : t ∈ Set.Icc 0 1) :
  PhyslibQuantumMechanics.Network.IsBilocal
      (PhyslibQuantumMechanics.Network.noisy r t PhyslibQuantumMechanics.Network.Swap.born) ↔
    r * t ≤ 1 / 2
```

Hypotheses:

- `hr : r ∈ Set.Icc 0 1`
- `ht : t ∈ Set.Icc 0 1`

### `PhyslibQuantumMechanics.Network.Swap.noisy_sources_iff`

The same threshold holds for arbitrary measurable hidden spaces.
The noise model is local replacement by a fair bit, with probabilities
1 − r and 1 − t, independent across the edges.

```lean
theorem PhyslibQuantumMechanics.Network.Swap.noisy_sources_iff {r t : ℝ} (hr : r ∈ Set.Icc 0 1)
  (ht : t ∈ Set.Icc 0 1) :
  PhyslibQuantumMechanics.Network.HasSources
      (PhyslibQuantumMechanics.Network.noisy r t PhyslibQuantumMechanics.Network.Swap.born) ↔
    r * t ≤ 1 / 2
```

Hypotheses:

- `hr : r ∈ Set.Icc 0 1`
- `ht : t ∈ Set.Icc 0 1`

### `PhyslibQuantumMechanics.Network.Swap.no_sources`

With clean readout, every independent-source model of the stated form
is excluded, even on arbitrary probability spaces.

```lean
theorem PhyslibQuantumMechanics.Network.Swap.no_sources :
  ¬PhyslibQuantumMechanics.Network.HasSources PhyslibQuantumMechanics.Network.Swap.born
```
