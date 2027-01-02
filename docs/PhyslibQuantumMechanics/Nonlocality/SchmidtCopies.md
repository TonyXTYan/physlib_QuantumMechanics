# Two coherent copies as a number reference for one another

Module `PhyslibQuantumMechanics.Nonlocality.SchmidtCopies`, source [`PhyslibQuantumMechanics/Nonlocality/SchmidtCopies.lean`](../../../PhyslibQuantumMechanics/Nonlocality/SchmidtCopies.lean).

Two copies occupy separate sets of modes. On each side the conserved
quantity is their sum. Swapping two different Schmidt labels leaves
both local totals unchanged. Testing just that pair suffices at any
Schmidt rank. This requires joint local control over both copies and
the pure tensor product before local number dephasing.

### `PhyslibQuantumMechanics.NumberSSR.Schmidt.twice`

Schmidt coefficients of the tensor square in local copy order.

```lean
def PhyslibQuantumMechanics.NumberSSR.Schmidt.twice.{u_1} {ι : Type u_1} (c : ι → ℝ) (p : ι × ι) : ℝ
```

Definition:

```lean
def twice (c : ι → ℝ) (p : ι × ι) := c p.1 * c p.2
```

### `PhyslibQuantumMechanics.NumberSSR.Schmidt.total`

The local number measured across both sets of modes.

```lean
def PhyslibQuantumMechanics.NumberSSR.Schmidt.total.{u_1} {ι : Type u_1} (n : ι → ℕ) (p : ι × ι) : ℕ
```

Definition:

```lean
def total (n : ι → ℕ) (p : ι × ι) := n p.1 + n p.2
```

### `PhyslibQuantumMechanics.NumberSSR.Schmidt.twice_unit`

```lean
theorem PhyslibQuantumMechanics.NumberSSR.Schmidt.twice_unit.{u_1} {ι : Type u_1} [Fintype ι] {c : ι → ℝ}
  (hc : ∑ r, c r ^ 2 = 1) : ∑ p, PhyslibQuantumMechanics.NumberSSR.Schmidt.twice c p ^ 2 = 1
```

Hypotheses:

- `hc : ∑ r, c r ^ 2 = 1`

### `PhyslibQuantumMechanics.NumberSSR.Schmidt.swap_iff`

```lean
theorem PhyslibQuantumMechanics.NumberSSR.Schmidt.swap_iff.{u_1} {ι : Type u_1} (c : ι → ℝ) (n m : ι → ℕ) :
  PhyslibQuantumMechanics.NumberSSR.Schmidt.accessible
      (PhyslibQuantumMechanics.NumberSSR.Schmidt.twice c)
      (PhyslibQuantumMechanics.NumberSSR.Schmidt.total n)
      (PhyslibQuantumMechanics.NumberSSR.Schmidt.total m) ↔
    ∃ i j, i ≠ j ∧ c i ≠ 0 ∧ c j ≠ 0
```

### `PhyslibQuantumMechanics.NumberSSR.Schmidt.two_copy_iff`

Two pure copies admit CHSH violation precisely at Schmidt rank at
least two, even if one copy has nondegenerate occupation labels.

```lean
theorem PhyslibQuantumMechanics.NumberSSR.Schmidt.two_copy_iff.{u_1} {ι : Type u_1} [DecidableEq ι]
  [Fintype ι] {c : ι → ℝ} (hc : ∑ r, c r ^ 2 = 1) (n m : ι → ℕ) :
  (∃ A B,
      2 <
        PhyslibQuantumMechanics.Fine.score
          (PhyslibQuantumMechanics.NumberSSR.table
            (PhyslibQuantumMechanics.NumberSSR.Schmidt.pure
              (PhyslibQuantumMechanics.NumberSSR.Schmidt.twice c))
            A B)
          false false) ↔
    ∃ i j, i ≠ j ∧ c i ≠ 0 ∧ c j ≠ 0
```

Hypotheses:

- `hc : ∑ r, c r ^ 2 = 1`

### `PhyslibQuantumMechanics.NumberSSR.Schmidt.swap_score`

With weights p and q on any two distinct Schmidt labels, their
swapped pair gives the all-trial score 2 + 4pq(√2 − 1).

```lean
theorem PhyslibQuantumMechanics.NumberSSR.Schmidt.swap_score.{u_1} {ι : Type u_1} [DecidableEq ι]
  [Fintype ι] {c : ι → ℝ} (hc : ∑ r, c r ^ 2 = 1) (n m : ι → ℕ) {i j : ι} (h : i ≠ j) (hi : c i ≠ 0)
  (hj : c j ≠ 0) :
  ∃ A B,
    PhyslibQuantumMechanics.Fine.score
        (PhyslibQuantumMechanics.NumberSSR.table
          (PhyslibQuantumMechanics.NumberSSR.Schmidt.pure
            (PhyslibQuantumMechanics.NumberSSR.Schmidt.twice c))
          A B)
        false false =
      2 + 4 * c i ^ 2 * c j ^ 2 * (√2 - 1)
```

Hypotheses:

- `hc : ∑ r, c r ^ 2 = 1`
- `h : i ≠ j`
- `hi : c i ≠ 0`
- `hj : c j ≠ 0`
