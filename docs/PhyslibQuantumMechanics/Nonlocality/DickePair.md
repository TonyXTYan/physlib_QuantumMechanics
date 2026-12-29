# Two-spin states of a symmetric preparation

Module `PhyslibQuantumMechanics.Nonlocality.DickePair`, source [`PhyslibQuantumMechanics/Nonlocality/DickePair.lean`](../../../PhyslibQuantumMechanics/Nonlocality/DickePair.lean).

An amplitude for each computational string depends only on the number
of down spins. Singling out any ordered pair leaves the same two-spin
density matrix. The trace over the other spins is a single binomial sum.
In particular the ten-spin example below needs nine terms per entry.

### `PhyslibQuantumMechanics.Dicke.Bits`

```lean
abbrev PhyslibQuantumMechanics.Dicke.Bits (n : ℕ) : Type
```

Definition:

```lean
abbrev Bits (n : ℕ) := Fin n → Fin 2
```

### `PhyslibQuantumMechanics.Dicke.weight`

Number of down spins.

```lean
def PhyslibQuantumMechanics.Dicke.weight.{u_1} {ι : Type u_1} [Fintype ι] (x : ι → Fin 2) : ℕ
```

Definition:

```lean
def weight {ι : Type*} [Fintype ι] (x : ι → Fin 2) := ∑ i, (x i).val
```

### `PhyslibQuantumMechanics.Dicke.sum_weight`

```lean
theorem PhyslibQuantumMechanics.Dicke.sum_weight.{u_1} {R : Type u_1} [AddCommMonoid R] (n : ℕ)
  (f : ℕ → R) :
  ∑ x, f (PhyslibQuantumMechanics.Dicke.weight x) = ∑ k ∈ Finset.range (n + 1), n.choose k • f k
```

### `PhyslibQuantumMechanics.Dicke.Sites`

Two distinguished sites followed by n spectator sites.

```lean
abbrev PhyslibQuantumMechanics.Dicke.Sites (n : ℕ) : Type
```

Definition:

```lean
abbrev Sites (n : ℕ) := Option (Option (Fin n))
```

### `PhyslibQuantumMechanics.Dicke.size`

```lean
theorem PhyslibQuantumMechanics.Dicke.size (n : ℕ) :
  Fintype.card (PhyslibQuantumMechanics.Dicke.Sites n) = n + 2
```

### `PhyslibQuantumMechanics.Dicke.choose_pair`

Assign the first two positions to any two distinct labelled sites.

```lean
theorem PhyslibQuantumMechanics.Dicke.choose_pair {n : ℕ} (i j : PhyslibQuantumMechanics.Dicke.Sites n)
  (h : i ≠ j) : ∃ e, e none = i ∧ e (some none) = j
```

Hypotheses:

- `h : i ≠ j`

### `PhyslibQuantumMechanics.Dicke.down`

```lean
def PhyslibQuantumMechanics.Dicke.down (p : PhyslibQuantumMechanics.TwoQubit.Pair) : ℕ
```

Definition:

```lean
def down (p : Pair) : ℕ := p.1.val + p.2.val
```

### `PhyslibQuantumMechanics.Dicke.amplitudes`

Rows are the selected pair and columns the remaining string.
The permutation e places the selected sites first.

```lean
def PhyslibQuantumMechanics.Dicke.amplitudes {n : ℕ}
  (e : Equiv.Perm (PhyslibQuantumMechanics.Dicke.Sites n)) (f : ℕ → ℂ) :
  Matrix PhyslibQuantumMechanics.TwoQubit.Pair (PhyslibQuantumMechanics.Dicke.Bits n) ℂ
```

Definition:

```lean
def amplitudes (e : Equiv.Perm (Sites n)) (f : ℕ → ℂ) : Matrix Pair (Bits n) ℂ :=
  of fun p r => f (weight (pack (p,r) ∘ e.symm))
```

### `PhyslibQuantumMechanics.Dicke.amplitudes_eq`

```lean
theorem PhyslibQuantumMechanics.Dicke.amplitudes_eq {n : ℕ}
  (e : Equiv.Perm (PhyslibQuantumMechanics.Dicke.Sites n)) (f : ℕ → ℂ)
  (p : PhyslibQuantumMechanics.TwoQubit.Pair) (r : PhyslibQuantumMechanics.Dicke.Bits n) :
  PhyslibQuantumMechanics.Dicke.amplitudes e f p r =
    f (PhyslibQuantumMechanics.Dicke.down p + PhyslibQuantumMechanics.Dicke.weight r)
```

### `PhyslibQuantumMechanics.Dicke.marginal`

Unnormalised partial trace in the computational basis.

```lean
def PhyslibQuantumMechanics.Dicke.marginal (n : ℕ) (f : ℕ → ℂ) : PhyslibQuantumMechanics.TwoQubit.PairOp
```

Definition:

```lean
def marginal (n : ℕ) (f : ℕ → ℂ) : PairOp :=
  of fun p q => ∑ k ∈ range (n+1),
    n.choose k • (f (down p + k) * star (f (down q + k)))
```

### `PhyslibQuantumMechanics.Dicke.partial_trace`

```lean
theorem PhyslibQuantumMechanics.Dicke.partial_trace {n : ℕ}
  (e : Equiv.Perm (PhyslibQuantumMechanics.Dicke.Sites n)) (f : ℕ → ℂ) :
  PhyslibQuantumMechanics.Dicke.amplitudes e f *
      (PhyslibQuantumMechanics.Dicke.amplitudes e f).conjTranspose =
    PhyslibQuantumMechanics.Dicke.marginal n f
```

### `PhyslibQuantumMechanics.Dicke.positive`

```lean
theorem PhyslibQuantumMechanics.Dicke.positive (n : ℕ) (f : ℕ → ℂ) :
  Matrix.PosSemidef (PhyslibQuantumMechanics.Dicke.marginal n f)
```

### `PhyslibQuantumMechanics.Dicke.norm_sum`

The trace fixes the normalisation on the full spin space.

```lean
theorem PhyslibQuantumMechanics.Dicke.norm_sum (n : ℕ) (f : ℕ → ℂ) :
  ∑ x, Complex.normSq (f (PhyslibQuantumMechanics.Dicke.weight x)) =
    (Matrix.trace (PhyslibQuantumMechanics.Dicke.marginal n f)).re
```
