# A symmetric state of ten spins

Module `PhyslibQuantumMechanics.Nonlocality.DickeTen`, source [`PhyslibQuantumMechanics/Nonlocality/DickeTen.lean`](../../../PhyslibQuantumMechanics/Nonlocality/DickeTen.lean).

Assign amplitude 1, 3, 1 per computational string in the sectors with
four, five and six down spins respectively, before normalisation. The
coefficients refer to individual strings, so a Dicke basis expansion
absorbs the square roots of the binomial multiplicities. The reduced
pair has a local model for every choice of two spin axes at each site.

### `PhyslibQuantumMechanics.Dicke.profile`

The unnormalised amplitude per string.

```lean
def PhyslibQuantumMechanics.Dicke.profile (k : ℕ) : ℂ
```

Definition:

```lean
def profile (k : ℕ) : ℂ := if k = 5 then 3 else if k = 4 ∨ k = 6 then 1 else 0
```

### `PhyslibQuantumMechanics.Dicke.ten`

```lean
def PhyslibQuantumMechanics.Dicke.ten (k : ℕ) : ℂ
```

Definition:

```lean
def ten (k : ℕ) : ℂ := ((√2688 : ℝ) : ℂ)⁻¹ * profile k
```

### `PhyslibQuantumMechanics.Dicke.ten_marginal`

```lean
theorem PhyslibQuantumMechanics.Dicke.ten_marginal :
  PhyslibQuantumMechanics.Dicke.marginal 8 PhyslibQuantumMechanics.Dicke.ten =
    (1 / 2688) • PhyslibQuantumMechanics.Dicke.marginal 8 PhyslibQuantumMechanics.Dicke.profile
```

### `PhyslibQuantumMechanics.Dicke.entry`

Two-spin matrix in order 00, 01, 10, 11, before dividing by 192.

```lean
def PhyslibQuantumMechanics.Dicke.entry (i j : ℕ) : ℂ
```

Definition:

```lean
def entry (i j : ℕ) : ℂ :=
  if i = 1 ∧ j = 1 then 53 else if i = j then 43 else if i = 1 ∨ j = 1 then 27 else 5
```

### `PhyslibQuantumMechanics.Dicke.ten_entry`

```lean
theorem PhyslibQuantumMechanics.Dicke.ten_entry (p q : PhyslibQuantumMechanics.TwoQubit.Pair) :
  PhyslibQuantumMechanics.Dicke.marginal 8 PhyslibQuantumMechanics.Dicke.ten p q =
    PhyslibQuantumMechanics.Dicke.entry (PhyslibQuantumMechanics.Dicke.down p)
        (PhyslibQuantumMechanics.Dicke.down q) /
      192
```

### `PhyslibQuantumMechanics.Dicke.ten_trace`

```lean
theorem PhyslibQuantumMechanics.Dicke.ten_trace :
  Matrix.trace (PhyslibQuantumMechanics.Dicke.marginal 8 PhyslibQuantumMechanics.Dicke.ten) = 1
```

### `PhyslibQuantumMechanics.Dicke.ten_unit`

```lean
theorem PhyslibQuantumMechanics.Dicke.ten_unit :
  ∑ x, Complex.normSq (PhyslibQuantumMechanics.Dicke.ten (PhyslibQuantumMechanics.Dicke.weight x)) =
    1
```

### `PhyslibQuantumMechanics.Dicke.pair`

```lean
def PhyslibQuantumMechanics.Dicke.pair : PhyslibQuantumMechanics.TwoQubit.State
```

Definition:

```lean
def pair : State := ⟨marginal 8 ten, positive .., ten_trace⟩
```

### `PhyslibQuantumMechanics.Dicke.all_pairs`

This same two-spin state occurs at all 90 ordered pairs.

```lean
theorem PhyslibQuantumMechanics.Dicke.all_pairs (i j : PhyslibQuantumMechanics.Dicke.Sites 8) (h : i ≠ j) :
  ∃ e,
    e none = i ∧
      e (some none) = j ∧
        PhyslibQuantumMechanics.Dicke.amplitudes e PhyslibQuantumMechanics.Dicke.ten *
            (PhyslibQuantumMechanics.Dicke.amplitudes e
                PhyslibQuantumMechanics.Dicke.ten).conjTranspose =
          PhyslibQuantumMechanics.Dicke.pair.ρ
```

Hypotheses:

- `h : i ≠ j`

### `PhyslibQuantumMechanics.Dicke.dot`

Correlations along arbitrary axes, in X,Y,Z order.

```lean
theorem PhyslibQuantumMechanics.Dicke.dot (a b : PhyslibQuantumMechanics.TwoQubit.Axis) :
  inner ℝ a ((PhyslibQuantumMechanics.TwoQubit.tensor PhyslibQuantumMechanics.Dicke.pair) b) =
    29 / 48 * a.ofLp 0 * b.ofLp 0 + 1 / 2 * a.ofLp 1 * b.ofLp 1 - 5 / 48 * a.ofLp 2 * b.ofLp 2
```

### `PhyslibQuantumMechanics.Dicke.image`

```lean
theorem PhyslibQuantumMechanics.Dicke.image (b : PhyslibQuantumMechanics.TwoQubit.Axis) :
  (PhyslibQuantumMechanics.TwoQubit.tensor PhyslibQuantumMechanics.Dicke.pair) b =
    !₂[29 / 48 * b.ofLp 0, 1 / 2 * b.ofLp 1, -5 / 48 * b.ofLp 2]
```

### `PhyslibQuantumMechanics.Dicke.pair_local`

Every two-spin table is CHSH-local, even with pure projectors and
independent choices of both unit axes at both sites.

```lean
theorem PhyslibQuantumMechanics.Dicke.pair_local {A B : Bool → PhyslibQuantumMechanics.TwoQubit.Axis}
  (ha : ∀ (x : Bool), ‖A x‖ = 1) (hb : ∀ (y : Bool), ‖B y‖ = 1) :
  PhyslibQuantumMechanics.TwoQubit.table PhyslibQuantumMechanics.Dicke.pair A B ∈
    PhyslibQuantumMechanics.Fine.localPolytope
```

Hypotheses:

- `ha : ∀ (x : Bool), ‖A x‖ = 1`
- `hb : ∀ (y : Bool), ‖B y‖ = 1`
