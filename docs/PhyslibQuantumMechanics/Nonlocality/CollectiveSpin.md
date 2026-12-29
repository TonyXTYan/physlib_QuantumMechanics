# A collective-spin witness from two-body correlations

Module `PhyslibQuantumMechanics.Nonlocality.CollectiveSpin`, source [`PhyslibQuantumMechanics/Nonlocality/CollectiveSpin.lean`](../../../PhyslibQuantumMechanics/Nonlocality/CollectiveSpin.lean).

Use the same two axes cX ± sZ at each site. In units of Pauli signs
the second moment of the Z sum includes one self term per particle.
The Bell expression cancels the XX and mixed terms exactly.

For fixed particle count and a common ordered-pair marginal,
`pair_score` gives the reduction directly from the two-qubit Born tables.
Normalisation of the axes is required to interpret the tables as
probabilities. The algebraic identities also hold off the unit circle.

### `PhyslibQuantumMechanics.Collective.witness`

Collective form of the score. X and Z are the means of the sums of
Pauli signs, ZZ the second moment of the Z sum, including the diagonal.

```lean
def PhyslibQuantumMechanics.Collective.witness (N X Z ZZ c s : ℝ) : ℝ
```

Definition:

```lean
def witness (N X Z ZZ c s : ℝ) : ℝ :=
  2 * (N - c * X - s * Z + s ^ 2 * (ZZ - N))
```

### `PhyslibQuantumMechanics.Collective.tilted`

The two signs in a pair can be measured along different axes.
Here u and v are their signed Z coefficients. The final four arguments
are sums over ordered distinct pairs.

```lean
def PhyslibQuantumMechanics.Collective.tilted (c u v XX XZ ZX ZZ : ℝ) : ℝ
```

Definition:

```lean
def tilted (c u v XX XZ ZX ZZ : ℝ) : ℝ :=
  c ^ 2 * XX + c * v * XZ + u * c * ZX + u * v * ZZ
```

### `PhyslibQuantumMechanics.Collective.reduction`

Cancellation of the transverse and mixed correlations. Equality
of the two mixed *sums* suffices, even for inequivalent particles.

```lean
theorem PhyslibQuantumMechanics.Collective.reduction (N X Z XX XZ ZX ZZ c s : ℝ) (h : XZ = ZX) :
  PhyslibQuantumMechanics.Collective.score N (c * X + s * Z)
      (PhyslibQuantumMechanics.Collective.tilted c s s XX XZ ZX ZZ)
      (PhyslibQuantumMechanics.Collective.tilted c s (-s) XX XZ ZX ZZ)
      (PhyslibQuantumMechanics.Collective.tilted c (-s) (-s) XX XZ ZX ZZ) =
    PhyslibQuantumMechanics.Collective.witness N X Z (N + ZZ) c s
```

Hypotheses:

- `h : XZ = ZX`

## Common ordered-pair marginal at fixed N

### `PhyslibQuantumMechanics.Collective.σX`

Pauli X in the computational basis.

```lean
def PhyslibQuantumMechanics.Collective.σX : PhyslibQuantumMechanics.TwoQubit.Q
```

Definition:

```lean
def σX : Q := !![0, 1; 1, 0]
```

### `PhyslibQuantumMechanics.Collective.σZ`

Pauli Z in the computational basis.

```lean
def PhyslibQuantumMechanics.Collective.σZ : PhyslibQuantumMechanics.TwoQubit.Q
```

Definition:

```lean
def σZ : Q := !![1, 0; 0, -1]
```

### `PhyslibQuantumMechanics.Collective.axis`

Setting zero tilts towards +Z and setting one towards −Z.

```lean
def PhyslibQuantumMechanics.Collective.axis (c s : ℝ) (x : Bool) : PhyslibQuantumMechanics.TwoQubit.Axis
```

Definition:

```lean
def axis (c s : ℝ) (x : Bool) : Axis := !₂[c, 0, if x then -s else s]
```

### `PhyslibQuantumMechanics.Collective.axis_unit`

```lean
theorem PhyslibQuantumMechanics.Collective.axis_unit {c s : ℝ} (hc : c ^ 2 + s ^ 2 = 1) (x : Bool) :
  ‖PhyslibQuantumMechanics.Collective.axis c s x‖ = 1
```

Hypotheses:

- `hc : c ^ 2 + s ^ 2 = 1`

### `PhyslibQuantumMechanics.Collective.pauli_axis`

```lean
theorem PhyslibQuantumMechanics.Collective.pauli_axis (c s : ℝ) (x : Bool) :
  PhyslibQuantumMechanics.TwoQubit.pauli (PhyslibQuantumMechanics.Collective.axis c s x) =
    c • PhyslibQuantumMechanics.Collective.σX +
      (if x = true then -s else s) • PhyslibQuantumMechanics.Collective.σZ
```

### `PhyslibQuantumMechanics.Collective.pairTable`

Two-particle Born law at the two calibrated settings.

```lean
def PhyslibQuantumMechanics.Collective.pairTable (D : PhyslibQuantumMechanics.TwoQubit.State)
  (c s : ℝ) : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def pairTable (D : State) (c s : ℝ) : Fine.Table := table D (axis c s) (axis c s)
```

### `PhyslibQuantumMechanics.Collective.pair_valid`

```lean
theorem PhyslibQuantumMechanics.Collective.pair_valid (D : PhyslibQuantumMechanics.TwoQubit.State) {c s : ℝ}
  (hc : c ^ 2 + s ^ 2 = 1) :
  PhyslibQuantumMechanics.Fine.Valid (PhyslibQuantumMechanics.Collective.pairTable D c s)
```

Hypotheses:

- `hc : c ^ 2 + s ^ 2 = 1`

### `PhyslibQuantumMechanics.Collective.pair_noSignalling`

```lean
theorem PhyslibQuantumMechanics.Collective.pair_noSignalling (D : PhyslibQuantumMechanics.TwoQubit.State)
  (c s : ℝ) :
  PhyslibQuantumMechanics.Fine.NoSignalling (PhyslibQuantumMechanics.Collective.pairTable D c s)
```

### `PhyslibQuantumMechanics.Collective.firstMean`

Mean first sign at setting zero, with the second setting fixed at zero.

```lean
def PhyslibQuantumMechanics.Collective.firstMean (p : PhyslibQuantumMechanics.Fine.Table) : ℝ
```

Definition:

```lean
def firstMean (p : Fine.Table) : ℝ :=
  (∑ b, p false false false b) - ∑ b, p false false true b
```

### `PhyslibQuantumMechanics.Collective.tableScore`

Score for identical ordered-pair marginals. There are N(N−1)
ordered distinct pairs at fixed N.

```lean
def PhyslibQuantumMechanics.Collective.tableScore (N : ℝ) (p : PhyslibQuantumMechanics.Fine.Table) : ℝ
```

Definition:

```lean
def tableScore (N : ℝ) (p : Fine.Table) : ℝ :=
  score N (N * firstMean p) (N * (N - 1) * Fine.corr p false false)
    (N * (N - 1) * Fine.corr p false true) (N * (N - 1) * Fine.corr p true true)
```

### `PhyslibQuantumMechanics.Collective.TableLocal`

Particle-local reproducibility of these aggregated moments of a
common pair table. This only asks for the moments used in the score.

```lean
def PhyslibQuantumMechanics.Collective.TableLocal (N : ℝ) (p : PhyslibQuantumMechanics.Fine.Table) :
  Prop
```

Definition:

```lean
def TableLocal (N : ℝ) (p : Fine.Table) : Prop :=
  ParticleLocal N (N * firstMean p) (N * (N - 1) * Fine.corr p false false)
    (N * (N - 1) * Fine.corr p false true) (N * (N - 1) * Fine.corr p true true)
```

### `PhyslibQuantumMechanics.Collective.table_local_bound`

```lean
theorem PhyslibQuantumMechanics.Collective.table_local_bound {N : ℝ}
  {p : PhyslibQuantumMechanics.Fine.Table} (h : PhyslibQuantumMechanics.Collective.TableLocal N p) :
  0 ≤ PhyslibQuantumMechanics.Collective.tableScore N p
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Collective.TableLocal N p`

### `PhyslibQuantumMechanics.Collective.firstMean_pair`

```lean
theorem PhyslibQuantumMechanics.Collective.firstMean_pair (D : PhyslibQuantumMechanics.TwoQubit.State)
  (c s : ℝ) :
  PhyslibQuantumMechanics.Collective.firstMean
      (PhyslibQuantumMechanics.Collective.pairTable D c s) =
    c * PhyslibQuantumMechanics.TwoQubit.expect D PhyslibQuantumMechanics.Collective.σX 1 +
      s * PhyslibQuantumMechanics.TwoQubit.expect D PhyslibQuantumMechanics.Collective.σZ 1
```

### `PhyslibQuantumMechanics.Collective.corr_pair`

```lean
theorem PhyslibQuantumMechanics.Collective.corr_pair (D : PhyslibQuantumMechanics.TwoQubit.State) (c s : ℝ)
  (x y : Bool) :
  PhyslibQuantumMechanics.Fine.corr (PhyslibQuantumMechanics.Collective.pairTable D c s) x y =
    PhyslibQuantumMechanics.Collective.tilted c (if x = true then -s else s)
      (if y = true then -s else s)
      (PhyslibQuantumMechanics.TwoQubit.expect D PhyslibQuantumMechanics.Collective.σX
        PhyslibQuantumMechanics.Collective.σX)
      (PhyslibQuantumMechanics.TwoQubit.expect D PhyslibQuantumMechanics.Collective.σX
        PhyslibQuantumMechanics.Collective.σZ)
      (PhyslibQuantumMechanics.TwoQubit.expect D PhyslibQuantumMechanics.Collective.σZ
        PhyslibQuantumMechanics.Collective.σX)
      (PhyslibQuantumMechanics.TwoQubit.expect D PhyslibQuantumMechanics.Collective.σZ
        PhyslibQuantumMechanics.Collective.σZ)
```

### `PhyslibQuantumMechanics.Collective.pair_score`

For a common ordered-pair marginal the mixed terms cancel by exchange
symmetry. To apply this to N particles one must establish the common
marginal of their state independently.

```lean
theorem PhyslibQuantumMechanics.Collective.pair_score (N : ℝ) (D : PhyslibQuantumMechanics.TwoQubit.State)
  (c s : ℝ)
  (h :
    PhyslibQuantumMechanics.TwoQubit.expect D PhyslibQuantumMechanics.Collective.σX
        PhyslibQuantumMechanics.Collective.σZ =
      PhyslibQuantumMechanics.TwoQubit.expect D PhyslibQuantumMechanics.Collective.σZ
        PhyslibQuantumMechanics.Collective.σX) :
  PhyslibQuantumMechanics.Collective.tableScore N
      (PhyslibQuantumMechanics.Collective.pairTable D c s) =
    PhyslibQuantumMechanics.Collective.witness N
      (N * PhyslibQuantumMechanics.TwoQubit.expect D PhyslibQuantumMechanics.Collective.σX 1)
      (N * PhyslibQuantumMechanics.TwoQubit.expect D PhyslibQuantumMechanics.Collective.σZ 1)
      (N +
        N * (N - 1) *
          PhyslibQuantumMechanics.TwoQubit.expect D PhyslibQuantumMechanics.Collective.σZ
            PhyslibQuantumMechanics.Collective.σZ)
      c s
```

Hypotheses:

- `h : PhyslibQuantumMechanics.TwoQubit.expect D PhyslibQuantumMechanics.Collective.σX PhyslibQuantumMechanics.Collective.σZ = PhyslibQuantumMechanics.TwoQubit.expect D PhyslibQuantumMechanics.Collective.σZ PhyslibQuantumMechanics.Collective.σX`
