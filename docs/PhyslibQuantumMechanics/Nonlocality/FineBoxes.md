# The Popescu–Rohrlich box and the noisy CHSH family

Module `PhyslibQuantumMechanics.Nonlocality.FineBoxes`, source [`PhyslibQuantumMechanics/Nonlocality/FineBoxes.lean`](../../../PhyslibQuantumMechanics/Nonlocality/FineBoxes.lean).

The isotropic family has fair marginals and correlations `v,v,v,−v`.
At `v = 0` it is white noise. The Popescu–Rohrlich box at `v = 1` wins
at every setting pair while revealing nothing locally about the other
station's setting.

* `isotropic_local_iff` gives the exact local interval `|v| ≤ 1/2`.
* `quantum_score_le` applies the Hilbert-space Tsirelson bound to
  correlations of commuting binary observables at opposite stations.
* `isotropic_bragg` obtains the complete table at `v = √2/2` from
  the ideal Bragg splitters and a momentum-entangled pair.
* `pr_not_quantum` excludes a quantum representation of the PR correlations.

### `PhyslibQuantumMechanics.Fine.isotropic`

Each winning output pair has weight `(1+v)/4` and each losing
pair has weight `(1−v)/4`. For `v ≥ 0` this mixes PR with white noise.

```lean
def PhyslibQuantumMechanics.Fine.isotropic (v : ℝ) : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def isotropic (v : ℝ) : Table := fun x y a b =>
  if CHSH.win x y a b then (1 + v) / 4 else (1 - v) / 4
```

### `PhyslibQuantumMechanics.Fine.pr`

Popescu–Rohrlich probabilities for `a xor b = x and y`.

```lean
def PhyslibQuantumMechanics.Fine.pr : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def pr : Table := isotropic 1
```

### `PhyslibQuantumMechanics.Fine.isotropic_marginals`

All four row and column marginals are fair.

```lean
theorem PhyslibQuantumMechanics.Fine.isotropic_marginals (v : ℝ) (x y c : Bool) :
  ∑ b, PhyslibQuantumMechanics.Fine.isotropic v x y c b = 1 / 2 ∧
    ∑ a, PhyslibQuantumMechanics.Fine.isotropic v x y a c = 1 / 2
```

### `PhyslibQuantumMechanics.Fine.isotropic_valid_iff`

Exact range of valid isotropic tables.

```lean
theorem PhyslibQuantumMechanics.Fine.isotropic_valid_iff (v : ℝ) :
  PhyslibQuantumMechanics.Fine.Valid (PhyslibQuantumMechanics.Fine.isotropic v) ↔ |v| ≤ 1
```

### `PhyslibQuantumMechanics.Fine.isotropic_noSignalling`

Changing either setting leaves the remote marginal fixed.

```lean
theorem PhyslibQuantumMechanics.Fine.isotropic_noSignalling (v : ℝ) :
  PhyslibQuantumMechanics.Fine.NoSignalling (PhyslibQuantumMechanics.Fine.isotropic v)
```

### `PhyslibQuantumMechanics.Fine.corr_isotropic`

The fourth setting pair has the opposite correlation to the first three.

```lean
theorem PhyslibQuantumMechanics.Fine.corr_isotropic (v : ℝ) (x y : Bool) :
  PhyslibQuantumMechanics.Fine.corr (PhyslibQuantumMechanics.Fine.isotropic v) x y =
    if (x && y) = true then -v else v
```

### `PhyslibQuantumMechanics.Fine.score_isotropic`

Only one of the four signed CHSH expressions can be nonzero.

```lean
theorem PhyslibQuantumMechanics.Fine.score_isotropic (v : ℝ) (x y : Bool) :
  PhyslibQuantumMechanics.Fine.score (PhyslibQuantumMechanics.Fine.isotropic v) x y =
    if (x || y) = true then 0 else 4 * v
```

### `PhyslibQuantumMechanics.Fine.isotropic_local_iff`

Sharp white-noise threshold for the local polytope.

```lean
theorem PhyslibQuantumMechanics.Fine.isotropic_local_iff (v : ℝ) :
  PhyslibQuantumMechanics.Fine.isotropic v ∈ PhyslibQuantumMechanics.Fine.localPolytope ↔
    |v| ≤ 1 / 2
```

### `PhyslibQuantumMechanics.Fine.pr_separation`

The PR table is valid and no-signalling but admits no joint law.
Its signed CHSH score is four.

```lean
theorem PhyslibQuantumMechanics.Fine.pr_separation :
  PhyslibQuantumMechanics.Fine.Valid PhyslibQuantumMechanics.Fine.pr ∧
    PhyslibQuantumMechanics.Fine.NoSignalling PhyslibQuantumMechanics.Fine.pr ∧
      PhyslibQuantumMechanics.Fine.score PhyslibQuantumMechanics.Fine.pr false false = 4 ∧
        ¬PhyslibQuantumMechanics.Fine.HasJoint PhyslibQuantumMechanics.Fine.pr
```

## The algebraic maximum

### `PhyslibQuantumMechanics.Fine.score_le_four`

The algebraic bound holds even when the marginals are inconsistent.

```lean
theorem PhyslibQuantumMechanics.Fine.score_le_four {p : PhyslibQuantumMechanics.Fine.Table}
  (hv : PhyslibQuantumMechanics.Fine.Valid p) (x y : Bool) :
  |PhyslibQuantumMechanics.Fine.score p x y| ≤ 4
```

Hypotheses:

- `hv : PhyslibQuantumMechanics.Fine.Valid p`

### `PhyslibQuantumMechanics.Fine.pr_unique`

At score four the first three pairs always agree and the fourth
always disagrees. Consistency of the one-site marginals then forces
each bit to be fair and fixes every cell of the table.

```lean
theorem PhyslibQuantumMechanics.Fine.pr_unique {p : PhyslibQuantumMechanics.Fine.Table}
  (hv : PhyslibQuantumMechanics.Fine.Valid p) (hn : PhyslibQuantumMechanics.Fine.NoSignalling p)
  (hs : PhyslibQuantumMechanics.Fine.score p false false = 4) : p = PhyslibQuantumMechanics.Fine.pr
```

Hypotheses:

- `hv : PhyslibQuantumMechanics.Fine.Valid p`
- `hn : PhyslibQuantumMechanics.Fine.NoSignalling p`
- `hs : PhyslibQuantumMechanics.Fine.score p false false = 4`

### `PhyslibQuantumMechanics.Fine.Reproduces`

A unit vector and opposite-site commuting self-adjoint involutions
reproduce the four correlations. This requires only the correlations
to match, so failure also rules out reproducing every cell.

```lean
def PhyslibQuantumMechanics.Fine.Reproduces.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] (p : PhyslibQuantumMechanics.Fine.Table)
  (A B : Bool → E →L[ℂ] E) (ψ : E) : Prop
```

Definition:

```lean
def Reproduces (p : Table) (A B : Bool → E →L[ℂ] E) (ψ : E) : Prop :=
  ‖ψ‖ = 1 ∧ (∀ x, IsSelfAdjoint (A x)) ∧ (∀ y, IsSelfAdjoint (B y)) ∧
  (∀ x, A x * A x = 1) ∧ (∀ y, B y * B y = 1) ∧ (∀ x y, Commute (A x) (B y)) ∧
  ∀ x y, inner ℂ ψ ((A x * B y) ψ) = (corr p x y : ℂ)
```

### `PhyslibQuantumMechanics.Fine.quantum_score_le`

Every such quantum model obeys the Tsirelson bound in each orientation.

```lean
theorem PhyslibQuantumMechanics.Fine.quantum_score_le.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {p : PhyslibQuantumMechanics.Fine.Table}
  {A B : Bool → E →L[ℂ] E} {ψ : E} (h : PhyslibQuantumMechanics.Fine.Reproduces p A B ψ)
  (x y : Bool) : |PhyslibQuantumMechanics.Fine.score p x y| ≤ 2 * √2
```

Hypotheses:

- `[CompleteSpace E]`
- `h : PhyslibQuantumMechanics.Fine.Reproduces p A B ψ`

### `PhyslibQuantumMechanics.Fine.isotropic_quantum_le`

The magnitude of the isotropic correlation cannot exceed `√2/2` in
a quantum representation.

```lean
theorem PhyslibQuantumMechanics.Fine.isotropic_quantum_le.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {v : ℝ} {A B : Bool → E →L[ℂ] E} {ψ : E}
  (h : PhyslibQuantumMechanics.Fine.Reproduces (PhyslibQuantumMechanics.Fine.isotropic v) A B ψ) :
  |v| ≤ √2 / 2
```

Hypotheses:

- `[CompleteSpace E]`
- `h : PhyslibQuantumMechanics.Fine.Reproduces (PhyslibQuantumMechanics.Fine.isotropic v) A B ψ`

### `PhyslibQuantumMechanics.Fine.pr_not_quantum`

Even matching only the correlations of the PR box is impossible.

```lean
theorem PhyslibQuantumMechanics.Fine.pr_not_quantum.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] (A B : Bool → E →L[ℂ] E) (ψ : E) :
  ¬PhyslibQuantumMechanics.Fine.Reproduces PhyslibQuantumMechanics.Fine.pr A B ψ
```

Hypotheses:

- `[CompleteSpace E]`

### `PhyslibQuantumMechanics.Fine.isotropic_bragg`

The ideal momentum pair and four Bragg phases realise exactly the
isotropic table at the quantum boundary. Both outputs are recorded.

```lean
theorem PhyslibQuantumMechanics.Fine.isotropic_bragg (α : ℝ) (x y a b : Bool) :
  PhyslibQuantumMechanics.Fine.isotropic (√2 / 2) x y a b =
    PhyslibQuantumMechanics.Bell.outProb
      (PhyslibQuantumMechanics.Bragg.splitter (if x = true then α + Real.pi / 2 else α))
      (PhyslibQuantumMechanics.Bragg.splitter
        (if y = true then 5 * Real.pi / 4 else 3 * Real.pi / 4))
      (PhyslibQuantumMechanics.Bell.momentumPair α) (if a = true then 1 else 0)
      (if b = true then 1 else 0)
```

### `PhyslibQuantumMechanics.Fine.bragg_nonlocal`

The ideal Bragg table lies strictly outside the local polytope.

```lean
theorem PhyslibQuantumMechanics.Fine.bragg_nonlocal :
  PhyslibQuantumMechanics.Fine.isotropic (√2 / 2) ∉ PhyslibQuantumMechanics.Fine.localPolytope
```
