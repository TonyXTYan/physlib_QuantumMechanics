# CHSH with a partially coherent pair and deterministic trials

Module `PhyslibQuantumMechanics.Nonlocality.ActivationScore`, source [`PhyslibQuantumMechanics/Nonlocality/ActivationScore.lean`](../../../PhyslibQuantumMechanics/Nonlocality/ActivationScore.lean).

A fraction w of trials gives fair singles and a correlation tensor
diag(v, −v, 1). On all other trials both stations return +1. The
weight and the signed coherence are common to all settings. Every
trial enters the probabilities, marginals and scores.

The pair correlations agree with those of a suitable pure state.
This lets us use the exact pure-state bound even though the singles
of the two states generally differ. Opposite tilts through arctan v
attain the bound after the deterministic trials are included.

### `PhyslibQuantumMechanics.Activation.fringe`

Correlation in the sector carrying the two logical qubits.

```lean
def PhyslibQuantumMechanics.Activation.fringe (v θ φ η ψ : ℝ) : ℝ
```

Definition:

```lean
def fringe (v θ φ η ψ : ℝ) : ℝ :=
  cos θ * cos η + v * sin θ * sin η * cos (φ + ψ)
```

### `PhyslibQuantumMechanics.Activation.middle`

A conditional distribution within the logical sector.

```lean
def PhyslibQuantumMechanics.Activation.middle (v θ φ η ψ : ℝ) (a b : Bool) : ℝ
```

Definition:

```lean
def middle (v θ φ η ψ : ℝ) (a b : Bool) : ℝ :=
  (1 + Circuit.sign a * Circuit.sign b * fringe v θ φ η ψ) / 4
```

### `PhyslibQuantumMechanics.Activation.fixed`

Deterministic record (+1,+1).

```lean
def PhyslibQuantumMechanics.Activation.fixed (a b : Bool) : ℝ
```

Definition:

```lean
def fixed (a b : Bool) : ℝ := if a = false ∧ b = false then 1 else 0
```

### `PhyslibQuantumMechanics.Activation.table`

Alice and Bob choose polar and azimuthal angles independently.
The two terms are unnormalised probabilities on disjoint sectors.

```lean
def PhyslibQuantumMechanics.Activation.table (w v : ℝ) (θ φ η ψ : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def table (w v : ℝ) (θ φ η ψ : Bool → ℝ) : Fine.Table := fun x y a b =>
  (1 - w) * fixed a b + w * middle v (θ x) (φ x) (η y) (ψ y) a b
```

### `PhyslibQuantumMechanics.Activation.middle_ideal`

The logical sector gives every circuit probability at full coherence.

```lean
theorem PhyslibQuantumMechanics.Activation.middle_ideal (x y a b : Bool) :
  PhyslibQuantumMechanics.Activation.middle 1 (PhyslibQuantumMechanics.Circuit.alice x) 0
      (PhyslibQuantumMechanics.Circuit.bob y) 0 a b =
    PhyslibQuantumMechanics.Circuit.ideal x y a b
```

### `PhyslibQuantumMechanics.Activation.valid`

```lean
theorem PhyslibQuantumMechanics.Activation.valid {w v : ℝ} (hw : w ∈ Set.Icc 0 1) (hv : |v| ≤ 1)
  (θ φ η ψ : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.Valid (PhyslibQuantumMechanics.Activation.table w v θ φ η ψ)
```

Hypotheses:

- `hw : w ∈ Set.Icc 0 1`
- `hv : |v| ≤ 1`

### `PhyslibQuantumMechanics.Activation.marginals`

The deterministic trials bias each output in exactly the same way.

```lean
theorem PhyslibQuantumMechanics.Activation.marginals (w v : ℝ) (θ φ η ψ : Bool → ℝ) (x y a : Bool) :
  (∑ b, PhyslibQuantumMechanics.Activation.table w v θ φ η ψ x y a b =
      if a = true then w / 2 else 1 - w / 2) ∧
    ∑ b, PhyslibQuantumMechanics.Activation.table w v θ φ η ψ x y b a =
      if a = true then w / 2 else 1 - w / 2
```

### `PhyslibQuantumMechanics.Activation.noSignalling`

```lean
theorem PhyslibQuantumMechanics.Activation.noSignalling (w v : ℝ) (θ φ η ψ : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.NoSignalling (PhyslibQuantumMechanics.Activation.table w v θ φ η ψ)
```

### `PhyslibQuantumMechanics.Activation.corr`

```lean
theorem PhyslibQuantumMechanics.Activation.corr (w v : ℝ) (θ φ η ψ : Bool → ℝ) (x y : Bool) :
  PhyslibQuantumMechanics.Fine.corr (PhyslibQuantumMechanics.Activation.table w v θ φ η ψ) x y =
    1 - w + w * PhyslibQuantumMechanics.Activation.fringe v (θ x) (φ x) (η y) (ψ y)
```

### `PhyslibQuantumMechanics.Activation.score_le`

Sharp upper bound for every facet, with arbitrary polar angles and azimuths.

```lean
theorem PhyslibQuantumMechanics.Activation.score_le {w v : ℝ} (hw : w ∈ Set.Icc 0 1) (hv : |v| ≤ 1)
  (θ φ η ψ : Bool → ℝ) (x y : Bool) :
  |PhyslibQuantumMechanics.Fine.score (PhyslibQuantumMechanics.Activation.table w v θ φ η ψ) x y| ≤
    2 * (1 - w) + 2 * w * √(1 + v ^ 2)
```

Hypotheses:

- `hw : w ∈ Set.Icc 0 1`
- `hv : |v| ≤ 1`

### `PhyslibQuantumMechanics.Activation.tilt`

The two polar angles on Bob's side.

```lean
def PhyslibQuantumMechanics.Activation.tilt (v : ℝ) (y : Bool) : ℝ
```

Definition:

```lean
def tilt (v : ℝ) (y : Bool) : ℝ := if y then -arctan v else arctan v
```

### `PhyslibQuantumMechanics.Activation.tuned_score`

A concrete choice of angles attains the bound, even at zero coherence.

```lean
theorem PhyslibQuantumMechanics.Activation.tuned_score (w v : ℝ) :
  PhyslibQuantumMechanics.Fine.score
      (PhyslibQuantumMechanics.Activation.table w v PhyslibQuantumMechanics.Circuit.alice 0
        (PhyslibQuantumMechanics.Activation.tilt v) 0)
      false false =
    2 * (1 - w) + 2 * w * √(1 + v ^ 2)
```

### `PhyslibQuantumMechanics.Activation.local_of_zero`

If either the weight or the coherence vanishes, every choice of
the four axes admits a common local model for the sixteen probabilities.

```lean
theorem PhyslibQuantumMechanics.Activation.local_of_zero {w v : ℝ} (hw : w ∈ Set.Icc 0 1) (hv : |v| ≤ 1)
  (h : w * v = 0) (θ φ η ψ : Bool → ℝ) :
  PhyslibQuantumMechanics.Activation.table w v θ φ η ψ ∈ PhyslibQuantumMechanics.Fine.localPolytope
```

Hypotheses:

- `hw : w ∈ Set.Icc 0 1`
- `hv : |v| ≤ 1`
- `h : w * v = 0`

### `PhyslibQuantumMechanics.Activation.tuned_violation_iff`

Conversely, nonzero weighted coherence gives a strict violation.

```lean
theorem PhyslibQuantumMechanics.Activation.tuned_violation_iff {w v : ℝ} (hw : w ∈ Set.Icc 0 1) :
  2 <
      PhyslibQuantumMechanics.Fine.score
        (PhyslibQuantumMechanics.Activation.table w v PhyslibQuantumMechanics.Circuit.alice 0
          (PhyslibQuantumMechanics.Activation.tilt v) 0)
        false false ↔
    w * v ≠ 0
```

Hypotheses:

- `hw : w ∈ Set.Icc 0 1`
