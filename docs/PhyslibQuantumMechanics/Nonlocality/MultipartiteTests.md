# Which GHZ experiments rule out which local models?

Module `PhyslibQuantumMechanics.Nonlocality.MultipartiteTests`, source [`PhyslibQuantumMechanics/Nonlocality/MultipartiteTests.lean`](../../../PhyslibQuantumMechanics/Nonlocality/MultipartiteTests.lean).

Use orthogonal equatorial settings at each station, an offset φ for
Charlie, and visibility V in [0,1]. The complement of the pure signal
is uniform white noise.

* At zero offset, the Mermin expression reaches four. The data exclude
  fully local models exactly above visibility 1/2. Even at unit visibility
  the complete table still admits a hybrid model.
* At offset −π/4, the Svetlichny expression reaches 4√2. Both classes of
  models are excluded exactly above visibility √2/2.
* `experiment_local_iff` and `experiment_hybrid_iff` give the complete
  phase dependence. The converses reproduce all 64 output probabilities.

The two ceilings in `MultipartiteQuantum` hold for arbitrary Hilbert
spaces with opposite-site commuting binary observables. The examples
below saturate them using just three qubits.

### `PhyslibQuantumMechanics.Multipartite.scores`

Both Mermin scores and their signed sum as a function of Charlie's offset.

```lean
theorem PhyslibQuantumMechanics.Multipartite.scores (V φ : ℝ) :
  PhyslibQuantumMechanics.Multipartite.mermin
        (PhyslibQuantumMechanics.Multipartite.corr
          (PhyslibQuantumMechanics.Multipartite.experiment V φ)) =
      4 * V * Real.cos φ ∧
    PhyslibQuantumMechanics.Multipartite.odd
          (PhyslibQuantumMechanics.Multipartite.corr
            (PhyslibQuantumMechanics.Multipartite.experiment V φ)) =
        -4 * V * Real.sin φ ∧
      PhyslibQuantumMechanics.Multipartite.svetlichny
          (PhyslibQuantumMechanics.Multipartite.corr
            (PhyslibQuantumMechanics.Multipartite.experiment V φ)) =
        4 * V * (Real.cos φ - Real.sin φ)
```

### `PhyslibQuantumMechanics.Multipartite.visibility_sq`

The two Mermin scores together determine the squared visibility
even with an unknown phase offset.

```lean
theorem PhyslibQuantumMechanics.Multipartite.visibility_sq (V φ : ℝ) :
  PhyslibQuantumMechanics.Multipartite.mermin
          (PhyslibQuantumMechanics.Multipartite.corr
            (PhyslibQuantumMechanics.Multipartite.experiment V φ)) ^
        2 +
      PhyslibQuantumMechanics.Multipartite.odd
          (PhyslibQuantumMechanics.Multipartite.corr
            (PhyslibQuantumMechanics.Multipartite.experiment V φ)) ^
        2 =
    16 * V ^ 2
```

### `PhyslibQuantumMechanics.Multipartite.experiment_local_iff`

Exact fully local region for the noisy GHZ table.

```lean
theorem PhyslibQuantumMechanics.Multipartite.experiment_local_iff {V : ℝ} (hV : 0 ≤ V) (φ : ℝ) :
  PhyslibQuantumMechanics.Multipartite.LocalLaw
      (PhyslibQuantumMechanics.Multipartite.experiment V φ) ↔
    V * max |Real.cos φ| |Real.sin φ| ≤ 1 / 2
```

Hypotheses:

- `hV : 0 ≤ V`

### `PhyslibQuantumMechanics.Multipartite.experiment_hybrid_iff`

Exact hybrid region for the noisy GHZ table.

```lean
theorem PhyslibQuantumMechanics.Multipartite.experiment_hybrid_iff {V : ℝ} (hV : 0 ≤ V) (φ : ℝ) :
  PhyslibQuantumMechanics.Multipartite.HybridLaw
      (PhyslibQuantumMechanics.Multipartite.experiment V φ) ↔
    V * (|Real.cos φ| + |Real.sin φ|) ≤ 1
```

Hypotheses:

- `hV : 0 ≤ V`

### `PhyslibQuantumMechanics.Multipartite.phase_independent`

Above √2/2 visibility at least one Mermin test excludes full locality,
whatever the common offset.

```lean
theorem PhyslibQuantumMechanics.Multipartite.phase_independent {V : ℝ} (hV : √2 / 2 < V) (φ : ℝ) :
  ¬PhyslibQuantumMechanics.Multipartite.LocalLaw
      (PhyslibQuantumMechanics.Multipartite.experiment V φ)
```

Hypotheses:

- `hV : √2 / 2 < V`

### `PhyslibQuantumMechanics.Multipartite.xy_threshold`

With the X/Y choices full locality holds exactly up to visibility
one half. The hybrid model is possible at every visibility.

```lean
theorem PhyslibQuantumMechanics.Multipartite.xy_threshold {V : ℝ} (hV : V ∈ Set.Icc 0 1) :
  (PhyslibQuantumMechanics.Multipartite.LocalLaw
        (PhyslibQuantumMechanics.Multipartite.experiment V 0) ↔
      V ≤ 1 / 2) ∧
    PhyslibQuantumMechanics.Multipartite.HybridLaw
      (PhyslibQuantumMechanics.Multipartite.experiment V 0)
```

Hypotheses:

- `hV : V ∈ Set.Icc 0 1`

### `PhyslibQuantumMechanics.Multipartite.tilted`

Charlie rotates both settings by −π/4.

```lean
def PhyslibQuantumMechanics.Multipartite.tilted : ℝ
```

Definition:

```lean
def tilted : ℝ := -(Real.pi / 4)
```

### `PhyslibQuantumMechanics.Multipartite.tilted_threshold`

At the tilted settings the local and hybrid thresholds coincide.

```lean
theorem PhyslibQuantumMechanics.Multipartite.tilted_threshold {V : ℝ} (hV : 0 ≤ V) :
  (PhyslibQuantumMechanics.Multipartite.LocalLaw
        (PhyslibQuantumMechanics.Multipartite.experiment V
          PhyslibQuantumMechanics.Multipartite.tilted) ↔
      V ≤ √2 / 2) ∧
    (PhyslibQuantumMechanics.Multipartite.HybridLaw
        (PhyslibQuantumMechanics.Multipartite.experiment V
          PhyslibQuantumMechanics.Multipartite.tilted) ↔
      V ≤ √2 / 2)
```

Hypotheses:

- `hV : 0 ≤ V`

### `PhyslibQuantumMechanics.Multipartite.mermin_attained`

Simultaneous realisation and violation of the local Mermin ceiling
in the X/Y experiment. A hybrid explanation of the full table survives.

```lean
theorem PhyslibQuantumMechanics.Multipartite.mermin_attained :
  PhyslibQuantumMechanics.Multipartite.Realises
      (PhyslibQuantumMechanics.Multipartite.corr
        (PhyslibQuantumMechanics.Multipartite.experiment 1 0))
      PhyslibQuantumMechanics.Multipartite.alice PhyslibQuantumMechanics.Multipartite.bob
      (PhyslibQuantumMechanics.Multipartite.charlie 0) PhyslibQuantumMechanics.Multipartite.vector ∧
    PhyslibQuantumMechanics.Multipartite.mermin
          (PhyslibQuantumMechanics.Multipartite.corr
            (PhyslibQuantumMechanics.Multipartite.experiment 1 0)) =
        4 ∧
      ¬PhyslibQuantumMechanics.Multipartite.LocalLaw
            (PhyslibQuantumMechanics.Multipartite.experiment 1 0) ∧
        PhyslibQuantumMechanics.Multipartite.HybridLaw
          (PhyslibQuantumMechanics.Multipartite.experiment 1 0)
```

### `PhyslibQuantumMechanics.Multipartite.svetlichny_attained`

The tilted experiment reaches 4√2, excluding even mixtures over
all cuts with unrestricted within-pair communication.

```lean
theorem PhyslibQuantumMechanics.Multipartite.svetlichny_attained :
  PhyslibQuantumMechanics.Multipartite.Realises
      (PhyslibQuantumMechanics.Multipartite.corr
        (PhyslibQuantumMechanics.Multipartite.experiment 1
          PhyslibQuantumMechanics.Multipartite.tilted))
      PhyslibQuantumMechanics.Multipartite.alice PhyslibQuantumMechanics.Multipartite.bob
      (PhyslibQuantumMechanics.Multipartite.charlie PhyslibQuantumMechanics.Multipartite.tilted)
      PhyslibQuantumMechanics.Multipartite.vector ∧
    PhyslibQuantumMechanics.Multipartite.svetlichny
          (PhyslibQuantumMechanics.Multipartite.corr
            (PhyslibQuantumMechanics.Multipartite.experiment 1
              PhyslibQuantumMechanics.Multipartite.tilted)) =
        4 * √2 ∧
      ¬PhyslibQuantumMechanics.Multipartite.HybridLaw
          (PhyslibQuantumMechanics.Multipartite.experiment 1
            PhyslibQuantumMechanics.Multipartite.tilted)
```
