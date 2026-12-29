# Optimal CHSH measurements on a real correlation tensor

Module `PhyslibQuantumMechanics.Nonlocality.Horodecki`, source [`PhyslibQuantumMechanics/Nonlocality/Horodecki.lean`](../../../PhyslibQuantumMechanics/Nonlocality/Horodecki.lean).

The two sums and differences of Bob's unit directions are perpendicular.
Their squared lengths add to four. Projecting onto the strongest singular
direction gives a bound by the two largest squared singular values.
The construction in `attain_plane` also handles a direction in the kernel.

### `PhyslibQuantumMechanics.TwoQubit.Axis`

Cartesian Bloch coordinates in X,Y,Z order.

```lean
abbrev PhyslibQuantumMechanics.TwoQubit.Axis : Type
```

Definition:

```lean
abbrev Axis := EuclideanSpace ℝ (Fin 3)
```

### `PhyslibQuantumMechanics.TwoQubit.Tensor`

The real linear map from Bob's coordinates to Alice's.

```lean
abbrev PhyslibQuantumMechanics.TwoQubit.Tensor : Type
```

Definition:

```lean
abbrev Tensor := Axis →ₗ[ℝ] Axis
```

### `PhyslibQuantumMechanics.TwoQubit.score`

Signed CHSH score for four analyser directions.

```lean
def PhyslibQuantumMechanics.TwoQubit.score (T : PhyslibQuantumMechanics.TwoQubit.Tensor)
  (a c b d : PhyslibQuantumMechanics.TwoQubit.Axis) : ℝ
```

Definition:

```lean
def score (T : Tensor) (a c b d : Axis) : ℝ :=
  ⟪a, T b⟫_ℝ + ⟪a, T d⟫_ℝ + ⟪c, T b⟫_ℝ - ⟪c, T d⟫_ℝ
```

### `PhyslibQuantumMechanics.TwoQubit.scores`

Attainable absolute scores for non-degenerate binary projective measurements.

```lean
def PhyslibQuantumMechanics.TwoQubit.scores (T : PhyslibQuantumMechanics.TwoQubit.Tensor) : Set ℝ
```

Definition:

```lean
def scores (T : Tensor) : Set ℝ :=
  {s | ∃ a c b d : Axis, ‖a‖ = 1 ∧ ‖c‖ = 1 ∧ ‖b‖ = 1 ∧ ‖d‖ = 1 ∧ |score T a c b d| = s}
```

### `PhyslibQuantumMechanics.TwoQubit.squaredGain`

Eigenvalues of TᵀT in decreasing order, with multiplicity.

```lean
def PhyslibQuantumMechanics.TwoQubit.squaredGain (T : PhyslibQuantumMechanics.TwoQubit.Tensor) :
  Fin 3 → ℝ
```

Definition:

```lean
def squaredGain (T : Tensor) : Fin 3 → ℝ :=
  (isSymmetric_adjoint_comp_self T).eigenvalues finrank_euclideanSpace_fin
```

### `PhyslibQuantumMechanics.TwoQubit.frame`

A frame of right singular directions, including zero singular values.

```lean
def PhyslibQuantumMechanics.TwoQubit.frame (T : PhyslibQuantumMechanics.TwoQubit.Tensor) :
  OrthonormalBasis (Fin 3) ℝ PhyslibQuantumMechanics.TwoQubit.Axis
```

Definition:

```lean
def frame (T : Tensor) : OrthonormalBasis (Fin 3) ℝ Axis :=
  (isSymmetric_adjoint_comp_self T).eigenvectorBasis finrank_euclideanSpace_fin
```

### `PhyslibQuantumMechanics.TwoQubit.gain_antitone`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.gain_antitone (T : PhyslibQuantumMechanics.TwoQubit.Tensor) :
  Antitone (PhyslibQuantumMechanics.TwoQubit.squaredGain T)
```

### `PhyslibQuantumMechanics.TwoQubit.spectral`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.spectral (T : PhyslibQuantumMechanics.TwoQubit.Tensor) (i : Fin 3)
  (x : PhyslibQuantumMechanics.TwoQubit.Axis) :
  inner ℝ (T ((PhyslibQuantumMechanics.TwoQubit.frame T) i)) (T x) =
    PhyslibQuantumMechanics.TwoQubit.squaredGain T i *
      inner ℝ ((PhyslibQuantumMechanics.TwoQubit.frame T) i) x
```

### `PhyslibQuantumMechanics.TwoQubit.gain_eq`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.gain_eq (T : PhyslibQuantumMechanics.TwoQubit.Tensor) (i : Fin 3) :
  PhyslibQuantumMechanics.TwoQubit.squaredGain T i =
    ‖T ((PhyslibQuantumMechanics.TwoQubit.frame T) i)‖ ^ 2
```

### `PhyslibQuantumMechanics.TwoQubit.plane_le`

Two perpendicular directions capture at most the leading two gains.

```lean
theorem PhyslibQuantumMechanics.TwoQubit.plane_le (T : PhyslibQuantumMechanics.TwoQubit.Tensor)
  {x y : PhyslibQuantumMechanics.TwoQubit.Axis} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
  (hxy : inner ℝ x y = 0) :
  ‖T x‖ ^ 2 + ‖T y‖ ^ 2 ≤
    PhyslibQuantumMechanics.TwoQubit.squaredGain T 0 +
      PhyslibQuantumMechanics.TwoQubit.squaredGain T 1
```

Hypotheses:

- `hx : ‖x‖ ≤ 1`
- `hy : ‖y‖ ≤ 1`
- `hxy : inner ℝ x y = 0`

### `PhyslibQuantumMechanics.TwoQubit.score_split`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.score_split (T : PhyslibQuantumMechanics.TwoQubit.Tensor)
  (a c b d : PhyslibQuantumMechanics.TwoQubit.Axis) :
  PhyslibQuantumMechanics.TwoQubit.score T a c b d = inner ℝ a (T (b + d)) + inner ℝ c (T (b - d))
```

### `PhyslibQuantumMechanics.TwoQubit.score_le`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.score_le (T : PhyslibQuantumMechanics.TwoQubit.Tensor)
  {a c b d : PhyslibQuantumMechanics.TwoQubit.Axis} (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) (hb : ‖b‖ = 1)
  (hd : ‖d‖ = 1) :
  |PhyslibQuantumMechanics.TwoQubit.score T a c b d| ≤
    2 *
      √(PhyslibQuantumMechanics.TwoQubit.squaredGain T 0 +
          PhyslibQuantumMechanics.TwoQubit.squaredGain T 1)
```

Hypotheses:

- `ha : ‖a‖ = 1`
- `hc : ‖c‖ = 1`
- `hb : ‖b‖ = 1`
- `hd : ‖d‖ = 1`

### `PhyslibQuantumMechanics.TwoQubit.attain_plane`

Alice aligns with the two images. Bob sets his half-angle by their
lengths. If both lengths vanish any common direction in this plane works.

```lean
theorem PhyslibQuantumMechanics.TwoQubit.attain_plane (T : PhyslibQuantumMechanics.TwoQubit.Tensor)
  {x y : PhyslibQuantumMechanics.TwoQubit.Axis} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
  (ho : inner ℝ x y = 0) : 2 * √(‖T x‖ ^ 2 + ‖T y‖ ^ 2) ∈ PhyslibQuantumMechanics.TwoQubit.scores T
```

Hypotheses:

- `hx : ‖x‖ = 1`
- `hy : ‖y‖ = 1`
- `ho : inner ℝ x y = 0`

### `PhyslibQuantumMechanics.TwoQubit.horodecki`

Horodecki's formula, as a maximum with a witnessing quadruple.

```lean
theorem PhyslibQuantumMechanics.TwoQubit.horodecki (T : PhyslibQuantumMechanics.TwoQubit.Tensor) :
  IsGreatest (PhyslibQuantumMechanics.TwoQubit.scores T)
    (2 *
      √(PhyslibQuantumMechanics.TwoQubit.squaredGain T 0 +
          PhyslibQuantumMechanics.TwoQubit.squaredGain T 1))
```

### `PhyslibQuantumMechanics.TwoQubit.violation_iff`

Strict violation is possible precisely above the sum-of-squares boundary.

```lean
theorem PhyslibQuantumMechanics.TwoQubit.violation_iff (T : PhyslibQuantumMechanics.TwoQubit.Tensor) :
  (∃ s ∈ PhyslibQuantumMechanics.TwoQubit.scores T, 2 < s) ↔
    1 <
      PhyslibQuantumMechanics.TwoQubit.squaredGain T 0 +
        PhyslibQuantumMechanics.TwoQubit.squaredGain T 1
```
