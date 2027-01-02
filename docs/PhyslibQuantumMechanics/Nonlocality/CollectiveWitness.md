# Optimising the collective witness

Module `PhyslibQuantumMechanics.Nonlocality.CollectiveWitness`, source [`PhyslibQuantumMechanics/Nonlocality/CollectiveWitness.lean`](../../../PhyslibQuantumMechanics/Nonlocality/CollectiveWitness.lean).

Take the mean Z spin to vanish and orient X so its mean is nonnegative.
For each choice of c the other coefficient must satisfy c² + s² = 1.
The optimum may be an endpoint, including when there is no squeezing.
The strict threshold in `violation_iff` is for this two-axis family.

`visibility_iff` treats a different question, the tolerance to an
unpolarised background with vanishing distinct-particle correlations
when the axes are kept fixed.

### `PhyslibQuantumMechanics.Collective.complete_square`

Complete the square without dividing by the reduction N − ZZ
in the second moment relative to uncorrelated unpolarised spins.

```lean
theorem PhyslibQuantumMechanics.Collective.complete_square {c s : ℝ} (N X ZZ : ℝ) (hc : c ^ 2 + s ^ 2 = 1) :
  2 * (N - ZZ) * PhyslibQuantumMechanics.Collective.witness N X 0 ZZ c s =
    (2 * (N - ZZ) * c - X) ^ 2 + 4 * (N - ZZ) * ZZ - X ^ 2
```

Hypotheses:

- `hc : c ^ 2 + s ^ 2 = 1`

### `PhyslibQuantumMechanics.Collective.endpoint`

If the formal stationary point is outside the admissible interval,
or the quadratic is concave or constant, c = 1 attains the minimum.

```lean
theorem PhyslibQuantumMechanics.Collective.endpoint {N X ZZ c s : ℝ} (hx : 0 ≤ X) (he : 2 * (N - ZZ) ≤ X)
  (hc : c ^ 2 + s ^ 2 = 1) :
  PhyslibQuantumMechanics.Collective.witness N X 0 ZZ 1 0 ≤
    PhyslibQuantumMechanics.Collective.witness N X 0 ZZ c s
```

Hypotheses:

- `hx : 0 ≤ X`
- `he : 2 * (N - ZZ) ≤ X`
- `hc : c ^ 2 + s ^ 2 = 1`

### `PhyslibQuantumMechanics.Collective.interior`

An interior optimum with explicit unit axes. The theorem also
gives the minimum value and its comparison with every other tilt.

```lean
theorem PhyslibQuantumMechanics.Collective.interior {N X ZZ : ℝ} (hx : 0 ≤ X) (hi : X < 2 * (N - ZZ)) :
  have u := X / (2 * (N - ZZ));
  have v := √(1 - u ^ 2);
  u ^ 2 + v ^ 2 = 1 ∧
    PhyslibQuantumMechanics.Collective.witness N X 0 ZZ u v =
        (4 * (N - ZZ) * ZZ - X ^ 2) / (2 * (N - ZZ)) ∧
      ∀ (c s : ℝ),
        c ^ 2 + s ^ 2 = 1 →
          PhyslibQuantumMechanics.Collective.witness N X 0 ZZ u v ≤
            PhyslibQuantumMechanics.Collective.witness N X 0 ZZ c s
```

Hypotheses:

- `hx : 0 ≤ X`
- `hi : X < 2 * (N - ZZ)`

### `PhyslibQuantumMechanics.Collective.violation_iff`

Exact threshold with X oriented along the mean spin. The physical
bound X ≤ N excludes violation at the endpoint. Equality at the threshold
does not violate the Bell inequality.

```lean
theorem PhyslibQuantumMechanics.Collective.violation_iff {N X : ℝ} (hx : 0 ≤ X) (hN : X ≤ N) (ZZ : ℝ) :
  (∃ c s, c ^ 2 + s ^ 2 = 1 ∧ PhyslibQuantumMechanics.Collective.witness N X 0 ZZ c s < 0) ↔
    ZZ < (N - √(N ^ 2 - X ^ 2)) / 2
```

Hypotheses:

- `hx : 0 ≤ X`
- `hN : X ≤ N`

### `PhyslibQuantumMechanics.Collective.visibility`

Mix with a background of the same count, zero mean spins and zero
distinct-pair correlations. The mean count is unchanged.

```lean
theorem PhyslibQuantumMechanics.Collective.visibility (N X Z ZZ c s v : ℝ) :
  PhyslibQuantumMechanics.Collective.witness N (v * X) (v * Z) (v * ZZ + (1 - v) * N) c s =
    v * PhyslibQuantumMechanics.Collective.witness N X Z ZZ c s + (1 - v) * (2 * N)
```

### `PhyslibQuantumMechanics.Collective.visibility_iff`

Exact fixed-axis visibility threshold for an initially negative score.
For a physical mixture the signal fraction v lies between zero and one.

```lean
theorem PhyslibQuantumMechanics.Collective.visibility_iff {N X Z ZZ c s : ℝ} (hN : 0 < N)
  (hw : PhyslibQuantumMechanics.Collective.witness N X Z ZZ c s < 0) (v : ℝ) :
  PhyslibQuantumMechanics.Collective.witness N (v * X) (v * Z) (v * ZZ + (1 - v) * N) c s < 0 ↔
    2 * N / (2 * N - PhyslibQuantumMechanics.Collective.witness N X Z ZZ c s) < v
```

Hypotheses:

- `hN : 0 < N`
- `hw : PhyslibQuantumMechanics.Collective.witness N X Z ZZ c s < 0`
