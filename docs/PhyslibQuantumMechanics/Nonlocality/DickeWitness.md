# A collective violation with CHSH-local two-spin marginals

Module `PhyslibQuantumMechanics.Nonlocality.DickeWitness`, source [`PhyslibQuantumMechanics/Nonlocality/DickeWitness.lean`](../../../PhyslibQuantumMechanics/Nonlocality/DickeWitness.lean).

On every ordered pair of the symmetric ten-spin preparation measure
cX ± sZ. Mix the preparation with white noise independently of the
settings. The two-spin projection of the white component is maximally
mixed. Its fraction is 1 − v, with the same v for every ordered pair.

A negative collective score rules out one set of local instructions
for all ten spins. Each pair separately still admits local instructions,
even for arbitrary projective axes. The collective test uses the full
ensemble and requires the particle-local hypothesis of `Collective`.

### `PhyslibQuantumMechanics.Dicke.moments`

Moments in Pauli units. The second moment of the Z sum includes
all ten self terms.

```lean
theorem PhyslibQuantumMechanics.Dicke.moments :
  PhyslibQuantumMechanics.TwoQubit.expect PhyslibQuantumMechanics.Dicke.pair
        PhyslibQuantumMechanics.Collective.σX 1 =
      9 / 16 ∧
    PhyslibQuantumMechanics.TwoQubit.expect PhyslibQuantumMechanics.Dicke.pair
          PhyslibQuantumMechanics.Collective.σZ 1 =
        0 ∧
      PhyslibQuantumMechanics.TwoQubit.expect PhyslibQuantumMechanics.Dicke.pair
            PhyslibQuantumMechanics.Collective.σZ PhyslibQuantumMechanics.Collective.σZ =
          -5 / 48 ∧
        PhyslibQuantumMechanics.TwoQubit.expect PhyslibQuantumMechanics.Dicke.pair
              PhyslibQuantumMechanics.Collective.σX PhyslibQuantumMechanics.Collective.σZ =
            0 ∧
          PhyslibQuantumMechanics.TwoQubit.expect PhyslibQuantumMechanics.Dicke.pair
              PhyslibQuantumMechanics.Collective.σZ PhyslibQuantumMechanics.Collective.σX =
            0
```

### `PhyslibQuantumMechanics.Dicke.collective_moments`

```lean
theorem PhyslibQuantumMechanics.Dicke.collective_moments :
  10 *
        PhyslibQuantumMechanics.TwoQubit.expect PhyslibQuantumMechanics.Dicke.pair
          PhyslibQuantumMechanics.Collective.σX 1 =
      45 / 8 ∧
    10 *
          PhyslibQuantumMechanics.TwoQubit.expect PhyslibQuantumMechanics.Dicke.pair
            PhyslibQuantumMechanics.Collective.σZ 1 =
        0 ∧
      10 +
          90 *
            PhyslibQuantumMechanics.TwoQubit.expect PhyslibQuantumMechanics.Dicke.pair
              PhyslibQuantumMechanics.Collective.σZ PhyslibQuantumMechanics.Collective.σZ =
        5 / 8
```

### `PhyslibQuantumMechanics.Dicke.experiment`

All two-spin probabilities, including preparation noise.

```lean
def PhyslibQuantumMechanics.Dicke.experiment (v : ↑(Set.Icc 0 1)) (c s : ℝ) :
  PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def experiment (c s : ℝ) := pairTable (depolarise pair v) c s
```

### `PhyslibQuantumMechanics.Dicke.probability`

```lean
theorem PhyslibQuantumMechanics.Dicke.probability (v : ↑(Set.Icc 0 1)) (c s : ℝ) (x y a b : Bool) :
  PhyslibQuantumMechanics.Dicke.experiment v c s x y a b =
    ↑v *
        PhyslibQuantumMechanics.Collective.pairTable PhyslibQuantumMechanics.Dicke.pair c s x y a
          b +
      (1 - ↑v) / 4
```

### `PhyslibQuantumMechanics.Dicke.valid_table`

```lean
theorem PhyslibQuantumMechanics.Dicke.valid_table (v : ↑(Set.Icc 0 1)) {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
  PhyslibQuantumMechanics.Fine.Valid (PhyslibQuantumMechanics.Dicke.experiment v c s)
```

Hypotheses:

- `h : c ^ 2 + s ^ 2 = 1`

### `PhyslibQuantumMechanics.Dicke.noisy_pair_local`

Each isolated pair admits a local model, for any two projective
axes per station, for the entire noise range.

```lean
theorem PhyslibQuantumMechanics.Dicke.noisy_pair_local (v : ↑(Set.Icc 0 1))
  {A B : Bool → PhyslibQuantumMechanics.TwoQubit.Axis} (ha : ∀ (x : Bool), ‖A x‖ = 1)
  (hb : ∀ (y : Bool), ‖B y‖ = 1) :
  PhyslibQuantumMechanics.TwoQubit.table
      (PhyslibQuantumMechanics.TwoQubit.depolarise PhyslibQuantumMechanics.Dicke.pair v) A B ∈
    PhyslibQuantumMechanics.Fine.localPolytope
```

Hypotheses:

- `ha : ∀ (x : Bool), ‖A x‖ = 1`
- `hb : ∀ (y : Bool), ‖B y‖ = 1`

### `PhyslibQuantumMechanics.Dicke.collective_score`

Exact quadratic in the common X component of the two unit axes.

```lean
theorem PhyslibQuantumMechanics.Dicke.collective_score (v : ↑(Set.Icc 0 1)) {c s : ℝ}
  (h : c ^ 2 + s ^ 2 = 1) :
  PhyslibQuantumMechanics.Collective.tableScore 10
      (PhyslibQuantumMechanics.Dicke.experiment v c s) =
    20 - 327 / 16 * ↑v + 75 / 4 * ↑v * (c - 3 / 10) ^ 2
```

Hypotheses:

- `h : c ^ 2 + s ^ 2 = 1`

### `PhyslibQuantumMechanics.Dicke.calibrated`

```lean
theorem PhyslibQuantumMechanics.Dicke.calibrated : (3 / 10) ^ 2 + (√91 / 10) ^ 2 = 1
```

### `PhyslibQuantumMechanics.Dicke.minimum`

Exact minimum within the common-axis family, including v = 0.

```lean
theorem PhyslibQuantumMechanics.Dicke.minimum (v : ↑(Set.Icc 0 1)) :
  IsLeast
    {r |
      ∃ c s,
        c ^ 2 + s ^ 2 = 1 ∧
          PhyslibQuantumMechanics.Collective.tableScore 10
              (PhyslibQuantumMechanics.Dicke.experiment v c s) =
            r}
    (20 - 327 / 16 * ↑v)
```

### `PhyslibQuantumMechanics.Dicke.detects_iff`

Threshold for this witness. A nonnegative score alone does not
establish a common ten-spin hidden-variable model.

```lean
theorem PhyslibQuantumMechanics.Dicke.detects_iff (v : ↑(Set.Icc 0 1)) :
  (∃ c s,
      c ^ 2 + s ^ 2 = 1 ∧
        PhyslibQuantumMechanics.Collective.tableScore 10
            (PhyslibQuantumMechanics.Dicke.experiment v c s) <
          0) ↔
    320 / 327 < ↑v
```

### `PhyslibQuantumMechanics.Dicke.separation`

Opposite verdicts for the two questions about locality on the
same measured pair table.

```lean
theorem PhyslibQuantumMechanics.Dicke.separation (v : ↑(Set.Icc 0 1)) (hv : 320 / 327 < ↑v) :
  PhyslibQuantumMechanics.Dicke.experiment v (3 / 10) (√91 / 10) ∈
      PhyslibQuantumMechanics.Fine.localPolytope ∧
    ¬PhyslibQuantumMechanics.Collective.TableLocal 10
        (PhyslibQuantumMechanics.Dicke.experiment v (3 / 10) (√91 / 10))
```

Hypotheses:

- `hv : 320 / 327 < ↑v`

### `PhyslibQuantumMechanics.Dicke.examples`

```lean
theorem PhyslibQuantumMechanics.Dicke.examples :
  PhyslibQuantumMechanics.Collective.tableScore 10
        (PhyslibQuantumMechanics.Dicke.experiment 1 (3 / 10) (√91 / 10)) =
      -7 / 16 ∧
    PhyslibQuantumMechanics.Collective.tableScore 10
          (PhyslibQuantumMechanics.Dicke.experiment ⟨99 / 100, ⋯⟩ (3 / 10) (√91 / 10)) =
        -373 / 1600 ∧
      PhyslibQuantumMechanics.Collective.tableScore 10
          (PhyslibQuantumMechanics.Dicke.experiment ⟨97 / 100, ⋯⟩ (3 / 10) (√91 / 10)) =
        281 / 1600
```
