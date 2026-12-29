# From a four-setting table to a monitored CHSH experiment

Module `PhyslibQuantumMechanics.Nonlocality.CircuitEvidence`, source [`PhyslibQuantumMechanics/Nonlocality/CircuitEvidence.lean`](../../../PhyslibQuantumMechanics/Nonlocality/CircuitEvidence.lean).

The input can be any conditional probability table for two binary
outputs and two binary settings per party. Sample the settings uniformly.
The record includes both outputs for every pair of settings.

* `records_score` computes the one-shot win probability.
* `miss_le` bounds the probability of no threshold crossing in a fixed
  number of independent repetitions.
* `false_alarm` controls all inspections under the separate local null
  with conditionally uniform settings, allowing arbitrary memory.

### `PhyslibQuantumMechanics.Circuit.moment`

Mean reciprocal multiplier when a win pays b/4 and a loss costs 3b/4.
Here p denotes the probability of winning the game.

```lean
def PhyslibQuantumMechanics.Circuit.moment (p b : ℝ) : ℝ
```

Definition:

```lean
def Circuit.moment (p b : ℝ) : ℝ :=
  p * (1 + b / 4)⁻¹ + (1 - p) * (1 - 3 * b / 4)⁻¹
```

### `PhyslibQuantumMechanics.Fine.Valid.records`

Joint law of uniformly sampled settings and the two recorded bits.

```lean
def PhyslibQuantumMechanics.Fine.Valid.records {p : PhyslibQuantumMechanics.Fine.Table}
  (h : PhyslibQuantumMechanics.Fine.Valid p) :
  MeasureTheory.Measure PhyslibQuantumMechanics.CHSH.Record
```

Definition:

```lean
def records : Measure Record := h.pmf.toMeasure
```

### `PhyslibQuantumMechanics.Fine.Valid.records_probability`

```lean
instance PhyslibQuantumMechanics.Fine.Valid.records_probability {p : PhyslibQuantumMechanics.Fine.Table}
  (h : PhyslibQuantumMechanics.Fine.Valid p) : MeasureTheory.IsProbabilityMeasure h.records
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Fine.Valid p`

### `PhyslibQuantumMechanics.Fine.Valid.records_atom`

Every cell carries one quarter of its conditional mass.

```lean
theorem PhyslibQuantumMechanics.Fine.Valid.records_atom {p : PhyslibQuantumMechanics.Fine.Table}
  (h : PhyslibQuantumMechanics.Fine.Valid p) (x y a b : Bool) :
  h.records.real {((x, y), a, b)} = p x y a b / 4
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Fine.Valid p`

### `PhyslibQuantumMechanics.Fine.Valid.records_score`

The measured win indicator has the same expectation as the uniform game.

```lean
theorem PhyslibQuantumMechanics.Fine.Valid.records_score {p : PhyslibQuantumMechanics.Fine.Table}
  (h : PhyslibQuantumMechanics.Fine.Valid p) :
  ∫ (z : PhyslibQuantumMechanics.CHSH.Record), PhyslibQuantumMechanics.CHSH.score z ∂h.records =
    PhyslibQuantumMechanics.CHSH.Settings.uniform.game p
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Fine.Valid p`

### `PhyslibQuantumMechanics.Fine.Valid.reciprocal`

One step of the reciprocal-product test.

```lean
theorem PhyslibQuantumMechanics.Fine.Valid.reciprocal {p : PhyslibQuantumMechanics.Fine.Table}
  (h : PhyslibQuantumMechanics.Fine.Valid p) (b : ℝ) :
  ∫ (z : PhyslibQuantumMechanics.CHSH.Record),
      (1 + b * PhyslibQuantumMechanics.CHSH.advantage (1 / 4) z)⁻¹ ∂h.records =
    PhyslibQuantumMechanics.Circuit.moment (PhyslibQuantumMechanics.CHSH.Settings.uniform.game p) b
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Fine.Valid p`

### `PhyslibQuantumMechanics.Fine.Valid.miss_le`

Independent shots of the specified table and a constant stake below one.
No symmetry or independence of the two outputs is required.

```lean
theorem PhyslibQuantumMechanics.Fine.Valid.miss_le {p : PhyslibQuantumMechanics.Fine.Table}
  (h : PhyslibQuantumMechanics.Fine.Valid p) {b c : ℝ} (hb : b ∈ Set.Ico 0 1) (hc : 0 < c) (n : ℕ) :
  (MeasureTheory.Measure.infinitePi fun x => h.records).real
      {ω |
        ∀ i ≤ n,
          (PhyslibQuantumMechanics.CHSH.readStream ⋯).evidence
              (PhyslibQuantumMechanics.CHSH.constantStake
                (PhyslibQuantumMechanics.CHSH.past PhyslibQuantumMechanics.CHSH.Record) b ⋯)
              (PhyslibQuantumMechanics.CHSH.advantage (1 / 4)) i ω <
            c} ≤
    c *
      PhyslibQuantumMechanics.Circuit.moment (PhyslibQuantumMechanics.CHSH.Settings.uniform.game p)
          b ^
        n
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Fine.Valid p`
- `hb : b ∈ Set.Ico 0 1`
- `hc : 0 < c`

### `PhyslibQuantumMechanics.Circuit.false_alarm`

An arbitrary local sequence with conditional setting floor 1/4.
The hypothesis is separate from the preparation and gate model.

```lean
theorem PhyslibQuantumMechanics.Circuit.false_alarm.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {F : MeasureTheory.Filtration ℕ m} {μ : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure μ] (R : PhyslibQuantumMechanics.CHSH.Run F)
  (h : R.Local μ (1 / 4)) :
  μ.real
      {ω |
        ∃ n,
          20 ≤
            R.evidence (PhyslibQuantumMechanics.CHSH.constantStake F (3 / 10) ⋯)
              (PhyslibQuantumMechanics.CHSH.advantage (1 / 4)) n ω} ≤
    1 / 20
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `h : R.Local μ (1 / 4)`
