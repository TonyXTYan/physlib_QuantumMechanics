# A monitored CHSH circuit with a certified shot count

Module `PhyslibQuantumMechanics.Nonlocality.CircuitShots`, source [`PhyslibQuantumMechanics/Nonlocality/CircuitShots.lean`](../../../PhyslibQuantumMechanics/Nonlocality/CircuitShots.lean).

For independent repetitions under the specified alternative, the
chance of no crossing of 20 is at most five per cent by shot 349
with the ideal circuit and stake 3/10, or shot 1129 with the example
noise and stake 1/6. No fixed stake in [0,1) gives this particular
reciprocal-moment certificate at a smaller count in either case.
These are sufficient counts for the test itself.

### `PhyslibQuantumMechanics.Circuit.moment_upper`

The one-step reciprocal mean is below this rational bound.

```lean
theorem PhyslibQuantumMechanics.Circuit.moment_upper :
  PhyslibQuantumMechanics.Circuit.moment
      (PhyslibQuantumMechanics.CHSH.Settings.uniform.game PhyslibQuantumMechanics.Circuit.ideal)
      (3 / 10) ≤
    0.98297
```

### `PhyslibQuantumMechanics.Circuit.moment_lower`

Uniform lower bound across all allowed fixed stakes.

```lean
theorem PhyslibQuantumMechanics.Circuit.moment_lower {b : ℝ} (hb : b ∈ Set.Ico 0 1) :
  0.98296 ≤
    PhyslibQuantumMechanics.Circuit.moment
      (PhyslibQuantumMechanics.CHSH.Settings.uniform.game PhyslibQuantumMechanics.Circuit.ideal) b
```

Hypotheses:

- `hb : b ∈ Set.Ico 0 1`

### `PhyslibQuantumMechanics.Circuit.minimum`

Any smaller shot count fails the reciprocal-moment criterion with the
same threshold 20, error budget 1/20 and constant stake below one.

```lean
theorem PhyslibQuantumMechanics.Circuit.minimum {n : ℕ} {b : ℝ} (hb : b ∈ Set.Ico 0 1)
  (h :
    20 *
        PhyslibQuantumMechanics.Circuit.moment
            (PhyslibQuantumMechanics.CHSH.Settings.uniform.game
              PhyslibQuantumMechanics.Circuit.ideal)
            b ^
          n ≤
      1 / 20) :
  349 ≤ n
```

Hypotheses:

- `hb : b ∈ Set.Ico 0 1`
- `h : 20 * PhyslibQuantumMechanics.Circuit.moment (PhyslibQuantumMechanics.CHSH.Settings.uniform.game PhyslibQuantumMechanics.Circuit.ideal) b ^ n ≤ 1 / 20`

### `PhyslibQuantumMechanics.Circuit.miss`

Independent shots of the ideal circuit with uniform setting pairs.

```lean
theorem PhyslibQuantumMechanics.Circuit.miss :
  (MeasureTheory.Measure.infinitePi fun x => PhyslibQuantumMechanics.Circuit.valid.records).real
      {ω |
        ∀ i ≤ 349,
          (PhyslibQuantumMechanics.CHSH.readStream ⋯).evidence
              (PhyslibQuantumMechanics.CHSH.constantStake
                (PhyslibQuantumMechanics.CHSH.past PhyslibQuantumMechanics.CHSH.Record) (3 / 10) ⋯)
              (PhyslibQuantumMechanics.CHSH.advantage (1 / 4)) i ω <
            20} ≤
    1 / 20
```

### `PhyslibQuantumMechanics.Circuit.Noise.sample`

Independent example channels on both wires. The probabilities are
1.99% decay, 1% phase flip, 1% depolarisation and 1% or 2% readout
confusion according to the input bit.

```lean
def PhyslibQuantumMechanics.Circuit.Noise.sample : PhyslibQuantumMechanics.Circuit.Noise
```

Definition:

```lean
def sample : Noise := ⟨0.0199, 0.01, 0.99, 0.01, 0.02, by norm_num⟩
```

### `PhyslibQuantumMechanics.Circuit.Noise.sample_game`

An enclosure tight enough to determine the certified shot count.

```lean
theorem PhyslibQuantumMechanics.Circuit.Noise.sample_game :
  PhyslibQuantumMechanics.CHSH.Settings.uniform.game
      (PhyslibQuantumMechanics.Circuit.Noise.sample.table
        PhyslibQuantumMechanics.Circuit.Noise.sample) ∈
    Set.Icc 0.810214 0.810215
```

### `PhyslibQuantumMechanics.Circuit.Noise.sample_violation`

The noisy score still violates the classical bound.

```lean
theorem PhyslibQuantumMechanics.Circuit.Noise.sample_violation :
  2.48 <
    PhyslibQuantumMechanics.Fine.score
      (PhyslibQuantumMechanics.Circuit.Noise.sample.table
        PhyslibQuantumMechanics.Circuit.Noise.sample)
      false false
```

### `PhyslibQuantumMechanics.Circuit.Noise.white_control`

A local control. Replacing the first qubit by the maximally mixed
state gives white noise with ideal readout and a clean second wire.

```lean
theorem PhyslibQuantumMechanics.Circuit.Noise.white_control :
  { decay := 0, phase := 0, keep := 0, up := 0, down := 0, rates := ⋯ }.table
      PhyslibQuantumMechanics.Circuit.Noise.clean ∈
    PhyslibQuantumMechanics.Fine.localPolytope
```

### `PhyslibQuantumMechanics.Circuit.Noise.sample_minimum`

The reciprocal criterion for this noisy circuit cannot certify a
smaller shot count at any fixed allowed stake.

```lean
theorem PhyslibQuantumMechanics.Circuit.Noise.sample_minimum {n : ℕ} {b : ℝ} (hb : b ∈ Set.Ico 0 1)
  (h :
    20 *
        PhyslibQuantumMechanics.Circuit.moment
            (PhyslibQuantumMechanics.CHSH.Settings.uniform.game
              (PhyslibQuantumMechanics.Circuit.Noise.sample.table
                PhyslibQuantumMechanics.Circuit.Noise.sample))
            b ^
          n ≤
      1 / 20) :
  1129 ≤ n
```

Hypotheses:

- `hb : b ∈ Set.Ico 0 1`
- `h : 20 * PhyslibQuantumMechanics.Circuit.moment (PhyslibQuantumMechanics.CHSH.Settings.uniform.game (PhyslibQuantumMechanics.Circuit.Noise.sample.table PhyslibQuantumMechanics.Circuit.Noise.sample)) b ^ n ≤ 1 / 20`

### `PhyslibQuantumMechanics.Circuit.Noise.sample_miss`

Use a smaller stake to account for the lower win probability.

```lean
theorem PhyslibQuantumMechanics.Circuit.Noise.sample_miss :
  (MeasureTheory.Measure.infinitePi fun x => ⋯.records).real
      {ω |
        ∀ i ≤ 1129,
          (PhyslibQuantumMechanics.CHSH.readStream ⋯).evidence
              (PhyslibQuantumMechanics.CHSH.constantStake
                (PhyslibQuantumMechanics.CHSH.past PhyslibQuantumMechanics.CHSH.Record) (1 / 6) ⋯)
              (PhyslibQuantumMechanics.CHSH.advantage (1 / 4)) i ω <
            20} ≤
    1 / 20
```

### `PhyslibQuantumMechanics.Circuit.Noise.sample_false_alarm`

A separate local experiment can carry memory across trials.
Prespecify either this stake or 3/10 before inspecting the run.

```lean
theorem PhyslibQuantumMechanics.Circuit.Noise.sample_false_alarm.{u_1} {Ω : Type u_1}
  [m : MeasurableSpace Ω] {F : MeasureTheory.Filtration ℕ m} {μ : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure μ] (R : PhyslibQuantumMechanics.CHSH.Run F)
  (h : R.Local μ (1 / 4)) :
  μ.real
      {ω |
        ∃ n,
          20 ≤
            R.evidence (PhyslibQuantumMechanics.CHSH.constantStake F (1 / 6) ⋯)
              (PhyslibQuantumMechanics.CHSH.advantage (1 / 4)) n ω} ≤
    1 / 20
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `h : R.Local μ (1 / 4)`
