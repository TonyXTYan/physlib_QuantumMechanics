# Sequential CHSH tests with memory

Module `PhyslibQuantumMechanics.Nonlocality.CHSHAnytime`, source [`PhyslibQuantumMechanics/Nonlocality/CHSHAnytime.lean`](../../../PhyslibQuantumMechanics/Nonlocality/CHSHAnytime.lean).

Before trial i the observer knows F i and fixes a stake in [0,1]. By
time i + 1 the complete record is available. The local null allows new
hidden information and new response tables at every step, subject to the
conditional floor on the settings. Neither the win rate nor the device
state needs to be stationary.

Use the win advantage for a general floor or, under uniform settings,
the gain over two constant answers. The crossing bound covers all times
for one prespecified strategy. To choose between strategies after seeing
the data, allocate error levels in advance as in `ville_family`.

### `PhyslibQuantumMechanics.CHSH.Run`

Complete records, available at the end of each trial.

```lean
structure PhyslibQuantumMechanics.CHSH.Run.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω]
  (F : MeasureTheory.Filtration ℕ m) : Type u_1
```

Definition:

```lean
structure Run (F : Filtration ℕ m) where
  /-- Both settings and both scored outputs. -/
  read : ℕ → Ω → Record
  /-- At time i + 1 the observer knows record i. -/
  known : ∀ i, Measurable[F (i+1)] (read i)
```

### `PhyslibQuantumMechanics.CHSH.Strategy`

A predictable sequence of fractions, which can change after each record.

```lean
abbrev PhyslibQuantumMechanics.CHSH.Strategy.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω]
  (F : MeasureTheory.Filtration ℕ m) : Type u_1
```

Definition:

```lean
abbrev Strategy (F : Filtration ℕ m) := (i : ℕ) → Stake (F i)
```

### `PhyslibQuantumMechanics.CHSH.constantStake`

A fixed fraction for all trials.

```lean
def PhyslibQuantumMechanics.CHSH.constantStake.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω]
  (F : MeasureTheory.Filtration ℕ m) (b : ℝ) (hb : b ∈ Set.Icc 0 1) :
  PhyslibQuantumMechanics.CHSH.Strategy F
```

Definition:

```lean
def constantStake (F : Filtration ℕ m) (b : ℝ) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    Strategy F := fun _ => Stake.fixed _ b hb
```

### `PhyslibQuantumMechanics.CHSH.Run.Local`

Locality and the conditional setting floor at each stage of the experiment.

```lean
def PhyslibQuantumMechanics.CHSH.Run.Local.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {F : MeasureTheory.Filtration ℕ m} (R : PhyslibQuantumMechanics.CHSH.Run F)
  (μ : MeasureTheory.Measure Ω) (ℓ : ℝ) : Prop
```

Definition:

```lean
def Local (μ : Measure Ω) (ℓ : ℝ) : Prop := ∀ n, LocalAt μ (F n) ℓ (R.read n)
```

### `PhyslibQuantumMechanics.CHSH.Run.factors`

One multiplier per trial, including trials where neither station clicks.

```lean
def PhyslibQuantumMechanics.CHSH.Run.factors.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {F : MeasureTheory.Filtration ℕ m} (R : PhyslibQuantumMechanics.CHSH.Run F)
  (b : PhyslibQuantumMechanics.CHSH.Strategy F) (X : PhyslibQuantumMechanics.CHSH.Record → ℝ)
  (i : ℕ) : Ω → ℝ
```

Definition:

```lean
def factors (X : Record → ℝ) (i : ℕ) : Ω → ℝ := (b i).factor (X ∘ R.read i)
```

### `PhyslibQuantumMechanics.CHSH.Run.evidence`

Cumulative evidence after n recorded trials.

```lean
def PhyslibQuantumMechanics.CHSH.Run.evidence.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {F : MeasureTheory.Filtration ℕ m} (R : PhyslibQuantumMechanics.CHSH.Run F)
  (b : PhyslibQuantumMechanics.CHSH.Strategy F) (X : PhyslibQuantumMechanics.CHSH.Record → ℝ) :
  ℕ → Ω → ℝ
```

Definition:

```lean
def evidence (X : Record → ℝ) : ℕ → Ω → ℝ := capital (R.factors b X)
```

### `PhyslibQuantumMechanics.CHSH.Run.measurable`

A record is measurable on the full sample space.

```lean
theorem PhyslibQuantumMechanics.CHSH.Run.measurable.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {F : MeasureTheory.Filtration ℕ m} (R : PhyslibQuantumMechanics.CHSH.Run F) (i : ℕ) :
  Measurable (R.read i)
```

### `PhyslibQuantumMechanics.CHSH.Run.bounded`

The factors are observed in time and remain between zero and two.

```lean
theorem PhyslibQuantumMechanics.CHSH.Run.bounded.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {F : MeasureTheory.Filtration ℕ m} (R : PhyslibQuantumMechanics.CHSH.Run F)
  (b : PhyslibQuantumMechanics.CHSH.Strategy F) {X : PhyslibQuantumMechanics.CHSH.Record → ℝ}
  (hx : ∀ (z : PhyslibQuantumMechanics.CHSH.Record), |X z| ≤ 1) :
  PhyslibQuantumMechanics.Factors F (R.factors b X)
```

Hypotheses:

- `hx : ∀ (z : PhyslibQuantumMechanics.CHSH.Record), |X z| ≤ 1`

### `PhyslibQuantumMechanics.CHSH.Run.test`

The product for any bounded score with nonpositive conditional drift
is a test supermartingale.

```lean
theorem PhyslibQuantumMechanics.CHSH.Run.test.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {F : MeasureTheory.Filtration ℕ m} {μ : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure μ] (R : PhyslibQuantumMechanics.CHSH.Run F)
  (b : PhyslibQuantumMechanics.CHSH.Strategy F) {X : PhyslibQuantumMechanics.CHSH.Record → ℝ}
  (hx : ∀ (z : PhyslibQuantumMechanics.CHSH.Record), |X z| ≤ 1)
  (h : ∀ (i : ℕ), μ[X ∘ R.read i | ↑F i] ≤ᵐ[μ] 0) :
  MeasureTheory.Supermartingale (R.evidence b X) F μ
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hx : ∀ (z : PhyslibQuantumMechanics.CHSH.Record), |X z| ≤ 1`
- `h : ∀ (i : ℕ), μ[X ∘ R.read i | ↑F i] ≤ᵐ[μ] 0`

### `PhyslibQuantumMechanics.CHSH.Run.advantage_test`

Conditional locality makes the win-advantage product a nonnegative
supermartingale with initial value one.

```lean
theorem PhyslibQuantumMechanics.CHSH.Run.advantage_test.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {F : MeasureTheory.Filtration ℕ m} {μ : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure μ] (R : PhyslibQuantumMechanics.CHSH.Run F)
  (b : PhyslibQuantumMechanics.CHSH.Strategy F) {ℓ : ℝ} (hℓ : ℓ ∈ Set.Icc 0 (1 / 4))
  (h : R.Local μ ℓ) :
  MeasureTheory.Supermartingale (R.evidence b (PhyslibQuantumMechanics.CHSH.advantage ℓ)) F μ
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hℓ : ℓ ∈ Set.Icc 0 (1 / 4)`
- `h : R.Local μ ℓ`

### `PhyslibQuantumMechanics.CHSH.Run.anytime`

False-alarm probability for all inspections and any stopping policy,
including for an imperfect source of settings.

```lean
theorem PhyslibQuantumMechanics.CHSH.Run.anytime.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {F : MeasureTheory.Filtration ℕ m} {μ : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure μ] (R : PhyslibQuantumMechanics.CHSH.Run F)
  (b : PhyslibQuantumMechanics.CHSH.Strategy F) {c ℓ : ℝ} (hℓ : ℓ ∈ Set.Icc 0 (1 / 4))
  (h : R.Local μ ℓ) (hc : 0 < c) :
  μ.real {ω | ∃ n, c ≤ R.evidence b (PhyslibQuantumMechanics.CHSH.advantage ℓ) n ω} ≤ 1 / c
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hℓ : ℓ ∈ Set.Icc 0 (1 / 4)`
- `h : R.Local μ ℓ`
- `hc : 0 < c`

### `PhyslibQuantumMechanics.CHSH.Run.anytime_change`

When each pair has conditional probability one quarter, subtract
the constant-answer win on the very same settings. The result retains
the crossing guarantee while double misses have factor one.

```lean
theorem PhyslibQuantumMechanics.CHSH.Run.anytime_change.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {F : MeasureTheory.Filtration ℕ m} {μ : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure μ] (R : PhyslibQuantumMechanics.CHSH.Run F)
  (b : PhyslibQuantumMechanics.CHSH.Strategy F) {c : ℝ} (h : R.Local μ (1 / 4)) (hc : 0 < c) :
  μ.real {ω | ∃ n, c ≤ R.evidence b PhyslibQuantumMechanics.CHSH.change n ω} ≤ 1 / c
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `h : R.Local μ (1 / 4)`
- `hc : 0 < c`

### `PhyslibQuantumMechanics.CHSH.memory_anytime`

An explicit local experiment with shared memory and a five per cent
false-alarm bound even when evidence is monitored indefinitely.

```lean
theorem PhyslibQuantumMechanics.CHSH.memory_anytime
  (b : PhyslibQuantumMechanics.CHSH.Strategy (PhyslibQuantumMechanics.CHSH.past (Bool × Bool))) :
  have R :=
    { read := PhyslibQuantumMechanics.CHSH.memoryTrial,
      known := PhyslibQuantumMechanics.CHSH.memoryTrial_known };
  (MeasureTheory.Measure.infinitePi fun x => PhyslibQuantumMechanics.CHSH.fairPair).real
      {ω | ∃ n, 20 ≤ R.evidence b (PhyslibQuantumMechanics.CHSH.advantage (1 / 4)) n ω} ≤
    1 / 20
```
