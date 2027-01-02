# The evidence from one CHSH trial

Module `PhyslibQuantumMechanics.Nonlocality.CHSHFactor`, source [`PhyslibQuantumMechanics/Nonlocality/CHSHFactor.lean`](../../../PhyslibQuantumMechanics/Nonlocality/CHSHFactor.lean).

Subtract the local win ceiling from the win indicator and multiply the
difference by a stake in [0,1] chosen from the past. Adding one gives a
nonnegative factor of conditional mean at most one. The stake can depend
on earlier settings and outcomes. The bound would not justify choosing
it after seeing the current pair of settings.

### `PhyslibQuantumMechanics.CHSH.advantage`

Win indicator minus the local win ceiling at floor ℓ.

```lean
def PhyslibQuantumMechanics.CHSH.advantage (ℓ : ℝ) (z : PhyslibQuantumMechanics.CHSH.Record) : ℝ
```

Definition:

```lean
def advantage (ℓ : ℝ) (z : Record) : ℝ := score z - (1 - ℓ)
```

### `PhyslibQuantumMechanics.CHSH.advantage_abs`

The advantage lies in the unit ball, so even staking one cannot
make the product negative.

```lean
theorem PhyslibQuantumMechanics.CHSH.advantage_abs {ℓ : ℝ} (hℓ : ℓ ∈ Set.Icc 0 (1 / 4))
  (z : PhyslibQuantumMechanics.CHSH.Record) : |PhyslibQuantumMechanics.CHSH.advantage ℓ z| ≤ 1
```

Hypotheses:

- `hℓ : ℓ ∈ Set.Icc 0 (1 / 4)`

### `PhyslibQuantumMechanics.CHSH.LocalAt.cond_advantage_le`

Conditional advantage is nonpositive, allowing arbitrary shared memory.

```lean
theorem PhyslibQuantumMechanics.CHSH.LocalAt.cond_advantage_le.{u_1} {Ω : Type u_1} {H : MeasurableSpace Ω}
  [mΩ : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {ℓ : ℝ} {z : Ω → PhyslibQuantumMechanics.CHSH.Record}
  (h : PhyslibQuantumMechanics.CHSH.LocalAt μ H ℓ z) (hz : Measurable z) :
  μ[PhyslibQuantumMechanics.CHSH.advantage ℓ ∘ z | H] ≤ᵐ[μ] 0
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `h : PhyslibQuantumMechanics.CHSH.LocalAt μ H ℓ z`
- `hz : Measurable z`

### `PhyslibQuantumMechanics.CHSH.Stake`

A fraction of current wealth selected using the available history.

```lean
structure PhyslibQuantumMechanics.CHSH.Stake.{u_1} {Ω : Type u_1} (H : MeasurableSpace Ω) : Type u_1
```

Definition:

```lean
structure Stake (H : MeasurableSpace Ω) where
  /-- Fraction to stake on this trial. -/
  value : Ω → ℝ
  /-- Choosing the stake uses no information outside H. -/
  known : Measurable[H] value
  /-- No short selling or leverage. -/
  range : ∀ ω, value ω ∈ Set.Icc (0 : ℝ) 1
```

### `PhyslibQuantumMechanics.CHSH.Stake.fixed`

Constant stake, permitted at every history.

```lean
def PhyslibQuantumMechanics.CHSH.Stake.fixed.{u_1} {Ω : Type u_1} (H : MeasurableSpace Ω) (b : ℝ)
  (hb : b ∈ Set.Icc 0 1) : PhyslibQuantumMechanics.CHSH.Stake H
```

Definition:

```lean
def Stake.fixed (H : MeasurableSpace Ω) (b : ℝ) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    Stake H := ⟨fun _ => b, measurable_const, fun _ => hb⟩
```

### `PhyslibQuantumMechanics.CHSH.Stake.factor`

The multiplier is one plus the staked fraction times the signed score.

```lean
def PhyslibQuantumMechanics.CHSH.Stake.factor.{u_1} {Ω : Type u_1} {H : MeasurableSpace Ω}
  (b : PhyslibQuantumMechanics.CHSH.Stake H) (X : Ω → ℝ) : Ω → ℝ
```

Definition:

```lean
def Stake.factor (b : Stake H) (X : Ω → ℝ) : Ω → ℝ :=
  fun ω => 1 + b.value ω * X ω
```

### `PhyslibQuantumMechanics.CHSH.Stake.factor_mem`

A factor lies between zero and two for every score in [−1,1].

```lean
theorem PhyslibQuantumMechanics.CHSH.Stake.factor_mem.{u_1} {Ω : Type u_1} {H : MeasurableSpace Ω}
  {X : Ω → ℝ} (b : PhyslibQuantumMechanics.CHSH.Stake H) (hX : ∀ (ω : Ω), |X ω| ≤ 1) (ω : Ω) :
  b.factor X ω ∈ Set.Icc 0 2
```

Hypotheses:

- `hX : ∀ (ω : Ω), |X ω| ≤ 1`

### `PhyslibQuantumMechanics.CHSH.Stake.cond_factor`

The stake can be brought outside the conditional expectation.

```lean
theorem PhyslibQuantumMechanics.CHSH.Stake.cond_factor.{u_1} {Ω : Type u_1} {H : MeasurableSpace Ω}
  [mΩ : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {X : Ω → ℝ} (b : PhyslibQuantumMechanics.CHSH.Stake H) (hH : H ≤ mΩ)
  (hX : MeasureTheory.Integrable X μ) : μ[b.factor X | H] =ᵐ[μ] b.factor μ[X | H]
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hH : H ≤ mΩ`
- `hX : MeasureTheory.Integrable X μ`

### `PhyslibQuantumMechanics.CHSH.Stake.cond_factor_le`

Any integrable score of nonpositive conditional mean gives a multiplier
of conditional mean at most one.

```lean
theorem PhyslibQuantumMechanics.CHSH.Stake.cond_factor_le.{u_1} {Ω : Type u_1} {H : MeasurableSpace Ω}
  [mΩ : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {X : Ω → ℝ} (b : PhyslibQuantumMechanics.CHSH.Stake H) (hH : H ≤ mΩ)
  (hX : MeasureTheory.Integrable X μ) (h : μ[X | H] ≤ᵐ[μ] 0) : μ[b.factor X | H] ≤ᵐ[μ] 1
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hH : H ≤ mΩ`
- `hX : MeasureTheory.Integrable X μ`
- `h : μ[X | H] ≤ᵐ[μ] 0`

### `PhyslibQuantumMechanics.CHSH.LocalAt.cond_factor_le`

One step of the local test at setting floor ℓ with a predictable stake.

```lean
theorem PhyslibQuantumMechanics.CHSH.LocalAt.cond_factor_le.{u_1} {Ω : Type u_1} {H : MeasurableSpace Ω}
  [mΩ : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {ℓ : ℝ} {z : Ω → PhyslibQuantumMechanics.CHSH.Record}
  (h : PhyslibQuantumMechanics.CHSH.LocalAt μ H ℓ z) (hz : Measurable z)
  (b : PhyslibQuantumMechanics.CHSH.Stake H) :
  μ[b.factor (PhyslibQuantumMechanics.CHSH.advantage ℓ ∘ z) | H] ≤ᵐ[μ] 1
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `h : PhyslibQuantumMechanics.CHSH.LocalAt μ H ℓ z`
- `hz : Measurable z`
