# CHSH conditional on the past and the hidden state

Module `PhyslibQuantumMechanics.Nonlocality.CHSHConditional`, source [`PhyslibQuantumMechanics/Nonlocality/CHSHConditional.lean`](../../../PhyslibQuantumMechanics/Nonlocality/CHSHConditional.lean).

Each trial has two settings and two binary outputs. The observer knows the
past. A larger σ-algebra also fixes the two local response tables, which can
use arbitrary memory and shared randomness. Each setting pair still has
conditional probability at least ℓ given this larger σ-algebra. Marginal
frequencies alone do not imply this hypothesis.

For each setting pair, the event that the tables would lose there is known
in the larger σ-algebra. On that event a win costs at least that pair's
probability. At least one such event occurs. Conditioning back on just the
past gives the same upper bound without a finite hidden space or independent
trials.

### `PhyslibQuantumMechanics.CHSH.Record`

The pair of settings followed by the two scored outputs.

```lean
abbrev PhyslibQuantumMechanics.CHSH.Record : Type
```

Definition:

```lean
abbrev Record := (Bool × Bool) × (Bool × Bool)
```

### `PhyslibQuantumMechanics.CHSH.score`

One for a win and zero for a loss.

```lean
def PhyslibQuantumMechanics.CHSH.score (z : PhyslibQuantumMechanics.CHSH.Record) : ℝ
```

Definition:

```lean
def score (z : Record) : ℝ :=
  if win z.1.1 z.1.2 z.2.1 z.2.2 then 1 else 0
```

### `PhyslibQuantumMechanics.CHSH.selected`

Indicator that the selected pair of settings is s.

```lean
def PhyslibQuantumMechanics.CHSH.selected (s : Bool × Bool) (z : PhyslibQuantumMechanics.CHSH.Record) :
  ℝ
```

Definition:

```lean
def selected (s : Bool × Bool) (z : Record) : ℝ := if z.1 = s then 1 else 0
```

### `PhyslibQuantumMechanics.CHSH.LocalAt`

The responses may depend on the hidden information G and the local setting.
The floor on the four conditional probabilities is imposed *after* conditioning
on G, including the past H. No independence of the two setting bits is required.

```lean
def PhyslibQuantumMechanics.CHSH.LocalAt.{u_1} {Ω : Type u_1} [mΩ : MeasurableSpace Ω]
  (μ : MeasureTheory.Measure Ω) (H : MeasurableSpace Ω) (ℓ : ℝ)
  (z : Ω → PhyslibQuantumMechanics.CHSH.Record) : Prop
```

Definition:

```lean
def LocalAt (μ : Measure Ω) (H : MeasurableSpace Ω) (ℓ : ℝ) (z : Ω → Record) : Prop :=
  ∃ (G : MeasurableSpace Ω) (A B : Bool → Ω → Bool),
    H ≤ G ∧ G ≤ mΩ ∧ (∀ x, Measurable[G] (A x)) ∧ (∀ y, Measurable[G] (B y)) ∧
    (∀ᵐ ω ∂μ, (z ω).2 = (A (z ω).1.1 ω, B (z ω).1.2 ω)) ∧
    ∀ s, ∀ᵐ ω ∂μ, ℓ ≤ μ[selected s ∘ z | G] ω
```

### `PhyslibQuantumMechanics.CHSH.score_mem`

The score lies between zero and one, including on a trial with no clicks.

```lean
theorem PhyslibQuantumMechanics.CHSH.score_mem (z : PhyslibQuantumMechanics.CHSH.Record) :
  PhyslibQuantumMechanics.CHSH.score z ∈ Set.Icc 0 1
```

### `PhyslibQuantumMechanics.CHSH.score_integrable`

A measurable record has an integrable score on every probability space.

```lean
theorem PhyslibQuantumMechanics.CHSH.score_integrable.{u_1} {Ω : Type u_1} [mΩ : MeasurableSpace Ω]
  {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {z : Ω → PhyslibQuantumMechanics.CHSH.Record} (hz : Measurable z) :
  MeasureTheory.Integrable (PhyslibQuantumMechanics.CHSH.score ∘ z) μ
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hz : Measurable z`

### `PhyslibQuantumMechanics.CHSH.LocalAt.cond_score_le`

The local win ceiling under conditioning on the observed history.
G can contain a continuous hidden state and randomness retained from earlier trials.

```lean
theorem PhyslibQuantumMechanics.CHSH.LocalAt.cond_score_le.{u_1} {Ω : Type u_1} {H : MeasurableSpace Ω}
  [mΩ : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {z : Ω → PhyslibQuantumMechanics.CHSH.Record} {ℓ : ℝ}
  (h : PhyslibQuantumMechanics.CHSH.LocalAt μ H ℓ z) (hz : Measurable z) :
  ∀ᵐ (ω : Ω) ∂μ, μ[PhyslibQuantumMechanics.CHSH.score ∘ z | H] ω ≤ 1 - ℓ
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `h : PhyslibQuantumMechanics.CHSH.LocalAt μ H ℓ z`
- `hz : Measurable z`
