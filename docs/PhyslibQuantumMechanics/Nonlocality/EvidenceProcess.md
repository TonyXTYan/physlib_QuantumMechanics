# Products of conditional evidence factors

Module `PhyslibQuantumMechanics.Nonlocality.EvidenceProcess`, source [`PhyslibQuantumMechanics/Nonlocality/EvidenceProcess.lean`](../../../PhyslibQuantumMechanics/Nonlocality/EvidenceProcess.lean).

Factor i is available after trial i, at time i + 1. The product at time
zero is one. A uniform upper bound on the factors gives integrability at
each finite time. If each factor has conditional mean at most one, the
products form a nonnegative supermartingale. An alternative law can give
a separate bound on the chance of missing a signal by a given horizon,
using the conditional means of the reciprocal factors.

### `PhyslibQuantumMechanics.capital`

Product after exactly n trials. The next factor has index n.

```lean
def PhyslibQuantumMechanics.capital.{u_1} {Ω : Type u_1} (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ
```

Definition:

```lean
def capital (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∏ i ∈ Finset.range n, f i ω
```

### `PhyslibQuantumMechanics.capital_zero`

Initial wealth, independent of the outcome.

```lean
theorem PhyslibQuantumMechanics.capital_zero.{u_1} {Ω : Type u_1} (f : ℕ → Ω → ℝ) (ω : Ω) :
  PhyslibQuantumMechanics.capital f 0 ω = 1
```

### `PhyslibQuantumMechanics.capital_succ`

Multiplicative update by a single trial.

```lean
theorem PhyslibQuantumMechanics.capital_succ.{u_1} {Ω : Type u_1} (f : ℕ → Ω → ℝ) (n : ℕ) :
  PhyslibQuantumMechanics.capital f (n + 1) = PhyslibQuantumMechanics.capital f n * f n
```

### `PhyslibQuantumMechanics.Factors`

Uniformly bounded nonnegative factors, each observable after its trial.
This property does not restrict the law of the observations.

```lean
structure PhyslibQuantumMechanics.Factors.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω]
  (F : MeasureTheory.Filtration ℕ m) (f : ℕ → Ω → ℝ) : Prop
```

Definition:

```lean
structure Factors (F : Filtration ℕ m) (f : ℕ → Ω → ℝ) : Prop where
  /-- No use of future observations in a factor. -/
  known : ∀ n, Measurable[F (n+1)] (f n)
  /-- Factors cannot make wealth negative. -/
  nonneg : ∀ n ω, 0 ≤ f n ω
  /-- One common finite upper bound. -/
  bound : ∃ C : ℝ, ∀ n ω, f n ω ≤ C
```

### `PhyslibQuantumMechanics.Factors.adapted`

The product is observable from the information at time n.

```lean
theorem PhyslibQuantumMechanics.Factors.adapted.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {F : MeasureTheory.Filtration ℕ m} {f : ℕ → Ω → ℝ} (hf : PhyslibQuantumMechanics.Factors F f) :
  MeasureTheory.StronglyAdapted F (PhyslibQuantumMechanics.capital f)
```

Hypotheses:

- `hf : PhyslibQuantumMechanics.Factors F f`

### `PhyslibQuantumMechanics.Factors.capital_nonneg`

A nonnegative product on every path.

```lean
theorem PhyslibQuantumMechanics.Factors.capital_nonneg.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {F : MeasureTheory.Filtration ℕ m} {f : ℕ → Ω → ℝ} (hf : PhyslibQuantumMechanics.Factors F f)
  (n : ℕ) (ω : Ω) : 0 ≤ PhyslibQuantumMechanics.capital f n ω
```

Hypotheses:

- `hf : PhyslibQuantumMechanics.Factors F f`

### `PhyslibQuantumMechanics.Factors.integrable`

Each factor is integrable for every probability law on the space.

```lean
theorem PhyslibQuantumMechanics.Factors.integrable.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {F : MeasureTheory.Filtration ℕ m} {μ : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : PhyslibQuantumMechanics.Factors F f)
  (n : ℕ) : MeasureTheory.Integrable (f n) μ
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hf : PhyslibQuantumMechanics.Factors F f`

### `PhyslibQuantumMechanics.Factors.capital_integrable`

At each finite time the product is integrable. No infinite product is taken.

```lean
theorem PhyslibQuantumMechanics.Factors.capital_integrable.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {F : MeasureTheory.Filtration ℕ m} {μ : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : PhyslibQuantumMechanics.Factors F f)
  (n : ℕ) : MeasureTheory.Integrable (PhyslibQuantumMechanics.capital f n) μ
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hf : PhyslibQuantumMechanics.Factors F f`

### `PhyslibQuantumMechanics.Factors.capital_step`

Given the past, the next mean wealth is at most the current wealth
times the conditional upper bound on the mean multiplier.

```lean
theorem PhyslibQuantumMechanics.Factors.capital_step.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {F : MeasureTheory.Filtration ℕ m} {μ : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : PhyslibQuantumMechanics.Factors F f)
  (n : ℕ) {r : ℝ} (h : μ[f n | ↑F n] ≤ᵐ[μ] fun x => r) :
  μ[PhyslibQuantumMechanics.capital f (n + 1) | ↑F n] ≤ᵐ[μ] fun ω =>
    PhyslibQuantumMechanics.capital f n ω * r
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hf : PhyslibQuantumMechanics.Factors F f`
- `h : μ[f n | ↑F n] ≤ᵐ[μ] fun x => r`

### `PhyslibQuantumMechanics.Factors.supermartingale`

Conditional control at every step suffices for a supermartingale,
even with arbitrary dependence on the past.

```lean
theorem PhyslibQuantumMechanics.Factors.supermartingale.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {F : MeasureTheory.Filtration ℕ m} {μ : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : PhyslibQuantumMechanics.Factors F f)
  (h : ∀ (n : ℕ), μ[f n | ↑F n] ≤ᵐ[μ] 1) :
  MeasureTheory.Supermartingale (PhyslibQuantumMechanics.capital f) F μ
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hf : PhyslibQuantumMechanics.Factors F f`
- `h : ∀ (n : ℕ), μ[f n | ↑F n] ≤ᵐ[μ] 1`

### `PhyslibQuantumMechanics.Factors.anytime`

The probability of ever reaching c is at most its reciprocal.

```lean
theorem PhyslibQuantumMechanics.Factors.anytime.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {F : MeasureTheory.Filtration ℕ m} {μ : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : PhyslibQuantumMechanics.Factors F f)
  (h : ∀ (n : ℕ), μ[f n | ↑F n] ≤ᵐ[μ] 1) {c : ℝ} (hc : 0 < c) :
  μ.real {ω | ∃ n, c ≤ PhyslibQuantumMechanics.capital f n ω} ≤ 1 / c
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hf : PhyslibQuantumMechanics.Factors F f`
- `h : ∀ (n : ℕ), μ[f n | ↑F n] ≤ᵐ[μ] 1`
- `hc : 0 < c`

### `PhyslibQuantumMechanics.Factors.mean_le`

A common upper bound r on conditional means gives r raised to the
number of trials as an upper bound on the mean product.

```lean
theorem PhyslibQuantumMechanics.Factors.mean_le.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {F : MeasureTheory.Filtration ℕ m} {μ : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : PhyslibQuantumMechanics.Factors F f)
  {r : ℝ} (hr : 0 ≤ r) (h : ∀ (n : ℕ), μ[f n | ↑F n] ≤ᵐ[μ] fun x => r) (n : ℕ) :
  ∫ (ω : Ω), PhyslibQuantumMechanics.capital f n ω ∂μ ≤ r ^ n
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hf : PhyslibQuantumMechanics.Factors F f`
- `hr : 0 ≤ r`
- `h : ∀ (n : ℕ), μ[f n | ↑F n] ≤ᵐ[μ] fun x => r`

### `PhyslibQuantumMechanics.miss_by`

Power under a separate alternative. Positive multipliers with bounded
reciprocals and conditional reciprocal mean at most r give a miss probability
at most c rⁿ by time n. This is useful for r < 1.

```lean
theorem PhyslibQuantumMechanics.miss_by.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {F : MeasureTheory.Filtration ℕ m} {μ : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} {r c : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
  (hp : ∀ (n : ℕ) (ω : Ω), 0 < f n ω) (hf : PhyslibQuantumMechanics.Factors F fun n ω => (f n ω)⁻¹)
  (h : ∀ (n : ℕ), μ[fun ω => (f n ω)⁻¹ | ↑F n] ≤ᵐ[μ] fun x => r) (n : ℕ) :
  μ.real {ω | ∀ i ≤ n, PhyslibQuantumMechanics.capital f i ω < c} ≤ c * r ^ n
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hc : 0 < c`
- `hr : 0 ≤ r`
- `hp : ∀ (n : ℕ) (ω : Ω), 0 < f n ω`
- `hf : PhyslibQuantumMechanics.Factors F fun n ω => (f n ω)⁻¹`
- `h : ∀ (n : ℕ), μ[fun ω => (f n ω)⁻¹ | ↑F n] ≤ᵐ[μ] fun x => r`
