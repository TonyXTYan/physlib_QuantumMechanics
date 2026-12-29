# Reducing measurable independent sources to four response plans per side

Module `PhyslibQuantumMechanics.Nonlocality.NetworkReduction`, source [`PhyslibQuantumMechanics/Nonlocality/NetworkReduction.lean`](../../../PhyslibQuantumMechanics/Nonlocality/NetworkReduction.lean).

Allow arbitrary probability spaces for the two sources and measurable,
possibly stochastic response laws at all three stations. Integrate against
the product measure. For each source, sample a potential answer for each
of its two settings. The resulting two-bit plan reproduces the response
at whichever setting is chosen. The plans remain independent.

Average the central response conditional on these two plans. A pair with
zero weight may be given any central response. The resulting finite
model has deterministic edges and reproduces every cell of the original
table. Conversely every finite model has a realisation on discrete
probability spaces.

### `PhyslibQuantumMechanics.Network.Responses`

Measurable stochastic station responses for arbitrary hidden spaces.
The same responses and source laws serve all four pairs of settings.

```lean
structure PhyslibQuantumMechanics.Network.Responses.{u_3, u_4} (Ω : Type u_3) (Ξ : Type u_4)
  [MeasurableSpace Ω] [MeasurableSpace Ξ] : Type (max u_3 u_4)
```

Definition:

```lean
structure Responses (Ω Ξ : Type*) [MeasurableSpace Ω] [MeasurableSpace Ξ] where
  /-- Alice's conditional law at either setting. -/
  alice : Bit → Ω → Weights Bit
  /-- The centre may depend on both hidden variables. -/
  bob : Ω × Ξ → Weights Bits
  /-- Charlie's conditional law at either setting. -/
  charlie : Bit → Ξ → Weights Bit
  /-- Alice's probabilities are measurable in the left variable. -/
  ma : ∀ x a, Measurable fun i => (alice x i).mass a
  /-- Central probabilities are jointly measurable. -/
  mb : ∀ b, Measurable fun ij => (bob ij).mass b
  /-- Charlie's probabilities are measurable in the right variable. -/
  mc : ∀ z c, Measurable fun j => (charlie z j).mass c
```

### `PhyslibQuantumMechanics.Network.Weights.mass_le_one`

Each elementary probability is at most one.

```lean
theorem PhyslibQuantumMechanics.Network.Weights.mass_le_one.{u_3} {ι : Type u_3} [Fintype ι]
  (w : PhyslibQuantumMechanics.Network.Weights ι) (i : ι) : w.mass i ≤ 1
```

### `PhyslibQuantumMechanics.Network.Weights.plans`

Assign both potential outcomes by independent sampling conditional
on the source. This is one possible coupling of the two responses.

```lean
def PhyslibQuantumMechanics.Network.Weights.plans
  (A :
    PhyslibQuantumMechanics.Network.Bit →
      PhyslibQuantumMechanics.Network.Weights PhyslibQuantumMechanics.Network.Bit) :
  PhyslibQuantumMechanics.Network.Weights PhyslibQuantumMechanics.Network.Bits
```

Definition:

```lean
def plans (A : Bit → Weights Bit) : Weights Bits where
  mass p := (A 0).mass p.1 * (A 1).mass p.2
  nonneg p := mul_nonneg ((A 0).nonneg p.1) ((A 1).nonneg p.2)
  total := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, total, mul_one]
```

### `PhyslibQuantumMechanics.Network.Weights.read`

A deterministic local response, selecting the entry at the chosen setting.

```lean
def PhyslibQuantumMechanics.Network.Weights.read (x : PhyslibQuantumMechanics.Network.Bit)
  (p : PhyslibQuantumMechanics.Network.Bits) :
  PhyslibQuantumMechanics.Network.Weights PhyslibQuantumMechanics.Network.Bit
```

Definition:

```lean
def read (x : Bit) (p : Bits) : Weights Bit where
  mass a := if a = middle p x then 1 else 0
  nonneg a := by split <;> norm_num
  total := by simp
```

### `PhyslibQuantumMechanics.Network.Weights.read_plans`

Reading a random plan recovers the original stochastic response.

```lean
theorem PhyslibQuantumMechanics.Network.Weights.read_plans
  (A :
    PhyslibQuantumMechanics.Network.Bit →
      PhyslibQuantumMechanics.Network.Weights PhyslibQuantumMechanics.Network.Bit)
  (x a : PhyslibQuantumMechanics.Network.Bit) :
  ∑ p,
      (PhyslibQuantumMechanics.Network.Weights.read x p).mass a *
        (PhyslibQuantumMechanics.Network.Weights.plans A).mass p =
    (A x).mass a
```

### `PhyslibQuantumMechanics.Network.Weights.average`

Average any measurable finite law over the hidden source.

```lean
def PhyslibQuantumMechanics.Network.Weights.average.{u_1, u_3} {Ω : Type u_1} [MeasurableSpace Ω]
  {ι : Type u_3} [Fintype ι] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (w : Ω → PhyslibQuantumMechanics.Network.Weights ι)
  (h : ∀ (i : ι), Measurable fun t => (w t).mass i) : PhyslibQuantumMechanics.Network.Weights ι
```

Definition:

```lean
def average {ι : Type*} [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : Ω → Weights ι) (h : ∀ i, Measurable fun t => (w t).mass i) : Weights ι where
  mass i := ∫ t, (w t).mass i ∂μ
  nonneg i := integral_nonneg fun t => (w t).nonneg i
  total := by
    rw [← integral_finsetSum _ (fun i _ => mass_integrable μ w i (h i))]
    simp [total]
```

### `PhyslibQuantumMechanics.Network.Weights.product`

Product distribution on two finite sets.

```lean
def PhyslibQuantumMechanics.Network.Weights.product.{u_3, u_4} {ι : Type u_3} {κ : Type u_4} [Fintype ι]
  [Fintype κ] (w : PhyslibQuantumMechanics.Network.Weights ι)
  (v : PhyslibQuantumMechanics.Network.Weights κ) : PhyslibQuantumMechanics.Network.Weights (ι × κ)
```

Definition:

```lean
def product {ι κ : Type*} [Fintype ι] [Fintype κ] (w : Weights ι) (v : Weights κ) :
    Weights (ι × κ) where
  mass ij := w.mass ij.1 * v.mass ij.2
  nonneg ij := mul_nonneg (w.nonneg ij.1) (v.nonneg ij.2)
  total := by simp only [Fintype.sum_prod_type, ← Finset.mul_sum, total, mul_one]
```

### `PhyslibQuantumMechanics.Network.Responses.table`

The response probabilities factor conditional on the two independent
variables. The averaging measure is the product of their source laws.

```lean
def PhyslibQuantumMechanics.Network.Responses.table.{u_1, u_2} {Ω : Type u_1} {Ξ : Type u_2}
  [MeasurableSpace Ω] [MeasurableSpace Ξ] (D : PhyslibQuantumMechanics.Network.Responses Ω Ξ)
  (μ : MeasureTheory.Measure Ω) (ν : MeasureTheory.Measure Ξ) :
  PhyslibQuantumMechanics.Network.Table
```

Definition:

```lean
def table : Table := fun x z a b c => ∫ ij : Ω × Ξ,
  (D.alice x ij.1).mass a * (D.bob ij).mass b * (D.charlie z ij.2).mass c ∂μ.prod ν
```

### `PhyslibQuantumMechanics.Network.Responses.reduced`

At most four hidden values on each edge suffice, with deterministic
edge responses. An unreachable pair of plans uses a fixed fallback at the centre.

```lean
def PhyslibQuantumMechanics.Network.Responses.reduced.{u_1, u_2} {Ω : Type u_1} {Ξ : Type u_2}
  [MeasurableSpace Ω] [MeasurableSpace Ξ] (D : PhyslibQuantumMechanics.Network.Responses Ω Ξ)
  (μ : MeasureTheory.Measure Ω) (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure μ]
  [MeasureTheory.IsProbabilityMeasure ν] :
  PhyslibQuantumMechanics.Network.Model PhyslibQuantumMechanics.Network.Bits
    PhyslibQuantumMechanics.Network.Bits
```

Definition:

```lean
def reduced : Model Bits Bits where
  left := D.left μ
  right := D.right ν
  alice := read
  charlie := read
  bob p q := conditional (D.joint μ ν) (p,q) fallback
```

### `PhyslibQuantumMechanics.Network.Responses.reduced_table`

**Exact reduction.** The finite independent model agrees with the
product-measure experiment in *every* entry, even at settings with
vanishing outcome probabilities.

```lean
theorem PhyslibQuantumMechanics.Network.Responses.reduced_table.{u_1, u_2} {Ω : Type u_1} {Ξ : Type u_2}
  [MeasurableSpace Ω] [MeasurableSpace Ξ] (D : PhyslibQuantumMechanics.Network.Responses Ω Ξ)
  (μ : MeasureTheory.Measure Ω) (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure μ]
  [MeasureTheory.IsProbabilityMeasure ν] : (D.reduced μ ν).table = D.table μ ν
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `[MeasureTheory.IsProbabilityMeasure ν]`

### `PhyslibQuantumMechanics.Network.Responses.isBilocal`

Any measurable independent-source model belongs to the finite bilocal set.

```lean
theorem PhyslibQuantumMechanics.Network.Responses.isBilocal.{u_1, u_2} {Ω : Type u_1} {Ξ : Type u_2}
  [MeasurableSpace Ω] [MeasurableSpace Ξ] (D : PhyslibQuantumMechanics.Network.Responses Ω Ξ)
  (μ : MeasureTheory.Measure Ω) (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure μ]
  [MeasureTheory.IsProbabilityMeasure ν] : PhyslibQuantumMechanics.Network.IsBilocal (D.table μ ν)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `[MeasureTheory.IsProbabilityMeasure ν]`

### `PhyslibQuantumMechanics.Network.Responses.bilocal`

The nonlinear bound holds on arbitrary hidden probability spaces.

```lean
theorem PhyslibQuantumMechanics.Network.Responses.bilocal.{u_1, u_2} {Ω : Type u_1} {Ξ : Type u_2}
  [MeasurableSpace Ω] [MeasurableSpace Ξ] (D : PhyslibQuantumMechanics.Network.Responses Ω Ξ)
  (μ : MeasureTheory.Measure Ω) (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure μ]
  [MeasureTheory.IsProbabilityMeasure ν] : PhyslibQuantumMechanics.Network.witness (D.table μ ν) ≤ 1
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `[MeasureTheory.IsProbabilityMeasure ν]`

### `PhyslibQuantumMechanics.Network.Weights.measure`

View the finite weights as a sum of point masses.

```lean
def PhyslibQuantumMechanics.Network.Weights.measure.{u_3} {ι : Type u_3} [Fintype ι] [MeasurableSpace ι]
  (w : PhyslibQuantumMechanics.Network.Weights ι) : MeasureTheory.Measure ι
```

Definition:

```lean
def measure : Measure ι := ∑ i, ENNReal.ofReal (w.mass i) • Measure.dirac i
```

### `PhyslibQuantumMechanics.Network.Weights.probability`

This atomic measure has total mass one.

```lean
theorem PhyslibQuantumMechanics.Network.Weights.probability.{u_3} {ι : Type u_3} [Fintype ι]
  [MeasurableSpace ι] (w : PhyslibQuantumMechanics.Network.Weights ι) :
  MeasureTheory.IsProbabilityMeasure w.measure
```

### `PhyslibQuantumMechanics.Network.Weights.integral_measure`

Integration against the point masses agrees with the original mean.

```lean
theorem PhyslibQuantumMechanics.Network.Weights.integral_measure.{u_3} {ι : Type u_3} [Fintype ι]
  [MeasurableSpace ι] (w : PhyslibQuantumMechanics.Network.Weights ι) [MeasurableSingletonClass ι]
  (f : ι → ℝ) : ∫ (i : ι), f i ∂w.measure = w.mean f
```

Hypotheses:

- `[MeasurableSingletonClass ι]`

### `PhyslibQuantumMechanics.Network.Model.responses`

Finite response laws on the discrete spaces are measurable.

```lean
def PhyslibQuantumMechanics.Network.Model.responses.{u_3, u_4} {ι : Type u_3} {κ : Type u_4} [Fintype ι]
  [Fintype κ] [MeasurableSpace ι] [MeasurableSpace κ] [MeasurableSingletonClass ι]
  [MeasurableSingletonClass κ] (M : PhyslibQuantumMechanics.Network.Model ι κ) :
  PhyslibQuantumMechanics.Network.Responses ι κ
```

Definition:

```lean
def responses : Responses ι κ where
  alice := M.alice
  bob ij := M.bob ij.1 ij.2
  charlie := M.charlie
  ma _ _ := measurable_of_finite _
  mb _ := measurable_of_finite _
  mc _ _ := measurable_of_finite _
```

### `PhyslibQuantumMechanics.Network.Model.responses_table`

**Converse embedding.** Every finite model is a product-measure model.

```lean
theorem PhyslibQuantumMechanics.Network.Model.responses_table.{u_3, u_4} {ι : Type u_3} {κ : Type u_4}
  [Fintype ι] [Fintype κ] [MeasurableSpace ι] [MeasurableSpace κ] [MeasurableSingletonClass ι]
  [MeasurableSingletonClass κ] (M : PhyslibQuantumMechanics.Network.Model ι κ) :
  M.responses.table M.left.measure M.right.measure = M.table
```

Hypotheses:

- `[MeasurableSingletonClass ι]`
- `[MeasurableSingletonClass κ]`

### `PhyslibQuantumMechanics.Network.HasSources`

Product-measure realisation with arbitrary measurable hidden spaces.

```lean
def PhyslibQuantumMechanics.Network.HasSources (P : PhyslibQuantumMechanics.Network.Table) : Prop
```

Definition:

```lean
def HasSources (P : Table) : Prop :=
  ∃ (Ω Ξ : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Ξ) (μ : Measure Ω)
    (ν : Measure Ξ) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
    (D : Responses Ω Ξ), D.table μ ν = P
```

### `PhyslibQuantumMechanics.Network.hasSources_iff`

For this experiment arbitrary measurable independent sources generate
exactly the same tables as finite independent sources.

```lean
theorem PhyslibQuantumMechanics.Network.hasSources_iff (P : PhyslibQuantumMechanics.Network.Table) :
  PhyslibQuantumMechanics.Network.HasSources P ↔ PhyslibQuantumMechanics.Network.IsBilocal P
```

### `PhyslibQuantumMechanics.Network.four_plans_iff`

A table is bilocal exactly when a model with four plans at each source,
deterministic edge responses and a joint stochastic central response fits it.

```lean
theorem PhyslibQuantumMechanics.Network.four_plans_iff (P : PhyslibQuantumMechanics.Network.Table) :
  PhyslibQuantumMechanics.Network.HasSources P ↔
    ∃ M,
      M.alice = PhyslibQuantumMechanics.Network.Weights.read ∧
        M.charlie = PhyslibQuantumMechanics.Network.Weights.read ∧ M.table = P
```
