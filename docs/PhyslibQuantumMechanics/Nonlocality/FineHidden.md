# Stochastic local responses and Fine's joint law

Module `PhyslibQuantumMechanics.Nonlocality.FineHidden`, source [`PhyslibQuantumMechanics/Nonlocality/FineHidden.lean`](../../../PhyslibQuantumMechanics/Nonlocality/FineHidden.lean).

The hidden state may have any probability distribution. At each state
the two stations sample independently from binary responses depending
only on their own setting. The same hidden law is used at all settings.

* `joint_of_responses` averages products of local responses to construct
  a distribution on all sixteen plans.
* `factorises_iff_local` also proves the converse by choosing the plan
  as the hidden state, so stochastic responses give the same polytope.
* `local_of_means` applies Fine's theorem when the model reproduces just
  the correlations, provided the tables have compatible marginals.

### `PhyslibQuantumMechanics.Fine.Response`

An output distribution given a local setting and a hidden state.

```lean
structure PhyslibQuantumMechanics.Fine.Response.{u_1} (Ω : Type u_1) [MeasurableSpace Ω] : Type u_1
```

Definition:

```lean
structure Response (Ω : Type*) [MeasurableSpace Ω] where
  /-- Conditional probability of answer a at setting x and state ω. -/
  mass : Bool → Bool → Ω → ℝ
  /-- Measurability in the hidden state. -/
  measurable : ∀ x a, Measurable (mass x a)
  /-- Each output probability is nonnegative. -/
  nonneg : ∀ x a ω, 0 ≤ mass x a ω
  /-- All outputs count. -/
  total : ∀ x ω, ∑ a, mass x a ω = 1
```

### `PhyslibQuantumMechanics.Fine.Factorises`

A common setting-independent probability measure and two local
response distributions reproduce every measured pair probability.

```lean
def PhyslibQuantumMechanics.Fine.Factorises (p : PhyslibQuantumMechanics.Fine.Table) : Prop
```

Definition:

```lean
def Factorises (p : Table) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (A B : Response Ω), ∀ x y a b, p x y a b = ∫ ω, A.mass x a ω * B.mass y b ω ∂μ
```

### `PhyslibQuantumMechanics.Fine.joint_of_responses`

Any probability space of hidden states with factorised local responses
admits an extension to the four-answer law. The products used for pairs of
incompatible settings are a construction of one such extension.

```lean
theorem PhyslibQuantumMechanics.Fine.joint_of_responses.{u_1} {p : PhyslibQuantumMechanics.Fine.Table}
  {Ω : Type u_1} [MeasurableSpace Ω] (A B : PhyslibQuantumMechanics.Fine.Response Ω)
  (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (h : ∀ (x y a b : Bool), p x y a b = ∫ (ω : Ω), A.mass x a ω * B.mass y b ω ∂μ) :
  PhyslibQuantumMechanics.Fine.HasJoint p
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `h : ∀ (x y a b : Bool), p x y a b = ∫ (ω : Ω), A.mass x a ω * B.mass y b ω ∂μ`

### `PhyslibQuantumMechanics.Fine.local_of_means`

Matching the four correlations by products of bounded local means
already suffices for valid tables with compatible marginals. The extension
may use a different hidden variable from the given one.

```lean
theorem PhyslibQuantumMechanics.Fine.local_of_means.{u_1} {p : PhyslibQuantumMechanics.Fine.Table}
  {Ω : Type u_1} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure μ] (hv : PhyslibQuantumMechanics.Fine.Valid p)
  (hn : PhyslibQuantumMechanics.Fine.NoSignalling p) (f g : Bool → Ω → ℝ)
  (mf : ∀ (x : Bool), MeasureTheory.AEStronglyMeasurable (f x) μ)
  (mg : ∀ (y : Bool), MeasureTheory.AEStronglyMeasurable (g y) μ)
  (hf : ∀ (x : Bool) (ω : Ω), |f x ω| ≤ 1) (hg : ∀ (y : Bool) (ω : Ω), |g y ω| ≤ 1)
  (he : ∀ (x y : Bool), PhyslibQuantumMechanics.Fine.corr p x y = ∫ (ω : Ω), f x ω * g y ω ∂μ) :
  p ∈ PhyslibQuantumMechanics.Fine.localPolytope
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hv : PhyslibQuantumMechanics.Fine.Valid p`
- `hn : PhyslibQuantumMechanics.Fine.NoSignalling p`
- `mf : ∀ (x : Bool), MeasureTheory.AEStronglyMeasurable (f x) μ`
- `mg : ∀ (y : Bool), MeasureTheory.AEStronglyMeasurable (g y) μ`
- `hf : ∀ (x : Bool) (ω : Ω), |f x ω| ≤ 1`
- `hg : ∀ (y : Bool) (ω : Ω), |g y ω| ≤ 1`
- `he : ∀ (x y : Bool), PhyslibQuantumMechanics.Fine.corr p x y = ∫ (ω : Ω), f x ω * g y ω ∂μ`

### `PhyslibQuantumMechanics.Fine.HasJoint.factorises`

The distribution on answer plans itself serves as a hidden law.

```lean
theorem PhyslibQuantumMechanics.Fine.HasJoint.factorises {p : PhyslibQuantumMechanics.Fine.Table}
  (h : PhyslibQuantumMechanics.Fine.HasJoint p) : PhyslibQuantumMechanics.Fine.Factorises p
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Fine.HasJoint p`

### `PhyslibQuantumMechanics.Fine.factorises_iff_local`

Arbitrary stochastic local models and the convex hull of sixteen
deterministic strategies give exactly the same binary tables.

```lean
theorem PhyslibQuantumMechanics.Fine.factorises_iff_local {p : PhyslibQuantumMechanics.Fine.Table} :
  PhyslibQuantumMechanics.Fine.Factorises p ↔ p ∈ PhyslibQuantumMechanics.Fine.localPolytope
```
