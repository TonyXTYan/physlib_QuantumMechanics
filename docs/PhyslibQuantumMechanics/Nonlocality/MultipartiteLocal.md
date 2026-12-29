# Three stations and two notions of locality

Module `PhyslibQuantumMechanics.Nonlocality.MultipartiteLocal`, source [`PhyslibQuantumMechanics/Nonlocality/MultipartiteLocal.lean`](../../../PhyslibQuantumMechanics/Nonlocality/MultipartiteLocal.lean).

A full correlation is the mean product of the three signs. For a fully
local model the three conditional mean responses multiply. For a hybrid
model only one station is isolated. The other two can have any joint
response to their two settings, even allowing communication. The isolated
station can vary with the hidden variable.

* `mermin_local` bounds both Mermin expressions by two in absolute value.
* `svetlichny_hybrid` bounds the sum of their absolute values by four
  for every hybrid model. This includes both signs of the Svetlichny test.
* `local_saturates` gives a single local strategy attaining the first
  Mermin and Svetlichny bounds together.

These are constraints on the eight full correlations. The hidden-state
measure is the same at all setting triples and can be continuous. All
trials have an output sign at each station.

### `PhyslibQuantumMechanics.Multipartite.Corr`

Mean product of the three outputs as a function of the three settings.

```lean
abbrev PhyslibQuantumMechanics.Multipartite.Corr : Type
```

Definition:

```lean
abbrev Corr := Bool → Bool → Bool → ℝ
```

### `PhyslibQuantumMechanics.Multipartite.Product`

Three stochastic local responses that factor conditionally.

```lean
def PhyslibQuantumMechanics.Multipartite.Product (E : PhyslibQuantumMechanics.Multipartite.Corr) : Prop
```

Definition:

```lean
def Product (E : Corr) : Prop :=
  ∃ a b c : Bool → ℝ, (∀ x, |a x| ≤ 1) ∧ (∀ y, |b y| ≤ 1) ∧
    (∀ z, |c z| ≤ 1) ∧ ∀ x y z, E x y z = a x * b y * c z
```

### `PhyslibQuantumMechanics.Multipartite.Cut`

A choice of which single station is isolated from the other two.

```lean
inductive PhyslibQuantumMechanics.Multipartite.Cut : Type
```

Definition:

```lean
inductive Cut where
  | alice
  | bob
  | charlie
```

### `PhyslibQuantumMechanics.Multipartite.Cut.response`

A single response at one station times a joint product expectation at
the other two. The latter can depend on both settings without restriction
apart from its range.

```lean
def PhyslibQuantumMechanics.Multipartite.Cut.response (k : PhyslibQuantumMechanics.Multipartite.Cut)
  (a : Bool → ℝ) (d : Bool → Bool → ℝ) : PhyslibQuantumMechanics.Multipartite.Corr
```

Definition:

```lean
def Cut.response (k : Cut) (a : Bool → ℝ) (d : Bool → Bool → ℝ) : Corr :=
  match k with
  | .alice => fun x y z => a x * d y z
  | .bob => fun x y z => a y * d x z
  | .charlie => fun x y z => a z * d x y
```

### `PhyslibQuantumMechanics.Multipartite.Split`

A single hidden state respecting any one of the three cuts.

```lean
def PhyslibQuantumMechanics.Multipartite.Split (E : PhyslibQuantumMechanics.Multipartite.Corr) : Prop
```

Definition:

```lean
def Split (E : Corr) : Prop :=
  ∃ (k : Cut) (a : Bool → ℝ) (d : Bool → Bool → ℝ),
    (∀ x, |a x| ≤ 1) ∧ (∀ y z, |d y z| ≤ 1) ∧ E = k.response a d
```

### `PhyslibQuantumMechanics.Multipartite.Mixture`

A common probability measure over admissible response tables.
Only the resulting conditional tables need to be measurable.
They are averaged before applying the test.

```lean
def PhyslibQuantumMechanics.Multipartite.Mixture {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (allowed : X → Prop) (E : X) : Prop
```

Definition:

```lean
def Mixture {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (allowed : X → Prop) (E : X) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (T : Ω → X), Integrable T μ ∧ (∀ ω, allowed (T ω)) ∧ E = ∫ ω, T ω ∂μ
```

### `PhyslibQuantumMechanics.Multipartite.Local`

Fully local full correlations, with shared randomness.

```lean
def PhyslibQuantumMechanics.Multipartite.Local (E : PhyslibQuantumMechanics.Multipartite.Corr) : Prop
```

Definition:

```lean
def Local (E : Corr) : Prop := Mixture Product E
```

### `PhyslibQuantumMechanics.Multipartite.Hybrid`

Svetlichny's hybrid model. Both the cut and the two response tables
may vary with the hidden state.

```lean
def PhyslibQuantumMechanics.Multipartite.Hybrid (E : PhyslibQuantumMechanics.Multipartite.Corr) : Prop
```

Definition:

```lean
def Hybrid (E : Corr) : Prop := Mixture Split E
```

### `PhyslibQuantumMechanics.Multipartite.Mixture.uniform`

A uniform finite mixture is a particular hidden-state model.

```lean
theorem PhyslibQuantumMechanics.Multipartite.Mixture.uniform {X : Type} [NormedAddCommGroup X]
  [NormedSpace ℝ X] [CompleteSpace X] {ι : Type} [Fintype ι] [Nonempty ι] {allowed : X → Prop}
  (T : ι → X) (h : ∀ (i : ι), allowed (T i)) :
  PhyslibQuantumMechanics.Multipartite.Mixture allowed ((↑(Fintype.card ι))⁻¹ • ∑ i, T i)
```

Hypotheses:

- `[CompleteSpace X]`
- `[Nonempty ι]`
- `h : ∀ (i : ι), allowed (T i)`

### `PhyslibQuantumMechanics.Multipartite.Mixture.map`

A linear statistic takes a mixture to a mixture.

```lean
theorem PhyslibQuantumMechanics.Multipartite.Mixture.map {X Y : Type} [NormedAddCommGroup X]
  [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {allowed : X → Prop} {accepted : Y → Prop} {E : X}
  (h : PhyslibQuantumMechanics.Multipartite.Mixture allowed E) (L : X →L[ℝ] Y)
  (hl : ∀ (T : X), allowed T → accepted (L T)) :
  PhyslibQuantumMechanics.Multipartite.Mixture accepted (L E)
```

Hypotheses:

- `[CompleteSpace X]`
- `[CompleteSpace Y]`
- `h : PhyslibQuantumMechanics.Multipartite.Mixture allowed E`
- `hl : ∀ (T : X), allowed T → accepted (L T)`

### `PhyslibQuantumMechanics.Multipartite.Local.hybrid`

A fully local model obeys the hybrid restrictions with a fixed cut.

```lean
theorem PhyslibQuantumMechanics.Multipartite.Local.hybrid {E : PhyslibQuantumMechanics.Multipartite.Corr}
  (h : PhyslibQuantumMechanics.Multipartite.Local E) : PhyslibQuantumMechanics.Multipartite.Hybrid E
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Multipartite.Local E`

### `PhyslibQuantumMechanics.Multipartite.entry`

Reading a fixed entry of a correlation table is linear.

```lean
def PhyslibQuantumMechanics.Multipartite.entry (x y z : Bool) :
  PhyslibQuantumMechanics.Multipartite.Corr →L[ℝ] ℝ
```

Definition:

```lean
def entry (x y z : Bool) : Corr →L[ℝ] ℝ :=
  { toFun := fun E => E x y z
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := by fun_prop }
```

### `PhyslibQuantumMechanics.Multipartite.mermin`

Mermin expression on the settings with an even number of second choices.

```lean
def PhyslibQuantumMechanics.Multipartite.mermin : PhyslibQuantumMechanics.Multipartite.Corr →L[ℝ] ℝ
```

Definition:

```lean
def mermin : Corr →L[ℝ] ℝ :=
  entry false false false - entry false true true -
    entry true false true - entry true true false
```

### `PhyslibQuantumMechanics.Multipartite.odd`

Mermin expression on the complementary four settings.

```lean
def PhyslibQuantumMechanics.Multipartite.odd : PhyslibQuantumMechanics.Multipartite.Corr →L[ℝ] ℝ
```

Definition:

```lean
def odd : Corr →L[ℝ] ℝ :=
  entry false false true + entry false true false +
    entry true false false - entry true true true
```

### `PhyslibQuantumMechanics.Multipartite.svetlichny`

The eight-term Svetlichny expression, positive at zero or one
second choices and negative at two or three.

```lean
def PhyslibQuantumMechanics.Multipartite.svetlichny : PhyslibQuantumMechanics.Multipartite.Corr →L[ℝ] ℝ
```

Definition:

```lean
def svetlichny : Corr →L[ℝ] ℝ := mermin + odd
```

### `PhyslibQuantumMechanics.Multipartite.mermin_eq`

Explicit sign convention for the even settings.

```lean
theorem PhyslibQuantumMechanics.Multipartite.mermin_eq (E : PhyslibQuantumMechanics.Multipartite.Corr) :
  PhyslibQuantumMechanics.Multipartite.mermin E =
    E false false false - E false true true - E true false true - E true true false
```

### `PhyslibQuantumMechanics.Multipartite.odd_eq`

Explicit sign convention for the odd settings.

```lean
theorem PhyslibQuantumMechanics.Multipartite.odd_eq (E : PhyslibQuantumMechanics.Multipartite.Corr) :
  PhyslibQuantumMechanics.Multipartite.odd E =
    E false false true + E false true false + E true false false - E true true true
```

### `PhyslibQuantumMechanics.Multipartite.abs_pair`

Two signed bounds are equivalent to a bound on total absolute size.

```lean
theorem PhyslibQuantumMechanics.Multipartite.abs_pair {u v r : ℝ} :
  |u| + |v| ≤ r ↔ |u + v| ≤ r ∧ |u - v| ≤ r
```

### `PhyslibQuantumMechanics.Multipartite.Mixture.bound`

A fixed linear bound on every admissible response table holds for
their mixture with the same probability law at all settings.

```lean
theorem PhyslibQuantumMechanics.Multipartite.Mixture.bound
  {allowed : PhyslibQuantumMechanics.Multipartite.Corr → Prop}
  {E : PhyslibQuantumMechanics.Multipartite.Corr}
  (h : PhyslibQuantumMechanics.Multipartite.Mixture allowed E)
  (L : PhyslibQuantumMechanics.Multipartite.Corr →L[ℝ] ℝ) {r : ℝ}
  (hL : ∀ (T : PhyslibQuantumMechanics.Multipartite.Corr), allowed T → |L T| ≤ r) : |L E| ≤ r
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Multipartite.Mixture allowed E`
- `hL : ∀ (T : PhyslibQuantumMechanics.Multipartite.Corr), allowed T → |L T| ≤ r`

### `PhyslibQuantumMechanics.Multipartite.mermin_local`

A fully local stochastic model has both Mermin scores between −2 and 2.

```lean
theorem PhyslibQuantumMechanics.Multipartite.mermin_local {E : PhyslibQuantumMechanics.Multipartite.Corr}
  (h : PhyslibQuantumMechanics.Multipartite.Local E) :
  |PhyslibQuantumMechanics.Multipartite.mermin E| ≤ 2 ∧
    |PhyslibQuantumMechanics.Multipartite.odd E| ≤ 2
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Multipartite.Local E`

### `PhyslibQuantumMechanics.Multipartite.svetlichny_hybrid`

Hybrid models obey both signed Svetlichny inequalities, even if
the joint pair can signal internally and the cut varies from trial to trial.

```lean
theorem PhyslibQuantumMechanics.Multipartite.svetlichny_hybrid
  {E : PhyslibQuantumMechanics.Multipartite.Corr}
  (h : PhyslibQuantumMechanics.Multipartite.Hybrid E) :
  |PhyslibQuantumMechanics.Multipartite.mermin E| + |PhyslibQuantumMechanics.Multipartite.odd E| ≤ 4
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Multipartite.Hybrid E`

### `PhyslibQuantumMechanics.Multipartite.svetlichny_le`

The usual Svetlichny bound for a mixture over the three bipartitions.

```lean
theorem PhyslibQuantumMechanics.Multipartite.svetlichny_le {E : PhyslibQuantumMechanics.Multipartite.Corr}
  (h : PhyslibQuantumMechanics.Multipartite.Hybrid E) :
  |PhyslibQuantumMechanics.Multipartite.svetlichny E| ≤ 4
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Multipartite.Hybrid E`

### `PhyslibQuantumMechanics.Multipartite.local_saturates`

A local table attaining both bounds. Only Alice changes her sign.

```lean
theorem PhyslibQuantumMechanics.Multipartite.local_saturates :
  ∃ E,
    PhyslibQuantumMechanics.Multipartite.Local E ∧
      PhyslibQuantumMechanics.Multipartite.mermin E = 2 ∧
        PhyslibQuantumMechanics.Multipartite.svetlichny E = 4
```
