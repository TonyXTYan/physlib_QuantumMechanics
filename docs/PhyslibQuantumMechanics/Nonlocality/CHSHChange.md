# A score for trials with rare detections

Module `PhyslibQuantumMechanics.Nonlocality.CHSHChange`, source [`PhyslibQuantumMechanics/Nonlocality/CHSHChange.lean`](../../../PhyslibQuantumMechanics/Nonlocality/CHSHChange.lean).

Subtract the win indicator of two constant positive answers at the
actual settings. An agreement now contributes zero, so a double miss
scored as two positive answers leaves the product unchanged. No trial
is removed. Uniform conditional settings give a nonpositive local mean.
At a lower setting floor ℓ, the general upper bound is 1 − 4ℓ.

### `PhyslibQuantumMechanics.CHSH.change`

Change from always reporting false at both stations. A false binary
output denotes a positive sign in the correlator.

```lean
def PhyslibQuantumMechanics.CHSH.change (z : PhyslibQuantumMechanics.CHSH.Record) : ℝ
```

Definition:

```lean
def change (z : Record) : ℝ := score z - score (z.1, false, false)
```

### `PhyslibQuantumMechanics.CHSH.change_agree`

Outcomes that agree, including two misses scored alike, contribute zero.

```lean
theorem PhyslibQuantumMechanics.CHSH.change_agree (s : Bool × Bool) (a : Bool) :
  PhyslibQuantumMechanics.CHSH.change (s, a, a) = 0
```

### `PhyslibQuantumMechanics.CHSH.change_values`

Only a disagreement can change the score, by one in either direction.

```lean
theorem PhyslibQuantumMechanics.CHSH.change_values (z : PhyslibQuantumMechanics.CHSH.Record) :
  PhyslibQuantumMechanics.CHSH.change z = -1 ∨
    PhyslibQuantumMechanics.CHSH.change z = 0 ∨ PhyslibQuantumMechanics.CHSH.change z = 1
```

### `PhyslibQuantumMechanics.CHSH.change_abs`

Every change is in the unit ball.

```lean
theorem PhyslibQuantumMechanics.CHSH.change_abs (z : PhyslibQuantumMechanics.CHSH.Record) :
  |PhyslibQuantumMechanics.CHSH.change z| ≤ 1
```

### `PhyslibQuantumMechanics.CHSH.LocalAt.cond_selected`

A conditional lower bound on setting probabilities given the hidden
information persists when only the observed past is retained.

```lean
theorem PhyslibQuantumMechanics.CHSH.LocalAt.cond_selected.{u_1} {Ω : Type u_1} {H : MeasurableSpace Ω}
  [mΩ : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {ℓ : ℝ} {z : Ω → PhyslibQuantumMechanics.CHSH.Record}
  (h : PhyslibQuantumMechanics.CHSH.LocalAt μ H ℓ z) (s : Bool × Bool) :
  ∀ᵐ (ω : Ω) ∂μ, ℓ ≤ μ[PhyslibQuantumMechanics.CHSH.selected s ∘ z | H] ω
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `h : PhyslibQuantumMechanics.CHSH.LocalAt μ H ℓ z`

### `PhyslibQuantumMechanics.CHSH.LocalAt.cond_change_le`

A local bound on the gain over constant answers under imperfect randomness.
For the three settings where the constant answers win, each costs at least ℓ.

```lean
theorem PhyslibQuantumMechanics.CHSH.LocalAt.cond_change_le.{u_1} {Ω : Type u_1} {H : MeasurableSpace Ω}
  [mΩ : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {ℓ : ℝ} {z : Ω → PhyslibQuantumMechanics.CHSH.Record}
  (h : PhyslibQuantumMechanics.CHSH.LocalAt μ H ℓ z) (hz : Measurable z) :
  μ[PhyslibQuantumMechanics.CHSH.change ∘ z | H] ≤ᵐ[μ] fun x => 1 - 4 * ℓ
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `h : PhyslibQuantumMechanics.CHSH.LocalAt μ H ℓ z`
- `hz : Measurable z`

### `PhyslibQuantumMechanics.CHSH.LocalAt.fair_change`

With uniform conditional settings the local mean change is nonpositive.

```lean
theorem PhyslibQuantumMechanics.CHSH.LocalAt.fair_change.{u_1} {Ω : Type u_1} {H : MeasurableSpace Ω}
  [mΩ : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {z : Ω → PhyslibQuantumMechanics.CHSH.Record}
  (h : PhyslibQuantumMechanics.CHSH.LocalAt μ H (1 / 4) z) (hz : Measurable z) :
  μ[PhyslibQuantumMechanics.CHSH.change ∘ z | H] ≤ᵐ[μ] 0
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `h : PhyslibQuantumMechanics.CHSH.LocalAt μ H (1 / 4) z`
- `hz : Measurable z`
