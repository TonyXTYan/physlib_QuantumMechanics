# A point contact as the limit of contacts with a cut-off

Module `PhyslibQuantumMechanics.Dynamics.ContactCutoff`, source [`PhyslibQuantumMechanics/Dynamics/ContactCutoff.lean`](../../../PhyslibQuantumMechanics/Dynamics/ContactCutoff.lean).

## Overview

`ContactForce` builds two atoms with a point contact directly. This file shows that they are what is
left when a cut-off is taken away. With the cut-off `L` only momenta below `L` take part, and the
energy is `p² + g|χ⟩⟨χ|` with the strength `g = 1/(2π²α - 4πL)`, so that the scattering length stays
`1/α`. As `L` grows the strength goes to zero from below, and the motion converges for every state
and at every time.

## Key results

* `cut_equation` : `cutResolvent` is the inverse of the energy with a cut-off, plus `κ²`.
* `tendsto_coupling` : **the strength goes to zero, and in the end it attracts.**
* `tendsto_cutResolvent` : the inverses converge in norm.
* `exists_tendsto_motion` : **so do the motions.**

## Hypotheses

As in `ContactForce`. `κ` is any positive number other than `α`. The motions count energies from
`-κ²`, which changes each state by a phase that is the same for all of them.

### `PhyslibQuantumMechanics.Dynamics.Contact.memLp_low`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.memLp_low.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (L : ℝ) :
  MeasureTheory.MemLp ((Metric.ball 0 L).indicator fun x => 1) 2 MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.Contact.low`

All momenta below the cut-off `L`, each with the same share.

```lean
def PhyslibQuantumMechanics.Dynamics.Contact.low.{u_1} (V : Type u_1) [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (L : ℝ) :
  ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Definition:

```lean
def low (L : ℝ) : Wave V := (memLp_low L).toLp
```

### `PhyslibQuantumMechanics.Dynamics.Contact.low_ae`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.low_ae.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (L : ℝ) :
  ↑↑(PhyslibQuantumMechanics.Dynamics.Contact.low V L) =ᵐ[MeasureTheory.volume]
    (Metric.ball 0 L).indicator fun x => 1
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.Contact.free_low_ae`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.free_low_ae.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {κ : ℝ}
  (hκ : 0 < κ) (L : ℝ) :
  ↑↑((PhyslibQuantumMechanics.Dynamics.Contact.free hκ)
          (PhyslibQuantumMechanics.Dynamics.Contact.low V L)) =ᵐ[MeasureTheory.volume]
    (Metric.ball 0 L).indicator fun p => ↑(PhyslibQuantumMechanics.Dynamics.Contact.green κ p)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.Dynamics.Contact.coupling`

The strength of the contact with the cut-off `L`. It is chosen so that the scattering length
stays `1/α`.

```lean
def PhyslibQuantumMechanics.Dynamics.Contact.coupling (α L : ℝ) : ℝ
```

Definition:

```lean
def coupling (α L : ℝ) : ℝ := (2 * Real.pi ^ 2 * α - 4 * Real.pi * L)⁻¹
```

### `PhyslibQuantumMechanics.Dynamics.Contact.cutAnswer`

The answer of the contact with a cut-off.

```lean
def PhyslibQuantumMechanics.Dynamics.Contact.cutAnswer.{u_1} (V : Type u_1) [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (α κ L : ℝ) : ℝ
```

Definition:

```lean
def cutAnswer (α κ L : ℝ) : ℝ := 2 * Real.pi ^ 2 * α - ∫ p in ball (0 : V) L, gap κ ‖p‖
```

### `PhyslibQuantumMechanics.Dynamics.Contact.cutResolvent`

The inverse of `H + κ²` for the contact with the cut-off `L`.

```lean
def PhyslibQuantumMechanics.Dynamics.Contact.cutResolvent.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (α : ℝ) {κ : ℝ}
  (hκ : 0 < κ) (L : ℝ) :
  ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Definition:

```lean
def cutResolvent (α : ℝ) {κ : ℝ} (hκ : 0 < κ) (L : ℝ) : Wave V →L[ℂ] Wave V :=
  free hκ - ((cutAnswer V α κ L : ℂ))⁻¹ •
    InnerProductSpace.rankOne ℂ (free hκ (low V L)) (free hκ (low V L))
```

### `PhyslibQuantumMechanics.Dynamics.Contact.cutResolvent_apply`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.cutResolvent_apply.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (α : ℝ) {κ : ℝ} (hκ : 0 < κ) (L : ℝ)
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  (PhyslibQuantumMechanics.Dynamics.Contact.cutResolvent α hκ L) ψ =
    (PhyslibQuantumMechanics.Dynamics.Contact.free hκ) ψ -
      ((↑(PhyslibQuantumMechanics.Dynamics.Contact.cutAnswer V α κ L))⁻¹ *
          inner ℂ
            ((PhyslibQuantumMechanics.Dynamics.Contact.free hκ)
              (PhyslibQuantumMechanics.Dynamics.Contact.low V L))
            ψ) •
        (PhyslibQuantumMechanics.Dynamics.Contact.free hκ)
          (PhyslibQuantumMechanics.Dynamics.Contact.low V L)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.Dynamics.Contact.inner_cutResolvent`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.inner_cutResolvent.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (α : ℝ) {κ : ℝ} (hκ : 0 < κ) (L : ℝ)
  (ψ φ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  inner ℂ ((PhyslibQuantumMechanics.Dynamics.Contact.cutResolvent α hκ L) ψ) φ =
    inner ℂ ψ ((PhyslibQuantumMechanics.Dynamics.Contact.cutResolvent α hκ L) φ)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.Dynamics.Contact.inner_low`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.inner_low.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (hV : Module.finrank ℝ V = 3) {κ : ℝ} (hκ : 0 < κ) {L : ℝ} (hL : 0 < L) :
  inner ℂ (PhyslibQuantumMechanics.Dynamics.Contact.low V L)
      ((PhyslibQuantumMechanics.Dynamics.Contact.free hκ)
        (PhyslibQuantumMechanics.Dynamics.Contact.low V L)) =
    ↑(4 * Real.pi * L -
        ∫ (p : V) in Metric.ball 0 L, PhyslibQuantumMechanics.Dynamics.Contact.gap κ ‖p‖)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `hκ : 0 < κ`
- `hL : 0 < L`

### `PhyslibQuantumMechanics.Dynamics.Contact.cut_equation`

**The contact with a cut-off really has the energy `p² + g|χ⟩⟨χ|`**, where `χ` holds all momenta
below the cut-off: `φ = R ψ` solves `(p² + κ²) φ + g ⟨χ, φ⟩ χ = ψ`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.cut_equation.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (hV : Module.finrank ℝ V = 3) {α κ : ℝ} (hκ : 0 < κ) {L : ℝ} (hL : 0 < L)
  (h1 : 2 * Real.pi ^ 2 * α - 4 * Real.pi * L ≠ 0)
  (h2 : PhyslibQuantumMechanics.Dynamics.Contact.cutAnswer V α κ L ≠ 0)
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  ∀ᵐ (p : V),
    ↑(‖p‖ ^ 2 + κ ^ 2) * ↑↑((PhyslibQuantumMechanics.Dynamics.Contact.cutResolvent α hκ L) ψ) p +
        ↑(PhyslibQuantumMechanics.Dynamics.Contact.coupling α L) *
            inner ℂ (PhyslibQuantumMechanics.Dynamics.Contact.low V L)
              ((PhyslibQuantumMechanics.Dynamics.Contact.cutResolvent α hκ L) ψ) *
          ↑↑(PhyslibQuantumMechanics.Dynamics.Contact.low V L) p =
      ↑↑ψ p
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `hκ : 0 < κ`
- `hL : 0 < L`
- `h1 : 2 * Real.pi ^ 2 * α - 4 * Real.pi * L ≠ 0`
- `h2 : PhyslibQuantumMechanics.Dynamics.Contact.cutAnswer V α κ L ≠ 0`

### `PhyslibQuantumMechanics.Dynamics.Contact.cutResolvent_injective`

So it loses no state.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.cutResolvent_injective.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (hV : Module.finrank ℝ V = 3) {α κ : ℝ} (hκ : 0 < κ) {L : ℝ} (hL : 0 < L)
  (h1 : 2 * Real.pi ^ 2 * α - 4 * Real.pi * L ≠ 0)
  (h2 : PhyslibQuantumMechanics.Dynamics.Contact.cutAnswer V α κ L ≠ 0)
  {ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (h : (PhyslibQuantumMechanics.Dynamics.Contact.cutResolvent α hκ L) ψ = 0) : ψ = 0
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `hκ : 0 < κ`
- `hL : 0 < L`
- `h1 : 2 * Real.pi ^ 2 * α - 4 * Real.pi * L ≠ 0`
- `h2 : PhyslibQuantumMechanics.Dynamics.Contact.cutAnswer V α κ L ≠ 0`
- `h : (PhyslibQuantumMechanics.Dynamics.Contact.cutResolvent α hκ L) ψ = 0`

### Taking the cut-off away

### `PhyslibQuantumMechanics.Dynamics.Contact.tendsto_ball`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.tendsto_ball.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {f : V → ℝ}
  (hf : MeasureTheory.Integrable f MeasureTheory.volume) :
  Filter.Tendsto (fun L => ∫ (p : V) in Metric.ball 0 L, f p) Filter.atTop (nhds (∫ (p : V), f p))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hf : MeasureTheory.Integrable f MeasureTheory.volume`

### `PhyslibQuantumMechanics.Dynamics.Contact.tendsto_coupling`

**The strength of the contact goes to zero**: the smaller the contact, the weaker it has to be,
and in the end it always attracts.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.tendsto_coupling (α : ℝ) :
  Filter.Tendsto (PhyslibQuantumMechanics.Dynamics.Contact.coupling α) Filter.atTop
    (nhdsWithin 0 (Set.Iio 0))
```

### `PhyslibQuantumMechanics.Dynamics.Contact.tendsto_cutAnswer`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.tendsto_cutAnswer.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (hV : Module.finrank ℝ V = 3) (α : ℝ) {κ : ℝ} (hκ : 0 < κ) :
  Filter.Tendsto (fun L => ↑(PhyslibQuantumMechanics.Dynamics.Contact.cutAnswer V α κ L))
    Filter.atTop (nhds (PhyslibQuantumMechanics.Dynamics.Contact.answer α κ))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.Dynamics.Contact.tendsto_free_low`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.tendsto_free_low.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (hV : Module.finrank ℝ V = 3) {κ : ℝ} (hκ : 0 < κ) :
  Filter.Tendsto
    (fun L =>
      (PhyslibQuantumMechanics.Dynamics.Contact.free hκ)
        (PhyslibQuantumMechanics.Dynamics.Contact.low V L))
    Filter.atTop (nhds (PhyslibQuantumMechanics.Dynamics.Contact.greenWave hV hκ))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.Dynamics.Contact.tendsto_rankOne`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.tendsto_rankOne.{u_1, u_2} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {ι : Type u_2} {l : Filter ι}
  {u : ι → ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  {v : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)} (h : Filter.Tendsto u l (nhds v)) :
  Filter.Tendsto (fun i => ((InnerProductSpace.rankOne ℂ) (u i)) (u i)) l
    (nhds (((InnerProductSpace.rankOne ℂ) v) v))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `h : Filter.Tendsto u l (nhds v)`

### `PhyslibQuantumMechanics.Dynamics.Contact.tendsto_cutResolvent`

**Without the cut-off the inverses converge to the one of the point contact.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.tendsto_cutResolvent.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (hV : Module.finrank ℝ V = 3) {α κ : ℝ} (hκ : 0 < κ) (h : κ ≠ α) :
  Filter.Tendsto (fun L => PhyslibQuantumMechanics.Dynamics.Contact.cutResolvent α hκ L)
    Filter.atTop (nhds (PhyslibQuantumMechanics.Dynamics.Contact.resolvent hV α hκ))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `hκ : 0 < κ`
- `h : κ ≠ α`

### `PhyslibQuantumMechanics.Dynamics.Contact.exists_tendsto_motion`

**The point contact is the limit of contacts with a cut-off, also in time.** Count energies from
`-κ²`. From some cut-off on there is a motion `W L` with the cut-off `L`, there is a motion `U`
without one, and for every state and at every time `W L` comes to `U`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.exists_tendsto_motion.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (hV : Module.finrank ℝ V = 3) {α κ : ℝ} (hκ : 0 < κ) (h : κ ≠ α) :
  ∃ U W,
    PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow
        (PhyslibQuantumMechanics.Dynamics.Contact.resolvent hV α hκ) U ∧
      (∀ᶠ (L : ℝ) in Filter.atTop,
          PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow
            (PhyslibQuantumMechanics.Dynamics.Contact.cutResolvent α hκ L) (W L)) ∧
        ∀ (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (t : ℝ),
          Filter.Tendsto (fun L => (W L t) ψ) Filter.atTop (nhds ((U t) ψ))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `hκ : 0 < κ`
- `h : κ ≠ α`
