# Sums over all momenta for a point contact in three dimensions

Module `PhyslibQuantumMechanics.Dynamics.ContactIntegrals`, source [`PhyslibQuantumMechanics/Dynamics/ContactIntegrals.lean`](../../../PhyslibQuantumMechanics/Dynamics/ContactIntegrals.lean).

## Overview

A point contact in three dimensions couples all momenta, and the sum of `1/p²` over them has no
limit. This file computes what is left when that part is taken away.

## Key results

* `integral_gap` : `∫ (1/p² - 1/(p² + κ²)) d³p = 2π²κ`.
* `integral_ball` : up to the momentum `L` the sum of `1/p²` is `4πL`.
* `integral_green_mul` : the overlap of two waves with the energies `-κ²` and `-l²`.

## Hypotheses

Three dimensions, `κ > 0` and `l > 0`.

### `PhyslibQuantumMechanics.Dynamics.Contact.green`

The size of a wave with the energy `-κ²` as a function of its momentum `p`.

```lean
def PhyslibQuantumMechanics.Dynamics.Contact.green.{u_1} {V : Type u_1} [NormedAddCommGroup V] (κ : ℝ)
  (p : V) : ℝ
```

Definition:

```lean
def green (κ : ℝ) (p : V) : ℝ := (‖p‖ ^ 2 + κ ^ 2)⁻¹
```

### `PhyslibQuantumMechanics.Dynamics.Contact.denom_pos`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.denom_pos.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  {κ : ℝ} (hκ : 0 < κ) (p : V) : 0 < ‖p‖ ^ 2 + κ ^ 2
```

Hypotheses:

- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.Dynamics.Contact.green_pos`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.green_pos.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  {κ : ℝ} (hκ : 0 < κ) (p : V) : 0 < PhyslibQuantumMechanics.Dynamics.Contact.green κ p
```

Hypotheses:

- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.Dynamics.Contact.green_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.green_le.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  {κ : ℝ} (hκ : 0 < κ) (p : V) : PhyslibQuantumMechanics.Dynamics.Contact.green κ p ≤ (κ ^ 2)⁻¹
```

Hypotheses:

- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.Dynamics.Contact.continuous_green`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.continuous_green.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] {κ : ℝ} (hκ : 0 < κ) :
  Continuous (PhyslibQuantumMechanics.Dynamics.Contact.green κ)
```

Hypotheses:

- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.Dynamics.Contact.integral_radial`

In three dimensions a sum over all directions gives the factor `4πp²`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.integral_radial.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (hV : Module.finrank ℝ V = 3) (f : ℝ → ℝ) :
  ∫ (p : V), f ‖p‖ = 4 * Real.pi * ∫ (y : ℝ) in Set.Ioi 0, y ^ 2 * f y
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`

### `PhyslibQuantumMechanics.Dynamics.Contact.gap`

The part of `1/p²` that the energy `-κ²` takes away.

```lean
def PhyslibQuantumMechanics.Dynamics.Contact.gap (κ y : ℝ) : ℝ
```

Definition:

```lean
def gap (κ : ℝ) (y : ℝ) : ℝ := κ ^ 2 * ((y ^ 2)⁻¹ * (y ^ 2 + κ ^ 2)⁻¹)
```

### `PhyslibQuantumMechanics.Dynamics.Contact.gap_nonneg`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.gap_nonneg (κ y : ℝ) :
  0 ≤ PhyslibQuantumMechanics.Dynamics.Contact.gap κ y
```

### `PhyslibQuantumMechanics.Dynamics.Contact.radial_gap`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.radial_gap {κ : ℝ} (hκ : 0 < κ) (y : ℝ) :
  y ∈ Set.Ioi 0 → y ^ 2 * PhyslibQuantumMechanics.Dynamics.Contact.gap κ y = (1 + (κ⁻¹ * y) ^ 2)⁻¹
```

Hypotheses:

- `hκ : 0 < κ`
- `y ∈ Set.Ioi 0`

### `PhyslibQuantumMechanics.Dynamics.Contact.integrable_gap`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.integrable_gap.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (hV : Module.finrank ℝ V = 3) {κ : ℝ} (hκ : 0 < κ) :
  MeasureTheory.Integrable (fun p => PhyslibQuantumMechanics.Dynamics.Contact.gap κ ‖p‖)
    MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.Dynamics.Contact.integral_gap`

**The sum behind a point contact is finite once the part without energy is taken away.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.integral_gap.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (hV : Module.finrank ℝ V = 3) {κ : ℝ} (hκ : 0 < κ) :
  ∫ (p : V), PhyslibQuantumMechanics.Dynamics.Contact.gap κ ‖p‖ = 2 * Real.pi ^ 2 * κ
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.Dynamics.Contact.integral_ball`

Without a cut-off the sum of `1/p²` grows with the largest momentum `L`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.integral_ball.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (hV : Module.finrank ℝ V = 3) {L : ℝ} (hL : 0 < L) :
  ∫ (p : V) in Metric.ball 0 L, (‖p‖ ^ 2)⁻¹ = 4 * Real.pi * L
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `hL : 0 < L`

### `PhyslibQuantumMechanics.Dynamics.Contact.ae_ne_zero`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.ae_ne_zero.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (hV : Module.finrank ℝ V = 3) : ∀ᵐ (p : V), p ≠ 0
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`

### `PhyslibQuantumMechanics.Dynamics.Contact.gap_eq`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.gap_eq.{u_1} {V : Type u_1} [NormedAddCommGroup V] {κ : ℝ}
  (hκ : 0 < κ) {p : V} (hp : p ≠ 0) :
  PhyslibQuantumMechanics.Dynamics.Contact.gap κ ‖p‖ =
    (‖p‖ ^ 2)⁻¹ - PhyslibQuantumMechanics.Dynamics.Contact.green κ p
```

Hypotheses:

- `hκ : 0 < κ`
- `hp : p ≠ 0`

### `PhyslibQuantumMechanics.Dynamics.Contact.green_sub`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.green_sub.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  {κ l : ℝ} (hκ : 0 < κ) (hl : 0 < l) (p : V) :
  PhyslibQuantumMechanics.Dynamics.Contact.green κ p -
      PhyslibQuantumMechanics.Dynamics.Contact.green l p =
    (l ^ 2 - κ ^ 2) *
      (PhyslibQuantumMechanics.Dynamics.Contact.green κ p *
        PhyslibQuantumMechanics.Dynamics.Contact.green l p)
```

Hypotheses:

- `hκ : 0 < κ`
- `hl : 0 < l`

### `PhyslibQuantumMechanics.Dynamics.Contact.integrable_green_mul`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.integrable_green_mul.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (hV : Module.finrank ℝ V = 3) {κ l : ℝ} (hκ : 0 < κ) (hl : 0 < l) :
  MeasureTheory.Integrable
    (fun p =>
      PhyslibQuantumMechanics.Dynamics.Contact.green κ p *
        PhyslibQuantumMechanics.Dynamics.Contact.green l p)
    MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `hκ : 0 < κ`
- `hl : 0 < l`

### `PhyslibQuantumMechanics.Dynamics.Contact.integral_green_mul`

**The overlap of two bound waves.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.integral_green_mul.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (hV : Module.finrank ℝ V = 3) {κ l : ℝ} (hκ : 0 < κ) (hl : 0 < l) :
  (l ^ 2 - κ ^ 2) *
      ∫ (p : V),
        PhyslibQuantumMechanics.Dynamics.Contact.green κ p *
          PhyslibQuantumMechanics.Dynamics.Contact.green l p =
    2 * Real.pi ^ 2 * (l - κ)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `hκ : 0 < κ`
- `hl : 0 < l`
