# The coupling of a contact interaction depends on the cut-off

Module `PhyslibQuantumMechanics.QuantumFields.ContactCoupling`, source [`PhyslibQuantumMechanics/QuantumFields/ContactCoupling.lean`](../../../PhyslibQuantumMechanics/QuantumFields/ContactCoupling.lean).

## Overview

Two particles that meet only at a point couple every relative mode `i` of energy `e i` to every
other with the same strength `g`. The particles can collide any number of times. Adding up the
collisions gives the scattering amplitude `T = g + g L T`, where `L = ∑ 1/(z - e i)` runs over the
modes in between (the bubble diagram of the field theory). Hence `T = g / (1 - g L)`.

In three dimensions `∑ 1/e i` grows without bound as more modes are kept. What is measured at low
energy is `T` at `z = 0`, not `g`. This file shows what that does to the theory.

## Key results

* `amplitude_unique` : `T = g / (1 - g L)` is the only solution.
* `inv_amplitude` : `1/T = 1/g - L`. The energy dependence doesn't contain the coupling.
* `amplitude_renormalised` : choose `g` at every cut-off so that `T = G` at zero energy. Then
  `1/T = 1/G - z ∑ 1/(e i (z - e i))`.
* `tendsto_amplitude` : if `∑ 1/(e i)²` converges, `T` has a limit as all modes are kept, and it
  depends on `G` only.
* `tendsto_bare` : the coupling `g` itself goes to zero.
* `repulsive_le`, `tendsto_repulsive` : **a repulsive contact interaction disappears.** For `g ≥ 0`,
  whatever its size at each cut-off, `0 ≤ T ≤ 1/∑ 1/e i → 0`. Scattering survives only when the bare
  coupling is negative.
* `exists_levels` : there are energies that meet every assumption made here.

## Hypotheses

The mode energies are positive, so the mode at rest is left out of the sums. The cut-offs are finite
sets of modes that grow to contain every mode. The divergence of `∑ 1/e i` and the convergence of
`∑ 1/(e i)²` are assumptions. They are expected for the kinetic energies in a cubic box in three
dimensions, which is not proved here. The volume of the box is included in `g`.

### `PhyslibQuantumMechanics.QuantumFields.Contact.bubble`

The sum over the modes that the pair passes through between two collisions.

```lean
def PhyslibQuantumMechanics.QuantumFields.Contact.bubble.{u_1} {ι : Type u_1} (e : ι → ℝ) (s : Finset ι)
  (z : ℂ) : ℂ
```

Definition:

```lean
noncomputable def bubble (e : ι → ℝ) (s : Finset ι) (z : ℂ) : ℂ := ∑ i ∈ s, (z - e i)⁻¹
```

### `PhyslibQuantumMechanics.QuantumFields.Contact.amplitude`

The scattering amplitude of a contact interaction of strength `g`.

```lean
def PhyslibQuantumMechanics.QuantumFields.Contact.amplitude (g L : ℂ) : ℂ
```

Definition:

```lean
noncomputable def amplitude (g L : ℂ) : ℂ := g / (1 - g * L)
```

### `PhyslibQuantumMechanics.QuantumFields.Contact.amplitude_unique`

**All repeated collisions are in one fraction.**

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Contact.amplitude_unique {g L T : ℂ} (h : 1 - g * L ≠ 0) :
  T = g + g * L * T ↔ T = PhyslibQuantumMechanics.QuantumFields.Contact.amplitude g L
```

Hypotheses:

- `h : 1 - g * L ≠ 0`

### `PhyslibQuantumMechanics.QuantumFields.Contact.inv_amplitude`

The coupling and the energy enter the inverse amplitude separately.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Contact.inv_amplitude {g : ℂ} (hg : g ≠ 0) (L : ℂ) :
  (PhyslibQuantumMechanics.QuantumFields.Contact.amplitude g L)⁻¹ = g⁻¹ - L
```

Hypotheses:

- `hg : g ≠ 0`

### `PhyslibQuantumMechanics.QuantumFields.Contact.bubble_zero`

At zero energy the bubble is minus the sum of the inverse energies.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Contact.bubble_zero.{u_1} {ι : Type u_1} {e : ι → ℝ}
  (s : Finset ι) : PhyslibQuantumMechanics.QuantumFields.Contact.bubble e s 0 = -↑(∑ i ∈ s, (e i)⁻¹)
```

### `PhyslibQuantumMechanics.QuantumFields.Contact.bare`

The coupling that gives the amplitude `G` at zero energy when the modes `s` are kept.

```lean
def PhyslibQuantumMechanics.QuantumFields.Contact.bare.{u_1} {ι : Type u_1} (e : ι → ℝ) (G : ℝ)
  (s : Finset ι) : ℝ
```

Definition:

```lean
noncomputable def bare (e : ι → ℝ) (G : ℝ) (s : Finset ι) : ℝ := (G⁻¹ - ∑ i ∈ s, (e i)⁻¹)⁻¹
```

### `PhyslibQuantumMechanics.QuantumFields.Contact.inv_bare`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Contact.inv_bare.{u_1} {ι : Type u_1} {e : ι → ℝ} (G : ℝ)
  (s : Finset ι) :
  (↑(PhyslibQuantumMechanics.QuantumFields.Contact.bare e G s))⁻¹ =
    (↑G)⁻¹ + PhyslibQuantumMechanics.QuantumFields.Contact.bubble e s 0
```

### `PhyslibQuantumMechanics.QuantumFields.Contact.bubble_sub`

The bubble at energy `z`, less its value at rest, has one more power of the energy below.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Contact.bubble_sub.{u_1} {ι : Type u_1} {e : ι → ℝ} {z : ℂ}
  (he : ∀ (i : ι), 0 < e i) (hz : ∀ (i : ι), z ≠ ↑(e i)) (s : Finset ι) :
  PhyslibQuantumMechanics.QuantumFields.Contact.bubble e s z -
      PhyslibQuantumMechanics.QuantumFields.Contact.bubble e s 0 =
    ∑ i ∈ s, z * (↑(e i) * (z - ↑(e i)))⁻¹
```

Hypotheses:

- `he : ∀ (i : ι), 0 < e i`
- `hz : ∀ (i : ι), z ≠ ↑(e i)`

### `PhyslibQuantumMechanics.QuantumFields.Contact.amplitude_renormalised`

**The cut-off drops out of the energy dependence.**

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Contact.amplitude_renormalised.{u_1} {ι : Type u_1}
  {e : ι → ℝ} {z : ℂ} (he : ∀ (i : ι), 0 < e i) (hz : ∀ (i : ι), z ≠ ↑(e i)) {G : ℝ} {s : Finset ι}
  (hb : PhyslibQuantumMechanics.QuantumFields.Contact.bare e G s ≠ 0) :
  (PhyslibQuantumMechanics.QuantumFields.Contact.amplitude
        (↑(PhyslibQuantumMechanics.QuantumFields.Contact.bare e G s))
        (PhyslibQuantumMechanics.QuantumFields.Contact.bubble e s z))⁻¹ =
    (↑G)⁻¹ - ∑ i ∈ s, z * (↑(e i) * (z - ↑(e i)))⁻¹
```

Hypotheses:

- `he : ∀ (i : ι), 0 < e i`
- `hz : ∀ (i : ι), z ≠ ↑(e i)`
- `hb : PhyslibQuantumMechanics.QuantumFields.Contact.bare e G s ≠ 0`

### `PhyslibQuantumMechanics.QuantumFields.Contact.eventually_ge`

If the inverse squares can be summed, all but finitely many energies lie above any bound.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Contact.eventually_ge.{u_1} {ι : Type u_1} {e : ι → ℝ}
  (he : ∀ (i : ι), 0 < e i) (hs : Summable fun i => (e i)⁻¹ ^ 2) (r : ℝ) :
  ∀ᶠ (i : ι) in Filter.cofinite, r ≤ e i
```

Hypotheses:

- `he : ∀ (i : ι), 0 < e i`
- `hs : Summable fun i => (e i)⁻¹ ^ 2`

### `PhyslibQuantumMechanics.QuantumFields.Contact.summable_rest`

The remaining sum converges when the inverse squares of the energies do.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Contact.summable_rest.{u_1} {ι : Type u_1} {e : ι → ℝ} {z : ℂ}
  (he : ∀ (i : ι), 0 < e i) (hs : Summable fun i => (e i)⁻¹ ^ 2) :
  Summable fun i => z * (↑(e i) * (z - ↑(e i)))⁻¹
```

Hypotheses:

- `he : ∀ (i : ι), 0 < e i`
- `hs : Summable fun i => (e i)⁻¹ ^ 2`

### `PhyslibQuantumMechanics.QuantumFields.Contact.tendsto_bare`

**The bare coupling goes to zero**, from below: it is negative once enough modes are kept.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Contact.tendsto_bare.{u_1} {ι : Type u_1} {e : ι → ℝ}
  (hd : Filter.Tendsto (fun s => ∑ i ∈ s, (e i)⁻¹) Filter.atTop Filter.atTop) (G : ℝ) :
  Filter.Tendsto (PhyslibQuantumMechanics.QuantumFields.Contact.bare e G) Filter.atTop (nhds 0) ∧
    ∀ᶠ (s : Finset ι) in Filter.atTop, PhyslibQuantumMechanics.QuantumFields.Contact.bare e G s < 0
```

Hypotheses:

- `hd : Filter.Tendsto (fun s => ∑ i ∈ s, (e i)⁻¹) Filter.atTop Filter.atTop`

### `PhyslibQuantumMechanics.QuantumFields.Contact.tendsto_amplitude`

**A limit without a cut-off.** With the low-energy amplitude `G` held fixed, the amplitude at
energy `z` tends to a value that depends on `G` and on no cut-off. In Lean `0⁻¹ = 0`, so `G = 0` stands for an infinite amplitude at
rest, not for no scattering.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Contact.tendsto_amplitude.{u_1} {ι : Type u_1} {e : ι → ℝ}
  {z : ℂ} (he : ∀ (i : ι), 0 < e i) (hz : ∀ (i : ι), z ≠ ↑(e i))
  (hs : Summable fun i => (e i)⁻¹ ^ 2) {G : ℝ}
  (hd : Filter.Tendsto (fun s => ∑ i ∈ s, (e i)⁻¹) Filter.atTop Filter.atTop)
  (h0 : (↑G)⁻¹ - ∑' (i : ι), z * (↑(e i) * (z - ↑(e i)))⁻¹ ≠ 0) :
  Filter.Tendsto
    (fun s =>
      PhyslibQuantumMechanics.QuantumFields.Contact.amplitude
        (↑(PhyslibQuantumMechanics.QuantumFields.Contact.bare e G s))
        (PhyslibQuantumMechanics.QuantumFields.Contact.bubble e s z))
    Filter.atTop (nhds ((↑G)⁻¹ - ∑' (i : ι), z * (↑(e i) * (z - ↑(e i)))⁻¹)⁻¹)
```

Hypotheses:

- `he : ∀ (i : ι), 0 < e i`
- `hz : ∀ (i : ι), z ≠ ↑(e i)`
- `hs : Summable fun i => (e i)⁻¹ ^ 2`
- `hd : Filter.Tendsto (fun s => ∑ i ∈ s, (e i)⁻¹) Filter.atTop Filter.atTop`
- `h0 : (↑G)⁻¹ - ∑' (i : ι), z * (↑(e i) * (z - ↑(e i)))⁻¹ ≠ 0`

### `PhyslibQuantumMechanics.QuantumFields.Contact.atRest`

The amplitude at zero energy for a given bare coupling.

```lean
def PhyslibQuantumMechanics.QuantumFields.Contact.atRest.{u_1} {ι : Type u_1} (e : ι → ℝ) (g : ℝ)
  (s : Finset ι) : ℝ
```

Definition:

```lean
noncomputable def atRest (e : ι → ℝ) (g : ℝ) (s : Finset ι) : ℝ := g / (1 + g * ∑ i ∈ s, (e i)⁻¹)
```

### `PhyslibQuantumMechanics.QuantumFields.Contact.atRest_eq`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Contact.atRest_eq.{u_1} {ι : Type u_1} {e : ι → ℝ} (g : ℝ)
  (s : Finset ι) :
  ↑(PhyslibQuantumMechanics.QuantumFields.Contact.atRest e g s) =
    PhyslibQuantumMechanics.QuantumFields.Contact.amplitude (↑g)
      (PhyslibQuantumMechanics.QuantumFields.Contact.bubble e s 0)
```

### `PhyslibQuantumMechanics.QuantumFields.Contact.repulsive_le`

A repulsive contact interaction scatters no more than the cut-off allows, however strong.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Contact.repulsive_le.{u_1} {ι : Type u_1} {e : ι → ℝ} {g : ℝ}
  (hg : 0 ≤ g) {s : Finset ι} (hS : 0 < ∑ i ∈ s, (e i)⁻¹) :
  0 ≤ PhyslibQuantumMechanics.QuantumFields.Contact.atRest e g s ∧
    PhyslibQuantumMechanics.QuantumFields.Contact.atRest e g s ≤ (∑ i ∈ s, (e i)⁻¹)⁻¹
```

Hypotheses:

- `hg : 0 ≤ g`
- `hS : 0 < ∑ i ∈ s, (e i)⁻¹`

### `PhyslibQuantumMechanics.QuantumFields.Contact.tendsto_repulsive`

**Repulsive contact interactions vanish** as the cut-off is removed, for every choice of
couplings `g s ≥ 0`, even growing ones.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Contact.tendsto_repulsive.{u_1} {ι : Type u_1} {e : ι → ℝ}
  (hd : Filter.Tendsto (fun s => ∑ i ∈ s, (e i)⁻¹) Filter.atTop Filter.atTop) {g : Finset ι → ℝ}
  (hg : ∀ (s : Finset ι), 0 ≤ g s) :
  Filter.Tendsto (fun s => PhyslibQuantumMechanics.QuantumFields.Contact.atRest e (g s) s)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hd : Filter.Tendsto (fun s => ∑ i ∈ s, (e i)⁻¹) Filter.atTop Filter.atTop`
- `hg : ∀ (s : Finset ι), 0 ≤ g s`

### The assumptions can be met

### `PhyslibQuantumMechanics.QuantumFields.Contact.exists_levels`

The levels `1, 2, 3, …` satisfy both assumptions on the energies.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Contact.exists_levels :
  ∃ e,
    (∀ (i : ℕ), 0 < e i) ∧
      Filter.Tendsto (fun s => ∑ i ∈ s, (e i)⁻¹) Filter.atTop Filter.atTop ∧
        Summable fun i => (e i)⁻¹ ^ 2
```
