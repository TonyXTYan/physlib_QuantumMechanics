# A contact interaction in a cubic box

Module `PhyslibQuantumMechanics.QuantumFields.ContactBox`, source [`PhyslibQuantumMechanics/QuantumFields/ContactBox.lean`](../../../PhyslibQuantumMechanics/QuantumFields/ContactBox.lean).

## Overview

In a cubic box with periodic walls the momenta are `2πħ n/L`, with three whole numbers in `n`. The
kinetic energy of the mode `n` is `κ (n₁² + n₂² + n₃²)`. This file proves the two properties of
these energies that `ContactCoupling` assumes: `∑ 1/e` diverges, and `∑ 1/e²` converges. So its
results hold for two particles in a box.

## Key results

* `summable_box` : `∑ 1/e(n)²` converges.
* `tendsto_box` : `∑ 1/e(n)` grows without bound.
* `box_amplitude` : with the amplitude at rest held fixed, the amplitude in the box has a limit
  without a cut-off.
* `box_repulsive` : **a repulsive contact interaction in the box disappears.**

## Hypotheses

`κ > 0`. For a pair with the reduced mass `m` it is `(2πħ/L)²/(2m)`. The mode at rest, `n = 0`, is
left out. Space has three dimensions. In one dimension the first sum would converge, and in four the
second would diverge.

### `PhyslibQuantumMechanics.QuantumFields.Contact.BoxMode`

The modes of the box, without the one at rest.

```lean
abbrev PhyslibQuantumMechanics.QuantumFields.Contact.BoxMode : Type
```

Definition:

```lean
abbrev BoxMode : Type := {n : Fin 3 → ℤ // n ≠ 0}
```

### `PhyslibQuantumMechanics.QuantumFields.Contact.boxEnergy`

The kinetic energy of a mode of the box.

```lean
def PhyslibQuantumMechanics.QuantumFields.Contact.boxEnergy (κ : ℝ)
  (n : PhyslibQuantumMechanics.QuantumFields.Contact.BoxMode) : ℝ
```

Definition:

```lean
noncomputable def boxEnergy (κ : ℝ) (n : BoxMode) : ℝ := κ * ∑ i, (n.1 i : ℝ) ^ 2
```

### `PhyslibQuantumMechanics.QuantumFields.Contact.one_le_sum_sq`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Contact.one_le_sum_sq
  (n : PhyslibQuantumMechanics.QuantumFields.Contact.BoxMode) : 1 ≤ ∑ i, ↑(↑n i) ^ 2
```

### `PhyslibQuantumMechanics.QuantumFields.Contact.boxEnergy_pos`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Contact.boxEnergy_pos {κ : ℝ} (hκ : 0 < κ)
  (n : PhyslibQuantumMechanics.QuantumFields.Contact.BoxMode) :
  0 < PhyslibQuantumMechanics.QuantumFields.Contact.boxEnergy κ n
```

Hypotheses:

- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.QuantumFields.Contact.factor`

One of the three factors that bound `1/e²`.

```lean
def PhyslibQuantumMechanics.QuantumFields.Contact.factor (a : ℤ) : ℝ
```

Definition:

```lean
noncomputable def factor (a : ℤ) : ℝ := (1 + (a : ℝ) ^ 2) ^ (-(2 / 3) : ℝ)
```

### `PhyslibQuantumMechanics.QuantumFields.Contact.factor_nonneg`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Contact.factor_nonneg (a : ℤ) :
  0 ≤ PhyslibQuantumMechanics.QuantumFields.Contact.factor a
```

### `PhyslibQuantumMechanics.QuantumFields.Contact.summable_factor`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Contact.summable_factor :
  Summable PhyslibQuantumMechanics.QuantumFields.Contact.factor
```

### `PhyslibQuantumMechanics.QuantumFields.Contact.inv_sq_le_factor`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Contact.inv_sq_le_factor
  (n : PhyslibQuantumMechanics.QuantumFields.Contact.BoxMode) :
  (∑ i, ↑(↑n i) ^ 2)⁻¹ ^ 2 ≤
    4 *
      (PhyslibQuantumMechanics.QuantumFields.Contact.factor (↑n 0) *
        (PhyslibQuantumMechanics.QuantumFields.Contact.factor (↑n 1) *
          PhyslibQuantumMechanics.QuantumFields.Contact.factor (↑n 2)))
```

### `PhyslibQuantumMechanics.QuantumFields.Contact.summable_box`

**The sum of the inverse squares converges** in three dimensions.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Contact.summable_box (κ : ℝ) :
  Summable fun n => (PhyslibQuantumMechanics.QuantumFields.Contact.boxEnergy κ n)⁻¹ ^ 2
```

### `PhyslibQuantumMechanics.QuantumFields.Contact.face`

The modes `(k + 1, a, b)` with `a, b ≤ k`. There are `(k + 1)²` of them.

```lean
def PhyslibQuantumMechanics.QuantumFields.Contact.face (x : (k : ℕ) × Fin (k + 1) × Fin (k + 1)) :
  PhyslibQuantumMechanics.QuantumFields.Contact.BoxMode
```

Definition:

```lean
def face (x : Σ k : ℕ, Fin (k + 1) × Fin (k + 1)) : BoxMode :=
  ⟨![(x.1 : ℤ) + 1, (x.2.1 : ℕ), (x.2.2 : ℕ)], fun h => by
    have := congrFun h 0
    simp at this
    omega⟩
```

### `PhyslibQuantumMechanics.QuantumFields.Contact.face_injective`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Contact.face_injective :
  Function.Injective PhyslibQuantumMechanics.QuantumFields.Contact.face
```

### `PhyslibQuantumMechanics.QuantumFields.Contact.not_summable_box`

**The sum of the inverse energies diverges** in three dimensions: each face of the cube adds the
same amount.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Contact.not_summable_box {κ : ℝ} (hκ : 0 < κ) :
  ¬Summable fun n => (PhyslibQuantumMechanics.QuantumFields.Contact.boxEnergy κ n)⁻¹
```

Hypotheses:

- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.QuantumFields.Contact.tendsto_box`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Contact.tendsto_box {κ : ℝ} (hκ : 0 < κ) :
  Filter.Tendsto (fun s => ∑ n ∈ s, (PhyslibQuantumMechanics.QuantumFields.Contact.boxEnergy κ n)⁻¹)
    Filter.atTop Filter.atTop
```

Hypotheses:

- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.QuantumFields.Contact.box_amplitude`

**Contact interactions in a box have a limit without a cut-off.**

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Contact.box_amplitude {κ : ℝ} (hκ : 0 < κ) {z : ℂ}
  (hz :
    ∀ (n : PhyslibQuantumMechanics.QuantumFields.Contact.BoxMode),
      z ≠ ↑(PhyslibQuantumMechanics.QuantumFields.Contact.boxEnergy κ n))
  {G : ℝ}
  (h0 :
    (↑G)⁻¹ -
        ∑' (n : PhyslibQuantumMechanics.QuantumFields.Contact.BoxMode),
          z *
            (↑(PhyslibQuantumMechanics.QuantumFields.Contact.boxEnergy κ n) *
                (z - ↑(PhyslibQuantumMechanics.QuantumFields.Contact.boxEnergy κ n)))⁻¹ ≠
      0) :
  Filter.Tendsto
    (fun s =>
      PhyslibQuantumMechanics.QuantumFields.Contact.amplitude
        (↑(PhyslibQuantumMechanics.QuantumFields.Contact.bare
            (PhyslibQuantumMechanics.QuantumFields.Contact.boxEnergy κ) G s))
        (PhyslibQuantumMechanics.QuantumFields.Contact.bubble
          (PhyslibQuantumMechanics.QuantumFields.Contact.boxEnergy κ) s z))
    Filter.atTop
    (nhds
      ((↑G)⁻¹ -
          ∑' (n : PhyslibQuantumMechanics.QuantumFields.Contact.BoxMode),
            z *
              (↑(PhyslibQuantumMechanics.QuantumFields.Contact.boxEnergy κ n) *
                  (z - ↑(PhyslibQuantumMechanics.QuantumFields.Contact.boxEnergy κ n)))⁻¹)⁻¹)
```

Hypotheses:

- `hκ : 0 < κ`
- `hz : ∀ (n : PhyslibQuantumMechanics.QuantumFields.Contact.BoxMode), z ≠ ↑(PhyslibQuantumMechanics.QuantumFields.Contact.boxEnergy κ n)`
- `h0 : (↑G)⁻¹ - ∑' (n : PhyslibQuantumMechanics.QuantumFields.Contact.BoxMode), z * (↑(PhyslibQuantumMechanics.QuantumFields.Contact.boxEnergy κ n) * (z - ↑(PhyslibQuantumMechanics.QuantumFields.Contact.boxEnergy κ n)))⁻¹ ≠ 0`

### `PhyslibQuantumMechanics.QuantumFields.Contact.box_repulsive`

**A repulsive contact interaction in a box disappears** as the cut-off is removed.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Contact.box_repulsive {κ : ℝ} (hκ : 0 < κ)
  {g : Finset PhyslibQuantumMechanics.QuantumFields.Contact.BoxMode → ℝ}
  (hg : ∀ (s : Finset PhyslibQuantumMechanics.QuantumFields.Contact.BoxMode), 0 ≤ g s) :
  Filter.Tendsto
    (fun s =>
      PhyslibQuantumMechanics.QuantumFields.Contact.atRest
        (PhyslibQuantumMechanics.QuantumFields.Contact.boxEnergy κ) (g s) s)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hκ : 0 < κ`
- `hg : ∀ (s : Finset PhyslibQuantumMechanics.QuantumFields.Contact.BoxMode), 0 ≤ g s`
