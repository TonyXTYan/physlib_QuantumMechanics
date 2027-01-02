# Repeated collisions of two relativistic particles in a box

Module `PhyslibQuantumMechanics.QuantumFields.RelativisticRepeated`, source [`PhyslibQuantumMechanics/QuantumFields/RelativisticRepeated.lean`](../../../PhyslibQuantumMechanics/QuantumFields/RelativisticRepeated.lean).

## Overview

Two particles meet at a point in a cubic box and can collide any number of times. With the
relativistic normalisation of the fields each mode in between has a weight `(m₁c²/E₁)(m₂c²/E₂)`,
which falls with the momentum. So the sum over repeated collisions should grow more slowly than for
Newtonian particles, which isn't proved here. This file shows that it still has no bound.

## Key results

* `not_summable_pair` : the sum over the modes in between diverges. Each face of the cube adds at
  least a fixed share of `1/(k + 1)`.
* `relativistic_repulsive` : **a repulsive contact interaction between relativistic particles
  disappears at rest** as the cut-off is removed, whatever its strength at each cut-off.

## Hypotheses

Both masses, the speed of light and `q = 2πħ/L` are positive. The pair is at rest as a whole, and
the mode at rest is left out. Only the repeated collisions of one pair are summed. A relativistic
field theory has more terms, with new pairs in between, and nothing is claimed about those.

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.boxMomentum`

The length of the momentum of a mode of the box, with `q = 2πħ/L`.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.boxMomentum (q : ℝ)
  (n : PhyslibQuantumMechanics.QuantumFields.Contact.BoxMode) : ℝ
```

Definition:

```lean
noncomputable def boxMomentum (q : ℝ) (n : BoxMode) : ℝ := q * √(∑ i, (n.1 i : ℝ) ^ 2)
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.pairEnergy`

The energy that a pair at rest needs to reach the mode `n` with opposite momenta.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.pairEnergy (m₁ m₂ c q : ℝ)
  (n : PhyslibQuantumMechanics.QuantumFields.Contact.BoxMode) : ℝ
```

Definition:

```lean
noncomputable def pairEnergy (m₁ m₂ c q : ℝ) (n : BoxMode) : ℝ :=
  energy m₁ c (boxMomentum q n) + energy m₂ c (boxMomentum q n) - (m₁ + m₂) * c ^ 2
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.pairWeight`

The weight of the mode in the sum over repeated collisions, from the relativistic normalisation
of the fields.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.pairWeight (m₁ m₂ c q : ℝ)
  (n : PhyslibQuantumMechanics.QuantumFields.Contact.BoxMode) : ℝ
```

Definition:

```lean
noncomputable def pairWeight (m₁ m₂ c q : ℝ) (n : BoxMode) : ℝ :=
  m₁ * c ^ 2 / energy m₁ c (boxMomentum q n) * (m₂ * c ^ 2 / energy m₂ c (boxMomentum q n))
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.energy_le_add`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.energy_le_add {m c : ℝ} (hm : 0 ≤ m) (hc : 0 < c)
  {p : ℝ} (hp : 0 ≤ p) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.energy m c p ≤ p * c + m * c ^ 2
```

Hypotheses:

- `hm : 0 ≤ m`
- `hc : 0 < c`
- `hp : 0 ≤ p`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.rest_lt_energy`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.rest_lt_energy {m c : ℝ} (hm : 0 < m)
  (hc : 0 < c) {p : ℝ} (hp : 0 < p) :
  m * c ^ 2 < PhyslibQuantumMechanics.ReferenceFrames.Relativistic.energy m c p
```

Hypotheses:

- `hm : 0 < m`
- `hc : 0 < c`
- `hp : 0 < p`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.boxMomentum_pos`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.boxMomentum_pos {q : ℝ} (hq : 0 < q)
  (n : PhyslibQuantumMechanics.QuantumFields.Contact.BoxMode) :
  0 < PhyslibQuantumMechanics.QuantumFields.Relativistic.boxMomentum q n
```

Hypotheses:

- `hq : 0 < q`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.pairEnergy_pos`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.pairEnergy_pos {m₁ m₂ c q : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (hc : 0 < c) (hq : 0 < q)
  (n : PhyslibQuantumMechanics.QuantumFields.Contact.BoxMode) :
  0 < PhyslibQuantumMechanics.QuantumFields.Relativistic.pairEnergy m₁ m₂ c q n
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hc : 0 < c`
- `hq : 0 < q`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.pairWeight_pos`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.pairWeight_pos {m₁ m₂ c q : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (hc : 0 < c) (hq : 0 < q)
  (n : PhyslibQuantumMechanics.QuantumFields.Contact.BoxMode) :
  0 < PhyslibQuantumMechanics.QuantumFields.Relativistic.pairWeight m₁ m₂ c q n
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hc : 0 < c`
- `hq : 0 < q`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.le_weight_div`

On the face `k` of the cube every mode adds at least a fixed share of `1/(k + 1)³`.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.le_weight_div {m₁ m₂ c q : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (hc : 0 < c) (hq : 0 < q) :
  ∃ C,
    0 < C ∧
      ∀ (k : ℕ) (x : Fin (k + 1) × Fin (k + 1)),
        C / (↑k + 1) ^ 3 ≤
          PhyslibQuantumMechanics.QuantumFields.Relativistic.pairWeight m₁ m₂ c q
              (PhyslibQuantumMechanics.QuantumFields.Contact.face ⟨k, x⟩) /
            PhyslibQuantumMechanics.QuantumFields.Relativistic.pairEnergy m₁ m₂ c q
              (PhyslibQuantumMechanics.QuantumFields.Contact.face ⟨k, x⟩)
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hc : 0 < c`
- `hq : 0 < q`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.not_summable_pair`

**The sum over repeated collisions still diverges** with relativistic energies and weights.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.not_summable_pair {m₁ m₂ c q : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (hc : 0 < c) (hq : 0 < q) :
  ¬Summable fun n =>
      PhyslibQuantumMechanics.QuantumFields.Relativistic.pairWeight m₁ m₂ c q n /
        PhyslibQuantumMechanics.QuantumFields.Relativistic.pairEnergy m₁ m₂ c q n
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hc : 0 < c`
- `hq : 0 < q`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.relativistic_repulsive`

**A repulsive contact interaction between relativistic particles disappears too**, at rest and
in the sum over repeated collisions of the same pair.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.relativistic_repulsive {m₁ m₂ c q : ℝ}
  (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hc : 0 < c) (hq : 0 < q)
  {g : Finset PhyslibQuantumMechanics.QuantumFields.Contact.BoxMode → ℝ}
  (hg : ∀ (s : Finset PhyslibQuantumMechanics.QuantumFields.Contact.BoxMode), 0 ≤ g s) :
  Filter.Tendsto
    (fun s =>
      PhyslibQuantumMechanics.QuantumFields.Contact.atRest
        (fun n =>
          PhyslibQuantumMechanics.QuantumFields.Relativistic.pairEnergy m₁ m₂ c q n /
            PhyslibQuantumMechanics.QuantumFields.Relativistic.pairWeight m₁ m₂ c q n)
        (g s) s)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hc : 0 < c`
- `hq : 0 < q`
- `hg : ∀ (s : Finset PhyslibQuantumMechanics.QuantumFields.Contact.BoxMode), 0 ≤ g s`
