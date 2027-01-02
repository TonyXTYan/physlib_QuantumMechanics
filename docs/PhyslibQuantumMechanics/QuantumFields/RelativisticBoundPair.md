# Bound pairs of relativistic particles that meet at a point

Module `PhyslibQuantumMechanics.QuantumFields.RelativisticBoundPair`, source [`PhyslibQuantumMechanics/QuantumFields/RelativisticBoundPair.lean`](../../../PhyslibQuantumMechanics/QuantumFields/RelativisticBoundPair.lean).

## Overview

For Newtonian particles a contact with any positive scattering length `a` binds a pair. This file
asks the same for two relativistic particles of mass `m` that collide again and again.

The answer changes once `a` is close to the Compton wavelength `1/m`. A shorter `a` binds the pair
more tightly, and at `a = π/(2m)` the binding has used up the whole rest energy. Below that no bound
pair is left. The amplitude has a pole at a negative square of the energy instead, which means that
the vacuum of this sum isn't stable. So a contact between relativistic points can't be both
positive and arbitrarily weak.

## Key results

* `integral_below`, `integral_spacelike` : the sum over the momenta in between, for a pair below
  threshold and for a negative square of the total energy.
* `bound_pair_iff` : **a bound pair exists exactly if `π/2 < m a`.** Its total energy is
  `2 m sin φ`.
* `bound_pair_unique` : there is at most one.
* `exists_spacelike` : if `0 < m a < π/2` there is a pole at a negative square of the energy.

## Hypotheses

Units have `ħ = c = 1`, and both `m` and `a` are positive. Only the repeated collisions of one pair
are summed, so this isn't the full `φ⁴` theory. The sum is the whole answer only if there are very
many kinds of particle. That a pole of the amplitude is a state of the pair is the usual reading and
isn't proved here. Atoms have a size, so nothing here holds for them when `a` is that short.

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.integral_below`

**Below threshold** the same sum has no pole. With `κ = m cos φ` the pair has the total energy
`2 m sin φ`.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.integral_below {m : ℝ} (hm : 0 < m) {φ : ℝ}
  (h0 : 0 < φ) (h1 : φ < Real.pi / 2) :
  ∫ (p : ℝ) in Set.Ioi 0,
      1 /
        (PhyslibQuantumMechanics.QuantumFields.Relativistic.shell m p *
          (p ^ 2 + (m * Real.cos φ) ^ 2)) =
    φ / (m * Real.cos φ * (m * Real.sin φ))
```

Hypotheses:

- `hm : 0 < m`
- `h0 : 0 < φ`
- `h1 : φ < Real.pi / 2`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.integral_spacelike`

At a spacelike total momentum: with `κ = m cosh η` the square of the total energy of the pair is
`-(2 m sinh η)²`.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.integral_spacelike {m : ℝ} (hm : 0 < m) {η : ℝ}
  (h0 : 0 < η) :
  ∫ (p : ℝ) in Set.Ioi 0,
      1 /
        (PhyslibQuantumMechanics.QuantumFields.Relativistic.shell m p *
          (p ^ 2 + (m * Real.cosh η) ^ 2)) =
    η / (m * Real.cosh η * (m * Real.sinh η))
```

Hypotheses:

- `hm : 0 < m`
- `h0 : 0 < η`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.belowThreshold`

The inverse amplitude of the repeated collisions, up to a factor, where the momentum `k` of
`repeated` is continued to `k² = -κ²`. The square of the total energy is `4 (m² - κ²)`, and a zero
is a pole of the amplitude.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.belowThreshold (m a κ : ℝ) : ℝ
```

Definition:

```lean
def belowThreshold (m a κ : ℝ) : ℝ :=
  -(1 / (m * a)) + 2 / π * (κ ^ 2 * ∫ p in Ioi (0 : ℝ), 1 / (shell m p * (p ^ 2 + κ ^ 2)))
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.belowThreshold_cos`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.belowThreshold_cos {m : ℝ} (hm : 0 < m) (a : ℝ)
  {φ : ℝ} (h0 : 0 < φ) (h1 : φ < Real.pi / 2) :
  PhyslibQuantumMechanics.QuantumFields.Relativistic.belowThreshold m a (m * Real.cos φ) =
    -(1 / (m * a)) + 2 / Real.pi * (φ * Real.cos φ / Real.sin φ)
```

Hypotheses:

- `hm : 0 < m`
- `h0 : 0 < φ`
- `h1 : φ < Real.pi / 2`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.belowThreshold_cosh`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.belowThreshold_cosh {m : ℝ} (hm : 0 < m) (a : ℝ)
  {η : ℝ} (h0 : 0 < η) :
  PhyslibQuantumMechanics.QuantumFields.Relativistic.belowThreshold m a (m * Real.cosh η) =
    -(1 / (m * a)) + 2 / Real.pi * (η * Real.cosh η / Real.sinh η)
```

Hypotheses:

- `hm : 0 < m`
- `h0 : 0 < η`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.strictAntiOn_cot`

`φ cot φ` falls from `1` to `0`.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.strictAntiOn_cot :
  StrictAntiOn (fun φ => φ * Real.cos φ / Real.sin φ) (Set.Ioo 0 (Real.pi / 2))
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.bound_pair_iff`

**The repeated collisions bind a pair exactly if the scattering length is more than `π/2`
Compton wavelengths.** The total energy of the pair is `2 m sin φ`.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.bound_pair_iff {m a : ℝ} (hm : 0 < m)
  (ha : 0 < a) :
  (∃ φ,
      0 < φ ∧
        φ < Real.pi / 2 ∧
          PhyslibQuantumMechanics.QuantumFields.Relativistic.belowThreshold m a (m * Real.cos φ) =
            0) ↔
    Real.pi / 2 < m * a
```

Hypotheses:

- `hm : 0 < m`
- `ha : 0 < a`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.bound_pair_unique`

There is at most one such pair.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.bound_pair_unique {m a : ℝ} (hm : 0 < m)
  {φ χ : ℝ} (hφ : φ ∈ Set.Ioo 0 (Real.pi / 2)) (hχ : χ ∈ Set.Ioo 0 (Real.pi / 2))
  (h : PhyslibQuantumMechanics.QuantumFields.Relativistic.belowThreshold m a (m * Real.cos φ) = 0)
  (h' :
    PhyslibQuantumMechanics.QuantumFields.Relativistic.belowThreshold m a (m * Real.cos χ) = 0) :
  φ = χ
```

Hypotheses:

- `hm : 0 < m`
- `hφ : φ ∈ Set.Ioo 0 (Real.pi / 2)`
- `hχ : χ ∈ Set.Ioo 0 (Real.pi / 2)`
- `h : PhyslibQuantumMechanics.QuantumFields.Relativistic.belowThreshold m a (m * Real.cos φ) = 0`
- `h' : PhyslibQuantumMechanics.QuantumFields.Relativistic.belowThreshold m a (m * Real.cos χ) = 0`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.exists_spacelike`

**With a smaller positive scattering length the vacuum isn't stable.** The amplitude then has a
pole where the square of the total energy is negative, `-(2 m sinh η)²`.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.exists_spacelike {m a : ℝ} (hm : 0 < m)
  (ha : 0 < a) (h : m * a < Real.pi / 2) :
  ∃ η,
    0 < η ∧
      PhyslibQuantumMechanics.QuantumFields.Relativistic.belowThreshold m a (m * Real.cosh η) = 0
```

Hypotheses:

- `hm : 0 < m`
- `ha : 0 < a`
- `h : m * a < Real.pi / 2`
