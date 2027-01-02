# A slow relativistic particle follows Schrödinger's equation

Module `PhyslibQuantumMechanics.QuantumFields.RelativisticEnergy`, source [`PhyslibQuantumMechanics/QuantumFields/RelativisticEnergy.lean`](../../../PhyslibQuantumMechanics/QuantumFields/RelativisticEnergy.lean).

## Overview

A free relativistic field has the mode energies `√((pc)² + (mc²)²)`. A non-relativistic field has
`mc² + p²/(2m)`. This file bounds the difference for every momentum. It follows that the free
evolution of every square-integrable state tends to the Schrödinger evolution as `c → ∞`, once the
phase of the rest energy is taken out.

## Key results

* `kinetic_le`, `le_kinetic` : `p²/(2m) - p⁴/(8m³c²) ≤ √((pc)² + (mc²)²) - mc² ≤ p²/(2m)`.
* `no_new_particles` : particles with masses `μ i` can't be made out of an energy below `∑ μ i c²`.
* `phase_sub_le` : after a time `t` the two phases differ by at most `|t| p⁴/(8m³c²ħ)`.
* `tendsto_evolution` : **the relativistic evolution tends to the Schrödinger evolution** in the
  norm of `L²`, for every state.

## Hypotheses

The mass and the speed of light are positive, and the state is square integrable. Momentum space is
any measure space `K` with a measurable function `p`, the length of the momentum, so the result
holds in every dimension. The particle is free. Nothing is said about how fast the limit is reached
for a state without a bound on its momenta.

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.rest_le_energy`

The energy is never below the rest energy.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.rest_le_energy (m c p : ℝ) :
  m * c ^ 2 ≤ PhyslibQuantumMechanics.ReferenceFrames.Relativistic.energy m c p
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.kinetic_le`

The relativistic kinetic energy is at most the Newtonian one.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.kinetic_le {m c : ℝ} (hm : 0 < m) (p : ℝ) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.energy m c p - m * c ^ 2 ≤ p ^ 2 / (2 * m)
```

Hypotheses:

- `hm : 0 < m`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.le_kinetic`

It is lower by at most `p⁴/(8m³c²)`, a fraction `p²/(2mc)²` of the whole.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.le_kinetic {m c : ℝ} (hm : 0 < m) (hc : 0 < c)
  (p : ℝ) :
  p ^ 2 / (2 * m) - p ^ 4 / (8 * m ^ 3 * c ^ 2) ≤
    PhyslibQuantumMechanics.ReferenceFrames.Relativistic.energy m c p - m * c ^ 2
```

Hypotheses:

- `hm : 0 < m`
- `hc : 0 < c`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.no_new_particles`

**Pair creation has a threshold.** If the total energy is below the rest energy of a set of
particles, no choice of their momenta conserves energy.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.no_new_particles.{u_1} {c : ℝ} {ι : Type u_1}
  (s : Finset ι) {μ : ι → ℝ} {W : ℝ} (hW : W < ∑ i ∈ s, μ i * c ^ 2) (p : ι → ℝ) :
  ∑ i ∈ s, PhyslibQuantumMechanics.ReferenceFrames.Relativistic.energy (μ i) c (p i) ≠ W
```

Hypotheses:

- `hW : W < ∑ i ∈ s, μ i * c ^ 2`

### The limit of slow particles

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.tendsto_kinetic`

As the speed of light grows, the kinetic energy tends to the Newtonian one.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.tendsto_kinetic {m : ℝ} (hm : 0 < m) (p : ℝ) :
  Filter.Tendsto
    (fun c => PhyslibQuantumMechanics.ReferenceFrames.Relativistic.energy m c p - m * c ^ 2)
    Filter.atTop (nhds (p ^ 2 / (2 * m)))
```

Hypotheses:

- `hm : 0 < m`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.phase`

The phase that an energy `E` gives in the time `t`.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.phase (ħ t E : ℝ) : ℂ
```

Definition:

```lean
noncomputable def phase (ħ t E : ℝ) : ℂ := Complex.exp (Complex.I * ((-(E * t / ħ) : ℝ) : ℂ))
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.norm_phase`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.norm_phase (ħ t E : ℝ) :
  ‖PhyslibQuantumMechanics.QuantumFields.Relativistic.phase ħ t E‖ = 1
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.continuous_phase`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.continuous_phase (ħ t : ℝ) :
  Continuous (PhyslibQuantumMechanics.QuantumFields.Relativistic.phase ħ t)
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.phase_sub_phase_le`

Two phases differ by no more than their angles.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.phase_sub_phase_le (ħ t E E' : ℝ) :
  ‖PhyslibQuantumMechanics.QuantumFields.Relativistic.phase ħ t E -
        PhyslibQuantumMechanics.QuantumFields.Relativistic.phase ħ t E'‖ ≤
    |t / ħ| * |E - E'|
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.phase_sub_le`

**How long the non-relativistic theory lasts**: the error in the phase is at most
`|t| p⁴/(8m³c²ħ)`.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.phase_sub_le {m c : ℝ} (hm : 0 < m) (hc : 0 < c)
  (ħ t p : ℝ) :
  ‖PhyslibQuantumMechanics.QuantumFields.Relativistic.phase ħ t
          (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.energy m c p - m * c ^ 2) -
        PhyslibQuantumMechanics.QuantumFields.Relativistic.phase ħ t (p ^ 2 / (2 * m))‖ ≤
    |t / ħ| * (p ^ 4 / (8 * m ^ 3 * c ^ 2))
```

Hypotheses:

- `hm : 0 < m`
- `hc : 0 < c`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.tendsto_evolution`

**Slow particles follow Schrödinger's equation.** For every square-integrable state `φ` and
every time, the mean square difference between the relativistic and the Schrödinger evolution goes
to zero as the speed of light grows.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.tendsto_evolution.{u_1} {m : ℝ} {K : Type u_1}
  [MeasurableSpace K] {ν : MeasureTheory.Measure K} (hm : 0 < m) (ħ t : ℝ) {p : K → ℝ}
  (hp : Measurable p) {φ : K → ℂ} (hφ : MeasureTheory.MemLp φ 2 ν) :
  Filter.Tendsto
    (fun c =>
      ∫ (k : K),
        ‖PhyslibQuantumMechanics.QuantumFields.Relativistic.phase ħ t
                  (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.energy m c (p k) -
                    m * c ^ 2) *
                φ k -
              PhyslibQuantumMechanics.QuantumFields.Relativistic.phase ħ t (p k ^ 2 / (2 * m)) *
                φ k‖ ^
          2 ∂ν)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hm : 0 < m`
- `hp : Measurable p`
- `hφ : MeasureTheory.MemLp φ 2 ν`
