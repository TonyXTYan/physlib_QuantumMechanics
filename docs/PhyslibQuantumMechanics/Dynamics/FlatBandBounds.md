# A discrete state at the centre and edge of a flat band

Module `PhyslibQuantumMechanics.Dynamics.FlatBandBounds`, source [`PhyslibQuantumMechanics/Dynamics/FlatBandBounds.lean`](../../../PhyslibQuantumMechanics/Dynamics/FlatBandBounds.lean).

## Overview

The band occupies energies from −1 to 1. Moving just the discrete level from
zero to −1 leaves the band and the coupling unchanged. At the lower edge the
leading rate is now half its value at the centre in the long-time limit.
Explicit bounds on the exact departure probability establish the same
factor of two in a joint limit of long time and weak coupling.

## Key results

* `norm_V` evaluates the norm of the coupling operator.
* `centre_error_le` and `edge_error_le` bound the scaled departure probability
  relative to 2π at the centre and π at the lower edge.
* `edge_goldenRule` gives the exact weak-coupling limit at the lower edge.

## Hypotheses

We use the L² model of `FlatBand` with ħ = 1. The coupling g and duration t
are positive. The limit assumes g(t)t → 0, with g fixed during each run.

### `PhyslibQuantumMechanics.Dynamics.FlatBand.norm_V`

The operator norm is the square root of the band width.

```lean
theorem PhyslibQuantumMechanics.Dynamics.FlatBand.norm_V :
  ‖PhyslibQuantumMechanics.Dynamics.FlatBand.V‖ = √2
```

### `PhyslibQuantumMechanics.Dynamics.FlatBand.shifted`

Shift only the energy of the discrete state to e.

```lean
def PhyslibQuantumMechanics.Dynamics.FlatBand.shifted (e : ℝ) :
  ↥PhyslibQuantumMechanics.Dynamics.FlatBand.Space →L[ℂ]
    ↥PhyslibQuantumMechanics.Dynamics.FlatBand.Space
```

Definition:

```lean
def shifted (e : ℝ) : Space →L[ℂ] Space :=
  H₀ + (e : ℂ) • InnerProductSpace.rankOne ℂ x x
```

### `PhyslibQuantumMechanics.Dynamics.FlatBand.selfAdjoint_shifted`

The shift is a real multiple of an orthogonal projection.

```lean
theorem PhyslibQuantumMechanics.Dynamics.FlatBand.selfAdjoint_shifted (e : ℝ) :
  IsSelfAdjoint (PhyslibQuantumMechanics.Dynamics.FlatBand.shifted e)
```

### `PhyslibQuantumMechanics.Dynamics.FlatBand.shifted_x`

The discrete state has energy e after the shift.

```lean
theorem PhyslibQuantumMechanics.Dynamics.FlatBand.shifted_x (e : ℝ) :
  (PhyslibQuantumMechanics.Dynamics.FlatBand.shifted e)
      PhyslibQuantumMechanics.Dynamics.FlatBand.x =
    ↑e • PhyslibQuantumMechanics.Dynamics.FlatBand.x
```

### `PhyslibQuantumMechanics.Dynamics.FlatBand.shifted_density`

The shift has no effect on the free motion of the source Vx, since its
overlap with x vanishes throughout this motion.

```lean
theorem PhyslibQuantumMechanics.Dynamics.FlatBand.shifted_density (e : ℝ) :
  PhyslibQuantumMechanics.Dynamics.Transitions.HasDensity 1
    (PhyslibQuantumMechanics.Dynamics.FlatBand.shifted e)
    (PhyslibQuantumMechanics.Dynamics.FlatBand.V PhyslibQuantumMechanics.Dynamics.FlatBand.x)
    PhyslibQuantumMechanics.Dynamics.FlatBand.W
```

### `PhyslibQuantumMechanics.Dynamics.FlatBand.centre_error_le`

**Centre of the band.** For any positive g and t, the finite-time error
is bounded by 8/t plus the contribution of higher orders in g.

```lean
theorem PhyslibQuantumMechanics.Dynamics.FlatBand.centre_error_le {g t : ℝ} (hg : 0 < g) (ht : 0 < t) :
  have d := g * t * √2;
  |PhyslibQuantumMechanics.Dynamics.Transitions.departure 1
            PhyslibQuantumMechanics.Dynamics.FlatBand.H₀ PhyslibQuantumMechanics.Dynamics.FlatBand.V
            PhyslibQuantumMechanics.Dynamics.FlatBand.x g t /
          (g ^ 2 * t) -
        2 * Real.pi| ≤
    8 / t + 2 * Real.pi * d * (2 + d)
```

Hypotheses:

- `hg : 0 < g`
- `ht : 0 < t`

### `PhyslibQuantumMechanics.Dynamics.FlatBand.edge_error_le`

**Lower edge of the band.** With the same coupling and the discrete level
at −1, the scaled probability differs from π by at most 2/t plus the contribution
of higher orders in g.

```lean
theorem PhyslibQuantumMechanics.Dynamics.FlatBand.edge_error_le {g t : ℝ} (hg : 0 < g) (ht : 0 < t) :
  have d := g * t * √2;
  |PhyslibQuantumMechanics.Dynamics.Transitions.departure 1
            (PhyslibQuantumMechanics.Dynamics.FlatBand.shifted (-1))
            PhyslibQuantumMechanics.Dynamics.FlatBand.V PhyslibQuantumMechanics.Dynamics.FlatBand.x
            g t /
          (g ^ 2 * t) -
        Real.pi| ≤
    2 / t + 2 * Real.pi * d * (2 + d)
```

Hypotheses:

- `hg : 0 < g`
- `ht : 0 < t`

### `PhyslibQuantumMechanics.Dynamics.FlatBand.edge_goldenRule`

The exact rate in the weak-coupling limit is π, half its value at the centre
of the same band, with no remaining assumptions about the spectrum.

```lean
theorem PhyslibQuantumMechanics.Dynamics.FlatBand.edge_goldenRule {g : ℝ → ℝ}
  (hg : ∀ᶠ (t : ℝ) in Filter.atTop, 0 < g t)
  (hs : Filter.Tendsto (fun t => g t * t) Filter.atTop (nhds 0)) :
  Filter.Tendsto
    (fun t =>
      PhyslibQuantumMechanics.Dynamics.Transitions.departure 1
          (PhyslibQuantumMechanics.Dynamics.FlatBand.shifted (-1))
          PhyslibQuantumMechanics.Dynamics.FlatBand.V PhyslibQuantumMechanics.Dynamics.FlatBand.x
          (g t) t /
        (g t ^ 2 * t))
    Filter.atTop (nhds Real.pi)
```

Hypotheses:

- `hg : ∀ᶠ (t : ℝ) in Filter.atTop, 0 < g t`
- `hs : Filter.Tendsto (fun t => g t * t) Filter.atTop (nhds 0)`
