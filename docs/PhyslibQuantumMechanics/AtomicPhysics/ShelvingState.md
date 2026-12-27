# Stationary population and bright rate with shelving

Module `PhyslibQuantumMechanics.AtomicPhysics.ShelvingState`, source [`PhyslibQuantumMechanics/AtomicPhysics/ShelvingState.lean`](../../../PhyslibQuantumMechanics/AtomicPhysics/ShelvingState.lean).

## Overview

Let R be the scattering rate of the original two-level system, including
all its decays. A fraction β of them takes the atom out of that system.
Balance with a return of rate κ leaves a fraction κ/(κ + βR) of the atoms
in the driven pair of levels. Even within this fraction only the branch
1 − β returns directly to the ground state and gives a bright photon.

## Key results

* `stationary_posSemidef` and `stationary_trace` verify a physical state.
* `stationary_zero`, `stationary_unique` and `stationary_fixed` identify
  the unique equilibrium and its evolution by the full channel.
* `stationary_dark` gives the probability of occupying the dark state.
* `stationary_rate` gives the bright rate including the time spent dark.

## Hypotheses

Use a constant real drive, positive total linewidth Γ, branching fraction
0 ≤ β ≤ 1 and positive incoherent return rate κ. The three decay channels
are independent, and only the return from the excited to the ground state
is counted in the bright rate.

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.active`

The fraction of atoms in the two driven levels.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.Shelving.active (Γ Δ Ω β κ : ℝ) : ℝ
```

Definition:

```lean
def active (Γ Δ Ω β κ : ℝ) := κ / (κ + β * scattering Γ Δ Ω)
```

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary`

The two-level stationary state weighted by the active fraction, with
the remaining population in the dark state.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary (Γ Δ Ω β κ : ℝ) :
  PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat
```

Definition:

```lean
def stationary (Γ Δ Ω β κ : ℝ) : Mat :=
  block ((active Γ Δ Ω β κ : ℂ) • AtomicPhysics.stationary Γ Δ Ω)
    (1 - active Γ Δ Ω β κ)
```

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.active_bounds`

For positive κ there is always nonzero weight on the driven pair.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.active_bounds {Γ β κ : ℝ} (hΓ : 0 < Γ)
  (hβ : β ∈ Set.Icc 0 1) (hκ : 0 < κ) (Δ Ω : ℝ) :
  PhyslibQuantumMechanics.AtomicPhysics.Shelving.active Γ Δ Ω β κ ∈ Set.Ioc 0 1
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hβ : β ∈ Set.Icc 0 1`
- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary_dark`

Weight on the dark state as a fraction of the total.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary_dark {Γ β κ : ℝ} (hΓ : 0 < Γ)
  (hβ : β ∈ Set.Icc 0 1) (hκ : 0 < κ) (Δ Ω : ℝ) :
  PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark
      (PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary Γ Δ Ω β κ) =
    β * PhyslibQuantumMechanics.AtomicPhysics.scattering Γ Δ Ω /
      (κ + β * PhyslibQuantumMechanics.AtomicPhysics.scattering Γ Δ Ω)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hβ : β ∈ Set.Icc 0 1`
- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary_excited`

The stationary excitation is reduced by the active fraction.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary_excited (Γ Δ Ω β κ : ℝ) :
  (PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary Γ Δ Ω β κ 1 1).re =
    PhyslibQuantumMechanics.AtomicPhysics.Shelving.active Γ Δ Ω β κ *
      PhyslibQuantumMechanics.AtomicPhysics.excitation Γ Δ Ω
```

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary_rate`

The factor 1 − β selects bright emissions from all decays of the
excited level. The additional factor κ/(κ + βR) accounts for shelving.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary_rate {Γ β : ℝ} (hΓ : 0 ≤ Γ)
  (hβ : β ∈ Set.Icc 0 1) (Δ Ω κ : ℝ) :
  PhyslibQuantumMechanics.AtomicPhysics.Shelving.brightRate Γ β
      (PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary Γ Δ Ω β κ) =
    (1 - β) * κ * PhyslibQuantumMechanics.AtomicPhysics.scattering Γ Δ Ω /
      (κ + β * PhyslibQuantumMechanics.AtomicPhysics.scattering Γ Δ Ω)
```

Hypotheses:

- `hΓ : 0 ≤ Γ`
- `hβ : β ∈ Set.Icc 0 1`

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary_trace`

The two blocks together have trace one.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary_trace (Γ Δ Ω β κ : ℝ) :
  Matrix.trace (PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary Γ Δ Ω β κ) = 1
```

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary_posSemidef`

Positivity includes zero drive and vanishing branching fraction.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary_posSemidef {Γ β κ : ℝ} (hΓ : 0 < Γ)
  (hβ : β ∈ Set.Icc 0 1) (hκ : 0 < κ) (Δ Ω : ℝ) :
  Matrix.PosSemidef (PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary Γ Δ Ω β κ)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hβ : β ∈ Set.Icc 0 1`
- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary_zero`

The full three-level generator vanishes at this state.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary_zero {Γ β κ : ℝ} (hΓ : 0 < Γ)
  (hβ : β ∈ Set.Icc 0 1) (hκ : 0 < κ) (Δ Ω : ℝ) :
  (PhyslibQuantumMechanics.Lindblad.generator
        (PhyslibQuantumMechanics.AtomicPhysics.Shelving.drive Δ Ω)
        (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ))
      (PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary Γ Δ Ω β κ) =
    0
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hβ : β ∈ Set.Icc 0 1`
- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary_fixed`

The Lindblad channel fixes the equilibrium.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary_fixed {Γ β κ : ℝ} (hΓ : 0 < Γ)
  (hβ : β ∈ Set.Icc 0 1) (hκ : 0 < κ) (Δ Ω t : ℝ) :
  (PhyslibQuantumMechanics.Lindblad.evolve
        (PhyslibQuantumMechanics.AtomicPhysics.Shelving.drive Δ Ω)
        (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ) t)
      (PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary Γ Δ Ω β κ) =
    PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary Γ Δ Ω β κ
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hβ : β ∈ Set.Icc 0 1`
- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary_unique`

Any Hermitian trace-one zero of the generator is the state above.
No initial condition on the coherences with the dark level is needed.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary_unique {Γ Δ Ω β κ : ℝ} (hΓ : 0 < Γ)
  (hβ : β ∈ Set.Icc 0 1) (hκ : 0 < κ) {ρ : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat}
  (hh : Matrix.IsHermitian ρ) (ht : Matrix.trace ρ = 1)
  (hz :
    (PhyslibQuantumMechanics.Lindblad.generator
          (PhyslibQuantumMechanics.AtomicPhysics.Shelving.drive Δ Ω)
          (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ))
        ρ =
      0) :
  ρ = PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary Γ Δ Ω β κ
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hβ : β ∈ Set.Icc 0 1`
- `hκ : 0 < κ`
- `hh : Matrix.IsHermitian ρ`
- `ht : Matrix.trace ρ = 1`
- `hz : (PhyslibQuantumMechanics.Lindblad.generator (PhyslibQuantumMechanics.AtomicPhysics.Shelving.drive Δ Ω) (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ)) ρ = 0`
