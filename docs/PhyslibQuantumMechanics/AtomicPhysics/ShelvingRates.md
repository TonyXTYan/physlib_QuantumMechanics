# Matching the brightness of a shelved emitter

Module `PhyslibQuantumMechanics.AtomicPhysics.ShelvingRates`, source [`PhyslibQuantumMechanics/AtomicPhysics/ShelvingRates.lean`](../../../PhyslibQuantumMechanics/AtomicPhysics/ShelvingRates.lean).

## Overview

A bright photon certifies that the decay returned directly to the
ground state. If some decays go to the dark state, a stronger drive
can compensate, up to a ceiling set by the return rate. Once the
bright rate is fixed, the dark population is determined by branching
and return alone. It need not be small even for weak leakage.

## Key results

* `rate_spectrum` expresses the stationary bright rate in the drive parameters.
* `achievable_iff` characterises the range attainable by any finite drive.
* `rate_iff_power` fixes the squared drive for any rate in that range.
* `dark_of_rate` recovers the dark population from the bright rate.
* `benchmark` gives a bright rate of one photon per four lifetimes while
  more than one quarter of the atoms are dark.

## Hypotheses

Assume Markovian shelving and return as in `Shelving`, Γ > 0 and κ > 0.
The inverse problem requires an open bright branch, β < 1. All rates
refer to the stationary state, with no corrections for detection.

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.ceiling`

The limiting bright rate at high intensity.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.Shelving.ceiling (Γ β κ : ℝ) : ℝ
```

Definition:

```lean
def ceiling (Γ β κ : ℝ) := (1 - β) * κ * Γ / (2 * κ + β * Γ)
```

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.power`

The squared Rabi frequency for a target R strictly below the ceiling.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.Shelving.power (Γ Δ β κ R : ℝ) : ℝ
```

Definition:

```lean
def power (Γ Δ β κ R : ℝ) :=
  R * κ * (Γ ^ 2 + 4 * Δ ^ 2) / ((1 - β) * κ * Γ - R * (2 * κ + β * Γ))
```

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.rate_spectrum`

Line shape of the bright branch. When β = 0 this is the two-level rate.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.rate_spectrum {Γ β κ : ℝ} (hΓ : 0 < Γ)
  (hβ : β ∈ Set.Icc 0 1) (hκ : 0 < κ) (Δ Ω : ℝ) :
  PhyslibQuantumMechanics.AtomicPhysics.Shelving.brightRate Γ β
      (PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary Γ Δ Ω β κ) =
    (1 - β) * κ * Γ * Ω ^ 2 / (κ * (Γ ^ 2 + 4 * Δ ^ 2) + (2 * κ + β * Γ) * Ω ^ 2)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hβ : β ∈ Set.Icc 0 1`
- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark_of_rate`

Balance between shelving and return fixes the dark weight whenever
the bright branch has nonzero probability.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark_of_rate {Γ β κ : ℝ} (hΓ : 0 < Γ)
  (hβ : β ∈ Set.Ico 0 1) (hκ : 0 < κ) (Δ Ω : ℝ) :
  PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark
      (PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary Γ Δ Ω β κ) =
    β *
        PhyslibQuantumMechanics.AtomicPhysics.Shelving.brightRate Γ β
          (PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary Γ Δ Ω β κ) /
      ((1 - β) * κ)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hβ : β ∈ Set.Ico 0 1`
- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.rate_bounds`

The finite-drive rate is nonnegative and strictly below the ceiling.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.rate_bounds {Γ β κ : ℝ} (hΓ : 0 < Γ)
  (hβ : β ∈ Set.Ico 0 1) (hκ : 0 < κ) (Δ Ω : ℝ) :
  PhyslibQuantumMechanics.AtomicPhysics.Shelving.brightRate Γ β
      (PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary Γ Δ Ω β κ) ∈
    Set.Ico 0 (PhyslibQuantumMechanics.AtomicPhysics.Shelving.ceiling Γ β κ)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hβ : β ∈ Set.Ico 0 1`
- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.rate_iff_power`

Up to the sign of the real drive, the target rate fixes the drive
uniquely. The strength R = 0 requires switching off the drive.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.rate_iff_power {Γ β κ R : ℝ} (hΓ : 0 < Γ)
  (hβ : β ∈ Set.Ico 0 1) (hκ : 0 < κ)
  (hR : R < PhyslibQuantumMechanics.AtomicPhysics.Shelving.ceiling Γ β κ) (Δ Ω : ℝ) :
  PhyslibQuantumMechanics.AtomicPhysics.Shelving.brightRate Γ β
        (PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary Γ Δ Ω β κ) =
      R ↔
    Ω ^ 2 = PhyslibQuantumMechanics.AtomicPhysics.Shelving.power Γ Δ β κ R
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hβ : β ∈ Set.Ico 0 1`
- `hκ : 0 < κ`
- `hR : R < PhyslibQuantumMechanics.AtomicPhysics.Shelving.ceiling Γ β κ`

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.achievable_iff`

Every rate in the half-open interval is achieved by a real drive.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.achievable_iff {Γ β κ : ℝ} (hΓ : 0 < Γ)
  (hβ : β ∈ Set.Ico 0 1) (hκ : 0 < κ) (Δ R : ℝ) :
  (∃ Ω,
      PhyslibQuantumMechanics.AtomicPhysics.Shelving.brightRate Γ β
          (PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary Γ Δ Ω β κ) =
        R) ↔
    R ∈ Set.Ico 0 (PhyslibQuantumMechanics.AtomicPhysics.Shelving.ceiling Γ β κ)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hβ : β ∈ Set.Ico 0 1`
- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.benchmark`

In linewidth units a leakage fraction of one per cent and a return
rate of 1/100 give the same bright rate as a two-level atom at Ω = 1,
Δ = −1/2, despite a dark population above one quarter.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.benchmark {Ω : ℝ} (hΩ : Ω ^ 2 = 25 / 12) :
  PhyslibQuantumMechanics.AtomicPhysics.Shelving.brightRate 1 (1 / 100)
        (PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary 1 (-1 / 2) Ω (1 / 100)
          (1 / 100)) =
      1 / 4 ∧
    PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark
        (PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary 1 (-1 / 2) Ω (1 / 100)
          (1 / 100)) =
      25 / 99
```

Hypotheses:

- `hΩ : Ω ^ 2 = 25 / 12`
