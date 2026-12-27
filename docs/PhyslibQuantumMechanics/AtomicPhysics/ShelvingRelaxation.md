# Accuracy of a single exponential for shelving

Module `PhyslibQuantumMechanics.AtomicPhysics.ShelvingRelaxation`, source [`PhyslibQuantumMechanics/AtomicPhysics/ShelvingRelaxation.lean`](../../../PhyslibQuantumMechanics/AtomicPhysics/ShelvingRelaxation.lean).

## Overview

A rate approximation would replace the instantaneous excited population
by its steady value times the population still on the driven transition.
It predicts exponential approach of the dark population to its steady
value at rate κ + βR, with R the scattering rate without shelving.
The exact three-level quantum evolution differs from this prediction
by at most 2β in absolute population at every time.

If repumping is turned off, the active population itself decays to zero
under any nonzero drive and positive leakage. This also gives the exact
total integrated bright rate in an indefinitely long experiment.

## Key results

* `dark_response` controls the rate approximation with repumping.
* `active_decay` gives an exponential envelope when there is no return.
* `dark_limit` and `bright_limit` give the corresponding limits.

## Hypotheses

Assume the full Markovian shelving model, an initial density matrix and
forward time. The bound 2β is useful primarily at small leakage. No
separation of optical and shelving time scales is assumed.

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark_response`

For every initial state and duration, the error from using a
two-state rate equation for the dark population is at most 2β.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark_response {Γ β κ T : ℝ}
  {A : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat} (hΓ : 0 < Γ) (hβ : β ∈ Set.Icc 0 1)
  (hκ : 0 < κ) (Δ Ω : ℝ) (hA : Matrix.PosSemidef A) (h1 : Matrix.trace A = 1) (hT : 0 ≤ T) :
  have Z := κ + β * PhyslibQuantumMechanics.AtomicPhysics.scattering Γ Δ Ω;
  have d :=
    PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark
      (PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary Γ Δ Ω β κ);
  |PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark
            (PhyslibQuantumMechanics.AtomicPhysics.Shelving.flow Γ Δ Ω β κ A T) -
          d -
        (PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark A - d) * Real.exp (-Z * T)| ≤
    2 * β
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hβ : β ∈ Set.Icc 0 1`
- `hκ : 0 < κ`
- `hA : Matrix.PosSemidef A`
- `h1 : Matrix.trace A = 1`
- `hT : 0 ≤ T`

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.active_decay`

No repumping. The bound also allows β = 1 by weighting the
transient correction by half the branching fraction.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.active_decay {Γ β T : ℝ}
  {A : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat} (hΓ : 0 < Γ) (hβ : β ∈ Set.Icc 0 1)
  (Δ Ω : ℝ) (hA : Matrix.PosSemidef A) (h1 : Matrix.trace A = 1) (hT : 0 ≤ T) :
  1 -
      PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark
        (PhyslibQuantumMechanics.AtomicPhysics.Shelving.flow Γ Δ Ω β 0 A T) ≤
    3 * (1 - PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark A) *
      Real.exp (-(β * PhyslibQuantumMechanics.AtomicPhysics.scattering Γ Δ Ω / 3) * T)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hβ : β ∈ Set.Icc 0 1`
- `hA : Matrix.PosSemidef A`
- `h1 : Matrix.trace A = 1`
- `hT : 0 ≤ T`

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark_limit`

Without return, an arbitrarily weak but nonzero drive eventually
shelves the entire population if the leakage probability is positive.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark_limit {Γ Ω β : ℝ}
  {A : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat} (hΓ : 0 < Γ) (hβ : β ∈ Set.Ioc 0 1)
  (Δ : ℝ) (hΩ : Ω ≠ 0) (hA : Matrix.PosSemidef A) (h1 : Matrix.trace A = 1) :
  Filter.Tendsto
    (fun t =>
      PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark
        (PhyslibQuantumMechanics.AtomicPhysics.Shelving.flow Γ Δ Ω β 0 A t))
    Filter.atTop (nhds 1)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hβ : β ∈ Set.Ioc 0 1`
- `hΩ : Ω ≠ 0`
- `hA : Matrix.PosSemidef A`
- `h1 : Matrix.trace A = 1`

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.bright_limit`

Without return, the integrated bright emission per atom initially
outside the dark level approaches (1 − β)/β.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.bright_limit {Γ Ω β : ℝ}
  {A : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat} (hΓ : 0 < Γ) (hβ : β ∈ Set.Ioc 0 1)
  (Δ : ℝ) (hΩ : Ω ≠ 0) (hA : Matrix.PosSemidef A) (h1 : Matrix.trace A = 1) :
  Filter.Tendsto
    (fun t =>
      ∫ (s : ℝ) in 0..t,
        PhyslibQuantumMechanics.AtomicPhysics.Shelving.brightRate Γ β
          (PhyslibQuantumMechanics.AtomicPhysics.Shelving.flow Γ Δ Ω β 0 A s))
    Filter.atTop (nhds ((1 - β) / β * (1 - PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark A)))
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hβ : β ∈ Set.Ioc 0 1`
- `hΩ : Ω ≠ 0`
- `hA : Matrix.PosSemidef A`
- `h1 : Matrix.trace A = 1`
