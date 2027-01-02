# Persistence of the dark state

Module `PhyslibQuantumMechanics.AtomicPhysics.ShelvingSurvival`, source [`PhyslibQuantumMechanics/AtomicPhysics/ShelvingSurvival.lean`](../../../PhyslibQuantumMechanics/AtomicPhysics/ShelvingSurvival.lean).

## Overview

Population in the dark state leaves at rate κ. The leakage from the
excited state can only replenish it. Removing a fraction η of the
bright jump output does not change this balance directly, because that
jump resets the atom to the ground state. An extra uniform loss rate b
does contribute to loss of dark weight.

## Key results

* `dark_deriv` gives the exact rate of change, without normalisation.
* `dark_survival` gives a lower bound even if bright jump output is removed.
* `dark_propagate` applies it to an interval with no removal of output.

## Hypotheses

For the survival inequality the subnormalised state must be positive
semidefinite at all forward times and must solve the stated linear
equation. Its physical loss interpretation uses 0 ≤ η ≤ 1 and b ≥ 0.
The inequality itself requires no bound on η or b. Both can be set to
zero for an interval of ordinary dynamics.

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark_le_trace`

The total weight of a positive matrix dominates its dark weight.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark_le_trace
  {A : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat} (hA : Matrix.PosSemidef A) :
  PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark A ≤ (Matrix.trace A).re
```

Hypotheses:

- `hA : Matrix.PosSemidef A`

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark_deriv`

Bright emission never feeds the dark state. Uniform loss contributes
to dark decay with the same rate as for all other populations.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark_deriv {Γ Δ Ω β κ η b : ℝ}
  {ρ : ℝ → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat} (hΓ : 0 ≤ Γ) (hβ : β ∈ Set.Icc 0 1)
  (hκ : 0 ≤ κ) {t : ℝ}
  (hd :
    HasDerivAt ρ
      ((PhyslibQuantumMechanics.Lindblad.generator
              (PhyslibQuantumMechanics.AtomicPhysics.Shelving.drive Δ Ω)
              (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ))
            (ρ t) -
          ↑η •
            (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ 0 * ρ t *
              Matrix.conjTranspose (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ 0)) -
        ↑b • ρ t)
      t) :
  HasDerivAt (fun u => PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark (ρ u))
    (β * Γ * (ρ t 1 1).re - (κ + b) * PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark (ρ t)) t
```

Hypotheses:

- `hΓ : 0 ≤ Γ`
- `hβ : β ∈ Set.Icc 0 1`
- `hκ : 0 ≤ κ`
- `hd : HasDerivAt ρ ((PhyslibQuantumMechanics.Lindblad.generator (PhyslibQuantumMechanics.AtomicPhysics.Shelving.drive Δ Ω) (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ)) (ρ t) - ↑η • (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ 0 * ρ t * Matrix.conjTranspose (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ 0)) - ↑b • ρ t) t`

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark_survival`

Lower bound from the part initially shelved, with no assumption on
the excited population or the probability of re-entering the dark state.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark_survival {Γ Δ Ω β κ η b T : ℝ}
  {ρ : ℝ → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat} (hΓ : 0 < Γ) (hβ : β ∈ Set.Icc 0 1)
  (hκ : 0 < κ) (hρ : ∀ (t : ℝ), 0 ≤ t → Matrix.PosSemidef (ρ t))
  (hd :
    ∀ (t : ℝ),
      HasDerivAt ρ
        ((PhyslibQuantumMechanics.Lindblad.generator
                (PhyslibQuantumMechanics.AtomicPhysics.Shelving.drive Δ Ω)
                (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ))
              (ρ t) -
            ↑η •
              (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ 0 * ρ t *
                Matrix.conjTranspose
                  (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ 0)) -
          ↑b • ρ t)
        t)
  (hT : 0 ≤ T) :
  PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark (ρ 0) * Real.exp (-(κ + b) * T) ≤
    PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark (ρ T)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hβ : β ∈ Set.Icc 0 1`
- `hκ : 0 < κ`
- `hρ : ∀ (t : ℝ), 0 ≤ t → Matrix.PosSemidef (ρ t)`
- `hd : ∀ (t : ℝ), HasDerivAt ρ ((PhyslibQuantumMechanics.Lindblad.generator (PhyslibQuantumMechanics.AtomicPhysics.Shelving.drive Δ Ω) (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ)) (ρ t) - ↑η • (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ 0 * ρ t * Matrix.conjTranspose (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ 0)) - ↑b • ρ t) t`
- `hT : 0 ≤ T`

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark_propagate`

Ordinary evolution during a gap respects the same bound with b = 0.
It applies to an unnormalised initial state.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark_propagate {Γ β κ T : ℝ} (hΓ : 0 < Γ)
  (hβ : β ∈ Set.Icc 0 1) (hκ : 0 < κ) (Δ Ω : ℝ)
  {A : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat} (hA : Matrix.PosSemidef A) (hT : 0 ≤ T) :
  PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark A * Real.exp (-κ * T) ≤
    PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark
      ((PhyslibQuantumMechanics.Lindblad.evolve
          (PhyslibQuantumMechanics.AtomicPhysics.Shelving.drive Δ Ω)
          (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ) T)
        A)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hβ : β ∈ Set.Icc 0 1`
- `hκ : 0 < κ`
- `hA : Matrix.PosSemidef A`
- `hT : 0 ≤ T`
