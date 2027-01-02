# A driven transition with shelving and repumping

Module `PhyslibQuantumMechanics.AtomicPhysics.Shelving`, source [`PhyslibQuantumMechanics/AtomicPhysics/Shelving.lean`](../../../PhyslibQuantumMechanics/AtomicPhysics/Shelving.lean).

## Overview

In the order ground, excited, dark, the laser drives only the first
two states. The excited state decays at total rate Γ. A fraction β of
these decays takes the atom off the driven transition, into the dark
state. An incoherent return of rate κ can bring it back without an
excitation by the laser. Only the excited-to-ground branch is bright.

## Key results

* `bright_reset` gives the output of the bright jump on any input.
* `generator_eq` expands the three independent jumps.
* `generator_dark` gives the balance of inflow and outflow of dark atoms.
* `propagate_density` applies the quantum channel to all three levels.

## Hypotheses

Use a constant rotating-frame drive, laser minus atom detuning Δ,
independent Markovian jumps and no additional dephasing. The energy
of the dark state is set to zero. All frequencies are angular. Use
nonnegative Γ and κ, and β between zero and one.

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat`

Ground, excited and dark, in that order.

```lean
abbrev PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat : Type
```

Definition:

```lean
abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ
```

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.drive`

Rotating-frame Hamiltonian divided by ℏ. Only the ground and excited
states are coupled coherently.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.Shelving.drive (Δ Ω : ℝ) :
  PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat
```

Definition:

```lean
def drive (Δ Ω : ℝ) : Mat :=
  !![0, ↑(Ω / 2), 0; ↑(Ω / 2), ↑(-Δ), 0; 0, 0, 0]
```

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.drive_hermitian`

Real symmetric drive at every detuning.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.drive_hermitian (Δ Ω : ℝ) :
  Matrix.IsHermitian (PhyslibQuantumMechanics.AtomicPhysics.Shelving.drive Δ Ω)
```

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps`

The jumps are bright emission, shelving and incoherent return.
The first two rates add to the population linewidth Γ.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps (Γ β κ : ℝ) :
  Fin 3 → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat
```

Definition:

```lean
def jumps (Γ β κ : ℝ) : Fin 3 → Mat :=
  ![single 0 1 ↑(Real.sqrt ((1 - β) * Γ)), single 2 1 ↑(Real.sqrt (β * Γ)),
    single 0 2 ↑(Real.sqrt κ)]
```

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark`

Dark-state population. For a subnormalised state this is the weight
in the dark state before conditioning.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark
  (ρ : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) : ℝ
```

Definition:

```lean
def dark (ρ : Mat) := (ρ 2 2).re
```

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.brightRate`

Instantaneous bright photon rate. Leakage and return are unobserved.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.Shelving.brightRate (Γ β : ℝ)
  (ρ : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) : ℝ
```

Definition:

```lean
def brightRate (Γ β : ℝ) (ρ : Mat) :=
  (jumps Γ β 0 0 * ρ * (jumps Γ β 0 0)ᴴ).trace.re
```

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.bright_reset`

The bright jump puts all its output weight in the ground state.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.bright_reset {Γ β : ℝ} (hΓ : 0 ≤ Γ)
  (hβ : β ∈ Set.Icc 0 1) (κ : ℝ) (ρ : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) :
  PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ 0 * ρ *
      Matrix.conjTranspose (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ 0) =
    Matrix.single 0 0 (↑((1 - β) * Γ) * ρ 1 1)
```

Hypotheses:

- `hΓ : 0 ≤ Γ`
- `hβ : β ∈ Set.Icc 0 1`

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.brightRate_trace`

The bright jump has the same output for every return rate.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.brightRate_trace (Γ β κ : ℝ)
  (ρ : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) :
  PhyslibQuantumMechanics.AtomicPhysics.Shelving.brightRate Γ β ρ =
    (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ 0 * ρ *
          Matrix.conjTranspose
            (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ 0)).trace.re
```

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.brightRate_reset`

The bright jump alone cannot produce an immediate second bright emission.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.brightRate_reset {Γ β : ℝ} (hΓ : 0 ≤ Γ)
  (hβ : β ∈ Set.Icc 0 1) (κ : ℝ) (ρ : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) :
  PhyslibQuantumMechanics.AtomicPhysics.Shelving.brightRate Γ β
      (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ 0 * ρ *
        Matrix.conjTranspose (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ 0)) =
    0
```

Hypotheses:

- `hΓ : 0 ≤ Γ`
- `hβ : β ∈ Set.Icc 0 1`

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.brightRate_eq`

The radiative branch rate times the excited population.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.brightRate_eq {Γ β : ℝ} (hΓ : 0 ≤ Γ)
  (hβ : β ∈ Set.Icc 0 1) (ρ : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) :
  PhyslibQuantumMechanics.AtomicPhysics.Shelving.brightRate Γ β ρ = (1 - β) * Γ * (ρ 1 1).re
```

Hypotheses:

- `hΓ : 0 ≤ Γ`
- `hβ : β ∈ Set.Icc 0 1`

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.generator_eq`

Separate the incoherent inflows from the half-loss of the row and
column in each density matrix entry.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.generator_eq {Γ β κ : ℝ} (hΓ : 0 ≤ Γ)
  (hβ : β ∈ Set.Icc 0 1) (hκ : 0 ≤ κ) (Δ Ω : ℝ)
  (ρ : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) :
  (PhyslibQuantumMechanics.Lindblad.generator
        (PhyslibQuantumMechanics.AtomicPhysics.Shelving.drive Δ Ω)
        (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ))
      ρ =
    -Complex.I •
          (PhyslibQuantumMechanics.AtomicPhysics.Shelving.drive Δ Ω * ρ -
            ρ * PhyslibQuantumMechanics.AtomicPhysics.Shelving.drive Δ Ω) +
        (Matrix.single 0 0 (↑((1 - β) * Γ) * ρ 1 1) + Matrix.single 2 2 (↑(β * Γ) * ρ 1 1) +
          Matrix.single 0 0 (↑κ * ρ 2 2)) -
      (1 / 2) •
        ((Matrix.single 1 1 ↑Γ + Matrix.single 2 2 ↑κ) * ρ +
          ρ * (Matrix.single 1 1 ↑Γ + Matrix.single 2 2 ↑κ))
```

Hypotheses:

- `hΓ : 0 ≤ Γ`
- `hβ : β ∈ Set.Icc 0 1`
- `hκ : 0 ≤ κ`

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.generator_dark`

The dark state gains population through leakage and loses it through return.
This identity applies to arbitrary input matrices, including subnormalised states.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.generator_dark {Γ β κ : ℝ} (hΓ : 0 ≤ Γ)
  (hβ : β ∈ Set.Icc 0 1) (hκ : 0 ≤ κ) (Δ Ω : ℝ)
  (ρ : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) :
  (PhyslibQuantumMechanics.Lindblad.generator
        (PhyslibQuantumMechanics.AtomicPhysics.Shelving.drive Δ Ω)
        (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ))
      ρ 2 2 =
    ↑(β * Γ) * ρ 1 1 - ↑κ * ρ 2 2
```

Hypotheses:

- `hΓ : 0 ≤ Γ`
- `hβ : β ∈ Set.Icc 0 1`
- `hκ : 0 ≤ κ`

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.propagate_density`

The Lindblad channel sends every density matrix to another density matrix.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.propagate_density (Γ Δ Ω β κ : ℝ) {t : ℝ}
  (ht : 0 ≤ t) {ρ : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat} (hρ : Matrix.PosSemidef ρ)
  (h1 : Matrix.trace ρ = 1) :
  ((PhyslibQuantumMechanics.Lindblad.evolve
          (PhyslibQuantumMechanics.AtomicPhysics.Shelving.drive Δ Ω)
          (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ) t)
        ρ).PosSemidef ∧
    ((PhyslibQuantumMechanics.Lindblad.evolve
            (PhyslibQuantumMechanics.AtomicPhysics.Shelving.drive Δ Ω)
            (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ) t)
          ρ).trace =
      1
```

Hypotheses:

- `ht : 0 ≤ t`
- `hρ : Matrix.PosSemidef ρ`
- `h1 : Matrix.trace ρ = 1`
