# From spontaneous emission to the optical Bloch equations

Module `PhyslibQuantumMechanics.AtomicPhysics.DrivenAtom`, source [`PhyslibQuantumMechanics/AtomicPhysics/DrivenAtom.lean`](../../../PhyslibQuantumMechanics/AtomicPhysics/DrivenAtom.lean).

## Overview

Choose ground, excited order. A real drive Ω couples the levels and Δ
is the drive frequency minus the transition frequency. Use angular
frequencies throughout, including for `H/ℏ`. The only jump returns the
atom to the ground state at rate Γ times the excited population.

## Key results

* `generator_density` derives all entries of the generator in Bloch coordinates.
* `bloch_evolve` constructs a solution from the matrix exponential for
  every Hermitian initial matrix of trace one.
* `stationary_posSemidef`, `stationary_fixed` and `stationary_unique`
  identify the unique stationary density matrix for Γ > 0.
* `jump_rate_limit` gives the limiting jump rate for any initial state.

## Hypotheses

This is a two-level system with a constant drive in a rotating frame,
the rotating-wave approximation and a Markovian radiative decay channel.
The linewidth Γ is an input. Motion, extra levels, extra dephasing and
interactions with other atoms are excluded.

### `PhyslibQuantumMechanics.AtomicPhysics.Mat`

Matrices in the basis (ground, excited).

```lean
abbrev PhyslibQuantumMechanics.AtomicPhysics.Mat : Type
```

Definition:

```lean
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
```

### `PhyslibQuantumMechanics.AtomicPhysics.drive`

Rotating-frame Hamiltonian divided by ℏ, with the ground energy set to zero.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.drive (Δ Ω : ℝ) : PhyslibQuantumMechanics.AtomicPhysics.Mat
```

Definition:

```lean
def drive (Δ Ω : ℝ) : Mat := !![0, ↑(Ω / 2); ↑(Ω / 2), ↑(-Δ)]
```

### `PhyslibQuantumMechanics.AtomicPhysics.drive_hermitian`

The two off-diagonal couplings are real and equal.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.drive_hermitian (Δ Ω : ℝ) :
  Matrix.IsHermitian (PhyslibQuantumMechanics.AtomicPhysics.drive Δ Ω)
```

### `PhyslibQuantumMechanics.AtomicPhysics.decay`

A single radiative jump. Use Γ ≥ 0.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.decay (Γ : ℝ) :
  Unit → PhyslibQuantumMechanics.AtomicPhysics.Mat
```

Definition:

```lean
def decay (Γ : ℝ) (_ : Unit) : Mat := !![0, ↑(Real.sqrt Γ); 0, 0]
```

### `PhyslibQuantumMechanics.AtomicPhysics.propagate`

Evolution as a function on matrices, also defined on unnormalised jump outputs.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.propagate (Γ Δ Ω t : ℝ)
  (ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat) : PhyslibQuantumMechanics.AtomicPhysics.Mat
```

Definition:

```lean
def propagate (Γ Δ Ω t : ℝ) (ρ : Mat) : Mat := evolve (drive Δ Ω) (decay Γ) t ρ
```

### `PhyslibQuantumMechanics.AtomicPhysics.propagate_zero`

At zero time propagation leaves the matrix unchanged.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.propagate_zero (Γ Δ Ω : ℝ)
  (ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat) :
  PhyslibQuantumMechanics.AtomicPhysics.propagate Γ Δ Ω 0 ρ = ρ
```

### `PhyslibQuantumMechanics.AtomicPhysics.propagate_smul`

A scalar weight can be applied either before or after propagation.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.propagate_smul (Γ Δ Ω t : ℝ) (c : ℂ)
  (ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat) :
  PhyslibQuantumMechanics.AtomicPhysics.propagate Γ Δ Ω t (c • ρ) =
    c • PhyslibQuantumMechanics.AtomicPhysics.propagate Γ Δ Ω t ρ
```

### `PhyslibQuantumMechanics.AtomicPhysics.variation`

The increment in a Hermitian trace-one matrix.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.variation (x y p : ℝ) :
  PhyslibQuantumMechanics.AtomicPhysics.Mat
```

Definition:

```lean
def variation (x y p : ℝ) : Mat :=
  !![↑(-p), ↑(x / 2) + ↑(y / 2) * I; ↑(x / 2) - ↑(y / 2) * I, ↑p]
```

### `PhyslibQuantumMechanics.AtomicPhysics.density`

A Hermitian trace-one matrix in Bloch coordinates.
Positivity further restricts the coordinates to the Bloch ball.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.density (x y p : ℝ) :
  PhyslibQuantumMechanics.AtomicPhysics.Mat
```

Definition:

```lean
def density (x y p : ℝ) : Mat :=
  !![↑(1 - p), ↑(x / 2) + ↑(y / 2) * I; ↑(x / 2) - ↑(y / 2) * I, ↑p]
```

### `PhyslibQuantumMechanics.AtomicPhysics.density_trace`

Every matrix in these coordinates is normalised.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.density_trace (x y p : ℝ) :
  Matrix.trace (PhyslibQuantumMechanics.AtomicPhysics.density x y p) = 1
```

### `PhyslibQuantumMechanics.AtomicPhysics.ground`

Ground state projector.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.ground : PhyslibQuantumMechanics.AtomicPhysics.Mat
```

Definition:

```lean
def ground : Mat := density 0 0 0
```

### `PhyslibQuantumMechanics.AtomicPhysics.ground_eq`

Both coherences and the excited population vanish in the ground state.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.ground_eq :
  PhyslibQuantumMechanics.AtomicPhysics.ground = !![1, 0; 0, 0]
```

### `PhyslibQuantumMechanics.AtomicPhysics.ground_posSemidef`

The ground state has a positive semidefinite density matrix.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.ground_posSemidef :
  Matrix.PosSemidef PhyslibQuantumMechanics.AtomicPhysics.ground
```

### `PhyslibQuantumMechanics.AtomicPhysics.xCoord`

Twice the real part of the coherence.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.xCoord (ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat) : ℝ
```

Definition:

```lean
def xCoord (ρ : Mat) := 2 * (ρ 0 1).re
```

### `PhyslibQuantumMechanics.AtomicPhysics.yCoord`

Twice the imaginary part of the coherence.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.yCoord (ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat) : ℝ
```

Definition:

```lean
def yCoord (ρ : Mat) := 2 * (ρ 0 1).im
```

### `PhyslibQuantumMechanics.AtomicPhysics.population`

Population of the upper level.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.population (ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat) : ℝ
```

Definition:

```lean
def population (ρ : Mat) := (ρ 1 1).re
```

### `PhyslibQuantumMechanics.AtomicPhysics.density_coords`

The three Bloch coordinates determine a Hermitian trace-one matrix.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.density_coords {ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat}
  (hh : Matrix.IsHermitian ρ) (ht : Matrix.trace ρ = 1) :
  PhyslibQuantumMechanics.AtomicPhysics.density (PhyslibQuantumMechanics.AtomicPhysics.xCoord ρ)
      (PhyslibQuantumMechanics.AtomicPhysics.yCoord ρ)
      (PhyslibQuantumMechanics.AtomicPhysics.population ρ) =
    ρ
```

Hypotheses:

- `hh : Matrix.IsHermitian ρ`
- `ht : Matrix.trace ρ = 1`

### `PhyslibQuantumMechanics.AtomicPhysics.reset`

The jump part alone resets the atom, without renormalising it.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.reset {Γ : ℝ} (hΓ : 0 ≤ Γ)
  (ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat) :
  PhyslibQuantumMechanics.AtomicPhysics.decay Γ () * ρ *
      Matrix.conjTranspose (PhyslibQuantumMechanics.AtomicPhysics.decay Γ ()) =
    (↑Γ * ρ 1 1) • PhyslibQuantumMechanics.AtomicPhysics.ground
```

Hypotheses:

- `hΓ : 0 ≤ Γ`

### `PhyslibQuantumMechanics.AtomicPhysics.generator_density`

The three optical Bloch equations are exactly the matrix generator.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.generator_density {Γ : ℝ} (hΓ : 0 ≤ Γ) (Δ Ω x y p : ℝ) :
  (PhyslibQuantumMechanics.Lindblad.generator (PhyslibQuantumMechanics.AtomicPhysics.drive Δ Ω)
        (PhyslibQuantumMechanics.AtomicPhysics.decay Γ))
      (PhyslibQuantumMechanics.AtomicPhysics.density x y p) =
    PhyslibQuantumMechanics.AtomicPhysics.variation (Δ * y - Γ * x / 2)
      (-Δ * x + Ω * (1 - 2 * p) - Γ * y / 2) (Ω * y / 2 - Γ * p)
```

Hypotheses:

- `hΓ : 0 ≤ Γ`

### `PhyslibQuantumMechanics.AtomicPhysics.bloch_evolve`

Real Bloch coordinates of the matrix exponential obey all three scalar equations.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.bloch_evolve {Γ : ℝ}
  {ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat} (hΓ : 0 ≤ Γ) (Δ Ω : ℝ) (hh : Matrix.IsHermitian ρ)
  (ht : Matrix.trace ρ = 1) :
  PhyslibQuantumMechanics.AtomicPhysics.Bloch Γ Δ Ω
    (fun t =>
      PhyslibQuantumMechanics.AtomicPhysics.xCoord
        (PhyslibQuantumMechanics.AtomicPhysics.propagate Γ Δ Ω t ρ))
    (fun t =>
      PhyslibQuantumMechanics.AtomicPhysics.yCoord
        (PhyslibQuantumMechanics.AtomicPhysics.propagate Γ Δ Ω t ρ))
    fun t =>
    PhyslibQuantumMechanics.AtomicPhysics.population
      (PhyslibQuantumMechanics.AtomicPhysics.propagate Γ Δ Ω t ρ)
```

Hypotheses:

- `hΓ : 0 ≤ Γ`
- `hh : Matrix.IsHermitian ρ`
- `ht : Matrix.trace ρ = 1`

### `PhyslibQuantumMechanics.AtomicPhysics.stationary`

The stationary density matrix at any detuning for a positive decay rate.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.stationary (Γ Δ Ω : ℝ) :
  PhyslibQuantumMechanics.AtomicPhysics.Mat
```

Definition:

```lean
def stationary (Γ Δ Ω : ℝ) :=
  density (inPhase Γ Δ Ω) (quadrature Γ Δ Ω) (excitation Γ Δ Ω)
```

### `PhyslibQuantumMechanics.AtomicPhysics.stationary_trace`

The stationary matrix has trace one.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.stationary_trace (Γ Δ Ω : ℝ) :
  Matrix.trace (PhyslibQuantumMechanics.AtomicPhysics.stationary Γ Δ Ω) = 1
```

### `PhyslibQuantumMechanics.AtomicPhysics.stationary_ee`

The excited diagonal entry gives the stationary population.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.stationary_ee (Γ Δ Ω : ℝ) :
  PhyslibQuantumMechanics.AtomicPhysics.stationary Γ Δ Ω 1 1 =
    ↑(PhyslibQuantumMechanics.AtomicPhysics.excitation Γ Δ Ω)
```

### `PhyslibQuantumMechanics.AtomicPhysics.stationary_zero`

The stationary density matrix lies in the kernel of the generator.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.stationary_zero {Γ : ℝ} (hΓ : 0 < Γ) (Δ Ω : ℝ) :
  (PhyslibQuantumMechanics.Lindblad.generator (PhyslibQuantumMechanics.AtomicPhysics.drive Δ Ω)
        (PhyslibQuantumMechanics.AtomicPhysics.decay Γ))
      (PhyslibQuantumMechanics.AtomicPhysics.stationary Γ Δ Ω) =
    0
```

Hypotheses:

- `hΓ : 0 < Γ`

### `PhyslibQuantumMechanics.AtomicPhysics.stationary_fixed`

The stationary density matrix is unchanged by the full evolution.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.stationary_fixed {Γ : ℝ} (hΓ : 0 < Γ) (Δ Ω t : ℝ) :
  PhyslibQuantumMechanics.AtomicPhysics.propagate Γ Δ Ω t
      (PhyslibQuantumMechanics.AtomicPhysics.stationary Γ Δ Ω) =
    PhyslibQuantumMechanics.AtomicPhysics.stationary Γ Δ Ω
```

Hypotheses:

- `hΓ : 0 < Γ`

### `PhyslibQuantumMechanics.AtomicPhysics.stationary_posSemidef`

A Gram factorisation verifies positivity, including the undriven case Ω = 0.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.stationary_posSemidef {Γ : ℝ} (hΓ : 0 < Γ) (Δ Ω : ℝ) :
  Matrix.PosSemidef (PhyslibQuantumMechanics.AtomicPhysics.stationary Γ Δ Ω)
```

Hypotheses:

- `hΓ : 0 < Γ`

### `PhyslibQuantumMechanics.AtomicPhysics.stationary_unique`

No other Hermitian trace-one matrix is a zero of the generator.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.stationary_unique {Γ Δ Ω : ℝ}
  {ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat} (hΓ : 0 < Γ) (hh : Matrix.IsHermitian ρ)
  (ht : Matrix.trace ρ = 1)
  (hz :
    (PhyslibQuantumMechanics.Lindblad.generator (PhyslibQuantumMechanics.AtomicPhysics.drive Δ Ω)
          (PhyslibQuantumMechanics.AtomicPhysics.decay Γ))
        ρ =
      0) :
  ρ = PhyslibQuantumMechanics.AtomicPhysics.stationary Γ Δ Ω
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hh : Matrix.IsHermitian ρ`
- `ht : Matrix.trace ρ = 1`
- `hz : (PhyslibQuantumMechanics.Lindblad.generator (PhyslibQuantumMechanics.AtomicPhysics.drive Δ Ω) (PhyslibQuantumMechanics.AtomicPhysics.decay Γ)) ρ = 0`

### `PhyslibQuantumMechanics.AtomicPhysics.jumpRate`

Instantaneous rate for the jump operator, computed before normalisation.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.jumpRate (Γ : ℝ)
  (ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat) : ℝ
```

Definition:

```lean
def jumpRate (Γ : ℝ) (ρ : Mat) := (decay Γ () * ρ * (decay Γ ())ᴴ).trace.re
```

### `PhyslibQuantumMechanics.AtomicPhysics.jumpRate_eq`

One radiative decay channel gives rate Γ times the excited population.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.jumpRate_eq {Γ : ℝ} (hΓ : 0 ≤ Γ)
  (ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat) :
  PhyslibQuantumMechanics.AtomicPhysics.jumpRate Γ ρ =
    Γ * PhyslibQuantumMechanics.AtomicPhysics.population ρ
```

Hypotheses:

- `hΓ : 0 ≤ Γ`

### `PhyslibQuantumMechanics.AtomicPhysics.stationary_rate`

The saturated line shape follows from the stationary density matrix.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.stationary_rate {Γ : ℝ} (hΓ : 0 < Γ) (Δ Ω : ℝ) :
  PhyslibQuantumMechanics.AtomicPhysics.jumpRate Γ
      (PhyslibQuantumMechanics.AtomicPhysics.stationary Γ Δ Ω) =
    Γ * Ω ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2 + 4 * Δ ^ 2)
```

Hypotheses:

- `hΓ : 0 < Γ`

### `PhyslibQuantumMechanics.AtomicPhysics.jump_rate_limit`

Long-time jump rate obtained from the matrix dynamics.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.jump_rate_limit {Γ : ℝ}
  {ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat} (hΓ : 0 < Γ) (Δ Ω : ℝ) (hh : Matrix.IsHermitian ρ)
  (ht : Matrix.trace ρ = 1) :
  Filter.Tendsto
    (fun t =>
      PhyslibQuantumMechanics.AtomicPhysics.jumpRate Γ
        (PhyslibQuantumMechanics.AtomicPhysics.propagate Γ Δ Ω t ρ))
    Filter.atTop (nhds (PhyslibQuantumMechanics.AtomicPhysics.scattering Γ Δ Ω))
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hh : Matrix.IsHermitian ρ`
- `ht : Matrix.trace ρ = 1`

### `PhyslibQuantumMechanics.AtomicPhysics.propagate_density`

A physical input gives a physical output at every forward time.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.propagate_density
  {ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat} (Γ Δ Ω : ℝ) {t : ℝ} (ht : 0 ≤ t)
  (hρ : Matrix.PosSemidef ρ) (h1 : Matrix.trace ρ = 1) :
  Matrix.PosSemidef (PhyslibQuantumMechanics.AtomicPhysics.propagate Γ Δ Ω t ρ) ∧
    Matrix.trace (PhyslibQuantumMechanics.AtomicPhysics.propagate Γ Δ Ω t ρ) = 1
```

Hypotheses:

- `ht : 0 ≤ t`
- `hρ : Matrix.PosSemidef ρ`
- `h1 : Matrix.trace ρ = 1`

### `PhyslibQuantumMechanics.AtomicPhysics.population_bounds`

A population read from the evolving matrix is a probability.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.population_bounds
  {ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat} (Γ Δ Ω : ℝ) {t : ℝ} (ht : 0 ≤ t)
  (hρ : Matrix.PosSemidef ρ) (h1 : Matrix.trace ρ = 1) :
  PhyslibQuantumMechanics.AtomicPhysics.population
      (PhyslibQuantumMechanics.AtomicPhysics.propagate Γ Δ Ω t ρ) ∈
    Set.Icc 0 1
```

Hypotheses:

- `ht : 0 ≤ t`
- `hρ : Matrix.PosSemidef ρ`
- `h1 : Matrix.trace ρ = 1`
