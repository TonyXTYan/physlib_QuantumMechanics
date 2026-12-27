# The driven block of a shelved atom

Module `PhyslibQuantumMechanics.AtomicPhysics.ShelvingBlocks`, source [`PhyslibQuantumMechanics/AtomicPhysics/ShelvingBlocks.lean`](../../../PhyslibQuantumMechanics/AtomicPhysics/ShelvingBlocks.lean).

## Overview

In the two-dimensional driven subspace, leakage subtracts exactly the
net probability current into the dark state from the ground-state
equation. Thus at stationarity the driven block satisfies the original
two-level equation, with a generally smaller trace. The two coherences
linking it to the dark state vanish because the return rate is positive.

## Key results

* `coupled_generator` gives the current term for any input.
* `stationary_iff` separates the three-level steady-state problem into
  a two-level equation, balance of dark population and zero cross terms.

## Hypotheses

Use the rotating-frame Hamiltonian and independent jumps of `Shelving`.
The stationary equivalence uses positive linewidth and return rate.
It does not assume a normalised state or a nonzero drive.

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.coupled`

Restriction to the ground and excited levels, without renormalising.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.Shelving.coupled
  (ρ : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) :
  PhyslibQuantumMechanics.AtomicPhysics.Mat
```

Definition:

```lean
def coupled (ρ : Mat) : AtomicPhysics.Mat := ρ.submatrix Fin.castSucc Fin.castSucc
```

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.block`

A two-level block and a real weight on the dark state.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.Shelving.block (A : PhyslibQuantumMechanics.AtomicPhysics.Mat)
  (w : ℝ) : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat
```

Definition:

```lean
def block (A : AtomicPhysics.Mat) (w : ℝ) : Mat :=
  !![A 0 0, A 0 1, 0; A 1 0, A 1 1, 0; 0, 0, ↑w]
```

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.coupled_block`

Restricting a block recovers the original two-level matrix.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.coupled_block
  (A : PhyslibQuantumMechanics.AtomicPhysics.Mat) (w : ℝ) :
  PhyslibQuantumMechanics.AtomicPhysics.Shelving.coupled
      (PhyslibQuantumMechanics.AtomicPhysics.Shelving.block A w) =
    A
```

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark_block`

The dark weight in the block matrix.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark_block
  (A : PhyslibQuantumMechanics.AtomicPhysics.Mat) (w : ℝ) :
  PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark
      (PhyslibQuantumMechanics.AtomicPhysics.Shelving.block A w) =
    w
```

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.block_trace`

Total weight splits as a sum over the two subspaces.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.block_trace
  (A : PhyslibQuantumMechanics.AtomicPhysics.Mat) (w : ℝ) :
  Matrix.trace (PhyslibQuantumMechanics.AtomicPhysics.Shelving.block A w) = Matrix.trace A + ↑w
```

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.block_posSemidef`

A positive block and a nonnegative weight make a positive matrix.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.block_posSemidef
  {A : PhyslibQuantumMechanics.AtomicPhysics.Mat} (hA : Matrix.PosSemidef A) {w : ℝ} (hw : 0 ≤ w) :
  Matrix.PosSemidef (PhyslibQuantumMechanics.AtomicPhysics.Shelving.block A w)
```

Hypotheses:

- `hA : Matrix.PosSemidef A`
- `hw : 0 ≤ w`

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.coupled_generator`

The only change to the two-level equation is a current out of the
ground state, equal to the net rate of increase of dark population.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.coupled_generator {Γ β κ : ℝ} (hΓ : 0 ≤ Γ)
  (hβ : β ∈ Set.Icc 0 1) (hκ : 0 ≤ κ) (Δ Ω : ℝ)
  (ρ : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) :
  PhyslibQuantumMechanics.AtomicPhysics.Shelving.coupled
      ((PhyslibQuantumMechanics.Lindblad.generator
          (PhyslibQuantumMechanics.AtomicPhysics.Shelving.drive Δ Ω)
          (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ))
        ρ) =
    (PhyslibQuantumMechanics.Lindblad.generator (PhyslibQuantumMechanics.AtomicPhysics.drive Δ Ω)
          (PhyslibQuantumMechanics.AtomicPhysics.decay Γ))
        (PhyslibQuantumMechanics.AtomicPhysics.Shelving.coupled ρ) -
      Matrix.single 0 0
        ((PhyslibQuantumMechanics.Lindblad.generator
            (PhyslibQuantumMechanics.AtomicPhysics.Shelving.drive Δ Ω)
            (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ))
          ρ 2 2)
```

Hypotheses:

- `hΓ : 0 ≤ Γ`
- `hβ : β ∈ Set.Icc 0 1`
- `hκ : 0 ≤ κ`

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary_iff`

Necessary and sufficient conditions on the blocks, including the vanishing
of the dark coherences. The driven block itself is not rescaled to trace one.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary_iff {Γ β κ : ℝ}
  {ρ : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat} (hΓ : 0 < Γ) (hβ : β ∈ Set.Icc 0 1)
  (hκ : 0 < κ) (Δ Ω : ℝ) (hh : Matrix.IsHermitian ρ) :
  (PhyslibQuantumMechanics.Lindblad.generator
          (PhyslibQuantumMechanics.AtomicPhysics.Shelving.drive Δ Ω)
          (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ))
        ρ =
      0 ↔
    ρ =
        PhyslibQuantumMechanics.AtomicPhysics.Shelving.block
          (PhyslibQuantumMechanics.AtomicPhysics.Shelving.coupled ρ)
          (PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark ρ) ∧
      β * Γ * (ρ 1 1).re = κ * PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark ρ ∧
        (PhyslibQuantumMechanics.Lindblad.generator
              (PhyslibQuantumMechanics.AtomicPhysics.drive Δ Ω)
              (PhyslibQuantumMechanics.AtomicPhysics.decay Γ))
            (PhyslibQuantumMechanics.AtomicPhysics.Shelving.coupled ρ) =
          0
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hβ : β ∈ Set.Icc 0 1`
- `hκ : 0 < κ`
- `hh : Matrix.IsHermitian ρ`
