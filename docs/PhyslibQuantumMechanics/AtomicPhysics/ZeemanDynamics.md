# Exact shelving dynamics inside a four-level Zeeman atom

Module `PhyslibQuantumMechanics.AtomicPhysics.ZeemanDynamics`, source [`PhyslibQuantumMechanics/AtomicPhysics/ZeemanDynamics.lean`](../../../PhyslibQuantumMechanics/AtomicPhysics/ZeemanDynamics.lean).

## Overview

The first three coordinates are the lower −, upper + and lower + sublevels
of two J = 1/2 doublets. The last is the upper − sublevel. For pure σ⁺
drive the last coordinate cannot be excited. Its two decay amplitudes and
its detuning need not be small. For every initial matrix supported on the
first three coordinates, the four-level master equation reduces exactly to
the three-level equation at every time.

## Key results

* `laser_sigmaPlus` derives the active Rabi frequency from the drive.
* `evolve_shelving` identifies the complete evolution on the active subspace.
* `benchmark_stationary` recovers the stationary dark weight and bright rate.

## Hypotheses

Use the dipole, reservoir and return assumptions of `Zeeman`. The real
amplitude absorbs the common matrix element and laser phase. The radiation
channels of the two upper sublevels are independent. There is no coherent
mixing of the lower levels, whose energy shifts are absorbed into detuning
and the phase of the dark basis vector. All coefficients are constant.

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.Full`

The addressed three levels followed by the other upper sublevel.

```lean
abbrev PhyslibQuantumMechanics.AtomicPhysics.Zeeman.Full : Type
```

Definition:

```lean
abbrev Full := Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ
```

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.embed`

Zero population and no coherences on the last sublevel.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.Zeeman.embed
  (ρ : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) :
  PhyslibQuantumMechanics.AtomicPhysics.Zeeman.Full
```

Definition:

```lean
def embed (ρ : Shelving.Mat) : Full := fromBlocks ρ 0 0 0
```

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.laser`

Rotating-frame Hamiltonian in angular frequencies. Δ and δ refer
to the positive and negative upper sublevels. The field amplitudes
E are in the order σ⁺, π, σ⁻ and include the reduced dipole factor.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.Zeeman.laser (Δ «δ» : ℝ) (E : Fin 3 → ℂ) :
  PhyslibQuantumMechanics.AtomicPhysics.Zeeman.Full
```

Definition:

```lean
def laser (Δ δ : ℝ) (E : Fin 3 → ℂ) : Full :=
  let A := coupling E
  let b : Matrix Unit (Fin 3) ℂ := of fun _ => ![A 1 1 / 2, 0, A 1 0 / 2]
  fromBlocks !![0, conj (A 0 1) / 2, 0; A 0 1 / 2, ↑(-Δ), A 0 0 / 2;
    0, conj (A 0 0) / 2, 0] bᴴ b ((-δ : ℂ) • 1)
```

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.rabi`

The angular Rabi frequency for a real σ⁺ component.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.Zeeman.rabi (a : ℝ) : ℝ
```

Definition:

```lean
def rabi (a : ℝ) := -(a * Real.sqrt 2)
```

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.laser_sigmaPlus`

The σ⁺ selection rule leaves no coherent coupling to the fourth level.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Zeeman.laser_sigmaPlus (Δ «δ» a : ℝ) :
  PhyslibQuantumMechanics.AtomicPhysics.Zeeman.laser Δ «δ» ![↑a, 0, 0] =
    Matrix.fromBlocks
      (PhyslibQuantumMechanics.AtomicPhysics.Shelving.drive Δ
        (PhyslibQuantumMechanics.AtomicPhysics.Zeeman.rabi a))
      0 0 (-↑«δ» • 1)
```

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.decays`

The fourth sublevel may emit into either lower sublevel. The
amplitudes are arbitrary because this upper sublevel is never reached.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.Zeeman.decays
  (J : Fin 3 → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) (u v : ℂ) :
  Fin 3 ⊕ Fin 2 → PhyslibQuantumMechanics.AtomicPhysics.Zeeman.Full
```

Definition:

```lean
def decays (J : Fin 3 → Shelving.Mat) (u v : ℂ) : Fin 3 ⊕ Fin 2 → Full :=
  Sum.elim (fun k => embed (J k)) fun k =>
    fromBlocks 0 (![single 0 () u, single 2 () v] k) 0 0
```

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.evolve_shelving`

The complete driven four-level trajectory on the active subspace.
Only the two addressed branches enter its linewidth. The spectator
detuning δ and emission amplitudes u and v drop out at every time.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Zeeman.evolve_shelving {γ s p : ℝ} (hγ : 0 < γ) (hs : 0 ≤ s)
  (hp : 0 ≤ p) (h : 0 < s + p) (Δ «δ» a κ t : ℝ) (u v : ℂ)
  (ρ : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) :
  (PhyslibQuantumMechanics.Lindblad.evolve
        (PhyslibQuantumMechanics.AtomicPhysics.Zeeman.laser Δ «δ» ![↑a, 0, 0])
        (PhyslibQuantumMechanics.AtomicPhysics.Zeeman.decays
          (PhyslibQuantumMechanics.AtomicPhysics.Zeeman.resolvedJumps γ s p κ) u v)
        t)
      (PhyslibQuantumMechanics.AtomicPhysics.Zeeman.embed ρ) =
    PhyslibQuantumMechanics.AtomicPhysics.Zeeman.embed
      ((PhyslibQuantumMechanics.Lindblad.evolve
          (PhyslibQuantumMechanics.AtomicPhysics.Shelving.drive Δ
            (PhyslibQuantumMechanics.AtomicPhysics.Zeeman.rabi a))
          (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps
            (PhyslibQuantumMechanics.AtomicPhysics.Zeeman.linewidth γ s p)
            (PhyslibQuantumMechanics.AtomicPhysics.Zeeman.leakage γ s p) κ)
          t)
        ρ)
```

Hypotheses:

- `hγ : 0 < γ`
- `hs : 0 ≤ s`
- `hp : 0 ≤ p`
- `h : 0 < s + p`

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.bright_embed`

The bright jump keeps its entire output in the active block.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Zeeman.bright_embed
  (J : Fin 3 → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) (u v : ℂ)
  (ρ : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) :
  have B := PhyslibQuantumMechanics.AtomicPhysics.Zeeman.decays J u v (Sum.inl 0);
  B * PhyslibQuantumMechanics.AtomicPhysics.Zeeman.embed ρ * Matrix.conjTranspose B =
    PhyslibQuantumMechanics.AtomicPhysics.Zeeman.embed (J 0 * ρ * Matrix.conjTranspose (J 0))
```

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.trace_embed`

Embedding the active levels leaves the total weight unchanged.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Zeeman.trace_embed
  (ρ : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) :
  Matrix.trace (PhyslibQuantumMechanics.AtomicPhysics.Zeeman.embed ρ) = Matrix.trace ρ
```

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.posSemidef_embed`

Positivity is preserved when the upper spectator sublevel is added.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Zeeman.posSemidef_embed
  {ρ : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat} (hρ : Matrix.PosSemidef ρ) :
  Matrix.PosSemidef (PhyslibQuantumMechanics.AtomicPhysics.Zeeman.embed ρ)
```

Hypotheses:

- `hρ : Matrix.PosSemidef ρ`

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.bright_rate`

In the active subspace the four-level bright rate equals the
three-level bright rate, with no contribution from the other upper level.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Zeeman.bright_rate (Γ β κ : ℝ) (u v : ℂ)
  (ρ : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) :
  have B :=
    PhyslibQuantumMechanics.AtomicPhysics.Zeeman.decays
      (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ) u v (Sum.inl 0);
  (B * PhyslibQuantumMechanics.AtomicPhysics.Zeeman.embed ρ * Matrix.conjTranspose B).trace.re =
    PhyslibQuantumMechanics.AtomicPhysics.Shelving.brightRate Γ β ρ
```

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.benchmark_power`

A real field of squared amplitude 25/24 produces the benchmark power.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Zeeman.benchmark_power {a : ℝ} (ha : a ^ 2 = 25 / 24) :
  PhyslibQuantumMechanics.AtomicPhysics.Zeeman.rabi a ^ 2 = 25 / 12
```

Hypotheses:

- `ha : a ^ 2 = 25 / 24`

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.benchmark_stationary`

The resolved atom realises the stationary shelving benchmark.
At γ = 1 the relative weights 297/200 and 3/100 give Γ = 1. For
instance take the real field amplitude −√(25/24).

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Zeeman.benchmark_stationary {a : ℝ} (ha : a ^ 2 = 25 / 24)
  («δ» t : ℝ) (u v : ℂ) :
  have ρ :=
    PhyslibQuantumMechanics.AtomicPhysics.Shelving.stationary 1 (-1 / 2)
      (PhyslibQuantumMechanics.AtomicPhysics.Zeeman.rabi a) (1 / 100) (1 / 100);
  have J :=
    PhyslibQuantumMechanics.AtomicPhysics.Zeeman.decays
      (PhyslibQuantumMechanics.AtomicPhysics.Zeeman.resolvedJumps 1 (297 / 200) (3 / 100) (1 / 100))
      u v;
  have B := J (Sum.inl 0);
  (PhyslibQuantumMechanics.Lindblad.evolve
          (PhyslibQuantumMechanics.AtomicPhysics.Zeeman.laser (-1 / 2) «δ» ![↑a, 0, 0]) J t)
        (PhyslibQuantumMechanics.AtomicPhysics.Zeeman.embed ρ) =
      PhyslibQuantumMechanics.AtomicPhysics.Zeeman.embed ρ ∧
    (B * PhyslibQuantumMechanics.AtomicPhysics.Zeeman.embed ρ * Matrix.conjTranspose B).trace.re =
        1 / 4 ∧
      PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark ρ = 25 / 99
```

Hypotheses:

- `ha : a ^ 2 = 25 / 24`
