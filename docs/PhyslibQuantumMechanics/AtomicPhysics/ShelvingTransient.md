# Integrated brightness during shelving

Module `PhyslibQuantumMechanics.AtomicPhysics.ShelvingTransient`, source [`PhyslibQuantumMechanics/AtomicPhysics/ShelvingTransient.lean`](../../../PhyslibQuantumMechanics/AtomicPhysics/ShelvingTransient.lean).

## Overview

Let d be the dark population, p the excited population and R the rate
of the closed two-level transition with the same linewidth and drive.
The two-level transient correction F, applied without rescaling the
driven block, obeys F′ = Γp − R(1 − d). Combining this with the balance
law d′ = βΓp − κd eliminates the dark population. The integrated bright
rate follows from the initial and final values of κF + Rd.

## Key results

* `delay_bound` controls the transient correction by the weight in the
  two driven levels.
* `delay_deriv` gives the differential identity on the full dynamics.
* `bright_integral` evaluates the integral by the two endpoint states.
* `bright_without_return` bounds total bright emission even for a
  drive which stays on indefinitely.

## Hypotheses

The initial state has trace one. The bounds use positivity and
forward time. A bright photon is counted for each direct return
from the excited to the ground state. In this ideal model the detector
does not respond to shelving or repumping.

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.flow`

Evolution of an input state A for time t.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.Shelving.flow (Γ Δ Ω β κ : ℝ)
  (A : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ
```

Definition:

```lean
def flow (Γ Δ Ω β κ : ℝ) (A : Mat) (t : ℝ) :=
  evolve (drive Δ Ω) (jumps Γ β κ) t A
```

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.flow_zero`

The initial value of the flow.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.flow_zero (Γ Δ Ω β κ : ℝ)
  (A : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) :
  PhyslibQuantumMechanics.AtomicPhysics.Shelving.flow Γ Δ Ω β κ A 0 = A
```

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.delay`

The original optical Bloch correction evaluated on the driven
subspace, with no division by its weight.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.Shelving.delay (Γ Δ Ω : ℝ)
  (A : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) : ℝ
```

Definition:

```lean
def delay (Γ Δ Ω : ℝ) (A : Mat) :=
  offset Γ Δ Ω (2 * (A 0 1).re) (2 * (A 0 1).im) (A 1 1).re
```

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.delay_bound`

The absolute correction is at most the total remaining population
on the two-level transition. In particular it vanishes for a dark atom.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.delay_bound {Γ : ℝ}
  {A : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat} (hΓ : 0 < Γ) (Δ Ω : ℝ)
  (hA : Matrix.PosSemidef A) (h1 : Matrix.trace A = 1) :
  |PhyslibQuantumMechanics.AtomicPhysics.Shelving.delay Γ Δ Ω A| ≤
    1 - PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark A
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hA : Matrix.PosSemidef A`
- `h1 : Matrix.trace A = 1`

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.delay_deriv`

The derivative subtracts the two-level rate times the weight
still in the driven levels. This formula also holds with the return off.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.delay_deriv {Γ β κ : ℝ}
  {A : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat} (hΓ : 0 < Γ) (hβ : β ∈ Set.Icc 0 1)
  (hκ : 0 ≤ κ) (Δ Ω : ℝ) (hh : Matrix.IsHermitian A) (h1 : Matrix.trace A = 1) (t : ℝ) :
  HasDerivAt
    (fun s =>
      PhyslibQuantumMechanics.AtomicPhysics.Shelving.delay Γ Δ Ω
        (PhyslibQuantumMechanics.AtomicPhysics.Shelving.flow Γ Δ Ω β κ A s))
    (Γ * (PhyslibQuantumMechanics.AtomicPhysics.Shelving.flow Γ Δ Ω β κ A t 1 1).re -
      PhyslibQuantumMechanics.AtomicPhysics.scattering Γ Δ Ω *
        (1 -
          PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark
            (PhyslibQuantumMechanics.AtomicPhysics.Shelving.flow Γ Δ Ω β κ A t)))
    t
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hβ : β ∈ Set.Icc 0 1`
- `hκ : 0 ≤ κ`
- `hh : Matrix.IsHermitian A`
- `h1 : Matrix.trace A = 1`

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark_flow_deriv`

Exact dark-state balance along the evolution, including κ = 0.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark_flow_deriv {Γ β κ : ℝ} (hΓ : 0 ≤ Γ)
  (hβ : β ∈ Set.Icc 0 1) (hκ : 0 ≤ κ) (Δ Ω : ℝ)
  (A : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) (t : ℝ) :
  HasDerivAt
    (fun s =>
      PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark
        (PhyslibQuantumMechanics.AtomicPhysics.Shelving.flow Γ Δ Ω β κ A s))
    (β * Γ * (PhyslibQuantumMechanics.AtomicPhysics.Shelving.flow Γ Δ Ω β κ A t 1 1).re -
      κ *
        PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark
          (PhyslibQuantumMechanics.AtomicPhysics.Shelving.flow Γ Δ Ω β κ A t))
    t
```

Hypotheses:

- `hΓ : 0 ≤ Γ`
- `hβ : β ∈ Set.Icc 0 1`
- `hκ : 0 ≤ κ`

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.bright_integral`

A finite-time identity valid for any detuning or initial density matrix.
It is written without division, so it stays valid for zero drive or zero return.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.bright_integral {Γ β κ : ℝ}
  {A : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat} (hΓ : 0 < Γ) (hβ : β ∈ Set.Icc 0 1)
  (hκ : 0 ≤ κ) (Δ Ω : ℝ) (hh : Matrix.IsHermitian A) (h1 : Matrix.trace A = 1) (T : ℝ) :
  have R := PhyslibQuantumMechanics.AtomicPhysics.scattering Γ Δ Ω;
  have B := PhyslibQuantumMechanics.AtomicPhysics.Shelving.flow Γ Δ Ω β κ A T;
  (κ + β * R) *
      ∫ (s : ℝ) in 0..T,
        PhyslibQuantumMechanics.AtomicPhysics.Shelving.brightRate Γ β
          (PhyslibQuantumMechanics.AtomicPhysics.Shelving.flow Γ Δ Ω β κ A s) =
    (1 - β) *
      (κ * R * T +
          κ *
            (PhyslibQuantumMechanics.AtomicPhysics.Shelving.delay Γ Δ Ω B -
              PhyslibQuantumMechanics.AtomicPhysics.Shelving.delay Γ Δ Ω A) +
        R *
          (PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark B -
            PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark A))
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hβ : β ∈ Set.Icc 0 1`
- `hκ : 0 ≤ κ`
- `hh : Matrix.IsHermitian A`
- `h1 : Matrix.trace A = 1`

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.bright_without_return_eq`

With no return, the bright emission between two times is proportional
to the change in the dark population.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.bright_without_return_eq {Γ β : ℝ} (hΓ : 0 ≤ Γ)
  (hβ : β ∈ Set.Ioc 0 1) (Δ Ω : ℝ) (A : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat)
  (T : ℝ) :
  ∫ (s : ℝ) in 0..T,
      PhyslibQuantumMechanics.AtomicPhysics.Shelving.brightRate Γ β
        (PhyslibQuantumMechanics.AtomicPhysics.Shelving.flow Γ Δ Ω β 0 A s) =
    (1 - β) / β *
      (PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark
          (PhyslibQuantumMechanics.AtomicPhysics.Shelving.flow Γ Δ Ω β 0 A T) -
        PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark A)
```

Hypotheses:

- `hΓ : 0 ≤ Γ`
- `hβ : β ∈ Set.Ioc 0 1`

### `PhyslibQuantumMechanics.AtomicPhysics.Shelving.bright_without_return`

Without repumping, the integrated bright rate is bounded over every
forward window. No lower bound on the drive strength is needed.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Shelving.bright_without_return {Γ β T : ℝ}
  {A : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat} (hΓ : 0 ≤ Γ) (hβ : β ∈ Set.Ioc 0 1)
  (Δ Ω : ℝ) (hA : Matrix.PosSemidef A) (h1 : Matrix.trace A = 1) (hT : 0 ≤ T) :
  ∫ (s : ℝ) in 0..T,
      PhyslibQuantumMechanics.AtomicPhysics.Shelving.brightRate Γ β
        (PhyslibQuantumMechanics.AtomicPhysics.Shelving.flow Γ Δ Ω β 0 A s) ≤
    (1 - β) / β * (1 - PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark A)
```

Hypotheses:

- `hΓ : 0 ≤ Γ`
- `hβ : β ∈ Set.Ioc 0 1`
- `hA : Matrix.PosSemidef A`
- `h1 : Matrix.trace A = 1`
- `hT : 0 ≤ T`
