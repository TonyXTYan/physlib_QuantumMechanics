# Relaxation of a driven two-level atom

Module `PhyslibQuantumMechanics.AtomicPhysics.OpticalBloch`, source [`PhyslibQuantumMechanics/AtomicPhysics/OpticalBloch.lean`](../../../PhyslibQuantumMechanics/AtomicPhysics/OpticalBloch.lean).

## Overview

Use the ground state first. Write the upper right coherence as
`(x + iy)/2` and the excited population as `p`. The drive has real Rabi
frequency Ω, detuning Δ (drive minus atomic frequency) and population
decay rate Γ. All three are angular frequencies. The companion
`DrivenAtom` derives these equations from the matrix generator.

## Key results

* `equilibrium` solves the optical Bloch equations with constant entries.
* `Bloch.contraction` bounds the squared distance between two Bloch vectors
  by its initial value times exp(−Γt), for every detuning and drive.
* `Bloch.relaxes` gives the limit of each coordinate. In particular the
  scattering rate tends to ΓΩ²/(Γ² + 2Ω² + 4Δ²).

## Hypotheses

The coefficients are constant, Γ > 0 for relaxation, and the coherence
decays at half the population rate. There is no extra dephasing. The
contraction holds even for solutions outside the physical Bloch ball.

### `PhyslibQuantumMechanics.AtomicPhysics.Bloch`

Optical Bloch equations in the rotating frame.

```lean
structure PhyslibQuantumMechanics.AtomicPhysics.Bloch (Γ Δ Ω : ℝ) (x y p : ℝ → ℝ) : Prop
```

Definition:

```lean
structure Bloch (Γ Δ Ω : ℝ) (x y p : ℝ → ℝ) : Prop where
  dx : ∀ t, HasDerivAt x (Δ * y t - Γ * x t / 2) t
  dy : ∀ t, HasDerivAt y (-Δ * x t + Ω * (1 - 2 * p t) - Γ * y t / 2) t
  dp : ∀ t, HasDerivAt p (Ω * y t / 2 - Γ * p t) t
```

### `PhyslibQuantumMechanics.AtomicPhysics.width`

Power-broadened denominator of the stationary line shape.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.width (Γ Δ Ω : ℝ) : ℝ
```

Definition:

```lean
def width (Γ Δ Ω : ℝ) := Γ ^ 2 + 2 * Ω ^ 2 + 4 * Δ ^ 2
```

### `PhyslibQuantumMechanics.AtomicPhysics.width_pos`

A positive linewidth keeps the denominator positive even on resonance.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.width_pos {Γ : ℝ} (hΓ : 0 < Γ) (Δ Ω : ℝ) :
  0 < PhyslibQuantumMechanics.AtomicPhysics.width Γ Δ Ω
```

Hypotheses:

- `hΓ : 0 < Γ`

### `PhyslibQuantumMechanics.AtomicPhysics.inPhase`

Twice the real part of the stationary coherence.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.inPhase (Γ Δ Ω : ℝ) : ℝ
```

Definition:

```lean
def inPhase (Γ Δ Ω : ℝ) := 4 * Δ * Ω / width Γ Δ Ω
```

### `PhyslibQuantumMechanics.AtomicPhysics.quadrature`

Twice the imaginary part of the stationary coherence.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.quadrature (Γ Δ Ω : ℝ) : ℝ
```

Definition:

```lean
def quadrature (Γ Δ Ω : ℝ) := 2 * Γ * Ω / width Γ Δ Ω
```

### `PhyslibQuantumMechanics.AtomicPhysics.excitation`

Stationary excited-state population.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.excitation (Γ Δ Ω : ℝ) : ℝ
```

Definition:

```lean
def excitation (Γ Δ Ω : ℝ) := Ω ^ 2 / width Γ Δ Ω
```

### `PhyslibQuantumMechanics.AtomicPhysics.scattering`

Stationary photons per unit time, assuming one photon per decay.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.scattering (Γ Δ Ω : ℝ) : ℝ
```

Definition:

```lean
def scattering (Γ Δ Ω : ℝ) := Γ * excitation Γ Δ Ω
```

### `PhyslibQuantumMechanics.AtomicPhysics.equilibrium_eq`

The stationary coordinates set all three derivatives to zero.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.equilibrium_eq {Γ : ℝ} (hΓ : 0 < Γ) (Δ Ω : ℝ) :
  Δ * PhyslibQuantumMechanics.AtomicPhysics.quadrature Γ Δ Ω -
        Γ * PhyslibQuantumMechanics.AtomicPhysics.inPhase Γ Δ Ω / 2 =
      0 ∧
    -Δ * PhyslibQuantumMechanics.AtomicPhysics.inPhase Γ Δ Ω +
            Ω * (1 - 2 * PhyslibQuantumMechanics.AtomicPhysics.excitation Γ Δ Ω) -
          Γ * PhyslibQuantumMechanics.AtomicPhysics.quadrature Γ Δ Ω / 2 =
        0 ∧
      Ω * PhyslibQuantumMechanics.AtomicPhysics.quadrature Γ Δ Ω / 2 -
          Γ * PhyslibQuantumMechanics.AtomicPhysics.excitation Γ Δ Ω =
        0
```

Hypotheses:

- `hΓ : 0 < Γ`

### `PhyslibQuantumMechanics.AtomicPhysics.equilibrium`

The stationary solution at any detuning, including a switched-off drive.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.equilibrium {Γ : ℝ} (hΓ : 0 < Γ) (Δ Ω : ℝ) :
  PhyslibQuantumMechanics.AtomicPhysics.Bloch Γ Δ Ω
    (fun x => PhyslibQuantumMechanics.AtomicPhysics.inPhase Γ Δ Ω)
    (fun x => PhyslibQuantumMechanics.AtomicPhysics.quadrature Γ Δ Ω) fun x =>
    PhyslibQuantumMechanics.AtomicPhysics.excitation Γ Δ Ω
```

Hypotheses:

- `hΓ : 0 < Γ`

### `PhyslibQuantumMechanics.AtomicPhysics.excitation_pos`

Any nonzero drive excites the atom at stationarity.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.excitation_pos {Γ Ω : ℝ} (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) :
  0 < PhyslibQuantumMechanics.AtomicPhysics.excitation Γ Δ Ω
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`

### `PhyslibQuantumMechanics.AtomicPhysics.scattering_lt`

The stationary emission rate is strictly below Γ/2 at finite drive.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.scattering_lt {Γ : ℝ} (hΓ : 0 < Γ) (Δ Ω : ℝ) :
  PhyslibQuantumMechanics.AtomicPhysics.scattering Γ Δ Ω < Γ / 2
```

Hypotheses:

- `hΓ : 0 < Γ`

### `PhyslibQuantumMechanics.AtomicPhysics.sizeSq`

Squared length in Bloch coordinates. The longitudinal coordinate is 2p−1.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.sizeSq (x y p : ℝ) : ℝ
```

Definition:

```lean
def sizeSq (x y p : ℝ) : ℝ := x ^ 2 + y ^ 2 + 4 * p ^ 2
```

### `PhyslibQuantumMechanics.AtomicPhysics.sizeSq_nonneg`

Squared Bloch distance is nonnegative.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.sizeSq_nonneg (x y p : ℝ) :
  0 ≤ PhyslibQuantumMechanics.AtomicPhysics.sizeSq x y p
```

### `PhyslibQuantumMechanics.AtomicPhysics.Bloch.weighted_deriv`

The drive and detuning cancel in the derivative of the squared distance.
After taking out the transverse decay, the remaining term is longitudinal.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Bloch.weighted_deriv {Γ Δ Ω : ℝ} {x y p x' y' p' : ℝ → ℝ}
  (h : PhyslibQuantumMechanics.AtomicPhysics.Bloch Γ Δ Ω x y p)
  (h' : PhyslibQuantumMechanics.AtomicPhysics.Bloch Γ Δ Ω x' y' p') (t : ℝ) :
  HasDerivAt
    (fun s =>
      Real.exp (Γ * s) *
        PhyslibQuantumMechanics.AtomicPhysics.sizeSq (x s - x' s) (y s - y' s) (p s - p' s))
    (-4 * Γ * Real.exp (Γ * t) * (p t - p' t) ^ 2) t
```

Hypotheses:

- `h : PhyslibQuantumMechanics.AtomicPhysics.Bloch Γ Δ Ω x y p`
- `h' : PhyslibQuantumMechanics.AtomicPhysics.Bloch Γ Δ Ω x' y' p'`

### `PhyslibQuantumMechanics.AtomicPhysics.Bloch.contraction`

Uniform contraction, including far off resonance.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Bloch.contraction {Γ Δ Ω : ℝ} {x y p x' y' p' : ℝ → ℝ}
  (h : PhyslibQuantumMechanics.AtomicPhysics.Bloch Γ Δ Ω x y p)
  (h' : PhyslibQuantumMechanics.AtomicPhysics.Bloch Γ Δ Ω x' y' p') (hΓ : 0 ≤ Γ) {t : ℝ}
  (ht : 0 ≤ t) :
  PhyslibQuantumMechanics.AtomicPhysics.sizeSq (x t - x' t) (y t - y' t) (p t - p' t) ≤
    Real.exp (-(Γ * t)) *
      PhyslibQuantumMechanics.AtomicPhysics.sizeSq (x 0 - x' 0) (y 0 - y' 0) (p 0 - p' 0)
```

Hypotheses:

- `h : PhyslibQuantumMechanics.AtomicPhysics.Bloch Γ Δ Ω x y p`
- `h' : PhyslibQuantumMechanics.AtomicPhysics.Bloch Γ Δ Ω x' y' p'`
- `hΓ : 0 ≤ Γ`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.AtomicPhysics.Bloch.relaxes`

Every solution has the same long-time limit.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Bloch.relaxes {Γ Δ Ω : ℝ} {x y p : ℝ → ℝ}
  (h : PhyslibQuantumMechanics.AtomicPhysics.Bloch Γ Δ Ω x y p) (hΓ : 0 < Γ) :
  Filter.Tendsto x Filter.atTop (nhds (PhyslibQuantumMechanics.AtomicPhysics.inPhase Γ Δ Ω)) ∧
    Filter.Tendsto y Filter.atTop (nhds (PhyslibQuantumMechanics.AtomicPhysics.quadrature Γ Δ Ω)) ∧
      Filter.Tendsto p Filter.atTop (nhds (PhyslibQuantumMechanics.AtomicPhysics.excitation Γ Δ Ω))
```

Hypotheses:

- `h : PhyslibQuantumMechanics.AtomicPhysics.Bloch Γ Δ Ω x y p`
- `hΓ : 0 < Γ`

### `PhyslibQuantumMechanics.AtomicPhysics.Bloch.scattering_limit`

The mean photon rate converges without averaging in time.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Bloch.scattering_limit {Γ Δ Ω : ℝ} {x y p : ℝ → ℝ}
  (h : PhyslibQuantumMechanics.AtomicPhysics.Bloch Γ Δ Ω x y p) (hΓ : 0 < Γ) :
  Filter.Tendsto (fun t => Γ * p t) Filter.atTop
    (nhds (PhyslibQuantumMechanics.AtomicPhysics.scattering Γ Δ Ω))
```

Hypotheses:

- `h : PhyslibQuantumMechanics.AtomicPhysics.Bloch Γ Δ Ω x y p`
- `hΓ : 0 < Γ`
