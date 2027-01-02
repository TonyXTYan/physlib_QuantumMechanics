# The transient in the integrated decay rate

Module `PhyslibQuantumMechanics.AtomicPhysics.Transient`, source [`PhyslibQuantumMechanics/AtomicPhysics/Transient.lean`](../../../PhyslibQuantumMechanics/AtomicPhysics/Transient.lean).

## Overview

After preparing a ground-state atom, the number of decays predicted by
the optical Bloch model over a time T differs from T times the steady
rate. One linear combination of the three coordinates has derivative
equal to the instantaneous excess rate. It gives an endpoint formula
for this transient, without diagonalising the Bloch generator.

## Key results

* `Bloch.integrated_excess` gives the exact integral for a general start.
* `Bloch.ground_excess_bound` gives a uniform bound of exp(−ΓT/2)/2
  on the remainder from the ground state.
* `Bloch.ground_excess_limit` gives the signed offset at long times.
  It is negative on resonance for a nonzero drive and positive for
  4Δ² > 3Γ² under the same condition.

## Hypotheses

The same two-level equations as in `OpticalBloch`, with Γ > 0. This
integrates the rate Γp. Its interpretation as an expected count assumes
one detection per decay. The model does not include a detector.

### `PhyslibQuantumMechanics.AtomicPhysics.offset`

A primitive of the departure from the stationary jump rate.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.offset (Γ Δ Ω x y p : ℝ) : ℝ
```

Definition:

```lean
def offset (Γ Δ Ω x y p : ℝ) : ℝ :=
  (2 * Δ * Ω * x - Γ * Ω * y - (Γ ^ 2 + 4 * Δ ^ 2) * p) / width Γ Δ Ω
```

### `PhyslibQuantumMechanics.AtomicPhysics.excess`

Signed asymptotic offset for a ground-state start.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.excess (Γ Δ Ω : ℝ) : ℝ
```

Definition:

```lean
def excess (Γ Δ Ω : ℝ) := Ω ^ 2 * (4 * Δ ^ 2 - 3 * Γ ^ 2) / width Γ Δ Ω ^ 2
```

### `PhyslibQuantumMechanics.AtomicPhysics.Bloch.offset_deriv`

Integrate the population error using the coherences as well.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Bloch.offset_deriv {Γ Δ Ω : ℝ} {x y p : ℝ → ℝ}
  (h : PhyslibQuantumMechanics.AtomicPhysics.Bloch Γ Δ Ω x y p) (hΓ : 0 < Γ) (t : ℝ) :
  HasDerivAt (fun s => PhyslibQuantumMechanics.AtomicPhysics.offset Γ Δ Ω (x s) (y s) (p s))
    (Γ * p t - PhyslibQuantumMechanics.AtomicPhysics.scattering Γ Δ Ω) t
```

Hypotheses:

- `h : PhyslibQuantumMechanics.AtomicPhysics.Bloch Γ Δ Ω x y p`
- `hΓ : 0 < Γ`

### `PhyslibQuantumMechanics.AtomicPhysics.Bloch.integrated_excess`

Only the two endpoint matrices are needed to compute the integrated excess.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Bloch.integrated_excess {Γ Δ Ω : ℝ} {x y p : ℝ → ℝ}
  (h : PhyslibQuantumMechanics.AtomicPhysics.Bloch Γ Δ Ω x y p) (hΓ : 0 < Γ) (a b : ℝ) :
  ∫ (s : ℝ) in a..b, Γ * p s - PhyslibQuantumMechanics.AtomicPhysics.scattering Γ Δ Ω =
    PhyslibQuantumMechanics.AtomicPhysics.offset Γ Δ Ω (x b) (y b) (p b) -
      PhyslibQuantumMechanics.AtomicPhysics.offset Γ Δ Ω (x a) (y a) (p a)
```

Hypotheses:

- `h : PhyslibQuantumMechanics.AtomicPhysics.Bloch Γ Δ Ω x y p`
- `hΓ : 0 < Γ`

### `PhyslibQuantumMechanics.AtomicPhysics.offset_equilibrium`

At stationarity the primitive equals the ground-start asymptotic offset.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.offset_equilibrium (Γ Δ Ω : ℝ) :
  PhyslibQuantumMechanics.AtomicPhysics.offset Γ Δ Ω
      (PhyslibQuantumMechanics.AtomicPhysics.inPhase Γ Δ Ω)
      (PhyslibQuantumMechanics.AtomicPhysics.quadrature Γ Δ Ω)
      (PhyslibQuantumMechanics.AtomicPhysics.excitation Γ Δ Ω) =
    PhyslibQuantumMechanics.AtomicPhysics.excess Γ Δ Ω
```

### `PhyslibQuantumMechanics.AtomicPhysics.offset_bound`

The norm of the linear functional on Bloch vectors is at most 1/2.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.offset_bound {Γ : ℝ} (hΓ : 0 < Γ) (Δ Ω x y p : ℝ) :
  4 * PhyslibQuantumMechanics.AtomicPhysics.offset Γ Δ Ω x y p ^ 2 ≤
    PhyslibQuantumMechanics.AtomicPhysics.sizeSq x y p
```

Hypotheses:

- `hΓ : 0 < Γ`

### `PhyslibQuantumMechanics.AtomicPhysics.equilibrium_ground_bound`

The stationary Bloch vector is at distance at most one from the ground state.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.equilibrium_ground_bound {Γ : ℝ} (hΓ : 0 < Γ) (Δ Ω : ℝ) :
  PhyslibQuantumMechanics.AtomicPhysics.sizeSq
      (-PhyslibQuantumMechanics.AtomicPhysics.inPhase Γ Δ Ω)
      (-PhyslibQuantumMechanics.AtomicPhysics.quadrature Γ Δ Ω)
      (-PhyslibQuantumMechanics.AtomicPhysics.excitation Γ Δ Ω) ≤
    1
```

Hypotheses:

- `hΓ : 0 < Γ`

### `PhyslibQuantumMechanics.AtomicPhysics.Bloch.ground_excess_bound`

The error in the integrated transient is uniform in Rabi frequency and detuning.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Bloch.ground_excess_bound {Γ Δ Ω : ℝ} {x y p : ℝ → ℝ}
  (h : PhyslibQuantumMechanics.AtomicPhysics.Bloch Γ Δ Ω x y p) (hΓ : 0 < Γ) (hx : x 0 = 0)
  (hy : y 0 = 0) (hp : p 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
  |(∫ (s : ℝ) in 0..t, Γ * p s - PhyslibQuantumMechanics.AtomicPhysics.scattering Γ Δ Ω) -
        PhyslibQuantumMechanics.AtomicPhysics.excess Γ Δ Ω| ≤
    Real.exp (-(Γ * t) / 2) / 2
```

Hypotheses:

- `h : PhyslibQuantumMechanics.AtomicPhysics.Bloch Γ Δ Ω x y p`
- `hΓ : 0 < Γ`
- `hx : x 0 = 0`
- `hy : y 0 = 0`
- `hp : p 0 = 0`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.AtomicPhysics.Bloch.ground_excess_limit`

The integrated excess has a finite limit for an atom prepared in the ground state.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Bloch.ground_excess_limit {Γ Δ Ω : ℝ} {x y p : ℝ → ℝ}
  (h : PhyslibQuantumMechanics.AtomicPhysics.Bloch Γ Δ Ω x y p) (hΓ : 0 < Γ) (hx : x 0 = 0)
  (hy : y 0 = 0) (hp : p 0 = 0) :
  Filter.Tendsto
    (fun t => ∫ (s : ℝ) in 0..t, Γ * p s - PhyslibQuantumMechanics.AtomicPhysics.scattering Γ Δ Ω)
    Filter.atTop (nhds (PhyslibQuantumMechanics.AtomicPhysics.excess Γ Δ Ω))
```

Hypotheses:

- `h : PhyslibQuantumMechanics.AtomicPhysics.Bloch Γ Δ Ω x y p`
- `hΓ : 0 < Γ`
- `hx : x 0 = 0`
- `hy : y 0 = 0`
- `hp : p 0 = 0`
