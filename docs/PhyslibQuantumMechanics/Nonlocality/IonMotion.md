# Spin measurements with the motional mode unobserved

Module `PhyslibQuantumMechanics.Nonlocality.IonMotion`, source [`PhyslibQuantumMechanics/Nonlocality/IonMotion.lean`](../../../PhyslibQuantumMechanics/Nonlocality/IonMotion.lean).

Each carrier rotation acts identically on both motional components of
the state from the sideband sequence. Both ions are measured in the
computational basis. The two vacuum amplitudes interfere. The residual
one-phonon branch enters as a probability because the mode states are
orthogonal. No trial is discarded on account of the phonon.

`probability` gives all four probabilities for arbitrary local axes.
For equatorial analysers both marginals are fair even when the phonon
transfer is incomplete. The contrast then determines the entire table.

### `PhyslibQuantumMechanics.IonBell.traceMode`

Sum the joint spin and motion probabilities over the two phonon numbers.

```lean
def PhyslibQuantumMechanics.IonBell.traceMode (U V : PhyslibQuantumMechanics.Circuit.Gate)
  (p : PhyslibQuantumMechanics.IonBell.Packet) (a b : Bool) : ℝ
```

Definition:

```lean
def traceMode (U V : Gate) (p : Packet) (a b : Bool) : ℝ :=
  ∑ n, Bell.outProb U V (p n) (index a) (index b)
```

### `PhyslibQuantumMechanics.IonBell.trace_packet`

The three populations contribute separately, but only amplitudes in
the same motional state contribute to the cross term.

```lean
theorem PhyslibQuantumMechanics.IonBell.trace_packet (U V : PhyslibQuantumMechanics.Circuit.Gate)
  (u v w : ℝ) (a b : Bool) :
  PhyslibQuantumMechanics.IonBell.traceMode U V (PhyslibQuantumMechanics.IonBell.packet ↑u ↑v ↑w) a
      b =
    u ^ 2 * (PhyslibQuantumMechanics.Circuit.row U a).d₀ *
            (PhyslibQuantumMechanics.Circuit.row V b).d₀ +
          v ^ 2 * (PhyslibQuantumMechanics.Circuit.row U a).d₁ *
            (PhyslibQuantumMechanics.Circuit.row V b).d₁ +
        w ^ 2 * (PhyslibQuantumMechanics.Circuit.row U a).d₁ *
          (PhyslibQuantumMechanics.Circuit.row V b).d₀ +
      2 * u * v *
        ((PhyslibQuantumMechanics.Circuit.row U a).cross *
            (PhyslibQuantumMechanics.Circuit.row V b).cross).re
```

### `PhyslibQuantumMechanics.IonBell.contrast`

Interference visibility with its sign, set by the two pulse areas.

```lean
def PhyslibQuantumMechanics.IonBell.contrast (θ φ : ℝ) : ℝ
```

Definition:

```lean
def contrast (θ φ : ℝ) : ℝ := sin (2 * θ) * sin φ
```

### `PhyslibQuantumMechanics.IonBell.longitudinal`

Longitudinal correlation. A residual phonon marks opposite spin bits.

```lean
def PhyslibQuantumMechanics.IonBell.longitudinal (θ φ : ℝ) : ℝ
```

Definition:

```lean
def longitudinal (θ φ : ℝ) : ℝ := 1 - 2 * (sin θ * cos φ) ^ 2
```

### `PhyslibQuantumMechanics.IonBell.prob`

Alice's axis has polar angle α and azimuth p, Bob's angles are β and q.

```lean
def PhyslibQuantumMechanics.IonBell.prob (θ φ α p β q : ℝ) (a b : Bool) : ℝ
```

Definition:

```lean
def prob (θ φ α p β q : ℝ) (a b : Bool) : ℝ :=
  traceMode (analyser α p) (analyser β q) (state θ φ) a b
```

### `PhyslibQuantumMechanics.IonBell.probability`

The reduced spin law includes biased marginals along Z, and the
transverse correlations have opposite signs along X and Y.

```lean
theorem PhyslibQuantumMechanics.IonBell.probability (θ φ α p β q : ℝ) (a b : Bool) :
  PhyslibQuantumMechanics.IonBell.prob θ φ α p β q a b =
    (1 + PhyslibQuantumMechanics.Circuit.sign a * Real.cos α * (2 * Real.cos θ ^ 2 - 1) +
          PhyslibQuantumMechanics.Circuit.sign b * Real.cos β *
            (1 - 2 * (Real.sin θ * Real.sin φ) ^ 2) +
        PhyslibQuantumMechanics.Circuit.sign a * PhyslibQuantumMechanics.Circuit.sign b *
          (PhyslibQuantumMechanics.IonBell.longitudinal θ φ * Real.cos α * Real.cos β +
            PhyslibQuantumMechanics.IonBell.contrast θ φ * Real.sin α * Real.sin β *
              Real.cos (p + q))) /
      4
```

### `PhyslibQuantumMechanics.IonBell.equator`

Equatorial measurements retain exactly the transverse fringe.

```lean
theorem PhyslibQuantumMechanics.IonBell.equator (θ φ p q : ℝ) (a b : Bool) :
  PhyslibQuantumMechanics.IonBell.prob θ φ (Real.pi / 2) p (Real.pi / 2) q a b =
    (1 +
        PhyslibQuantumMechanics.Circuit.sign a * PhyslibQuantumMechanics.Circuit.sign b *
          (PhyslibQuantumMechanics.IonBell.contrast θ φ * Real.cos (p + q))) /
      4
```

### `PhyslibQuantumMechanics.IonBell.contrast_bound`

```lean
theorem PhyslibQuantumMechanics.IonBell.contrast_bound (θ φ : ℝ) :
  |PhyslibQuantumMechanics.IonBell.contrast θ φ| ≤ 1
```
