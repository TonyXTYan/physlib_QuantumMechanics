# Entangling two ions through one shared vibrational mode

Module `PhyslibQuantumMechanics.Nonlocality.IonSideband`, source [`PhyslibQuantumMechanics/Nonlocality/IonSideband.lean`](../../../PhyslibQuantumMechanics/Nonlocality/IonSideband.lean).

Start in |00,0⟩ with the last index denoting the phonon number. Alice's
blue sideband couples |00,0⟩ to |10,1⟩. Bob's red sideband couples |10,1⟩
to |11,0⟩ and leaves |00,0⟩ dark. The preparation uses just these three
amplitudes. The resonant square pulses have phase chosen to give the
Hamiltonian ΩY/2 on each ordered doublet in units with ℏ = 1.

These are effective resolved sidebands in a rotating frame. The model
assumes ground-state cooling, perfect addressing and an isolated mode
with no heating or additional off-resonant couplings. It allows either
pulse to miss its target area. Tracing over the mode keeps the entire
residual population in the spin measurement.

### `PhyslibQuantumMechanics.IonBell.drive`

Evolution on the addressed spin and motion doublet, in order of transfer.

```lean
def PhyslibQuantumMechanics.IonBell.drive (Ω t : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.State →L[ℂ] PhyslibQuantumMechanics.SpinHalf.State
```

Definition:

```lean
def drive (Ω t : ℝ) : SpinHalf.State →L[ℂ] SpinHalf.State :=
  evol 1 (fieldHam 1 Ω 0 1 0) t
```

### `PhyslibQuantumMechanics.IonBell.transfer`

The first component couples into the second with a real, positive
amplitude for a pulse area strictly between zero and 2π.

```lean
theorem PhyslibQuantumMechanics.IonBell.transfer (Ω t : ℝ) (z : ℂ) :
  (PhyslibQuantumMechanics.IonBell.drive Ω t) ![z, 0] =
    ![↑(Real.cos (Ω * t / 2)) * z, ↑(Real.sin (Ω * t / 2)) * z]
```

### `PhyslibQuantumMechanics.IonBell.Packet`

Spin amplitudes conditional on a basis index of the mode, without
normalising the two components separately.

```lean
abbrev PhyslibQuantumMechanics.IonBell.Packet : Type
```

Definition:

```lean
abbrev Packet := Fin 2 → Bell.PairState
```

### `PhyslibQuantumMechanics.IonBell.packet`

Amplitudes in the order |00,0⟩, |11,0⟩ and |10,1⟩.

```lean
def PhyslibQuantumMechanics.IonBell.packet (u v w : ℂ) : PhyslibQuantumMechanics.IonBell.Packet
```

Definition:

```lean
def packet (u v w : ℂ) : Packet :=
  ![fun ij => if ij = (0,0) then u else if ij = (1,1) then v else 0,
    fun ij => if ij = (1,0) then w else 0]
```

### `PhyslibQuantumMechanics.IonBell.sequence`

First excite the mode on Alice, then transfer its excitation to Bob.
The zero-phonon ground component bypasses the second pulse.

```lean
def PhyslibQuantumMechanics.IonBell.sequence (ΩA tA ΩB tB : ℝ) : PhyslibQuantumMechanics.IonBell.Packet
```

Definition:

```lean
def sequence (ΩA tA ΩB tB : ℝ) : Packet :=
  let blue := drive ΩA tA ![1,0]
  let red := drive ΩB tB ![blue 1,0]
  packet (blue 0) (red 1) (red 0)
```

### `PhyslibQuantumMechanics.IonBell.state`

Half-areas θ and φ for the blue and red sidebands respectively.

```lean
def PhyslibQuantumMechanics.IonBell.state (θ φ : ℝ) : PhyslibQuantumMechanics.IonBell.Packet
```

Definition:

```lean
def state (θ φ : ℝ) : Packet :=
  packet (cos θ) (sin θ * sin φ : ℝ) (sin θ * cos φ : ℝ)
```

### `PhyslibQuantumMechanics.IonBell.prepare`

Solve both coherent transfer steps, retaining any residual phonon.

```lean
theorem PhyslibQuantumMechanics.IonBell.prepare (ΩA tA ΩB tB : ℝ) :
  PhyslibQuantumMechanics.IonBell.sequence ΩA tA ΩB tB =
    PhyslibQuantumMechanics.IonBell.state (ΩA * tA / 2) (ΩB * tB / 2)
```

### `PhyslibQuantumMechanics.IonBell.closed`

At perfect transfer the mode is empty and the ions have the same
state as the Hadamard and CNOT preparation.

```lean
theorem PhyslibQuantumMechanics.IonBell.closed :
  PhyslibQuantumMechanics.IonBell.state (Real.pi / 4) (Real.pi / 2) =
    ![PhyslibQuantumMechanics.Circuit.prepared, 0]
```

### `PhyslibQuantumMechanics.IonBell.residual`

Probability of the untransferred motional excitation.

```lean
theorem PhyslibQuantumMechanics.IonBell.residual (θ φ : ℝ) :
  ∑ ij, Complex.normSq (PhyslibQuantumMechanics.IonBell.state θ φ 1 ij) =
    (Real.sin θ * Real.cos φ) ^ 2
```

### `PhyslibQuantumMechanics.IonBell.weights`

```lean
theorem PhyslibQuantumMechanics.IonBell.weights (θ φ : ℝ) :
  Real.cos θ ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 + (Real.sin θ * Real.cos φ) ^ 2 = 1
```

### `PhyslibQuantumMechanics.IonBell.normalised`

Total mass including the excited motional branch.

```lean
theorem PhyslibQuantumMechanics.IonBell.normalised (θ φ : ℝ) :
  ∑ n, ∑ ij, Complex.normSq (PhyslibQuantumMechanics.IonBell.state θ φ n ij) = 1
```
