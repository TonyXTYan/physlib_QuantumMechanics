# Projective readout at the endpoints of a repeater

Module `PhyslibQuantumMechanics.Nonlocality.RepeaterReadout`, source [`PhyslibQuantumMechanics/Nonlocality/RepeaterReadout.lean`](../../../PhyslibQuantumMechanics/Nonlocality/RepeaterReadout.lean).

`ket_eq` identifies the corrected Bell basis with the vectors used
for the Stern–Gerlach probabilities. Taking the Born probabilities
before averaging over Pauli errors gives a normalised nonsignalling
table. The tensor components follow directly from the three contrasts.

These are conditional predictions for a ready pair. The herald and
feedforward precede both choices. All terminal measurements are ideal
and all their outcomes count. No endpoint coincidence cut is made.

### `PhyslibQuantumMechanics.Repeater.kind`

The two label bits in the convention of the spin-pair amplitudes.

```lean
def PhyslibQuantumMechanics.Repeater.kind (e : PhyslibQuantumMechanics.Network.Bits) :
  PhyslibQuantumMechanics.SpinBell.Kind
```

Definition:

```lean
def kind (e : Bits) : SpinBell.Kind :=
  if e.1 = 0 then (if e.2 = 0 then .phiPlus else .phiMinus)
  else (if e.2 = 0 then .tripletZero else .singlet)
```

### `PhyslibQuantumMechanics.Repeater.ket_eq`

```lean
theorem PhyslibQuantumMechanics.Repeater.ket_eq (e ij : PhyslibQuantumMechanics.Network.Bits) :
  PhyslibQuantumMechanics.SpinBell.pair (PhyslibQuantumMechanics.Repeater.kind e) ij =
    ↑(PhyslibQuantumMechanics.Network.Swap.ket e ij)
```

### `PhyslibQuantumMechanics.Repeater.settings`

Mixture of the four Bell-state Born probabilities. The two angles
of each analyser are its polar angle and azimuth.

```lean
def PhyslibQuantumMechanics.Repeater.settings (P : PhyslibQuantumMechanics.Repeater.Law)
  (θ φ η ψ : Bool → ℝ) : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def settings (P : Law) (θ φ η ψ : Bool → ℝ) : Fine.Table := fun x y a b =>
  P.mean fun e => SpinBell.prob (kind e) (θ x) (φ x) (η y) (ψ y)
    (Circuit.index a) (Circuit.index b)
```

### `PhyslibQuantumMechanics.Repeater.correlation`

Diagonal correlation tensor evaluated on the endpoint settings.

```lean
def PhyslibQuantumMechanics.Repeater.correlation (P : PhyslibQuantumMechanics.Repeater.Law)
  (θ φ η ψ : ℝ) : ℝ
```

Definition:

```lean
def correlation (P : Law) (θ φ η ψ : ℝ) : ℝ :=
  contrast (0,1) P * (sin θ * cos φ) * (sin η * cos ψ)
  - contrast (1,1) P * (sin θ * sin φ) * (sin η * sin ψ)
  + contrast (1,0) P * cos θ * cos η
```

### `PhyslibQuantumMechanics.Repeater.mean_tensor`

```lean
theorem PhyslibQuantumMechanics.Repeater.mean_tensor (P : PhyslibQuantumMechanics.Repeater.Law)
  (θ φ η ψ : ℝ) :
  (PhyslibQuantumMechanics.Network.Weights.mean P fun e =>
      PhyslibQuantumMechanics.SpinBell.E (PhyslibQuantumMechanics.Repeater.kind e) θ φ η ψ) =
    PhyslibQuantumMechanics.Repeater.correlation P θ φ η ψ
```

### `PhyslibQuantumMechanics.Repeater.cell`

```lean
theorem PhyslibQuantumMechanics.Repeater.cell (P : PhyslibQuantumMechanics.Repeater.Law)
  (θ φ η ψ : Bool → ℝ) (x y a b : Bool) :
  PhyslibQuantumMechanics.Repeater.settings P θ φ η ψ x y a b =
    (1 +
        PhyslibQuantumMechanics.Circuit.sign a * PhyslibQuantumMechanics.Circuit.sign b *
          PhyslibQuantumMechanics.Repeater.correlation P (θ x) (φ x) (η y) (ψ y)) /
      4
```

### `PhyslibQuantumMechanics.Repeater.valid_settings`

```lean
theorem PhyslibQuantumMechanics.Repeater.valid_settings (P : PhyslibQuantumMechanics.Repeater.Law)
  (θ φ η ψ : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.Valid (PhyslibQuantumMechanics.Repeater.settings P θ φ η ψ)
```

### `PhyslibQuantumMechanics.Repeater.no_signalling`

```lean
theorem PhyslibQuantumMechanics.Repeater.no_signalling (P : PhyslibQuantumMechanics.Repeater.Law)
  (θ φ η ψ : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.NoSignalling (PhyslibQuantumMechanics.Repeater.settings P θ φ η ψ)
```

### `PhyslibQuantumMechanics.Repeater.corr`

```lean
theorem PhyslibQuantumMechanics.Repeater.corr (P : PhyslibQuantumMechanics.Repeater.Law)
  (θ φ η ψ : Bool → ℝ) (x y : Bool) :
  PhyslibQuantumMechanics.Fine.corr (PhyslibQuantumMechanics.Repeater.settings P θ φ η ψ) x y =
    PhyslibQuantumMechanics.Repeater.correlation P (θ x) (φ x) (η y) (ψ y)
```

### `PhyslibQuantumMechanics.Repeater.table`

Z and X on the left, and their bisectors on the right.

```lean
def PhyslibQuantumMechanics.Repeater.table (P : PhyslibQuantumMechanics.Repeater.Law) :
  PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def table (P : Law) := settings P Circuit.alice 0 Circuit.bob 0
```

### `PhyslibQuantumMechanics.Repeater.valid`

```lean
theorem PhyslibQuantumMechanics.Repeater.valid (P : PhyslibQuantumMechanics.Repeater.Law) :
  PhyslibQuantumMechanics.Fine.Valid (PhyslibQuantumMechanics.Repeater.table P)
```

### `PhyslibQuantumMechanics.Repeater.chain_score`

Fixed-setting score for a general independent Bell-diagonal chain.

```lean
theorem PhyslibQuantumMechanics.Repeater.chain_score (links : List PhyslibQuantumMechanics.Repeater.Law) :
  PhyslibQuantumMechanics.Fine.score
      (PhyslibQuantumMechanics.Repeater.table (PhyslibQuantumMechanics.Repeater.chain links)) false
      false =
    √2 *
      ((List.map (PhyslibQuantumMechanics.Repeater.contrast (1, 0)) links).prod +
        (List.map (PhyslibQuantumMechanics.Repeater.contrast (0, 1)) links).prod)
```
