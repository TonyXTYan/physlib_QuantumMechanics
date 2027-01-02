# Singlet projectors and Stern–Gerlach readout

Module `PhyslibQuantumMechanics.Nonlocality.SpinTensor`, source [`PhyslibQuantumMechanics/Nonlocality/SpinTensor.lean`](../../../PhyslibQuantumMechanics/Nonlocality/SpinTensor.lean).

The two routes to the joint probabilities agree at every direction.
The four coplanar settings also attain the tensor optimum for every
Werner visibility. A single fixed relabelling makes the score positive.

### `PhyslibQuantumMechanics.SpinBell.axis`

Spherical polar coordinates of a magnet direction.

```lean
def PhyslibQuantumMechanics.SpinBell.axis (θ φ : ℝ) : PhyslibQuantumMechanics.TwoQubit.Axis
```

Definition:

```lean
def axis (θ φ : ℝ) : Axis := !₂[sin θ * cos φ, sin θ * sin φ, cos θ]
```

### `PhyslibQuantumMechanics.SpinBell.axis_unit`

```lean
theorem PhyslibQuantumMechanics.SpinBell.axis_unit (θ φ : ℝ) :
  ‖PhyslibQuantumMechanics.SpinBell.axis θ φ‖ = 1
```

### `PhyslibQuantumMechanics.SpinBell.projector_eq`

Comparison of Born traces with projections onto the analyser eigenvectors.

```lean
theorem PhyslibQuantumMechanics.SpinBell.projector_eq (θ φ η ψ : ℝ) (a b : Bool) :
  PhyslibQuantumMechanics.TwoQubit.prob PhyslibQuantumMechanics.TwoQubit.singlet.state
      (PhyslibQuantumMechanics.SpinBell.axis θ φ) (PhyslibQuantumMechanics.SpinBell.axis η ψ) a b =
    PhyslibQuantumMechanics.SpinBell.prob PhyslibQuantumMechanics.SpinBell.Kind.singlet θ φ η ψ
      (if a = true then 1 else 0) (if b = true then 1 else 0)
```

### `PhyslibQuantumMechanics.SpinBell.leftAxis`

Choose the z and x axes and their two bisectors.

```lean
def PhyslibQuantumMechanics.SpinBell.leftAxis (x : Bool) : PhyslibQuantumMechanics.TwoQubit.Axis
```

Definition:

```lean
def leftAxis (x : Bool) := axis (if x then π / 2 else 0) 0
```

### `PhyslibQuantumMechanics.SpinBell.rightAxis`

```lean
def PhyslibQuantumMechanics.SpinBell.rightAxis (y : Bool) : PhyslibQuantumMechanics.TwoQubit.Axis
```

Definition:

```lean
def rightAxis (y : Bool) := axis (if y then -(π / 4) else π / 4) 0
```

### `PhyslibQuantumMechanics.SpinBell.table_eq`

```lean
theorem PhyslibQuantumMechanics.SpinBell.table_eq :
  PhyslibQuantumMechanics.TwoQubit.table PhyslibQuantumMechanics.TwoQubit.singlet.state
      PhyslibQuantumMechanics.SpinBell.leftAxis PhyslibQuantumMechanics.SpinBell.rightAxis =
    PhyslibQuantumMechanics.SpinBell.singletTable
```

### `PhyslibQuantumMechanics.SpinBell.bisectors_optimal`

A fixed choice of bisectors remains optimal after depolarisation.

```lean
theorem PhyslibQuantumMechanics.SpinBell.bisectors_optimal (v : ↑(Set.Icc 0 1)) :
  IsGreatest
    (PhyslibQuantumMechanics.TwoQubit.scores
      (PhyslibQuantumMechanics.TwoQubit.tensor (PhyslibQuantumMechanics.TwoQubit.werner v)))
    |PhyslibQuantumMechanics.Fine.score
        (PhyslibQuantumMechanics.TwoQubit.table (PhyslibQuantumMechanics.TwoQubit.werner v)
          PhyslibQuantumMechanics.SpinBell.leftAxis PhyslibQuantumMechanics.SpinBell.rightAxis)
        false false|
```

### `PhyslibQuantumMechanics.SpinBell.recorded`

```lean
theorem PhyslibQuantumMechanics.SpinBell.recorded (v : ↑(Set.Icc 0 1)) (x y a b : Bool) :
  (PhyslibQuantumMechanics.TwoQubit.table (PhyslibQuantumMechanics.TwoQubit.werner v)
      PhyslibQuantumMechanics.SpinBell.leftAxis PhyslibQuantumMechanics.SpinBell.rightAxis x y a
      !b) =
    PhyslibQuantumMechanics.Fine.isotropic (↑v * (√2 / 2)) x y a b
```
