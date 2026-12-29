# Local changes of basis

Module `PhyslibQuantumMechanics.Nonlocality.LocalAxes`, source [`PhyslibQuantumMechanics/Nonlocality/LocalAxes.lean`](../../../PhyslibQuantumMechanics/Nonlocality/LocalAxes.lean).

Moving a local unitary from the state to the measurement preserves the
complete Born table. In particular the set of achievable scores depends
only on the state up to independent local changes of basis.

### `PhyslibQuantumMechanics.TwoQubit.Gate`

```lean
abbrev PhyslibQuantumMechanics.TwoQubit.Gate : Submonoid (Matrix (Fin 2) (Fin 2) ℂ)
```

Definition:

```lean
abbrev Gate := unitaryGroup (Fin 2) ℂ
```

### `PhyslibQuantumMechanics.TwoQubit.rotate`

Local unitary evolution in the Schrödinger picture.

```lean
def PhyslibQuantumMechanics.TwoQubit.rotate (D : PhyslibQuantumMechanics.TwoQubit.State)
  (U V : ↥PhyslibQuantumMechanics.TwoQubit.Gate) : PhyslibQuantumMechanics.TwoQubit.State
```

Definition:

```lean
def rotate (D : State) (U V : Gate) : State where
  ρ := (U.val ⊗ₖ V.val) * D.ρ * (U.val ⊗ₖ V.val)ᴴ
  positive := D.positive.mul_mul_conjTranspose_same _
  normalised := by
    rw [trace_mul_cycle, conjTranspose_kronecker, ← mul_kronecker_mul,
      inv_mul, inv_mul, one_kronecker_one, one_mul, D.normalised]
```

### `PhyslibQuantumMechanics.TwoQubit.undo`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.undo (D : PhyslibQuantumMechanics.TwoQubit.State)
  (U V : ↥PhyslibQuantumMechanics.TwoQubit.Gate) :
  PhyslibQuantumMechanics.TwoQubit.rotate (PhyslibQuantumMechanics.TwoQubit.rotate D U V) (star U)
      (star V) =
    D
```

### `PhyslibQuantumMechanics.TwoQubit.pull`

Pull an axis back through the local gate in the Heisenberg picture.

```lean
def PhyslibQuantumMechanics.TwoQubit.pull (U : ↥PhyslibQuantumMechanics.TwoQubit.Gate)
  (a : PhyslibQuantumMechanics.TwoQubit.Axis) : PhyslibQuantumMechanics.TwoQubit.Axis
```

Definition:

```lean
def pull (U : Gate) (a : Axis) : Axis := (1/2 : ℝ) • arrow (U.valᴴ * pauli a * U.val)
```

### `PhyslibQuantumMechanics.TwoQubit.pull_pauli`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.pull_pauli (U : ↥PhyslibQuantumMechanics.TwoQubit.Gate)
  (a : PhyslibQuantumMechanics.TwoQubit.Axis) :
  PhyslibQuantumMechanics.TwoQubit.pauli (PhyslibQuantumMechanics.TwoQubit.pull U a) =
    (↑U).conjTranspose * PhyslibQuantumMechanics.TwoQubit.pauli a * ↑U
```

### `PhyslibQuantumMechanics.TwoQubit.pull_norm`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.pull_norm (U : ↥PhyslibQuantumMechanics.TwoQubit.Gate)
  (a : PhyslibQuantumMechanics.TwoQubit.Axis) : ‖PhyslibQuantumMechanics.TwoQubit.pull U a‖ = ‖a‖
```

### `PhyslibQuantumMechanics.TwoQubit.pull_projector`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.pull_projector (U : ↥PhyslibQuantumMechanics.TwoQubit.Gate)
  (a : PhyslibQuantumMechanics.TwoQubit.Axis) (s : Bool) :
  PhyslibQuantumMechanics.TwoQubit.projector (PhyslibQuantumMechanics.TwoQubit.pull U a) s =
    (↑U).conjTranspose * PhyslibQuantumMechanics.TwoQubit.projector a s * ↑U
```

### `PhyslibQuantumMechanics.TwoQubit.rotate_mean`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.rotate_mean (D : PhyslibQuantumMechanics.TwoQubit.State)
  (U V : ↥PhyslibQuantumMechanics.TwoQubit.Gate) (A B : PhyslibQuantumMechanics.TwoQubit.Q) :
  PhyslibQuantumMechanics.TwoQubit.expect (PhyslibQuantumMechanics.TwoQubit.rotate D U V) A B =
    PhyslibQuantumMechanics.TwoQubit.expect D ((↑U).conjTranspose * A * ↑U)
      ((↑V).conjTranspose * B * ↑V)
```

### `PhyslibQuantumMechanics.TwoQubit.rotate_prob`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.rotate_prob (D : PhyslibQuantumMechanics.TwoQubit.State)
  (U V : ↥PhyslibQuantumMechanics.TwoQubit.Gate) (a b : PhyslibQuantumMechanics.TwoQubit.Axis)
  (s t : Bool) :
  PhyslibQuantumMechanics.TwoQubit.prob (PhyslibQuantumMechanics.TwoQubit.rotate D U V) a b s t =
    PhyslibQuantumMechanics.TwoQubit.prob D (PhyslibQuantumMechanics.TwoQubit.pull U a)
      (PhyslibQuantumMechanics.TwoQubit.pull V b) s t
```

### `PhyslibQuantumMechanics.TwoQubit.rotate_score`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.rotate_score (D : PhyslibQuantumMechanics.TwoQubit.State)
  (U V : ↥PhyslibQuantumMechanics.TwoQubit.Gate) (a c b d : PhyslibQuantumMechanics.TwoQubit.Axis) :
  PhyslibQuantumMechanics.TwoQubit.score
      (PhyslibQuantumMechanics.TwoQubit.tensor (PhyslibQuantumMechanics.TwoQubit.rotate D U V)) a c
      b d =
    PhyslibQuantumMechanics.TwoQubit.score (PhyslibQuantumMechanics.TwoQubit.tensor D)
      (PhyslibQuantumMechanics.TwoQubit.pull U a) (PhyslibQuantumMechanics.TwoQubit.pull U c)
      (PhyslibQuantumMechanics.TwoQubit.pull V b) (PhyslibQuantumMechanics.TwoQubit.pull V d)
```

### `PhyslibQuantumMechanics.TwoQubit.local_invariance`

Local unitaries preserve the entire set of projective CHSH scores.

```lean
theorem PhyslibQuantumMechanics.TwoQubit.local_invariance (D : PhyslibQuantumMechanics.TwoQubit.State)
  (U V : ↥PhyslibQuantumMechanics.TwoQubit.Gate) :
  PhyslibQuantumMechanics.TwoQubit.scores
      (PhyslibQuantumMechanics.TwoQubit.tensor (PhyslibQuantumMechanics.TwoQubit.rotate D U V)) =
    PhyslibQuantumMechanics.TwoQubit.scores (PhyslibQuantumMechanics.TwoQubit.tensor D)
```
