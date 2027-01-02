# Pure pairs and the determinant of the amplitude matrix

Module `PhyslibQuantumMechanics.Nonlocality.PurePair`, source [`PhyslibQuantumMechanics/Nonlocality/PurePair.lean`](../../../PhyslibQuantumMechanics/Nonlocality/PurePair.lean).

Write a pure pair as a matrix C with Alice's index in the row.
A product measurement A,B has mean Re tr(C Bᵀ C† A). The determinant
of the Hermitian matrix C Bᵀ C† then controls the length of the
corresponding vector of spin averages. No choice of Schmidt basis
or assumption about real amplitudes is needed.

### `PhyslibQuantumMechanics.TwoQubit.arrow`

The vector of (unnormalised) spin averages of a Hermitian matrix.

```lean
def PhyslibQuantumMechanics.TwoQubit.arrow (K : PhyslibQuantumMechanics.TwoQubit.Q) :
  PhyslibQuantumMechanics.TwoQubit.Axis
```

Definition:

```lean
def arrow (K : Q) : Axis :=
  !₂[2 * (K 1 0).re, 2 * (K 1 0).im, (K 0 0).re - (K 1 1).re]
```

### `PhyslibQuantumMechanics.TwoQubit.dot_arrow`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.dot_arrow {K : PhyslibQuantumMechanics.TwoQubit.Q}
  (hk : Matrix.IsHermitian K) (a : PhyslibQuantumMechanics.TwoQubit.Axis) :
  inner ℝ a (PhyslibQuantumMechanics.TwoQubit.arrow K) =
    (K * PhyslibQuantumMechanics.TwoQubit.pauli a).trace.re
```

Hypotheses:

- `hk : Matrix.IsHermitian K`

### `PhyslibQuantumMechanics.TwoQubit.arrow_sq`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.arrow_sq {K : PhyslibQuantumMechanics.TwoQubit.Q}
  (hk : Matrix.IsHermitian K) :
  ‖PhyslibQuantumMechanics.TwoQubit.arrow K‖ ^ 2 = (Matrix.trace K).re ^ 2 - 4 * (Matrix.det K).re
```

Hypotheses:

- `hk : Matrix.IsHermitian K`

### `PhyslibQuantumMechanics.TwoQubit.pauli_arrow`

A traceless Hermitian matrix is already a Pauli observable up to scale.

```lean
theorem PhyslibQuantumMechanics.TwoQubit.pauli_arrow {K : PhyslibQuantumMechanics.TwoQubit.Q}
  (hk : Matrix.IsHermitian K) (ht : Matrix.trace K = 0) :
  PhyslibQuantumMechanics.TwoQubit.pauli ((1 / 2) • PhyslibQuantumMechanics.TwoQubit.arrow K) = K
```

Hypotheses:

- `hk : Matrix.IsHermitian K`
- `ht : Matrix.trace K = 0`

### `PhyslibQuantumMechanics.TwoQubit.Ket`

Normalised amplitude matrix of a pure pair.

```lean
structure PhyslibQuantumMechanics.TwoQubit.Ket : Type
```

Definition:

```lean
structure Ket where
  C : Q
  unit : (C * Cᴴ).trace = 1
```

### `PhyslibQuantumMechanics.TwoQubit.Ket.amp`

```lean
def PhyslibQuantumMechanics.TwoQubit.Ket.amp (v : PhyslibQuantumMechanics.TwoQubit.Ket) :
  PhyslibQuantumMechanics.TwoQubit.Pair → ℂ
```

Definition:

```lean
def amp (v : Ket) : Pair → ℂ := fun ij => v.C ij.1 ij.2
```

### `PhyslibQuantumMechanics.TwoQubit.Ket.state`

Pure projector in the computational basis.

```lean
def PhyslibQuantumMechanics.TwoQubit.Ket.state (v : PhyslibQuantumMechanics.TwoQubit.Ket) :
  PhyslibQuantumMechanics.TwoQubit.State
```

Definition:

```lean
def state (v : Ket) : State where
  ρ := vecMulVec v.amp (star v.amp)
  positive := posSemidef_vecMulVec_self_star _
  normalised := by
    rw [trace_vecMulVec, ← v.unit]
    simp [dotProduct, Fintype.sum_prod_type, trace, Matrix.mul_apply, amp]
```

### `PhyslibQuantumMechanics.TwoQubit.Ket.steer`

Transpose on Bob's side comes from the coefficient ordering.

```lean
def PhyslibQuantumMechanics.TwoQubit.Ket.steer (v : PhyslibQuantumMechanics.TwoQubit.Ket)
  (B : PhyslibQuantumMechanics.TwoQubit.Q) : PhyslibQuantumMechanics.TwoQubit.Q
```

Definition:

```lean
def steer (v : Ket) (B : Q) : Q := v.C * Bᵀ * v.Cᴴ
```

### `PhyslibQuantumMechanics.TwoQubit.Ket.steer_star`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.Ket.steer_star (v : PhyslibQuantumMechanics.TwoQubit.Ket)
  {B : PhyslibQuantumMechanics.TwoQubit.Q} (hb : Matrix.IsHermitian B) :
  Matrix.IsHermitian (v.steer B)
```

Hypotheses:

- `hb : Matrix.IsHermitian B`

### `PhyslibQuantumMechanics.TwoQubit.Ket.mean`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.Ket.mean (v : PhyslibQuantumMechanics.TwoQubit.Ket)
  (A B : PhyslibQuantumMechanics.TwoQubit.Q) :
  PhyslibQuantumMechanics.TwoQubit.expect v.state A B = (v.steer B * A).trace.re
```

### `PhyslibQuantumMechanics.TwoQubit.Ket.tensor_apply`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.Ket.tensor_apply (v : PhyslibQuantumMechanics.TwoQubit.Ket)
  (b : PhyslibQuantumMechanics.TwoQubit.Axis) :
  (PhyslibQuantumMechanics.TwoQubit.tensor v.state) b =
    PhyslibQuantumMechanics.TwoQubit.arrow (v.steer (PhyslibQuantumMechanics.TwoQubit.pauli b))
```

### `PhyslibQuantumMechanics.TwoQubit.Ket.tangle`

Four times the squared modulus of the determinant, the squared
concurrence of a pure two-qubit state.

```lean
def PhyslibQuantumMechanics.TwoQubit.Ket.tangle (v : PhyslibQuantumMechanics.TwoQubit.Ket) : ℝ
```

Definition:

```lean
def tangle (v : Ket) : ℝ := 4 * Complex.normSq v.C.det
```

### `PhyslibQuantumMechanics.TwoQubit.Ket.image_sq`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.Ket.image_sq (v : PhyslibQuantumMechanics.TwoQubit.Ket)
  (b : PhyslibQuantumMechanics.TwoQubit.Axis) :
  ‖(PhyslibQuantumMechanics.TwoQubit.tensor v.state) b‖ ^ 2 =
    inner ℝ b (PhyslibQuantumMechanics.TwoQubit.bob v.state) ^ 2 + v.tangle * ‖b‖ ^ 2
```

### `PhyslibQuantumMechanics.TwoQubit.Ket.marginal_sq`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.Ket.marginal_sq (v : PhyslibQuantumMechanics.TwoQubit.Ket) :
  ‖PhyslibQuantumMechanics.TwoQubit.bob v.state‖ ^ 2 = 1 - v.tangle
```
