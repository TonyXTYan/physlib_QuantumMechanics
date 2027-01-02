# Gisin's theorem for pure two-qubit states

Module `PhyslibQuantumMechanics.Nonlocality.Gisin`, source [`PhyslibQuantumMechanics/Nonlocality/Gisin.lean`](../../../PhyslibQuantumMechanics/Nonlocality/Gisin.lean).

The squared singular values of T are 1, τ, τ where τ is four times
the squared modulus of the determinant of the amplitude matrix.
A strict CHSH violation is attainable exactly for non-product states.

### `PhyslibQuantumMechanics.TwoQubit.Ket.Product`

The computational amplitudes factor into one vector on each side.
The factors may absorb an arbitrary reciprocal rescaling.

```lean
def PhyslibQuantumMechanics.TwoQubit.Ket.Product (v : PhyslibQuantumMechanics.TwoQubit.Ket) : Prop
```

Definition:

```lean
def Product (v : Ket) : Prop :=
  ∃ x y : Fin 2 → ℂ, ∀ i j, v.C i j = x i * y j
```

### `PhyslibQuantumMechanics.TwoQubit.Ket.product_iff`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.Ket.product_iff (v : PhyslibQuantumMechanics.TwoQubit.Ket) :
  v.Product ↔ Matrix.det v.C = 0
```

### `PhyslibQuantumMechanics.TwoQubit.Ket.spectrum`

Full spectrum, including product states and maximally entangled states.

```lean
theorem PhyslibQuantumMechanics.TwoQubit.Ket.spectrum (v : PhyslibQuantumMechanics.TwoQubit.Ket) :
  PhyslibQuantumMechanics.TwoQubit.squaredGain (PhyslibQuantumMechanics.TwoQubit.tensor v.state) =
    ![1, v.tangle, v.tangle]
```

### `PhyslibQuantumMechanics.TwoQubit.Ket.maximum`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.Ket.maximum (v : PhyslibQuantumMechanics.TwoQubit.Ket) :
  IsGreatest
    (PhyslibQuantumMechanics.TwoQubit.scores (PhyslibQuantumMechanics.TwoQubit.tensor v.state))
    (2 * √(1 + v.tangle))
```

### `PhyslibQuantumMechanics.TwoQubit.Ket.gisin`

A pure two-qubit state violates some CHSH inequality iff entangled.

```lean
theorem PhyslibQuantumMechanics.TwoQubit.Ket.gisin (v : PhyslibQuantumMechanics.TwoQubit.Ket) :
  (∃ s ∈ PhyslibQuantumMechanics.TwoQubit.scores (PhyslibQuantumMechanics.TwoQubit.tensor v.state),
      2 < s) ↔
    ¬v.Product
```
