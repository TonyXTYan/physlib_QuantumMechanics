# Local swap isometry from the two measured reflections

Module `PhyslibQuantumMechanics.Nonlocality.RigiditySwap`, source [`PhyslibQuantumMechanics/Nonlocality/RigiditySwap.lean`](../../../PhyslibQuantumMechanics/Nonlocality/RigiditySwap.lean).

On either arm split the state into the two eigenspaces of the first
observable. Copy the sign to a fresh qubit and act on the negative branch
with the second observable. Each step uses only that arm's operators.
Opposite arms' branches commute. A change of basis on Bob's output then
puts the target pair into the standard Bell convention.

The first observable intertwines exactly. For the second observable the
squared intertwining error is *half* the squared anticommutator on the
input vector. This construction needs no division by a singular operator
and works even when an observable has a trivial eigenspace.

### `PhyslibQuantumMechanics.CHSH.Rigidity.Arm.upper`

The branch that writes zero.

```lean
def PhyslibQuantumMechanics.CHSH.Rigidity.Arm.upper.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (A : PhyslibQuantumMechanics.CHSH.Rigidity.Arm E) : E →ₗ[ℂ] E
```

Definition:

```lean
def upper : E →ₗ[ℂ] E := (1 / 2 : ℝ) • (LinearMap.id + A.first.toLinearMap)
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.Arm.lower`

The branch that writes one.

```lean
def PhyslibQuantumMechanics.CHSH.Rigidity.Arm.lower.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (A : PhyslibQuantumMechanics.CHSH.Rigidity.Arm E) : E →ₗ[ℂ] E
```

Definition:

```lean
def lower : E →ₗ[ℂ] E :=
  A.second.toLinearMap.comp ((1 / 2 : ℝ) • (LinearMap.id - A.first.toLinearMap))
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.Arm.upper_apply`

Project onto the positive eigenspace.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.Arm.upper_apply.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (A : PhyslibQuantumMechanics.CHSH.Rigidity.Arm E) (u : E) :
  A.upper u = (1 / 2) • (u + A.first u)
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.Arm.lower_apply`

Project onto the negative eigenspace, then apply the second observable.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.Arm.lower_apply.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (A : PhyslibQuantumMechanics.CHSH.Rigidity.Arm E) (u : E) :
  A.lower u = (1 / 2) • (A.second u - A.second (A.first u))
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.Arm.split_sq`

A single local swap preserves the squared norm.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.Arm.split_sq.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (A : PhyslibQuantumMechanics.CHSH.Rigidity.Arm E) (u : E) :
  ‖A.upper u‖ ^ 2 + ‖A.lower u‖ ^ 2 = ‖u‖ ^ 2
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.Arm.upper_first`

A prior application of the first observable fixes the zero branch.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.Arm.upper_first.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (A : PhyslibQuantumMechanics.CHSH.Rigidity.Arm E) (u : E) :
  A.upper (A.first u) = A.upper u
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.Arm.lower_first`

A prior application of the first observable negates the one branch.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.Arm.lower_first.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (A : PhyslibQuantumMechanics.CHSH.Rigidity.Arm E) (u : E) :
  A.lower (A.first u) = -A.lower u
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.Arm.swap_error`

Interchanging the two branches simulates the second reflection
up to the anticommutator.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.Arm.swap_error.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (A : PhyslibQuantumMechanics.CHSH.Rigidity.Arm E) (u : E) :
  ‖A.upper (A.second u) - A.lower u‖ ^ 2 + ‖A.lower (A.second u) - A.upper u‖ ^ 2 =
    ‖A.anti u‖ ^ 2 / 2
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.Test.raw`

Each component is a product of local branch operators.

```lean
def PhyslibQuantumMechanics.CHSH.Rigidity.Test.raw.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (D : PhyslibQuantumMechanics.CHSH.Rigidity.Test E) :
  E →ₗᵢ[ℂ] PhyslibQuantumMechanics.CHSH.Rigidity.Output E
```

Definition:

```lean
def raw : E →ₗᵢ[ℂ] Output E where
  toFun u := quad (D.a.upper (D.b.upper u)) (D.a.upper (D.b.lower u))
    (D.a.lower (D.b.upper u)) (D.a.lower (D.b.lower u))
  map_add' u v := by apply output_ext <;> simp
  map_smul' z u := by apply output_ext <;> simp
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖quad _ _ _ _‖ ^ 2 = _
    rw [quad_sq]
    linarith only [D.a.split_sq (D.b.upper u), D.a.split_sq (D.b.lower u), D.b.split_sq u]
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.Test.raw_apply`

Read the four swap amplitudes by applying Bob’s branches first.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.Test.raw_apply.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (D : PhyslibQuantumMechanics.CHSH.Rigidity.Test E) (u : E) :
  D.raw u =
    PhyslibQuantumMechanics.CHSH.Rigidity.quad (D.a.upper (D.b.upper u)) (D.a.upper (D.b.lower u))
      (D.a.lower (D.b.upper u)) (D.a.lower (D.b.lower u))
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.Test.raw_reversed`

Locality of the construction. Performing the two swaps in the other
order gives exactly the same isometry, for every input state.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.Test.raw_reversed.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (D : PhyslibQuantumMechanics.CHSH.Rigidity.Test E) (u : E) :
  D.raw u =
    PhyslibQuantumMechanics.CHSH.Rigidity.quad (D.b.upper (D.a.upper u)) (D.b.lower (D.a.upper u))
      (D.b.upper (D.a.lower u)) (D.b.lower (D.a.lower u))
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.Test.extract`

Local extraction, followed by a basis change on Bob's qubit.

```lean
def PhyslibQuantumMechanics.CHSH.Rigidity.Test.extract.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (D : PhyslibQuantumMechanics.CHSH.Rigidity.Test E) :
  E →ₗᵢ[ℂ] PhyslibQuantumMechanics.CHSH.Rigidity.Output E
```

Definition:

```lean
def extract : E →ₗᵢ[ℂ] Output E := rotate.comp D.raw
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.Test.extract_apply`

The basis change on the second qubit follows the two local swaps.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.Test.extract_apply.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (D : PhyslibQuantumMechanics.CHSH.Rigidity.Test E) (u : E) :
  D.extract u = PhyslibQuantumMechanics.CHSH.Rigidity.rotate (D.raw u)
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.Test.extract_first_a`

Alice's first observable is exactly Pauli Z after extraction.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.Test.extract_first_a.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] (D : PhyslibQuantumMechanics.CHSH.Rigidity.Test E)
  (u : E) : D.extract (D.a.first u) = PhyslibQuantumMechanics.CHSH.Rigidity.za (D.extract u)
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.Test.extract_first_b`

Bob's first observable is exactly the positive tilt after extraction.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.Test.extract_first_b.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] (D : PhyslibQuantumMechanics.CHSH.Rigidity.Test E)
  (u : E) : D.extract (D.b.first u) = PhyslibQuantumMechanics.CHSH.Rigidity.plus (D.extract u)
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.Test.extract_second_a`

The state-dependent error in identifying Alice's second observable with Pauli X.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.Test.extract_second_a.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] (D : PhyslibQuantumMechanics.CHSH.Rigidity.Test E)
  (u : E) :
  ‖D.extract (D.a.second u) - PhyslibQuantumMechanics.CHSH.Rigidity.xa (D.extract u)‖ ^ 2 =
    ‖D.a.anti u‖ ^ 2 / 2
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.Test.extract_second_b`

The state-dependent error in identifying Bob's second observable with the negative tilt.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.Test.extract_second_b.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] (D : PhyslibQuantumMechanics.CHSH.Rigidity.Test E)
  (u : E) :
  ‖D.extract (D.b.second u) - PhyslibQuantumMechanics.CHSH.Rigidity.minus (D.extract u)‖ ^ 2 =
    ‖D.b.anti u‖ ^ 2 / 2
```
