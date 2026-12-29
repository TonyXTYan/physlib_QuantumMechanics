# From a two-qubit density matrix to binary records

Module `PhyslibQuantumMechanics.Nonlocality.QubitBorn`, source [`PhyslibQuantumMechanics/Nonlocality/QubitBorn.lean`](../../../PhyslibQuantumMechanics/Nonlocality/QubitBorn.lean).

A local measurement has projectors (I ± a·σ)/2 for a unit vector a.
The four joint probabilities involve two marginal Bloch vectors and
one real correlation tensor. `born` gives this expansion and `valid`
checks positivity by sandwiching the state between the projectors.

### `PhyslibQuantumMechanics.TwoQubit.Q`

```lean
abbrev PhyslibQuantumMechanics.TwoQubit.Q : Type
```

Definition:

```lean
abbrev Q := Matrix (Fin 2) (Fin 2) ℂ
```

### `PhyslibQuantumMechanics.TwoQubit.Pair`

```lean
abbrev PhyslibQuantumMechanics.TwoQubit.Pair : Type
```

Definition:

```lean
abbrev Pair := Fin 2 × Fin 2
```

### `PhyslibQuantumMechanics.TwoQubit.PairOp`

```lean
abbrev PhyslibQuantumMechanics.TwoQubit.PairOp : Type
```

Definition:

```lean
abbrev PairOp := Matrix Pair Pair ℂ
```

### `PhyslibQuantumMechanics.TwoQubit.State`

A physical two-qubit density matrix, in Alice then Bob order.

```lean
structure PhyslibQuantumMechanics.TwoQubit.State : Type
```

Definition:

```lean
structure State where
  ρ : PairOp
  positive : ρ.PosSemidef
  normalised : ρ.trace = 1
```

### `PhyslibQuantumMechanics.TwoQubit.length_sq`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.length_sq (a : PhyslibQuantumMechanics.TwoQubit.Axis) :
  ‖a‖ ^ 2 = a.ofLp 0 ^ 2 + a.ofLp 1 ^ 2 + a.ofLp 2 ^ 2
```

### `PhyslibQuantumMechanics.TwoQubit.pauli`

The Pauli observable is linear in the axis even off the sphere.

```lean
def PhyslibQuantumMechanics.TwoQubit.pauli :
  PhyslibQuantumMechanics.TwoQubit.Axis →ₗ[ℝ] PhyslibQuantumMechanics.TwoQubit.Q
```

Definition:

```lean
def pauli : Axis →ₗ[ℝ] Q where
  toFun a := SpinHalf.axisMatrix (a 0) (a 1) (a 2)
  map_add' a b := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [SpinHalf.axisMatrix] <;> ring
  map_smul' r a := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [SpinHalf.axisMatrix, Complex.real_smul] <;> ring
```

### `PhyslibQuantumMechanics.TwoQubit.pauli_apply`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.pauli_apply (a : PhyslibQuantumMechanics.TwoQubit.Axis) :
  PhyslibQuantumMechanics.TwoQubit.pauli a =
    PhyslibQuantumMechanics.SpinHalf.axisMatrix (a.ofLp 0) (a.ofLp 1) (a.ofLp 2)
```

### `PhyslibQuantumMechanics.TwoQubit.pauli_star`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.pauli_star (a : PhyslibQuantumMechanics.TwoQubit.Axis) :
  Matrix.conjTranspose (PhyslibQuantumMechanics.TwoQubit.pauli a) =
    PhyslibQuantumMechanics.TwoQubit.pauli a
```

### `PhyslibQuantumMechanics.TwoQubit.pauli_trace`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.pauli_trace (a : PhyslibQuantumMechanics.TwoQubit.Axis) :
  Matrix.trace (PhyslibQuantumMechanics.TwoQubit.pauli a) = 0
```

### `PhyslibQuantumMechanics.TwoQubit.pauli_det`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.pauli_det (a : PhyslibQuantumMechanics.TwoQubit.Axis) :
  Matrix.det (PhyslibQuantumMechanics.TwoQubit.pauli a) = -↑(‖a‖ ^ 2)
```

### `PhyslibQuantumMechanics.TwoQubit.pauli_square`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.pauli_square {a : PhyslibQuantumMechanics.TwoQubit.Axis}
  (ha : ‖a‖ = 1) :
  PhyslibQuantumMechanics.TwoQubit.pauli a * PhyslibQuantumMechanics.TwoQubit.pauli a = 1
```

Hypotheses:

- `ha : ‖a‖ = 1`

### `PhyslibQuantumMechanics.TwoQubit.sign`

Bit false denotes the +1 eigenspace.

```lean
def PhyslibQuantumMechanics.TwoQubit.sign (s : Bool) : ℝ
```

Definition:

```lean
def sign (s : Bool) : ℝ := if s then -1 else 1
```

### `PhyslibQuantumMechanics.TwoQubit.projector`

```lean
def PhyslibQuantumMechanics.TwoQubit.projector (a : PhyslibQuantumMechanics.TwoQubit.Axis) (s : Bool) :
  PhyslibQuantumMechanics.TwoQubit.Q
```

Definition:

```lean
def projector (a : Axis) (s : Bool) : Q := (1/2 : ℝ) • (1 + sign s • pauli a)
```

### `PhyslibQuantumMechanics.TwoQubit.projector_star`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.projector_star (a : PhyslibQuantumMechanics.TwoQubit.Axis)
  (s : Bool) :
  Matrix.conjTranspose (PhyslibQuantumMechanics.TwoQubit.projector a s) =
    PhyslibQuantumMechanics.TwoQubit.projector a s
```

### `PhyslibQuantumMechanics.TwoQubit.projector_square`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.projector_square {a : PhyslibQuantumMechanics.TwoQubit.Axis}
  (ha : ‖a‖ = 1) (s : Bool) :
  PhyslibQuantumMechanics.TwoQubit.projector a s * PhyslibQuantumMechanics.TwoQubit.projector a s =
    PhyslibQuantumMechanics.TwoQubit.projector a s
```

Hypotheses:

- `ha : ‖a‖ = 1`

### `PhyslibQuantumMechanics.TwoQubit.expect`

Real part of the expectation of a product operator.

```lean
def PhyslibQuantumMechanics.TwoQubit.expect (D : PhyslibQuantumMechanics.TwoQubit.State)
  (A B : PhyslibQuantumMechanics.TwoQubit.Q) : ℝ
```

Definition:

```lean
def expect (D : State) (A B : Q) : ℝ := (D.ρ * (A ⊗ₖ B)).trace.re
```

### `PhyslibQuantumMechanics.TwoQubit.expect_add_left`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.expect_add_left (D : PhyslibQuantumMechanics.TwoQubit.State)
  (A B C : PhyslibQuantumMechanics.TwoQubit.Q) :
  PhyslibQuantumMechanics.TwoQubit.expect D (A + B) C =
    PhyslibQuantumMechanics.TwoQubit.expect D A C + PhyslibQuantumMechanics.TwoQubit.expect D B C
```

### `PhyslibQuantumMechanics.TwoQubit.expect_add_right`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.expect_add_right (D : PhyslibQuantumMechanics.TwoQubit.State)
  (A B C : PhyslibQuantumMechanics.TwoQubit.Q) :
  PhyslibQuantumMechanics.TwoQubit.expect D A (B + C) =
    PhyslibQuantumMechanics.TwoQubit.expect D A B + PhyslibQuantumMechanics.TwoQubit.expect D A C
```

### `PhyslibQuantumMechanics.TwoQubit.expect_smul_left`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.expect_smul_left (D : PhyslibQuantumMechanics.TwoQubit.State)
  (r : ℝ) (A B : PhyslibQuantumMechanics.TwoQubit.Q) :
  PhyslibQuantumMechanics.TwoQubit.expect D (r • A) B =
    r * PhyslibQuantumMechanics.TwoQubit.expect D A B
```

### `PhyslibQuantumMechanics.TwoQubit.expect_smul_right`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.expect_smul_right (D : PhyslibQuantumMechanics.TwoQubit.State)
  (r : ℝ) (A B : PhyslibQuantumMechanics.TwoQubit.Q) :
  PhyslibQuantumMechanics.TwoQubit.expect D A (r • B) =
    r * PhyslibQuantumMechanics.TwoQubit.expect D A B
```

### `PhyslibQuantumMechanics.TwoQubit.expect_one`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.expect_one (D : PhyslibQuantumMechanics.TwoQubit.State) :
  PhyslibQuantumMechanics.TwoQubit.expect D 1 1 = 1
```

### `PhyslibQuantumMechanics.TwoQubit.weighted`

Alice's three spin averages weighted by a given Bob observable.

```lean
def PhyslibQuantumMechanics.TwoQubit.weighted (D : PhyslibQuantumMechanics.TwoQubit.State)
  (B : PhyslibQuantumMechanics.TwoQubit.Q) : PhyslibQuantumMechanics.TwoQubit.Axis
```

Definition:

```lean
def weighted (D : State) (B : Q) : Axis :=
  vector {
    toFun := fun a => expect D (pauli a) B
    map_add' := by simp [expect_add_left]
    map_smul' := by simp [expect_smul_left] }
```

### `PhyslibQuantumMechanics.TwoQubit.dot_weighted`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.dot_weighted (D : PhyslibQuantumMechanics.TwoQubit.State)
  (a : PhyslibQuantumMechanics.TwoQubit.Axis) (B : PhyslibQuantumMechanics.TwoQubit.Q) :
  inner ℝ a (PhyslibQuantumMechanics.TwoQubit.weighted D B) =
    PhyslibQuantumMechanics.TwoQubit.expect D (PhyslibQuantumMechanics.TwoQubit.pauli a) B
```

### `PhyslibQuantumMechanics.TwoQubit.tensor`

Correlation tensor with the Bob index in the column.

```lean
def PhyslibQuantumMechanics.TwoQubit.tensor (D : PhyslibQuantumMechanics.TwoQubit.State) :
  PhyslibQuantumMechanics.TwoQubit.Tensor
```

Definition:

```lean
def tensor (D : State) : Tensor where
  toFun b := weighted D (pauli b)
  map_add' b d := by
    apply ext_inner_left ℝ
    intro a
    rw [inner_add_right, dot_weighted, dot_weighted, dot_weighted, map_add, expect_add_right]
  map_smul' r b := by
    apply ext_inner_left ℝ
    intro a
    simp [real_inner_smul_right, dot_weighted, expect_smul_right]
```

### `PhyslibQuantumMechanics.TwoQubit.dot_tensor`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.dot_tensor (D : PhyslibQuantumMechanics.TwoQubit.State)
  (a b : PhyslibQuantumMechanics.TwoQubit.Axis) :
  inner ℝ a ((PhyslibQuantumMechanics.TwoQubit.tensor D) b) =
    PhyslibQuantumMechanics.TwoQubit.expect D (PhyslibQuantumMechanics.TwoQubit.pauli a)
      (PhyslibQuantumMechanics.TwoQubit.pauli b)
```

### `PhyslibQuantumMechanics.TwoQubit.alice`

```lean
def PhyslibQuantumMechanics.TwoQubit.alice (D : PhyslibQuantumMechanics.TwoQubit.State) :
  PhyslibQuantumMechanics.TwoQubit.Axis
```

Definition:

```lean
def alice (D : State) : Axis := weighted D 1
```

### `PhyslibQuantumMechanics.TwoQubit.bob`

```lean
def PhyslibQuantumMechanics.TwoQubit.bob (D : PhyslibQuantumMechanics.TwoQubit.State) :
  PhyslibQuantumMechanics.TwoQubit.Axis
```

Definition:

```lean
def bob (D : State) : Axis :=
  vector {
    toFun := fun b => expect D 1 (pauli b)
    map_add' := by simp [expect_add_right]
    map_smul' := by simp [expect_smul_right] }
```

### `PhyslibQuantumMechanics.TwoQubit.dot_bob`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.dot_bob (D : PhyslibQuantumMechanics.TwoQubit.State)
  (b : PhyslibQuantumMechanics.TwoQubit.Axis) :
  inner ℝ b (PhyslibQuantumMechanics.TwoQubit.bob D) =
    PhyslibQuantumMechanics.TwoQubit.expect D 1 (PhyslibQuantumMechanics.TwoQubit.pauli b)
```

### `PhyslibQuantumMechanics.TwoQubit.prob`

The Born probability for the pair of projectors.

```lean
def PhyslibQuantumMechanics.TwoQubit.prob (D : PhyslibQuantumMechanics.TwoQubit.State)
  (a b : PhyslibQuantumMechanics.TwoQubit.Axis) (s t : Bool) : ℝ
```

Definition:

```lean
def prob (D : State) (a b : Axis) (s t : Bool) : ℝ :=
  expect D (projector a s) (projector b t)
```

### `PhyslibQuantumMechanics.TwoQubit.born`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.born (D : PhyslibQuantumMechanics.TwoQubit.State)
  (a b : PhyslibQuantumMechanics.TwoQubit.Axis) (s t : Bool) :
  PhyslibQuantumMechanics.TwoQubit.prob D a b s t =
    (1 +
            PhyslibQuantumMechanics.TwoQubit.sign s *
              inner ℝ a (PhyslibQuantumMechanics.TwoQubit.alice D) +
          PhyslibQuantumMechanics.TwoQubit.sign t *
            inner ℝ b (PhyslibQuantumMechanics.TwoQubit.bob D) +
        PhyslibQuantumMechanics.TwoQubit.sign s * PhyslibQuantumMechanics.TwoQubit.sign t *
          inner ℝ a ((PhyslibQuantumMechanics.TwoQubit.tensor D) b)) /
      4
```

### `PhyslibQuantumMechanics.TwoQubit.prob_nonneg`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.prob_nonneg (D : PhyslibQuantumMechanics.TwoQubit.State)
  {a b : PhyslibQuantumMechanics.TwoQubit.Axis} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (s t : Bool) :
  0 ≤ PhyslibQuantumMechanics.TwoQubit.prob D a b s t
```

Hypotheses:

- `ha : ‖a‖ = 1`
- `hb : ‖b‖ = 1`

### `PhyslibQuantumMechanics.TwoQubit.marginal_left`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.marginal_left (D : PhyslibQuantumMechanics.TwoQubit.State)
  (a b : PhyslibQuantumMechanics.TwoQubit.Axis) (s : Bool) :
  ∑ t, PhyslibQuantumMechanics.TwoQubit.prob D a b s t =
    (1 +
        PhyslibQuantumMechanics.TwoQubit.sign s *
          inner ℝ a (PhyslibQuantumMechanics.TwoQubit.alice D)) /
      2
```

### `PhyslibQuantumMechanics.TwoQubit.marginal_right`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.marginal_right (D : PhyslibQuantumMechanics.TwoQubit.State)
  (a b : PhyslibQuantumMechanics.TwoQubit.Axis) (t : Bool) :
  ∑ s, PhyslibQuantumMechanics.TwoQubit.prob D a b s t =
    (1 +
        PhyslibQuantumMechanics.TwoQubit.sign t *
          inner ℝ b (PhyslibQuantumMechanics.TwoQubit.bob D)) /
      2
```

### `PhyslibQuantumMechanics.TwoQubit.table`

```lean
def PhyslibQuantumMechanics.TwoQubit.table (D : PhyslibQuantumMechanics.TwoQubit.State)
  (A B : Bool → PhyslibQuantumMechanics.TwoQubit.Axis) : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def table (D : State) (A B : Bool → Axis) : Fine.Table := fun x y => prob D (A x) (B y)
```

### `PhyslibQuantumMechanics.TwoQubit.valid`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.valid (D : PhyslibQuantumMechanics.TwoQubit.State)
  {A B : Bool → PhyslibQuantumMechanics.TwoQubit.Axis} (ha : ∀ (x : Bool), ‖A x‖ = 1)
  (hb : ∀ (y : Bool), ‖B y‖ = 1) :
  PhyslibQuantumMechanics.Fine.Valid (PhyslibQuantumMechanics.TwoQubit.table D A B)
```

Hypotheses:

- `ha : ∀ (x : Bool), ‖A x‖ = 1`
- `hb : ∀ (y : Bool), ‖B y‖ = 1`

### `PhyslibQuantumMechanics.TwoQubit.noSignalling`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.noSignalling (D : PhyslibQuantumMechanics.TwoQubit.State)
  (A B : Bool → PhyslibQuantumMechanics.TwoQubit.Axis) :
  PhyslibQuantumMechanics.Fine.NoSignalling (PhyslibQuantumMechanics.TwoQubit.table D A B)
```

### `PhyslibQuantumMechanics.TwoQubit.corr`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.corr (D : PhyslibQuantumMechanics.TwoQubit.State)
  (A B : Bool → PhyslibQuantumMechanics.TwoQubit.Axis) (x y : Bool) :
  PhyslibQuantumMechanics.Fine.corr (PhyslibQuantumMechanics.TwoQubit.table D A B) x y =
    inner ℝ (A x) ((PhyslibQuantumMechanics.TwoQubit.tensor D) (B y))
```

### `PhyslibQuantumMechanics.TwoQubit.table_score`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.table_score (D : PhyslibQuantumMechanics.TwoQubit.State)
  (A B : Bool → PhyslibQuantumMechanics.TwoQubit.Axis) :
  PhyslibQuantumMechanics.Fine.score (PhyslibQuantumMechanics.TwoQubit.table D A B) false false =
    PhyslibQuantumMechanics.TwoQubit.score (PhyslibQuantumMechanics.TwoQubit.tensor D) (A false)
      (A true) (B false) (B true)
```
