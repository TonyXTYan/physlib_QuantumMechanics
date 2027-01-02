# Quantum upper bounds and their three-qubit realisation

Module `PhyslibQuantumMechanics.Nonlocality.MultipartiteQuantum`, source [`PhyslibQuantumMechanics/Nonlocality/MultipartiteQuantum.lean`](../../../PhyslibQuantumMechanics/Nonlocality/MultipartiteQuantum.lean).

For three stations with binary projective observables on a common complex
Hilbert space, require commutation across sites. The Mermin expectation is
bounded by four. The Svetlichny operator splits into two CHSH operators,
each bounded by Tsirelson's theorem, for a total bound of 4√2.

The equatorial GHZ experiment realises its Born correlations in this
operator model on an eight-dimensional space. No finite-dimensional
assumption is needed for the upper bounds.

### `PhyslibQuantumMechanics.Multipartite.Realises`

Three commuting sites with a common pure state. The two observables
at one site need not commute.

```lean
structure PhyslibQuantumMechanics.Multipartite.Realises.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (E : PhyslibQuantumMechanics.Multipartite.Corr)
  (A B C : Bool → H →L[ℂ] H) (ψ : H) : Prop
```

Definition:

```lean
structure Realises (E : Corr) (A B C : Bool → H →L[ℂ] H) (ψ : H) : Prop where
  /-- The state has unit norm. -/
  unit : ‖ψ‖ = 1
  /-- Alice measures self-adjoint involutions. -/
  alice : ∀ x, IsSelfAdjoint (A x) ∧ A x * A x = 1
  /-- Bob measures self-adjoint involutions. -/
  bob : ∀ y, IsSelfAdjoint (B y) ∧ B y * B y = 1
  /-- Charlie measures self-adjoint involutions. -/
  charlie : ∀ z, IsSelfAdjoint (C z) ∧ C z * C z = 1
  /-- Alice's and Bob's measurements commute. -/
  ab : ∀ x y, Commute (A x) (B y)
  /-- Alice's and Charlie's measurements commute. -/
  ac : ∀ x z, Commute (A x) (C z)
  /-- Bob's and Charlie's measurements commute. -/
  bc : ∀ y z, Commute (B y) (C z)
  /-- The observables reproduce every triple product. -/
  value : ∀ x y z, inner ℂ ψ ((A x * (B y * C z)) ψ) = (E x y z : ℂ)
```

### `PhyslibQuantumMechanics.Multipartite.Realises.bounded`

The product of the three observables has expectation of magnitude at most one.

```lean
theorem PhyslibQuantumMechanics.Multipartite.Realises.bounded.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {E : PhyslibQuantumMechanics.Multipartite.Corr}
  {A B C : Bool → H →L[ℂ] H} {ψ : H} (h : PhyslibQuantumMechanics.Multipartite.Realises E A B C ψ)
  (x y z : Bool) : |E x y z| ≤ 1
```

Hypotheses:

- `[CompleteSpace H]`
- `h : PhyslibQuantumMechanics.Multipartite.Realises E A B C ψ`

### `PhyslibQuantumMechanics.Multipartite.quantum_mermin`

Quantum Mermin ceiling. The four correlations can all have unit magnitude.

```lean
theorem PhyslibQuantumMechanics.Multipartite.quantum_mermin.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {E : PhyslibQuantumMechanics.Multipartite.Corr}
  {A B C : Bool → H →L[ℂ] H} {ψ : H} (h : PhyslibQuantumMechanics.Multipartite.Realises E A B C ψ) :
  |PhyslibQuantumMechanics.Multipartite.mermin E| ≤ 4
```

Hypotheses:

- `[CompleteSpace H]`
- `h : PhyslibQuantumMechanics.Multipartite.Realises E A B C ψ`

### `PhyslibQuantumMechanics.Multipartite.quantum_svetlichny`

Svetlichny's quantum ceiling from two commuting-operator CHSH bounds.

```lean
theorem PhyslibQuantumMechanics.Multipartite.quantum_svetlichny.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {E : PhyslibQuantumMechanics.Multipartite.Corr}
  {A B C : Bool → H →L[ℂ] H} {ψ : H} (h : PhyslibQuantumMechanics.Multipartite.Realises E A B C ψ) :
  |PhyslibQuantumMechanics.Multipartite.svetlichny E| ≤ 4 * √2
```

Hypotheses:

- `[CompleteSpace H]`
- `h : PhyslibQuantumMechanics.Multipartite.Realises E A B C ψ`

## The three-qubit example as a commuting operator model

### `PhyslibQuantumMechanics.Multipartite.Three`

Three complex qubits with their usual Hilbert norm.

```lean
abbrev PhyslibQuantumMechanics.Multipartite.Three : Type
```

Definition:

```lean
abbrev Three := EuclideanSpace ℂ (Bool × Bool × Bool)
```

### `PhyslibQuantumMechanics.Multipartite.tensor`

Tensor the three local matrices and act on the eight-dimensional space.

```lean
def PhyslibQuantumMechanics.Multipartite.tensor (U V W : Matrix Bool Bool ℂ) :
  PhyslibQuantumMechanics.Multipartite.Three →L[ℂ] PhyslibQuantumMechanics.Multipartite.Three
```

Definition:

```lean
def tensor (U V W : Matrix Bool Bool ℂ) : Three →L[ℂ] Three :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bool × Bool × Bool) (U ⊗ₖ (V ⊗ₖ W))
```

### `PhyslibQuantumMechanics.Multipartite.vector`

The GHZ vector in the tensor-product space.

```lean
def PhyslibQuantumMechanics.Multipartite.vector : PhyslibQuantumMechanics.Multipartite.Three
```

Definition:

```lean
def vector : Three := WithLp.toLp 2 ghz
```

### `PhyslibQuantumMechanics.Multipartite.vector_unit`

The component normalisation is also unit Hilbert norm.

```lean
theorem PhyslibQuantumMechanics.Multipartite.vector_unit : ‖PhyslibQuantumMechanics.Multipartite.vector‖ = 1
```

### `PhyslibQuantumMechanics.Multipartite.tensor_expectation`

Each spin interchanges the two basis vectors with opposite phases.
Their product gives the same triple fringe as the joint probability table.

```lean
theorem PhyslibQuantumMechanics.Multipartite.tensor_expectation (α β γ : ℝ) :
  inner ℂ PhyslibQuantumMechanics.Multipartite.vector
      ((PhyslibQuantumMechanics.Multipartite.tensor (PhyslibQuantumMechanics.Multipartite.spin α)
          (PhyslibQuantumMechanics.Multipartite.spin β)
          (PhyslibQuantumMechanics.Multipartite.spin γ))
        PhyslibQuantumMechanics.Multipartite.vector) =
    ↑(Real.cos (α + β + γ))
```

### `PhyslibQuantumMechanics.Multipartite.alice`

Alice's X and Y on the first factor.

```lean
def PhyslibQuantumMechanics.Multipartite.alice (x : Bool) :
  PhyslibQuantumMechanics.Multipartite.Three →L[ℂ] PhyslibQuantumMechanics.Multipartite.Three
```

Definition:

```lean
def alice (x : Bool) : Three →L[ℂ] Three := tensor (spin (turn x)) 1 1
```

### `PhyslibQuantumMechanics.Multipartite.bob`

Bob's X and Y on the middle factor.

```lean
def PhyslibQuantumMechanics.Multipartite.bob (y : Bool) :
  PhyslibQuantumMechanics.Multipartite.Three →L[ℂ] PhyslibQuantumMechanics.Multipartite.Three
```

Definition:

```lean
def bob (y : Bool) : Three →L[ℂ] Three := tensor 1 (spin (turn y)) 1
```

### `PhyslibQuantumMechanics.Multipartite.charlie`

Charlie's two quadratures at an adjustable offset.

```lean
def PhyslibQuantumMechanics.Multipartite.charlie (φ : ℝ) (z : Bool) :
  PhyslibQuantumMechanics.Multipartite.Three →L[ℂ] PhyslibQuantumMechanics.Multipartite.Three
```

Definition:

```lean
def charlie (φ : ℝ) (z : Bool) : Three →L[ℂ] Three := tensor 1 1 (spin (φ + turn z))
```

### `PhyslibQuantumMechanics.Multipartite.ghz_realises`

The pure GHZ experiment realises the stated correlations in exactly
the operator model used for both quantum bounds.

```lean
theorem PhyslibQuantumMechanics.Multipartite.ghz_realises (φ : ℝ) :
  PhyslibQuantumMechanics.Multipartite.Realises
    (PhyslibQuantumMechanics.Multipartite.corr
      (PhyslibQuantumMechanics.Multipartite.experiment 1 φ))
    PhyslibQuantumMechanics.Multipartite.alice PhyslibQuantumMechanics.Multipartite.bob
    (PhyslibQuantumMechanics.Multipartite.charlie φ) PhyslibQuantumMechanics.Multipartite.vector
```
