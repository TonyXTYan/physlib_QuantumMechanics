# Two sums of squares for CHSH rigidity

Module `PhyslibQuantumMechanics.Nonlocality.RigidityDeficit`, source [`PhyslibQuantumMechanics/Nonlocality/RigidityDeficit.lean`](../../../PhyslibQuantumMechanics/Nonlocality/RigidityDeficit.lean).

Small deficit from the *positive* bound controls two different errors on the
given state. The first compares Alice's observables with the sum and difference
of Bob's. The second measures the failure of anticommutation within each arm.
Both vanish at saturation. The estimates are state dependent throughout.

We work with commuting arms on any complex inner product space. A binary
projective observable is a linear isometry squaring to the identity. On a
Hilbert space every self-adjoint involution has this form. The score is the
real part of the CHSH expectation in the convention of `CHSH.chsh`.

### `PhyslibQuantumMechanics.CHSH.Rigidity.Arm`

Two binary observables at one station, in order of their settings.

```lean
structure PhyslibQuantumMechanics.CHSH.Rigidity.Arm.{u_2} (E : Type u_2) [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] : Type u_2
```

Definition:

```lean
structure Arm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  /-- Observable at setting zero. -/
  first : E →ₗᵢ[ℂ] E
  /-- Observable at setting one. -/
  second : E →ₗᵢ[ℂ] E
  /-- The first reflection squares to the identity. -/
  first_sq : ∀ u, first (first u) = u
  /-- The second reflection squares to the identity. -/
  second_sq : ∀ u, second (second u) = u
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.Test`

A choice of two settings per arm. All operators from opposite arms commute.

```lean
structure PhyslibQuantumMechanics.CHSH.Rigidity.Test.{u_2} (E : Type u_2) [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] : Type u_2
```

Definition:

```lean
structure Test (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  /-- Alice’s station. -/
  a : Arm E
  /-- Bob’s station. -/
  b : Arm E
  /-- Commutation at settings 00. -/
  ff : ∀ u, a.first (b.first u) = b.first (a.first u)
  /-- Commutation at settings 01. -/
  fs : ∀ u, a.first (b.second u) = b.second (a.first u)
  /-- Commutation at settings 10. -/
  sf : ∀ u, a.second (b.first u) = b.first (a.second u)
  /-- Commutation at settings 11. -/
  ss : ∀ u, a.second (b.second u) = b.second (a.second u)
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.Test.ofObservables`

Use precisely the operator hypotheses of `CHSH.norm_inner_chsh_le`.

```lean
def PhyslibQuantumMechanics.CHSH.Rigidity.Test.ofObservables.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {A₀ A₁ B₀ B₁ : E →L[ℂ] E} (sA₀ : IsSelfAdjoint A₀)
  (sA₁ : IsSelfAdjoint A₁) (sB₀ : IsSelfAdjoint B₀) (sB₁ : IsSelfAdjoint B₁) (hA₀ : A₀ * A₀ = 1)
  (hA₁ : A₁ * A₁ = 1) (hB₀ : B₀ * B₀ = 1) (hB₁ : B₁ * B₁ = 1) (h₀₀ : Commute A₀ B₀)
  (h₀₁ : Commute A₀ B₁) (h₁₀ : Commute A₁ B₀) (h₁₁ : Commute A₁ B₁) :
  PhyslibQuantumMechanics.CHSH.Rigidity.Test E
```

Definition:

```lean
def Test.ofObservables {A₀ A₁ B₀ B₁ : E →L[ℂ] E}
    (sA₀ : IsSelfAdjoint A₀) (sA₁ : IsSelfAdjoint A₁)
    (sB₀ : IsSelfAdjoint B₀) (sB₁ : IsSelfAdjoint B₁)
    (hA₀ : A₀ * A₀ = 1) (hA₁ : A₁ * A₁ = 1)
    (hB₀ : B₀ * B₀ = 1) (hB₁ : B₁ * B₁ = 1)
    (h₀₀ : Commute A₀ B₀) (h₀₁ : Commute A₀ B₁)
    (h₁₀ : Commute A₁ B₀) (h₁₁ : Commute A₁ B₁) : Test E where
  a := ⟨reflection A₀ sA₀ hA₀, reflection A₁ sA₁ hA₁,
    fun u => DFunLike.congr_fun hA₀ u, fun u => DFunLike.congr_fun hA₁ u⟩
  b := ⟨reflection B₀ sB₀ hB₀, reflection B₁ sB₁ hB₁,
    fun u => DFunLike.congr_fun hB₀ u, fun u => DFunLike.congr_fun hB₁ u⟩
  ff u := DFunLike.congr_fun h₀₀.eq u
  fs u := DFunLike.congr_fun h₀₁.eq u
  sf u := DFunLike.congr_fun h₁₀.eq u
  ss u := DFunLike.congr_fun h₁₁.eq u
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.Arm.anti`

Anticommutator evaluated on the supplied vector.

```lean
def PhyslibQuantumMechanics.CHSH.Rigidity.Arm.anti.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (D : PhyslibQuantumMechanics.CHSH.Rigidity.Arm E) (u : E) : E
```

Definition:

```lean
def Arm.anti (D : Arm E) (u : E) : E := D.first (D.second u) + D.second (D.first u)
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.Test.C`

The CHSH operator acting on the input.

```lean
def PhyslibQuantumMechanics.CHSH.Rigidity.Test.C.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (D : PhyslibQuantumMechanics.CHSH.Rigidity.Test E) (u : E) : E
```

Definition:

```lean
def C (u : E) : E :=
  chsh D.a.first.toLinearMap D.a.second.toLinearMap
    D.b.first.toLinearMap D.b.second.toLinearMap u
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.Test.score`

Signed CHSH expectation. The vector should have unit norm for the usual score.

```lean
def PhyslibQuantumMechanics.CHSH.Rigidity.Test.score.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (D : PhyslibQuantumMechanics.CHSH.Rigidity.Test E) (u : E) : ℝ
```

Definition:

```lean
def score (u : E) : ℝ := (⟪u, D.C u⟫_ℂ).re
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.Test.C_apply`

Expand the CHSH operator as a signed sum of four products.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.Test.C_apply.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (D : PhyslibQuantumMechanics.CHSH.Rigidity.Test E) (u : E) :
  D.C u =
    D.a.first (D.b.first u) + D.a.first (D.b.second u) + D.a.second (D.b.first u) -
      D.a.second (D.b.second u)
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.Test.alignment`

The two alignment errors account for the entire deficit from the upper bound.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.Test.alignment.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (D : PhyslibQuantumMechanics.CHSH.Rigidity.Test E) (u : E) :
  ‖D.a.first u - PhyslibQuantumMechanics.CHSH.s • (D.b.first u + D.b.second u)‖ ^ 2 +
      ‖D.a.second u - PhyslibQuantumMechanics.CHSH.s • (D.b.first u - D.b.second u)‖ ^ 2 =
    √2 * (2 * √2 * ‖u‖ ^ 2 - D.score u)
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.Test.anti_identity`

Both anticommutators are small *on the state*. The other two nonnegative
terms measure the mismatch of commutators and the eigenvector residual.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.Test.anti_identity.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (D : PhyslibQuantumMechanics.CHSH.Rigidity.Test E) (u : E) :
  ‖D.a.anti u‖ ^ 2 + ‖D.b.anti u‖ ^ 2 +
        ‖D.a.first (D.a.second u) - D.a.second (D.a.first u) -
              (D.b.first (D.b.second u) - D.b.second (D.b.first u))‖ ^
          2 +
      2 * ‖D.C u - (2 * √2) • u‖ ^ 2 =
    8 * (√2 * (2 * √2 * ‖u‖ ^ 2 - D.score u))
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.Test.anti_bound`

State-dependent anticommutation at near-maximal violation.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.Test.anti_bound.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (D : PhyslibQuantumMechanics.CHSH.Rigidity.Test E) (u : E) :
  ‖D.a.anti u‖ ^ 2 + ‖D.b.anti u‖ ^ 2 ≤ 8 * (√2 * (2 * √2 * ‖u‖ ^ 2 - D.score u))
```
