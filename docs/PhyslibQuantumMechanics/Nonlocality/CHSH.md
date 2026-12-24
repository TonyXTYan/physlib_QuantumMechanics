# The CHSH inequality and Tsirelson's bound

Module `PhyslibQuantumMechanics.Nonlocality.CHSH`, source [`PhyslibQuantumMechanics/Nonlocality/CHSH.lean`](../../../PhyslibQuantumMechanics/Nonlocality/CHSH.lean).

## Overview

Alice measures one of two `±1`-valued observables `A₀, A₁`, Bob one of `B₀, B₁`. The CHSH
combination is

  `C = A₀ B₀ + A₀ B₁ + A₁ B₀ - A₁ B₁`.

* **Local hidden variables.** If every outcome is a pre-assigned number in `[-1, 1]` (a function of
  a hidden variable `ω`, averaged over any probability measure), then `|⟨C⟩| ≤ 2`.
* **Quantum mechanics.** If the observables are self-adjoint involutions in a C⋆-algebra and Alice's
  commute with Bob's, then `C² = 4 - [A₀, A₁] [B₀, B₁]`, hence `‖C‖ ≤ 2√2` (Tsirelson), and so
  `|⟨ψ, C ψ⟩| ≤ 2√2` for every unit vector `ψ` of a Hilbert space.
* **The bound is attained.** With `A₀ = σ_z`, `A₁ = σ_x`, `B₀ = (σ_z + σ_x)/√2`,
  `B₁ = (σ_z - σ_x)/√2` on two qubits and the Bell state `(|00⟩ + |11⟩)/√2`, the expectation is
  exactly `2√2`.

## Hypotheses

The quantum statements need only the algebraic relations above (`Aᵢ² = 1`, `Bⱼ² = 1`,
`[Aᵢ, Bⱼ] = 0`, self-adjointness); no tensor-product structure is assumed. The local bound allows
indeterministic outcomes in `[-1, 1]`.

## A. The CHSH operator in any ring

### `PhyslibQuantumMechanics.CHSH.chsh`

The CHSH combination `A₀ B₀ + A₀ B₁ + A₁ B₀ - A₁ B₁`.

```lean
def PhyslibQuantumMechanics.CHSH.chsh.{u_1} {R : Type u_1} [Ring R] (A₀ A₁ B₀ B₁ : R) : R
```

Definition:

```lean
def chsh (A₀ A₁ B₀ B₁ : R) : R := A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁
```

### `PhyslibQuantumMechanics.CHSH.chsh_mul_self`

The square of the CHSH operator: `C² = 4 - [A₀, A₁] [B₀, B₁]`, whenever all four observables
square to one and Alice's observables commute with Bob's.

```lean
theorem PhyslibQuantumMechanics.CHSH.chsh_mul_self.{u_1} {R : Type u_1} [Ring R] {A₀ A₁ B₀ B₁ : R}
  (hA₀ : A₀ * A₀ = 1) (hA₁ : A₁ * A₁ = 1) (hB₀ : B₀ * B₀ = 1) (hB₁ : B₁ * B₁ = 1)
  (h₀₀ : Commute A₀ B₀) (h₀₁ : Commute A₀ B₁) (h₁₀ : Commute A₁ B₀) (h₁₁ : Commute A₁ B₁) :
  PhyslibQuantumMechanics.CHSH.chsh A₀ A₁ B₀ B₁ * PhyslibQuantumMechanics.CHSH.chsh A₀ A₁ B₀ B₁ =
    4 - (A₀ * A₁ - A₁ * A₀) * (B₀ * B₁ - B₁ * B₀)
```

Hypotheses:

- `hA₀ : A₀ * A₀ = 1`
- `hA₁ : A₁ * A₁ = 1`
- `hB₀ : B₀ * B₀ = 1`
- `hB₁ : B₁ * B₁ = 1`
- `h₀₀ : Commute A₀ B₀`
- `h₀₁ : Commute A₀ B₁`
- `h₁₀ : Commute A₁ B₀`
- `h₁₁ : Commute A₁ B₁`

## B. Local hidden variables: `|⟨C⟩| ≤ 2`

### `PhyslibQuantumMechanics.CHSH.abs_chsh_le_two`

For outcomes in `[-1, 1]`, every single run satisfies `|C| ≤ 2`.

```lean
theorem PhyslibQuantumMechanics.CHSH.abs_chsh_le_two {a₀ a₁ b₀ b₁ : ℝ} (ha₀ : |a₀| ≤ 1) (ha₁ : |a₁| ≤ 1)
  (hb₀ : |b₀| ≤ 1) (hb₁ : |b₁| ≤ 1) : |PhyslibQuantumMechanics.CHSH.chsh a₀ a₁ b₀ b₁| ≤ 2
```

Hypotheses:

- `ha₀ : |a₀| ≤ 1`
- `ha₁ : |a₁| ≤ 1`
- `hb₀ : |b₀| ≤ 1`
- `hb₁ : |b₁| ≤ 1`

### `PhyslibQuantumMechanics.CHSH.abs_chsh_correlations_le_two`

**The CHSH inequality.** In any local hidden-variable model (outcomes `aᵢ ω, bⱼ ω ∈ [-1, 1]`
fixed by a hidden variable `ω` distributed by a probability measure `μ`), the four correlations
satisfy `|E₀₀ + E₀₁ + E₁₀ - E₁₁| ≤ 2`.

```lean
theorem PhyslibQuantumMechanics.CHSH.abs_chsh_correlations_le_two.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] {a₀ a₁ b₀ b₁ : Ω → ℝ}
  (ma₀ : MeasureTheory.AEStronglyMeasurable a₀ μ) (ma₁ : MeasureTheory.AEStronglyMeasurable a₁ μ)
  (mb₀ : MeasureTheory.AEStronglyMeasurable b₀ μ) (mb₁ : MeasureTheory.AEStronglyMeasurable b₁ μ)
  (ha₀ : ∀ (ω : Ω), |a₀ ω| ≤ 1) (ha₁ : ∀ (ω : Ω), |a₁ ω| ≤ 1) (hb₀ : ∀ (ω : Ω), |b₀ ω| ≤ 1)
  (hb₁ : ∀ (ω : Ω), |b₁ ω| ≤ 1) :
  |∫ (ω : Ω), a₀ ω * b₀ ω ∂μ + ∫ (ω : Ω), a₀ ω * b₁ ω ∂μ + ∫ (ω : Ω), a₁ ω * b₀ ω ∂μ -
        ∫ (ω : Ω), a₁ ω * b₁ ω ∂μ| ≤
    2
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `ma₀ : MeasureTheory.AEStronglyMeasurable a₀ μ`
- `ma₁ : MeasureTheory.AEStronglyMeasurable a₁ μ`
- `mb₀ : MeasureTheory.AEStronglyMeasurable b₀ μ`
- `mb₁ : MeasureTheory.AEStronglyMeasurable b₁ μ`
- `ha₀ : ∀ (ω : Ω), |a₀ ω| ≤ 1`
- `ha₁ : ∀ (ω : Ω), |a₁ ω| ≤ 1`
- `hb₀ : ∀ (ω : Ω), |b₀ ω| ≤ 1`
- `hb₁ : ∀ (ω : Ω), |b₁ ω| ≤ 1`

## C. Quantum mechanics: Tsirelson's bound `‖C‖ ≤ 2√2`

### `PhyslibQuantumMechanics.CHSH.norm_one_le_one`

```lean
theorem PhyslibQuantumMechanics.CHSH.norm_one_le_one.{u_1} {A : Type u_1} [NormedRing A] [StarRing A]
  [CStarRing A] : ‖1‖ ≤ 1
```

Hypotheses:

- `[CStarRing A]`

### `PhyslibQuantumMechanics.CHSH.norm_le_one_of_involution`

A self-adjoint involution (a `±1`-valued observable) has norm at most one.

```lean
theorem PhyslibQuantumMechanics.CHSH.norm_le_one_of_involution.{u_1} {A : Type u_1} [NormedRing A]
  [StarRing A] [CStarRing A] {a : A} (ha : IsSelfAdjoint a) (h : a * a = 1) : ‖a‖ ≤ 1
```

Hypotheses:

- `[CStarRing A]`
- `ha : IsSelfAdjoint a`
- `h : a * a = 1`

### `PhyslibQuantumMechanics.CHSH.norm_commutator_le`

```lean
theorem PhyslibQuantumMechanics.CHSH.norm_commutator_le.{u_1} {A : Type u_1} [NormedRing A] {a b : A}
  (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b - b * a‖ ≤ 2
```

Hypotheses:

- `ha : ‖a‖ ≤ 1`
- `hb : ‖b‖ ≤ 1`

### `PhyslibQuantumMechanics.CHSH.tsirelson`

**Tsirelson's bound.** For self-adjoint involutions `A₀, A₁, B₀, B₁` in a C⋆-algebra with
`[Aᵢ, Bⱼ] = 0`, the CHSH operator has norm at most `2√2`.

```lean
theorem PhyslibQuantumMechanics.CHSH.tsirelson.{u_1} {A : Type u_1} [NormedRing A] [StarRing A]
  [CStarRing A] {A₀ A₁ B₀ B₁ : A} (sA₀ : IsSelfAdjoint A₀) (sA₁ : IsSelfAdjoint A₁)
  (sB₀ : IsSelfAdjoint B₀) (sB₁ : IsSelfAdjoint B₁) (hA₀ : A₀ * A₀ = 1) (hA₁ : A₁ * A₁ = 1)
  (hB₀ : B₀ * B₀ = 1) (hB₁ : B₁ * B₁ = 1) (h₀₀ : Commute A₀ B₀) (h₀₁ : Commute A₀ B₁)
  (h₁₀ : Commute A₁ B₀) (h₁₁ : Commute A₁ B₁) :
  ‖PhyslibQuantumMechanics.CHSH.chsh A₀ A₁ B₀ B₁‖ ≤ 2 * √2
```

Hypotheses:

- `[CStarRing A]`
- `sA₀ : IsSelfAdjoint A₀`
- `sA₁ : IsSelfAdjoint A₁`
- `sB₀ : IsSelfAdjoint B₀`
- `sB₁ : IsSelfAdjoint B₁`
- `hA₀ : A₀ * A₀ = 1`
- `hA₁ : A₁ * A₁ = 1`
- `hB₀ : B₀ * B₀ = 1`
- `hB₁ : B₁ * B₁ = 1`
- `h₀₀ : Commute A₀ B₀`
- `h₀₁ : Commute A₀ B₁`
- `h₁₀ : Commute A₁ B₀`
- `h₁₁ : Commute A₁ B₁`

### `PhyslibQuantumMechanics.CHSH.norm_inner_chsh_le`

**Tsirelson's bound for states.** For `±1`-valued observables on a Hilbert space, with Alice's
commuting with Bob's, every state has `|⟨ψ, C ψ⟩| ≤ 2√2 ‖ψ‖²`.

```lean
theorem PhyslibQuantumMechanics.CHSH.norm_inner_chsh_le.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {A₀ A₁ B₀ B₁ : E →L[ℂ] E} (sA₀ : IsSelfAdjoint A₀)
  (sA₁ : IsSelfAdjoint A₁) (sB₀ : IsSelfAdjoint B₀) (sB₁ : IsSelfAdjoint B₁) (hA₀ : A₀ * A₀ = 1)
  (hA₁ : A₁ * A₁ = 1) (hB₀ : B₀ * B₀ = 1) (hB₁ : B₁ * B₁ = 1) (h₀₀ : Commute A₀ B₀)
  (h₀₁ : Commute A₀ B₁) (h₁₀ : Commute A₁ B₀) (h₁₁ : Commute A₁ B₁) (ψ : E) :
  ‖inner ℂ ψ ((PhyslibQuantumMechanics.CHSH.chsh A₀ A₁ B₀ B₁) ψ)‖ ≤ 2 * √2 * ‖ψ‖ ^ 2
```

Hypotheses:

- `[CompleteSpace E]`
- `sA₀ : IsSelfAdjoint A₀`
- `sA₁ : IsSelfAdjoint A₁`
- `sB₀ : IsSelfAdjoint B₀`
- `sB₁ : IsSelfAdjoint B₁`
- `hA₀ : A₀ * A₀ = 1`
- `hA₁ : A₁ * A₁ = 1`
- `hB₀ : B₀ * B₀ = 1`
- `hB₁ : B₁ * B₁ = 1`
- `h₀₀ : Commute A₀ B₀`
- `h₀₁ : Commute A₀ B₁`
- `h₁₀ : Commute A₁ B₀`
- `h₁₁ : Commute A₁ B₁`

## D. The bound is attained by the Bell state

### `PhyslibQuantumMechanics.CHSH.Q2`

Index set of two qubits.

```lean
abbrev PhyslibQuantumMechanics.CHSH.Q2 : Type
```

Definition:

```lean
abbrev Q2 := Fin 2 × Fin 2
```

### `PhyslibQuantumMechanics.CHSH.σz`

`σ_z`.

```lean
def PhyslibQuantumMechanics.CHSH.σz : Matrix (Fin 2) (Fin 2) ℝ
```

Definition:

```lean
def σz : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
```

### `PhyslibQuantumMechanics.CHSH.σx`

`σ_x`.

```lean
def PhyslibQuantumMechanics.CHSH.σx : Matrix (Fin 2) (Fin 2) ℝ
```

Definition:

```lean
def σx : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
```

### `PhyslibQuantumMechanics.CHSH.s`

`1/√2`.

```lean
def PhyslibQuantumMechanics.CHSH.s : ℝ
```

Definition:

```lean
noncomputable def s : ℝ := 1 / Real.sqrt 2
```

### `PhyslibQuantumMechanics.CHSH.s_sq`

```lean
theorem PhyslibQuantumMechanics.CHSH.s_sq :
  PhyslibQuantumMechanics.CHSH.s * PhyslibQuantumMechanics.CHSH.s = 1 / 2
```

### `PhyslibQuantumMechanics.CHSH.b₀`

Bob's first setting `(σ_z + σ_x)/√2`.

```lean
def PhyslibQuantumMechanics.CHSH.b₀ : Matrix (Fin 2) (Fin 2) ℝ
```

Definition:

```lean
noncomputable def b₀ : Matrix (Fin 2) (Fin 2) ℝ := !![s, s; s, -s]
```

### `PhyslibQuantumMechanics.CHSH.b₁`

Bob's second setting `(σ_z - σ_x)/√2`.

```lean
def PhyslibQuantumMechanics.CHSH.b₁ : Matrix (Fin 2) (Fin 2) ℝ
```

Definition:

```lean
noncomputable def b₁ : Matrix (Fin 2) (Fin 2) ℝ := !![s, -s; -s, -s]
```

### `PhyslibQuantumMechanics.CHSH.alice`

Alice's observable `a ⊗ 1`.

```lean
def PhyslibQuantumMechanics.CHSH.alice (a : Matrix (Fin 2) (Fin 2) ℝ) :
  Matrix PhyslibQuantumMechanics.CHSH.Q2 PhyslibQuantumMechanics.CHSH.Q2 ℝ
```

Definition:

```lean
def alice (a : Matrix (Fin 2) (Fin 2) ℝ) : Matrix Q2 Q2 ℝ := a ⊗ₖ 1
```

### `PhyslibQuantumMechanics.CHSH.bob`

Bob's observable `1 ⊗ b`.

```lean
def PhyslibQuantumMechanics.CHSH.bob (b : Matrix (Fin 2) (Fin 2) ℝ) :
  Matrix PhyslibQuantumMechanics.CHSH.Q2 PhyslibQuantumMechanics.CHSH.Q2 ℝ
```

Definition:

```lean
def bob (b : Matrix (Fin 2) (Fin 2) ℝ) : Matrix Q2 Q2 ℝ := 1 ⊗ₖ b
```

### `PhyslibQuantumMechanics.CHSH.bell`

The Bell state `(|00⟩ + |11⟩)/√2`.

```lean
def PhyslibQuantumMechanics.CHSH.bell : PhyslibQuantumMechanics.CHSH.Q2 → ℝ
```

Definition:

```lean
noncomputable def bell : Q2 → ℝ := fun ij => if ij.1 = ij.2 then s else 0
```

### `PhyslibQuantumMechanics.CHSH.σz_mul_self`

```lean
theorem PhyslibQuantumMechanics.CHSH.σz_mul_self :
  PhyslibQuantumMechanics.CHSH.σz * PhyslibQuantumMechanics.CHSH.σz = 1
```

### `PhyslibQuantumMechanics.CHSH.σx_mul_self`

```lean
theorem PhyslibQuantumMechanics.CHSH.σx_mul_self :
  PhyslibQuantumMechanics.CHSH.σx * PhyslibQuantumMechanics.CHSH.σx = 1
```

### `PhyslibQuantumMechanics.CHSH.b₀_mul_self`

```lean
theorem PhyslibQuantumMechanics.CHSH.b₀_mul_self :
  PhyslibQuantumMechanics.CHSH.b₀ * PhyslibQuantumMechanics.CHSH.b₀ = 1
```

### `PhyslibQuantumMechanics.CHSH.b₁_mul_self`

```lean
theorem PhyslibQuantumMechanics.CHSH.b₁_mul_self :
  PhyslibQuantumMechanics.CHSH.b₁ * PhyslibQuantumMechanics.CHSH.b₁ = 1
```

### `PhyslibQuantumMechanics.CHSH.alice_mul_self`

```lean
theorem PhyslibQuantumMechanics.CHSH.alice_mul_self {a : Matrix (Fin 2) (Fin 2) ℝ} (h : a * a = 1) :
  PhyslibQuantumMechanics.CHSH.alice a * PhyslibQuantumMechanics.CHSH.alice a = 1
```

Hypotheses:

- `h : a * a = 1`

### `PhyslibQuantumMechanics.CHSH.bob_mul_self`

```lean
theorem PhyslibQuantumMechanics.CHSH.bob_mul_self {b : Matrix (Fin 2) (Fin 2) ℝ} (h : b * b = 1) :
  PhyslibQuantumMechanics.CHSH.bob b * PhyslibQuantumMechanics.CHSH.bob b = 1
```

Hypotheses:

- `h : b * b = 1`

### `PhyslibQuantumMechanics.CHSH.commute_alice_bob`

```lean
theorem PhyslibQuantumMechanics.CHSH.commute_alice_bob (a b : Matrix (Fin 2) (Fin 2) ℝ) :
  Commute (PhyslibQuantumMechanics.CHSH.alice a) (PhyslibQuantumMechanics.CHSH.bob b)
```

### `PhyslibQuantumMechanics.CHSH.bell_norm`

```lean
theorem PhyslibQuantumMechanics.CHSH.bell_norm :
  PhyslibQuantumMechanics.CHSH.bell ⬝ᵥ PhyslibQuantumMechanics.CHSH.bell = 1
```

### `PhyslibQuantumMechanics.CHSH.bell_chsh`

**Tsirelson's bound is attained**: on the Bell state, with `A₀ = σ_z`, `A₁ = σ_x`,
`B₀ = (σ_z + σ_x)/√2`, `B₁ = (σ_z - σ_x)/√2`, the CHSH expectation equals `2√2`.

```lean
theorem PhyslibQuantumMechanics.CHSH.bell_chsh :
  PhyslibQuantumMechanics.CHSH.bell ⬝ᵥ
      (PhyslibQuantumMechanics.CHSH.chsh
            (PhyslibQuantumMechanics.CHSH.alice PhyslibQuantumMechanics.CHSH.σz)
            (PhyslibQuantumMechanics.CHSH.alice PhyslibQuantumMechanics.CHSH.σx)
            (PhyslibQuantumMechanics.CHSH.bob PhyslibQuantumMechanics.CHSH.b₀)
            (PhyslibQuantumMechanics.CHSH.bob PhyslibQuantumMechanics.CHSH.b₁)).mulVec
        PhyslibQuantumMechanics.CHSH.bell =
    2 * √2
```
