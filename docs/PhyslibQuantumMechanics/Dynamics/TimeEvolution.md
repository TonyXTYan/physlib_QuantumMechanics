# Time evolution for a bounded Hamiltonian

Module `PhyslibQuantumMechanics.Dynamics.TimeEvolution`, source [`PhyslibQuantumMechanics/Dynamics/TimeEvolution.lean`](../../../PhyslibQuantumMechanics/Dynamics/TimeEvolution.lean).

## Overview

For a bounded Hamiltonian `H` on a complex Banach space `E` (for instance any finite-dimensional
system) and `ħ ≠ 0`, the time-evolution operator is `U(t) = exp(-i t H / ħ)`.

## Key results

* `hasDerivAt_evol_apply`, `schrodinger` : `ψ(t) = U(t) ψ₀` solves `i ħ ψ' = H ψ`.
* `eq_evol_of_hasDerivAt` : **uniqueness.** Every solution of `i ħ ψ' = H ψ` is `U(t) ψ(0)`.
* `evol_add`, `evol_neg_mul` : `U(s + t) = U(s) U(t)`, `U(-t) U(t) = 1`.
* `evol_apply_eigenvector` : stationary states. If `H φ = E φ`, then `U(t) φ = e^{-iEt/ħ} φ`.

On a Hilbert space, with `H` self-adjoint:

* `evol_mem_unitary`, `norm_evol_apply` : `U(t)` is unitary, so `‖ψ(t)‖ = ‖ψ₀‖`.
* `hasDerivAt_expectation` : **Ehrenfest's theorem.**
  `d/dt ⟨ψ, A ψ⟩ = (i/ħ) ⟨ψ, [H, A] ψ⟩` for every bounded `A`.
* `expectation_hamiltonian_const` : energy is conserved.
* `norm_inner_eigenvector_evol` : the probability `|⟨φ, ψ(t)⟩|²` of finding an energy eigenstate
  does not change in time.
* `inner_heisenberg`, `hasDerivAt_heisenberg` : the Heisenberg picture `A(t) = U(t)† A U(t)` gives
  the same expectations and obeys `A'(t) = (i/ħ) [H, A(t)]`.

## Hypotheses

The Hamiltonian is a bounded operator. This covers every finite-dimensional system (spins,
qubits, two-level atoms, tight-binding chains) but not `p²/2m + V`, which needs Stone's theorem
for unbounded self-adjoint operators.

### `PhyslibQuantumMechanics.Dynamics.instNormedAlgebraRat`

The exponential on operators needs a `ℚ`-algebra structure; it is the one restricted from
`ℂ`.

```lean
def PhyslibQuantumMechanics.Dynamics.instNormedAlgebraRat.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℂ E] : NormedAlgebra ℚ (E →L[ℂ] E)
```

Definition:

```lean
noncomputable local instance instNormedAlgebraRat : NormedAlgebra ℚ (E →L[ℂ] E) :=
  NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)
```

### `PhyslibQuantumMechanics.Dynamics.gen`

The generator `-(i/ħ) H` of the Schrödinger flow.

```lean
def PhyslibQuantumMechanics.Dynamics.gen.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (ħ : ℝ) (H : E →L[ℂ] E) : E →L[ℂ] E
```

Definition:

```lean
noncomputable def gen (ħ : ℝ) (H : E →L[ℂ] E) : E →L[ℂ] E := (-(I / ħ)) • H
```

### `PhyslibQuantumMechanics.Dynamics.evol`

The time-evolution operator `U(t) = exp(-i t H / ħ)`.

```lean
def PhyslibQuantumMechanics.Dynamics.evol.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (ħ : ℝ) (H : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E
```

Definition:

```lean
noncomputable def evol (ħ : ℝ) (H : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  exp ((t : ℂ) • gen ħ H)
```

### `PhyslibQuantumMechanics.Dynamics.hasDerivAt_comp_ofReal`

The restriction to real times of a complex-differentiable curve.

```lean
theorem PhyslibQuantumMechanics.Dynamics.hasDerivAt_comp_ofReal.{u_2} {F : Type u_2} [NormedAddCommGroup F]
  [NormedSpace ℂ F] {e : ℂ → F} {e' : F} {z : ℝ} (hf : HasDerivAt e e' ↑z) :
  HasDerivAt (fun y => e ↑y) e' z
```

Hypotheses:

- `hf : HasDerivAt e e' ↑z`

### `PhyslibQuantumMechanics.Dynamics.clm_mul_apply`

```lean
theorem PhyslibQuantumMechanics.Dynamics.clm_mul_apply.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℂ E] (f g : E →L[ℂ] E) (x : E) : (f * g) x = f (g x)
```

## A. The evolution group

### `PhyslibQuantumMechanics.Dynamics.evol_zero`

```lean
theorem PhyslibQuantumMechanics.Dynamics.evol_zero.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℂ E] (ħ : ℝ) (H : E →L[ℂ] E) : PhyslibQuantumMechanics.Dynamics.evol ħ H 0 = 1
```

### `PhyslibQuantumMechanics.Dynamics.evol_add`

```lean
theorem PhyslibQuantumMechanics.Dynamics.evol_add.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E] (ħ : ℝ) (H : E →L[ℂ] E) (s t : ℝ) :
  PhyslibQuantumMechanics.Dynamics.evol ħ H (s + t) =
    PhyslibQuantumMechanics.Dynamics.evol ħ H s * PhyslibQuantumMechanics.Dynamics.evol ħ H t
```

Hypotheses:

- `[CompleteSpace E]`

### `PhyslibQuantumMechanics.Dynamics.evol_neg_mul`

```lean
theorem PhyslibQuantumMechanics.Dynamics.evol_neg_mul.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E] (ħ : ℝ) (H : E →L[ℂ] E) (t : ℝ) :
  PhyslibQuantumMechanics.Dynamics.evol ħ H (-t) * PhyslibQuantumMechanics.Dynamics.evol ħ H t = 1
```

Hypotheses:

- `[CompleteSpace E]`

### `PhyslibQuantumMechanics.Dynamics.evol_mul_neg`

```lean
theorem PhyslibQuantumMechanics.Dynamics.evol_mul_neg.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E] (ħ : ℝ) (H : E →L[ℂ] E) (t : ℝ) :
  PhyslibQuantumMechanics.Dynamics.evol ħ H t * PhyslibQuantumMechanics.Dynamics.evol ħ H (-t) = 1
```

Hypotheses:

- `[CompleteSpace E]`

### `PhyslibQuantumMechanics.Dynamics.commute_gen_evol`

```lean
theorem PhyslibQuantumMechanics.Dynamics.commute_gen_evol.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℂ E] (ħ : ℝ) (H : E →L[ℂ] E) (t : ℝ) :
  Commute (PhyslibQuantumMechanics.Dynamics.gen ħ H) (PhyslibQuantumMechanics.Dynamics.evol ħ H t)
```

### `PhyslibQuantumMechanics.Dynamics.commute_evol`

```lean
theorem PhyslibQuantumMechanics.Dynamics.commute_evol.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℂ E] (ħ : ℝ) (H : E →L[ℂ] E) (t : ℝ) :
  Commute H (PhyslibQuantumMechanics.Dynamics.evol ħ H t)
```

### `PhyslibQuantumMechanics.Dynamics.hasDerivAt_evol_apply`

```lean
theorem PhyslibQuantumMechanics.Dynamics.hasDerivAt_evol_apply.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E] (ħ : ℝ) (H : E →L[ℂ] E) (ψ₀ : E) (t : ℝ) :
  HasDerivAt (fun s => (PhyslibQuantumMechanics.Dynamics.evol ħ H s) ψ₀)
    ((PhyslibQuantumMechanics.Dynamics.gen ħ H) ((PhyslibQuantumMechanics.Dynamics.evol ħ H t) ψ₀))
    t
```

Hypotheses:

- `[CompleteSpace E]`

### `PhyslibQuantumMechanics.Dynamics.ihbar_smul_gen`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ihbar_smul_gen.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℂ E] (ħ : ℝ) (H : E →L[ℂ] E) (hħ : ħ ≠ 0) :
  (Complex.I * ↑ħ) • PhyslibQuantumMechanics.Dynamics.gen ħ H = H
```

Hypotheses:

- `hħ : ħ ≠ 0`

### `PhyslibQuantumMechanics.Dynamics.schrodinger`

**The Schrödinger equation.** `ψ(t) = U(t) ψ₀` satisfies `i ħ ψ'(t) = H ψ(t)`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.schrodinger.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E] (ħ : ℝ) (H : E →L[ℂ] E) (hħ : ħ ≠ 0) (ψ₀ : E) (t : ℝ) :
  HasDerivAt (fun s => (PhyslibQuantumMechanics.Dynamics.evol ħ H s) ψ₀)
      ((PhyslibQuantumMechanics.Dynamics.gen ħ H)
        ((PhyslibQuantumMechanics.Dynamics.evol ħ H t) ψ₀))
      t ∧
    (Complex.I * ↑ħ) •
        (PhyslibQuantumMechanics.Dynamics.gen ħ H)
          ((PhyslibQuantumMechanics.Dynamics.evol ħ H t) ψ₀) =
      H ((PhyslibQuantumMechanics.Dynamics.evol ħ H t) ψ₀)
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : ħ ≠ 0`

### `PhyslibQuantumMechanics.Dynamics.eq_evol_of_hasDerivAt`

**Uniqueness.** Any differentiable `φ` with `φ' = -(i/ħ) H φ` is `U(t) φ(0)`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.eq_evol_of_hasDerivAt.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E] (ħ : ℝ) (H : E →L[ℂ] E) {φ : ℝ → E}
  (hφ : ∀ (t : ℝ), HasDerivAt φ ((PhyslibQuantumMechanics.Dynamics.gen ħ H) (φ t)) t) (t : ℝ) :
  φ t = (PhyslibQuantumMechanics.Dynamics.evol ħ H t) (φ 0)
```

Hypotheses:

- `[CompleteSpace E]`
- `hφ : ∀ (t : ℝ), HasDerivAt φ ((PhyslibQuantumMechanics.Dynamics.gen ħ H) (φ t)) t`

### `PhyslibQuantumMechanics.Dynamics.evol_apply_eigenvector`

**Stationary states.** If `H φ = E φ` then `U(t) φ = e^{-iEt/ħ} φ`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.evol_apply_eigenvector.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E] (ħ : ℝ) (H : E →L[ℂ] E) {φ : E} {e : ℝ} (h : H φ = ↑e • φ)
  (t : ℝ) :
  (PhyslibQuantumMechanics.Dynamics.evol ħ H t) φ = Complex.exp (-(Complex.I * ↑e / ↑ħ) * ↑t) • φ
```

Hypotheses:

- `[CompleteSpace E]`
- `h : H φ = ↑e • φ`

## B. Hilbert space: unitarity, Ehrenfest, Heisenberg

### `PhyslibQuantumMechanics.Dynamics.gen_mem_skewAdjoint`

```lean
theorem PhyslibQuantumMechanics.Dynamics.gen_mem_skewAdjoint.{u_2} {E : Type u_2} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] (ħ : ℝ) {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (t : ℝ) :
  ↑t • PhyslibQuantumMechanics.Dynamics.gen ħ H ∈ skewAdjoint (E →L[ℂ] E)
```

Hypotheses:

- `[CompleteSpace E]`
- `hH : IsSelfAdjoint H`

### `PhyslibQuantumMechanics.Dynamics.evol_mem_unitary`

For self-adjoint `H`, `U(t)` is unitary.

```lean
theorem PhyslibQuantumMechanics.Dynamics.evol_mem_unitary.{u_2} {E : Type u_2} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] (ħ : ℝ) {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (t : ℝ) :
  PhyslibQuantumMechanics.Dynamics.evol ħ H t ∈ unitary (E →L[ℂ] E)
```

Hypotheses:

- `[CompleteSpace E]`
- `hH : IsSelfAdjoint H`

### `PhyslibQuantumMechanics.Dynamics.norm_evol_apply`

**Conservation of probability.** `‖U(t) ψ‖ = ‖ψ‖`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.norm_evol_apply.{u_2} {E : Type u_2} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] (ħ : ℝ) {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (t : ℝ)
  (ψ : E) : ‖(PhyslibQuantumMechanics.Dynamics.evol ħ H t) ψ‖ = ‖ψ‖
```

Hypotheses:

- `[CompleteSpace E]`
- `hH : IsSelfAdjoint H`

### `PhyslibQuantumMechanics.Dynamics.inner_evol_evol`

```lean
theorem PhyslibQuantumMechanics.Dynamics.inner_evol_evol.{u_2} {E : Type u_2} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] (ħ : ℝ) {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (t : ℝ)
  (x y : E) :
  inner ℂ ((PhyslibQuantumMechanics.Dynamics.evol ħ H t) x)
      ((PhyslibQuantumMechanics.Dynamics.evol ħ H t) y) =
    inner ℂ x y
```

Hypotheses:

- `[CompleteSpace E]`
- `hH : IsSelfAdjoint H`

### `PhyslibQuantumMechanics.Dynamics.adjoint_evol`

```lean
theorem PhyslibQuantumMechanics.Dynamics.adjoint_evol.{u_2} {E : Type u_2} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] (ħ : ℝ) {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (t : ℝ) :
  ContinuousLinearMap.adjoint (PhyslibQuantumMechanics.Dynamics.evol ħ H t) =
    PhyslibQuantumMechanics.Dynamics.evol ħ H (-t)
```

Hypotheses:

- `[CompleteSpace E]`
- `hH : IsSelfAdjoint H`

### `PhyslibQuantumMechanics.Dynamics.hasDerivAt_expectation`

**Ehrenfest's theorem.** For self-adjoint `H` and any bounded observable `A`,
`d/dt ⟨ψ(t), A ψ(t)⟩ = (i/ħ) ⟨ψ(t), [H, A] ψ(t)⟩`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.hasDerivAt_expectation.{u_2} {E : Type u_2} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] (ħ : ℝ) {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
  (A : E →L[ℂ] E) (ψ₀ : E) (t : ℝ) :
  HasDerivAt
    (fun s =>
      inner ℂ ((PhyslibQuantumMechanics.Dynamics.evol ħ H s) ψ₀)
        (A ((PhyslibQuantumMechanics.Dynamics.evol ħ H s) ψ₀)))
    (Complex.I / ↑ħ *
      inner ℂ ((PhyslibQuantumMechanics.Dynamics.evol ħ H t) ψ₀)
        ((H * A - A * H) ((PhyslibQuantumMechanics.Dynamics.evol ħ H t) ψ₀)))
    t
```

Hypotheses:

- `[CompleteSpace E]`
- `hH : IsSelfAdjoint H`

### `PhyslibQuantumMechanics.Dynamics.expectation_hamiltonian_const`

**Conservation of energy.** `⟨ψ(t), H ψ(t)⟩` is constant.

```lean
theorem PhyslibQuantumMechanics.Dynamics.expectation_hamiltonian_const.{u_2} {E : Type u_2}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (ħ : ℝ) {H : E →L[ℂ] E}
  (hH : IsSelfAdjoint H) (ψ₀ : E) (t : ℝ) :
  inner ℂ ((PhyslibQuantumMechanics.Dynamics.evol ħ H t) ψ₀)
      (H ((PhyslibQuantumMechanics.Dynamics.evol ħ H t) ψ₀)) =
    inner ℂ ψ₀ (H ψ₀)
```

Hypotheses:

- `[CompleteSpace E]`
- `hH : IsSelfAdjoint H`

### `PhyslibQuantumMechanics.Dynamics.norm_inner_eigenvector_evol`

**Stationary probabilities.** For an energy eigenvector `φ`, `|⟨φ, ψ(t)⟩|` does not depend on
`t`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.norm_inner_eigenvector_evol.{u_2} {E : Type u_2}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (ħ : ℝ) {H : E →L[ℂ] E}
  (hH : IsSelfAdjoint H) {φ : E} {e : ℝ} (h : H φ = ↑e • φ) (ψ₀ : E) (t : ℝ) :
  ‖inner ℂ φ ((PhyslibQuantumMechanics.Dynamics.evol ħ H t) ψ₀)‖ = ‖inner ℂ φ ψ₀‖
```

Hypotheses:

- `[CompleteSpace E]`
- `hH : IsSelfAdjoint H`
- `h : H φ = ↑e • φ`

### `PhyslibQuantumMechanics.Dynamics.heisenberg`

The Heisenberg-picture operator `A(t) = U(t)† A U(t)`.

```lean
def PhyslibQuantumMechanics.Dynamics.heisenberg.{u_2} {E : Type u_2} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (ħ : ℝ) (H A : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E
```

Definition:

```lean
noncomputable def heisenberg (H A : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  evol ħ H (-t) * A * evol ħ H t
```

### `PhyslibQuantumMechanics.Dynamics.inner_heisenberg`

The Schrödinger and Heisenberg pictures give the same expectations.

```lean
theorem PhyslibQuantumMechanics.Dynamics.inner_heisenberg.{u_2} {E : Type u_2} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] (ħ : ℝ) {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
  (A : E →L[ℂ] E) (ψ₀ : E) (t : ℝ) :
  inner ℂ ψ₀ ((PhyslibQuantumMechanics.Dynamics.heisenberg ħ H A t) ψ₀) =
    inner ℂ ((PhyslibQuantumMechanics.Dynamics.evol ħ H t) ψ₀)
      (A ((PhyslibQuantumMechanics.Dynamics.evol ħ H t) ψ₀))
```

Hypotheses:

- `[CompleteSpace E]`
- `hH : IsSelfAdjoint H`

### `PhyslibQuantumMechanics.Dynamics.hasDerivAt_heisenberg`

**The Heisenberg equation of motion.** `A'(t) = (i/ħ) [H, A(t)]`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.hasDerivAt_heisenberg.{u_2} {E : Type u_2} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] (ħ : ℝ) {H : E →L[ℂ] E} (A : E →L[ℂ] E) (t : ℝ) :
  HasDerivAt (PhyslibQuantumMechanics.Dynamics.heisenberg ħ H A)
    ((Complex.I / ↑ħ) •
      (H * PhyslibQuantumMechanics.Dynamics.heisenberg ħ H A t -
        PhyslibQuantumMechanics.Dynamics.heisenberg ħ H A t * H))
    t
```

Hypotheses:

- `[CompleteSpace E]`
