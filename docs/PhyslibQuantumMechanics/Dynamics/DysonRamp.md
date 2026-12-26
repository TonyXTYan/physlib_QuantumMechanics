# Time ordering for a linear ramp

Module `PhyslibQuantumMechanics.Dynamics.DysonRamp`, source [`PhyslibQuantumMechanics/Dynamics/DysonRamp.lean`](../../../PhyslibQuantumMechanics/Dynamics/DysonRamp.lean).

## Overview

Take a Hamiltonian `A + t B`. Write `X = −i A/ħ`, `Y = −i B/ħ` and
`K = t X + (t²/2) Y`. The first Dyson correction is `K x`. At second order
the ordered integral gives `K² x / 2 + (t³/12)(Y X − X Y) x`. The extra
term records that the operator applied later stands on the left.

## Key results

* `term_one` integrates the linear generator.
* `term_two` identifies the commutator and its sign.
* `second_eq_iff` characterises exact agreement with the quadratic term of
  the ordinary exponential on a given vector at nonzero time.
* `pauli_second_ne` exhibits a spin initially up along z for which the two
  quadratic terms differ at every nonzero time.

## Hypotheses

A and B are bounded operators on a complex Hilbert space. These integral
identities also hold without self-adjointness. The order counts powers of
the Hamiltonian, so a term of order two can contain four powers of time.

### `PhyslibQuantumMechanics.Dynamics.Dyson.ramp`

Linearly varying Hamiltonian.

```lean
def PhyslibQuantumMechanics.Dynamics.Dyson.ramp.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (A B : E →L[ℂ] E) (s : ℝ) : E →L[ℂ] E
```

Definition:

```lean
def ramp (A B : E →L[ℂ] E) (s : ℝ) : E →L[ℂ] E := A + s • B
```

### `PhyslibQuantumMechanics.Dynamics.Dyson.rampIntegral`

Integral of the generator from zero to time t.

```lean
def PhyslibQuantumMechanics.Dynamics.Dyson.rampIntegral.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (ħ : ℝ) (A B : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E
```

Definition:

```lean
def rampIntegral (t : ℝ) : E →L[ℂ] E := t • gen ħ A + (t ^ 2 / 2) • gen ħ B
```

### `PhyslibQuantumMechanics.Dynamics.Dyson.term_one`

The first time-ordered integral is the integral of the generator.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Dyson.term_one.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (ħ : ℝ) (A B : E →L[ℂ] E) [CompleteSpace E] (x : E) (t : ℝ) :
  PhyslibQuantumMechanics.Dynamics.Dyson.term ħ (PhyslibQuantumMechanics.Dynamics.Dyson.ramp A B) x
      1 t =
    (PhyslibQuantumMechanics.Dynamics.Dyson.rampIntegral ħ A B t) x
```

Hypotheses:

- `[CompleteSpace E]`

### `PhyslibQuantumMechanics.Dynamics.Dyson.term_two`

The second integral differs from the ordinary exponential coefficient by
one commutator. The sign comes from placing the latest factor on the left.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Dyson.term_two.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (ħ : ℝ) (A B : E →L[ℂ] E) [CompleteSpace E] (x : E) (t : ℝ) :
  PhyslibQuantumMechanics.Dynamics.Dyson.term ħ (PhyslibQuantumMechanics.Dynamics.Dyson.ramp A B) x
      2 t =
    (1 / 2) •
        (PhyslibQuantumMechanics.Dynamics.Dyson.rampIntegral ħ A B t)
          ((PhyslibQuantumMechanics.Dynamics.Dyson.rampIntegral ħ A B t) x) +
      (t ^ 3 / 12) •
        ((PhyslibQuantumMechanics.Dynamics.gen ħ B) ((PhyslibQuantumMechanics.Dynamics.gen ħ A) x) -
          (PhyslibQuantumMechanics.Dynamics.gen ħ A) ((PhyslibQuantumMechanics.Dynamics.gen ħ B) x))
```

Hypotheses:

- `[CompleteSpace E]`

### `PhyslibQuantumMechanics.Dynamics.Dyson.second_eq_iff`

At nonzero time the quadratic terms agree exactly on vectors annihilated by
the commutator of the two generators.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Dyson.second_eq_iff.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (ħ : ℝ) (A B : E →L[ℂ] E) [CompleteSpace E] (x : E) {t : ℝ} (ht : t ≠ 0) :
  PhyslibQuantumMechanics.Dynamics.Dyson.term ħ (PhyslibQuantumMechanics.Dynamics.Dyson.ramp A B) x
        2 t =
      (1 / 2) •
        (PhyslibQuantumMechanics.Dynamics.Dyson.rampIntegral ħ A B t)
          ((PhyslibQuantumMechanics.Dynamics.Dyson.rampIntegral ħ A B t) x) ↔
    (PhyslibQuantumMechanics.Dynamics.gen ħ B) ((PhyslibQuantumMechanics.Dynamics.gen ħ A) x) =
      (PhyslibQuantumMechanics.Dynamics.gen ħ A) ((PhyslibQuantumMechanics.Dynamics.gen ħ B) x)
```

Hypotheses:

- `[CompleteSpace E]`
- `ht : t ≠ 0`

## A spin in a changing field

### `PhyslibQuantumMechanics.Dynamics.Dyson.spinOp`

The spin operator in Pauli units for a field with components x, y and z.

```lean
def PhyslibQuantumMechanics.Dynamics.Dyson.spinOp (x y z : ℝ) :
  EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)
```

Definition:

```lean
def spinOp (x y z : ℝ) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (SpinHalf.axisMatrix x y z)
```

### `PhyslibQuantumMechanics.Dynamics.Dyson.spinOp_selfAdjoint`

A real field gives a self-adjoint spin operator.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Dyson.spinOp_selfAdjoint (x y z : ℝ) :
  IsSelfAdjoint (PhyslibQuantumMechanics.Dynamics.Dyson.spinOp x y z)
```

### `PhyslibQuantumMechanics.Dynamics.Dyson.pauli_selfAdjoint`

The example satisfies the self-adjointness hypothesis of the Dyson theorem.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Dyson.pauli_selfAdjoint (t : ℝ) :
  IsSelfAdjoint
    (PhyslibQuantumMechanics.Dynamics.Dyson.ramp
      (PhyslibQuantumMechanics.Dynamics.Dyson.spinOp 0 0 1)
      (PhyslibQuantumMechanics.Dynamics.Dyson.spinOp 1 0 0) t)
```

### `PhyslibQuantumMechanics.Dynamics.Dyson.pauli_second_ne`

In units with ħ = 1 take H(t) = σ_z + t σ_x and an initial spin up along z.
Time ordering changes the second term for every nonzero time.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Dyson.pauli_second_ne {t : ℝ} (ht : t ≠ 0) :
  have A := PhyslibQuantumMechanics.Dynamics.Dyson.spinOp 0 0 1;
  have B := PhyslibQuantumMechanics.Dynamics.Dyson.spinOp 1 0 0;
  have x := !₂[1, 0];
  PhyslibQuantumMechanics.Dynamics.Dyson.term 1 (PhyslibQuantumMechanics.Dynamics.Dyson.ramp A B) x
      2 t ≠
    (1 / 2) •
      (PhyslibQuantumMechanics.Dynamics.Dyson.rampIntegral 1 A B t)
        ((PhyslibQuantumMechanics.Dynamics.Dyson.rampIntegral 1 A B t) x)
```

Hypotheses:

- `ht : t ≠ 0`
