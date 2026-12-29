# The finite-dimensional Lindblad equation

Module `PhyslibQuantumMechanics.Dynamics.Lindblad`, source [`PhyslibQuantumMechanics/Dynamics/Lindblad.lean`](../../../PhyslibQuantumMechanics/Dynamics/Lindblad.lean).

## Overview

A matrix `H` in angular-frequency units and a family of jump operators `J k`
specify a linear differential equation on density matrices. The jump operators
include the square roots of the rates. The positive jump term transfers
population and the anticommutator removes it at the same rate.

## Key results

* `generator_apply` gives the commutator and the contribution of each jump.
* `hasDerivAt_evolve` and `eq_evolve_of_hasDerivAt` give the solution and its
  uniqueness. `hasDerivAt_evolve_entry` gives the equation for a matrix entry.
* `trace_evolve_of_matrix` and `isHermitian_evolve` give the conserved quantities.
* `evolve_of_generator_eq_zero` turns a zero of the generator into a stationary
  solution.

## Hypotheses

The state space and jump family are finite. All coefficients are independent of
time. The equation is the Markov model assumed here. A microscopic derivation of
its rates would require additional hypotheses. The solution exists at all real
times. The channel results in `LindbladChannel` use forward times and Hermitian
`H`.

### `PhyslibQuantumMechanics.Lindblad.generator`

The Lindblad generator. Multiply a dimensionless jump by the square root
of its rate before passing it as `J k`.

```lean
def PhyslibQuantumMechanics.Lindblad.generator.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] (H : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ) :
  Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ
```

Definition:

```lean
def generator (H : M) (J : κ → M) : M →L[ℂ] M :=
  let mul := ContinuousLinearMap.mulLeftRight ℂ M
  (-Complex.I) • (mul H 1 - mul 1 H) +
    ∑ k, (mul (J k) (J k)ᴴ - (1 / 2 : ℂ) •
      (mul ((J k)ᴴ * J k) 1 + mul 1 ((J k)ᴴ * J k)))
```

### `PhyslibQuantumMechanics.Lindblad.generator_apply`

The coherent and dissipative terms in the master equation.

```lean
theorem PhyslibQuantumMechanics.Lindblad.generator_apply.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [DecidableEq ι] [Fintype κ] (H : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ)
  (ρ : Matrix ι ι ℂ) :
  (PhyslibQuantumMechanics.Lindblad.generator H J) ρ =
    -Complex.I • (H * ρ - ρ * H) +
      ∑ k,
        (J k * ρ * (J k).conjTranspose -
          (1 / 2) • ((J k).conjTranspose * J k * ρ + ρ * (J k).conjTranspose * J k))
```

### `PhyslibQuantumMechanics.Lindblad.trace_generator`

Conservation of trace follows by cyclicity in each jump separately.

```lean
theorem PhyslibQuantumMechanics.Lindblad.trace_generator.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [DecidableEq ι] [Fintype κ] (H : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ)
  (ρ : Matrix ι ι ℂ) : ((PhyslibQuantumMechanics.Lindblad.generator H J) ρ).trace = 0
```

### `PhyslibQuantumMechanics.Lindblad.conjTranspose_generator`

Taking the adjoint commutes with the generator for Hermitian `H`.

```lean
theorem PhyslibQuantumMechanics.Lindblad.conjTranspose_generator.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [DecidableEq ι] [Fintype κ] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
  (J : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
  ((PhyslibQuantumMechanics.Lindblad.generator H J) ρ).conjTranspose =
    (PhyslibQuantumMechanics.Lindblad.generator H J) ρ.conjTranspose
```

Hypotheses:

- `hH : H.IsHermitian`

### `PhyslibQuantumMechanics.Lindblad.evolve`

Linear evolution `exp(t 𝓛)` with generator `𝓛`.

```lean
def PhyslibQuantumMechanics.Lindblad.evolve.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] (H : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ) (t : ℝ) :
  Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ
```

Definition:

```lean
def evolve (H : M) (J : κ → M) (t : ℝ) : M →L[ℂ] M :=
  exp ((t : ℂ) • generator H J)
```

### `PhyslibQuantumMechanics.Lindblad.evolve_zero`

The channel at time zero is the identity map.

```lean
theorem PhyslibQuantumMechanics.Lindblad.evolve_zero.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] (H : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ) :
  PhyslibQuantumMechanics.Lindblad.evolve H J 0 = 1
```

### `PhyslibQuantumMechanics.Lindblad.evolve_add`

Two consecutive intervals with the same generator combine.

```lean
theorem PhyslibQuantumMechanics.Lindblad.evolve_add.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] (H : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ) (s t : ℝ) :
  PhyslibQuantumMechanics.Lindblad.evolve H J (s + t) =
    PhyslibQuantumMechanics.Lindblad.evolve H J s * PhyslibQuantumMechanics.Lindblad.evolve H J t
```

### `PhyslibQuantumMechanics.Lindblad.hasDerivAt_evolve`

The exponential solves the master equation for any initial matrix.

```lean
theorem PhyslibQuantumMechanics.Lindblad.hasDerivAt_evolve.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [DecidableEq ι] [Fintype κ] (H : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ)
  (ρ : Matrix ι ι ℂ) (t : ℝ) :
  HasDerivAt (fun s => (PhyslibQuantumMechanics.Lindblad.evolve H J s) ρ)
    ((PhyslibQuantumMechanics.Lindblad.generator H J)
      ((PhyslibQuantumMechanics.Lindblad.evolve H J t) ρ))
    t
```

### `PhyslibQuantumMechanics.Lindblad.hasDerivAt_evolve_entry`

An entry of the exponential solves the corresponding scalar equation.

```lean
theorem PhyslibQuantumMechanics.Lindblad.hasDerivAt_evolve_entry.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [DecidableEq ι] [Fintype κ] (H : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ)
  (ρ : Matrix ι ι ℂ) (t : ℝ) (i j : ι) :
  HasDerivAt (fun s => (PhyslibQuantumMechanics.Lindblad.evolve H J s) ρ i j)
    ((PhyslibQuantumMechanics.Lindblad.generator H J)
      ((PhyslibQuantumMechanics.Lindblad.evolve H J t) ρ) i j)
    t
```

### `PhyslibQuantumMechanics.Lindblad.eq_evolve_of_hasDerivAt`

Every differentiable solution agrees with the exponential from its initial value.

```lean
theorem PhyslibQuantumMechanics.Lindblad.eq_evolve_of_hasDerivAt.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [DecidableEq ι] [Fintype κ] (H : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ)
  {f : ℝ → Matrix ι ι ℂ}
  (hf : ∀ (t : ℝ), HasDerivAt f ((PhyslibQuantumMechanics.Lindblad.generator H J) (f t)) t)
  (t : ℝ) : f t = (PhyslibQuantumMechanics.Lindblad.evolve H J t) (f 0)
```

Hypotheses:

- `hf : ∀ (t : ℝ), HasDerivAt f ((PhyslibQuantumMechanics.Lindblad.generator H J) (f t)) t`

### `PhyslibQuantumMechanics.Lindblad.evolve_of_generator_eq_zero`

Any initial matrix killed by the generator stays fixed.

```lean
theorem PhyslibQuantumMechanics.Lindblad.evolve_of_generator_eq_zero.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} [Fintype ι] [DecidableEq ι] [Fintype κ] {H : Matrix ι ι ℂ} {J : κ → Matrix ι ι ℂ}
  {ρ : Matrix ι ι ℂ} (h : (PhyslibQuantumMechanics.Lindblad.generator H J) ρ = 0) (t : ℝ) :
  (PhyslibQuantumMechanics.Lindblad.evolve H J t) ρ = ρ
```

Hypotheses:

- `h : (PhyslibQuantumMechanics.Lindblad.generator H J) ρ = 0`

### `PhyslibQuantumMechanics.Lindblad.trace_evolve_of_matrix`

The trace remains constant, including for unnormalised inputs.

```lean
theorem PhyslibQuantumMechanics.Lindblad.trace_evolve_of_matrix.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [DecidableEq ι] [Fintype κ] (H : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ) (t : ℝ)
  (ρ : Matrix ι ι ℂ) : ((PhyslibQuantumMechanics.Lindblad.evolve H J t) ρ).trace = ρ.trace
```

### `PhyslibQuantumMechanics.Lindblad.conjTranspose_evolve`

Taking the adjoint commutes with the evolution.

```lean
theorem PhyslibQuantumMechanics.Lindblad.conjTranspose_evolve.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [DecidableEq ι] [Fintype κ] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
  (J : κ → Matrix ι ι ℂ) (t : ℝ) (ρ : Matrix ι ι ℂ) :
  ((PhyslibQuantumMechanics.Lindblad.evolve H J t) ρ).conjTranspose =
    (PhyslibQuantumMechanics.Lindblad.evolve H J t) ρ.conjTranspose
```

Hypotheses:

- `hH : H.IsHermitian`

### `PhyslibQuantumMechanics.Lindblad.isHermitian_evolve`

Hermitian initial data remain Hermitian at every real time.

```lean
theorem PhyslibQuantumMechanics.Lindblad.isHermitian_evolve.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [DecidableEq ι] [Fintype κ] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
  (J : κ → Matrix ι ι ℂ) (t : ℝ) {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
  ((PhyslibQuantumMechanics.Lindblad.evolve H J t) ρ).IsHermitian
```

Hypotheses:

- `hH : H.IsHermitian`
- `hρ : ρ.IsHermitian`
