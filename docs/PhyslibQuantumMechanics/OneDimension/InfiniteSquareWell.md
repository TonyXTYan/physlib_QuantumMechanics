# The one-dimensional infinite square well

Module `PhyslibQuantumMechanics.OneDimension.InfiniteSquareWell`, source [`PhyslibQuantumMechanics/OneDimension/InfiniteSquareWell.lean`](../../../PhyslibQuantumMechanics/OneDimension/InfiniteSquareWell.lean).

## Overview

A particle of mass `m` confined to `[0, L]`. Inside the well the time-independent Schrödinger
equation is `-(ħ²/2m) ψ'' = E ψ`, and the walls impose `ψ(0) = ψ(L) = 0`.

## Key results

* `eigenfunction_tise`, `eigenfunction_zero`, `eigenfunction_L` :
  `ψₙ(x) = √(2/L) sin(nπx/L)` solves the equation with `Eₙ = ħ²n²π²/(2mL²)` and vanishes at
  both walls.
* `integral_eigenfunction_mul` : `∫₀ᴸ ψₙ ψₘ = δₙₘ` for `n, m ≥ 1` (orthonormality).
* `quantisation` : **these are all the energies.** Any solution that is `C¹` on `[0, L]`, `C²`
  inside, vanishes at both walls and is not identically zero has `E = Eₙ` for some `n ≥ 1`, and is
  a multiple of `sin(nπx/L)`. In particular there are no bound states with `E ≤ 0`.

## Hypotheses

The quantisation theorem is the ODE statement: `ψ` and `ψ'` are continuous on the closed well,
`ψ` is twice differentiable on the open well, and the equation holds there. Nothing is assumed
about the form of the solution. `ħ ≠ 0`, `m > 0`, `L > 0`.

## A. The eigenfunctions

### `PhyslibQuantumMechanics.InfiniteSquareWell.wavenumber`

The wave number `kₙ = nπ/L`.

```lean
def PhyslibQuantumMechanics.InfiniteSquareWell.wavenumber (L : ℝ) (n : ℕ) : ℝ
```

Definition:

```lean
noncomputable def wavenumber (L : ℝ) (n : ℕ) : ℝ := n * π / L
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.energy`

The energy `Eₙ = ħ² kₙ² / (2m) = ħ² n² π² / (2 m L²)`.

```lean
def PhyslibQuantumMechanics.InfiniteSquareWell.energy (ħ m L : ℝ) (n : ℕ) : ℝ
```

Definition:

```lean
noncomputable def energy (ħ m L : ℝ) (n : ℕ) : ℝ := ħ ^ 2 * wavenumber L n ^ 2 / (2 * m)
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction`

The normalised eigenfunction `ψₙ(x) = √(2/L) sin(nπx/L)`.

```lean
def PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction (L : ℝ) (n : ℕ) (x : ℝ) : ℝ
```

Definition:

```lean
noncomputable def eigenfunction (L : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  √(2 / L) * sin (wavenumber L n * x)
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction_zero`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction_zero {L : ℝ} (n : ℕ) :
  PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n 0 = 0
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction_L`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction_L {L : ℝ} (hL : L ≠ 0) (n : ℕ) :
  PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n L = 0
```

Hypotheses:

- `hL : L ≠ 0`

### `PhyslibQuantumMechanics.InfiniteSquareWell.hasDerivAt_eigenfunction`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.hasDerivAt_eigenfunction {L : ℝ} (n : ℕ) (x : ℝ) :
  HasDerivAt (PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n)
    (√(2 / L) *
      (PhyslibQuantumMechanics.InfiniteSquareWell.wavenumber L n *
        Real.cos (PhyslibQuantumMechanics.InfiniteSquareWell.wavenumber L n * x)))
    x
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.hasDerivAt_eigenfunction_deriv`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.hasDerivAt_eigenfunction_deriv {L : ℝ} (n : ℕ) (x : ℝ) :
  HasDerivAt
    (fun x =>
      √(2 / L) *
        (PhyslibQuantumMechanics.InfiniteSquareWell.wavenumber L n *
          Real.cos (PhyslibQuantumMechanics.InfiniteSquareWell.wavenumber L n * x)))
    (-PhyslibQuantumMechanics.InfiniteSquareWell.wavenumber L n ^ 2 *
      PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n x)
    x
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction_tise`

`ψₙ` solves the time-independent Schrödinger equation with energy `Eₙ`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction_tise {ħ m L : ℝ} (hm : m ≠ 0) (n : ℕ)
  (x : ℝ) :
  -(ħ ^ 2 / (2 * m)) *
      (-PhyslibQuantumMechanics.InfiniteSquareWell.wavenumber L n ^ 2 *
        PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n x) =
    PhyslibQuantumMechanics.InfiniteSquareWell.energy ħ m L n *
      PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n x
```

Hypotheses:

- `hm : m ≠ 0`

## B. Orthonormality

### `PhyslibQuantumMechanics.InfiniteSquareWell.integral_cos_int_mul`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.integral_cos_int_mul {L : ℝ} (hL : 0 < L) (k : ℤ) :
  ∫ (x : ℝ) in 0..L, Real.cos (↑k * Real.pi / L * x) = if k = 0 then L else 0
```

Hypotheses:

- `hL : 0 < L`

### `PhyslibQuantumMechanics.InfiniteSquareWell.integral_eigenfunction_mul`

**Orthonormality** of the square-well eigenfunctions: `∫₀ᴸ ψₙ ψₘ = δₙₘ` for `n, m ≥ 1`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.integral_eigenfunction_mul {L : ℝ} (hL : 0 < L) {n k : ℕ}
  (hn : 1 ≤ n) (hk : 1 ≤ k) :
  ∫ (x : ℝ) in 0..L,
      PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n x *
        PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L k x =
    if n = k then 1 else 0
```

Hypotheses:

- `hL : 0 < L`
- `hn : 1 ≤ n`
- `hk : 1 ≤ k`

## C. Quantisation: these are all the energies

### `PhyslibQuantumMechanics.InfiniteSquareWell.eqOn_const_of_hasDerivAt_zero`

A function continuous on `[a, b]` with zero derivative inside is constant on `[a, b]`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.eqOn_const_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ}
  (hf : ContinuousOn f (Set.Icc a b)) (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f 0 x) (x : ℝ) :
  x ∈ Set.Icc a b → f x = f a
```

Hypotheses:

- `hf : ContinuousOn f (Set.Icc a b)`
- `hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f 0 x`
- `x ∈ Set.Icc a b`

### `PhyslibQuantumMechanics.InfiniteSquareWell.deriv_eq_zero_of_eqOn`

If `f` vanishes on a neighbourhood-free interval but has derivative `d` at an interior point,
then `d = 0`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.deriv_eq_zero_of_eqOn {f : ℝ → ℝ} {a b x d : ℝ}
  (hx : x ∈ Set.Ioo a b) (hz : ∀ y ∈ Set.Ioo a b, f y = 0) (hd : HasDerivAt f d x) : d = 0
```

Hypotheses:

- `hx : x ∈ Set.Ioo a b`
- `hz : ∀ y ∈ Set.Ioo a b, f y = 0`
- `hd : HasDerivAt f d x`

### `PhyslibQuantumMechanics.InfiniteSquareWell.quantisation`

**Quantisation in the infinite square well.** Let `ψ` be continuous with continuous derivative
`ψ'` on `[0, L]`, twice differentiable inside, solving `-(ħ²/2m) ψ'' = E ψ` inside and vanishing at
both walls. If `ψ` is not identically zero, then `E = Eₙ` for some `n ≥ 1` and `ψ` is a multiple of
`sin(nπx/L)` on the well.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.quantisation {ħ m L : ℝ} (hħ : ħ ≠ 0) (hm : 0 < m)
  (hL : 0 < L) {E : ℝ} {ψ ψ' ψ'' : ℝ → ℝ} (cψ : ContinuousOn ψ (Set.Icc 0 L))
  (cψ' : ContinuousOn ψ' (Set.Icc 0 L)) (dψ : ∀ x ∈ Set.Ioo 0 L, HasDerivAt ψ (ψ' x) x)
  (dψ' : ∀ x ∈ Set.Ioo 0 L, HasDerivAt ψ' (ψ'' x) x)
  (tise : ∀ x ∈ Set.Ioo 0 L, -(ħ ^ 2 / (2 * m)) * ψ'' x = E * ψ x) (h0 : ψ 0 = 0) (hL0 : ψ L = 0)
  (hne : ∃ x ∈ Set.Icc 0 L, ψ x ≠ 0) :
  ∃ n,
    1 ≤ n ∧
      E = PhyslibQuantumMechanics.InfiniteSquareWell.energy ħ m L n ∧
        ∃ A,
          A ≠ 0 ∧
            ∀ x ∈ Set.Icc 0 L,
              ψ x = A * Real.sin (PhyslibQuantumMechanics.InfiniteSquareWell.wavenumber L n * x)
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hm : 0 < m`
- `hL : 0 < L`
- `cψ : ContinuousOn ψ (Set.Icc 0 L)`
- `cψ' : ContinuousOn ψ' (Set.Icc 0 L)`
- `dψ : ∀ x ∈ Set.Ioo 0 L, HasDerivAt ψ (ψ' x) x`
- `dψ' : ∀ x ∈ Set.Ioo 0 L, HasDerivAt ψ' (ψ'' x) x`
- `tise : ∀ x ∈ Set.Ioo 0 L, -(ħ ^ 2 / (2 * m)) * ψ'' x = E * ψ x`
- `h0 : ψ 0 = 0`
- `hL0 : ψ L = 0`
- `hne : ∃ x ∈ Set.Icc 0 L, ψ x ≠ 0`
