# Averages and matrix elements of the harmonic oscillator

Module `PhyslibQuantumMechanics.OneDimension.OscillatorLevels`, source [`PhyslibQuantumMechanics/OneDimension/OscillatorLevels.lean`](../../../PhyslibQuantumMechanics/OneDimension/OscillatorLevels.lean).

## Overview

Physlib gives the levels `ψₙ` of the one-dimensional harmonic oscillator, their energies and their
orthonormality. This file adds the action of `x` and `d/dx` on the levels and what follows from it.
The length `ξ` is `√(ħ/mω)`.

## Key results

* `x_mul_eigenfunction` : `x ψₙ = ξ (√((n+1)/2) ψₙ₊₁ + √(n/2) ψₙ₋₁)`.
* `hasDerivAt_eigenfunction` : `ψₙ' = (1/ξ) (√(n/2) ψₙ₋₁ - √((n+1)/2) ψₙ₊₁)`.
* `raise_eigenfunction`, `iterate_raise` : `b ψₙ = √(n+1) ψₙ₊₁`, so `bⁿ ψ₀ = √n! ψₙ`.
* `integral_x_succ`, `integral_x_eq_zero` : `⟨n+1|x|n⟩ = ξ √((n+1)/2)`; all pairs that are not
  neighbours give zero.
* `integral_x_sq`, `integral_deriv_sq` : `⟨x²⟩ = ξ²(n + 1/2)` and `⟨p²⟩ = (ħ/ξ)²(n + 1/2)`.
* `uncertainty_product` : `Δx Δp = (n + 1/2) ħ`.
* `mean_kinetic`, `mean_potential` : `⟨T⟩ = ⟨V⟩ = Eₙ/2`.
* `mean_position_superposition` : every finite superposition has `⟨x⟩ = A cos(ωt - δ)`.
* `mean_x_sq_one_three` : equal weights on levels 1 and 3 give
  `⟨x²⟩ = ξ² (5/2 + (√6/2) cos 2ωt)`.
* `zero_point_estimate` : `ħ²/(8ms²) + mω²s²/2 ≥ ħω/2`, with equality at `s² = ħ/(2mω)`.
* `linear_force_levels` : a constant force `F` lowers every level by `F²/(2mω²)`.

## A. `x` and `d/dx` on the levels

### `PhyslibQuantumMechanics.Oscillator.norm`

The normalisation `1/√(2ⁿ n!)`.

```lean
def PhyslibQuantumMechanics.Oscillator.norm (n : ℕ) : ℝ
```

Definition:

```lean
noncomputable def norm (n : ℕ) : ℝ := 1 / √(2 ^ n * n !)
```

### `PhyslibQuantumMechanics.Oscillator.eigenfunction_eq'`

```lean
theorem PhyslibQuantumMechanics.Oscillator.eigenfunction_eq'
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (n : ℕ) (x : ℝ) :
  Q.eigenfunction n x =
    ↑(PhyslibQuantumMechanics.Oscillator.norm n * ↑(Polynomial.physHermite n) (x / Q.ξ)) *
      Q.eigenfunction 0 x
```

### `PhyslibQuantumMechanics.Oscillator.norm_succ`

```lean
theorem PhyslibQuantumMechanics.Oscillator.norm_succ (n : ℕ) :
  PhyslibQuantumMechanics.Oscillator.norm n =
    √(2 * (↑n + 1)) * PhyslibQuantumMechanics.Oscillator.norm (n + 1)
```

### `PhyslibQuantumMechanics.Oscillator.sqrt_half`

```lean
theorem PhyslibQuantumMechanics.Oscillator.sqrt_half (a : ℝ) (ha : 0 ≤ a) : √(2 * a) / 2 = √(a / 2)
```

Hypotheses:

- `ha : 0 ≤ a`

### `PhyslibQuantumMechanics.Oscillator.hermite_rec`

`H_{n+1}(y) = 2y Hₙ(y) - 2n H_{n-1}(y)`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.hermite_rec (n : ℕ) (y : ℝ) :
  ↑(Polynomial.physHermite (n + 1)) y =
    2 * y * ↑(Polynomial.physHermite n) y - 2 * ↑n * ↑(Polynomial.physHermite (n - 1)) y
```

### `PhyslibQuantumMechanics.Oscillator.x_mul_eigenfunction`

**Position on a level.** `x ψₙ = ξ (√((n+1)/2) ψₙ₊₁ + √(n/2) ψₙ₋₁)`. For `n = 0` the second
coefficient is zero.

```lean
theorem PhyslibQuantumMechanics.Oscillator.x_mul_eigenfunction
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (n : ℕ) (x : ℝ) :
  ↑x * Q.eigenfunction n x =
    ↑Q.ξ * (↑√((↑n + 1) / 2) * Q.eigenfunction (n + 1) x + ↑√(↑n / 2) * Q.eigenfunction (n - 1) x)
```

### `PhyslibQuantumMechanics.Oscillator.hasDerivAt_ground`

```lean
theorem PhyslibQuantumMechanics.Oscillator.hasDerivAt_ground
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (x : ℝ) :
  HasDerivAt (Q.eigenfunction 0) (-↑(x / Q.ξ ^ 2) * Q.eigenfunction 0 x) x
```

### `PhyslibQuantumMechanics.Oscillator.hasDerivAt_eigenfunction`

**Slope of a level.** `ψₙ' = (1/ξ) (√(n/2) ψₙ₋₁ - √((n+1)/2) ψₙ₊₁)`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.hasDerivAt_eigenfunction
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (n : ℕ) (x : ℝ) :
  HasDerivAt (Q.eigenfunction n)
    (↑(1 / Q.ξ) *
      (↑√(↑n / 2) * Q.eigenfunction (n - 1) x - ↑√((↑n + 1) / 2) * Q.eigenfunction (n + 1) x))
    x
```

### `PhyslibQuantumMechanics.Oscillator.raise`

The raising operator `b f = (1/√2) (x f/ξ - ξ f')`.

```lean
def PhyslibQuantumMechanics.Oscillator.raise (Q : QuantumMechanics.OneDimension.HarmonicOscillator)
  (f : ℝ → ℂ) (x : ℝ) : ℂ
```

Definition:

```lean
noncomputable def raise (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 / √2 : ℝ) * ((x / Q.ξ : ℝ) * f x - Q.ξ * deriv f x)
```

### `PhyslibQuantumMechanics.Oscillator.lower`

The lowering operator `a f = (1/√2) (x f/ξ + ξ f')`.

```lean
def PhyslibQuantumMechanics.Oscillator.lower (Q : QuantumMechanics.OneDimension.HarmonicOscillator)
  (f : ℝ → ℂ) (x : ℝ) : ℂ
```

Definition:

```lean
noncomputable def lower (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 / √2 : ℝ) * ((x / Q.ξ : ℝ) * f x + Q.ξ * deriv f x)
```

### `PhyslibQuantumMechanics.Oscillator.two_sqrt_half`

```lean
theorem PhyslibQuantumMechanics.Oscillator.two_sqrt_half (a : ℝ) (ha : 0 ≤ a) : 1 / √2 * (2 * √(a / 2)) = √a
```

Hypotheses:

- `ha : 0 ≤ a`

### `PhyslibQuantumMechanics.Oscillator.raise_eigenfunction`

`b ψₙ = √(n+1) ψₙ₊₁`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.raise_eigenfunction
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (n : ℕ) (x : ℝ) :
  PhyslibQuantumMechanics.Oscillator.raise Q (Q.eigenfunction n) x =
    ↑√(↑n + 1) * Q.eigenfunction (n + 1) x
```

### `PhyslibQuantumMechanics.Oscillator.lower_eigenfunction`

`a ψₙ = √n ψₙ₋₁`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.lower_eigenfunction
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (n : ℕ) (x : ℝ) :
  PhyslibQuantumMechanics.Oscillator.lower Q (Q.eigenfunction n) x =
    ↑√↑n * Q.eigenfunction (n - 1) x
```

### `PhyslibQuantumMechanics.Oscillator.iterate_raise`

**Every level from the ground state.** `bⁿ ψ₀ = √n! ψₙ`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.iterate_raise
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (n : ℕ) :
  (PhyslibQuantumMechanics.Oscillator.raise Q)^[n] (Q.eigenfunction 0) = fun x =>
    ↑√↑n.factorial * Q.eigenfunction n x
```

## B. Matrix elements

### `PhyslibQuantumMechanics.Oscillator.integral_eigenfunction_mul`

Orthonormality as an integral of two real waves.

```lean
theorem PhyslibQuantumMechanics.Oscillator.integral_eigenfunction_mul
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (n p : ℕ) :
  ∫ (x : ℝ), Q.eigenfunction n x * Q.eigenfunction p x = if n = p then 1 else 0
```

### `PhyslibQuantumMechanics.Oscillator.integrable_eigenfunction_mul`

```lean
theorem PhyslibQuantumMechanics.Oscillator.integrable_eigenfunction_mul
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (n p : ℕ) :
  MeasureTheory.Integrable (fun x => Q.eigenfunction n x * Q.eigenfunction p x) MeasureTheory.volume
```

### `PhyslibQuantumMechanics.Oscillator.integral_x`

`⟨m|x|n⟩ = ξ (√((n+1)/2) δ_{m,n+1} + √(n/2) δ_{m,n-1})`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.integral_x (Q : QuantumMechanics.OneDimension.HarmonicOscillator)
  (m n : ℕ) :
  ∫ (x : ℝ), Q.eigenfunction m x * (↑x * Q.eigenfunction n x) =
    ↑Q.ξ *
      ((↑√((↑n + 1) / 2) * if m = n + 1 then 1 else 0) + ↑√(↑n / 2) * if m = n - 1 then 1 else 0)
```

### `PhyslibQuantumMechanics.Oscillator.integral_x_succ`

**Neighbours.** `⟨n+1|x|n⟩ = ξ √((n+1)/2)`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.integral_x_succ
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (n : ℕ) :
  ∫ (x : ℝ), Q.eigenfunction (n + 1) x * (↑x * Q.eigenfunction n x) = ↑(Q.ξ * √((↑n + 1) / 2))
```

### `PhyslibQuantumMechanics.Oscillator.integral_x_eq_zero`

**All other pairs give zero**, the mean position of a level included.

```lean
theorem PhyslibQuantumMechanics.Oscillator.integral_x_eq_zero
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) {m n : ℕ} (h1 : m ≠ n + 1)
  (h2 : n ≠ m + 1) : ∫ (x : ℝ), Q.eigenfunction m x * (↑x * Q.eigenfunction n x) = 0
```

Hypotheses:

- `h1 : m ≠ n + 1`
- `h2 : n ≠ m + 1`

### `PhyslibQuantumMechanics.Oscillator.mean_x`

`⟨x⟩ = 0` in every level.

```lean
theorem PhyslibQuantumMechanics.Oscillator.mean_x (Q : QuantumMechanics.OneDimension.HarmonicOscillator)
  (n : ℕ) : ∫ (x : ℝ), Q.eigenfunction n x * (↑x * Q.eigenfunction n x) = 0
```

### `PhyslibQuantumMechanics.Oscillator.mean_deriv`

`⟨p⟩ = 0` in every level: `∫ ψₙ ψₙ' = 0`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.mean_deriv (Q : QuantumMechanics.OneDimension.HarmonicOscillator)
  (n : ℕ) : ∫ (x : ℝ), Q.eigenfunction n x * deriv (Q.eigenfunction n) x = 0
```

### `PhyslibQuantumMechanics.Oscillator.integral_neighbours`

The four products of neighbours, integrated. `σ = 1` gives `x²`, `σ = -1` the slopes.

```lean
theorem PhyslibQuantumMechanics.Oscillator.integral_neighbours
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (σ : ℂ) (m n : ℕ) (a b c d : ℂ) :
  ∫ (x : ℝ),
      (a * Q.eigenfunction (m + 1) x + σ * (b * Q.eigenfunction (m - 1) x)) *
        (c * Q.eigenfunction (n + 1) x + σ * (d * Q.eigenfunction (n - 1) x)) =
    (((a * c * if m + 1 = n + 1 then 1 else 0) + σ * (a * d) * if m + 1 = n - 1 then 1 else 0) +
        σ * (b * c) * if m - 1 = n + 1 then 1 else 0) +
      σ ^ 2 * (b * d) * if m - 1 = n - 1 then 1 else 0
```

### `PhyslibQuantumMechanics.Oscillator.sqrt_mul_self_half`

```lean
theorem PhyslibQuantumMechanics.Oscillator.sqrt_mul_self_half (a : ℝ) (ha : 0 ≤ a) :
  ↑√(a / 2) * ↑√(a / 2) = ↑a / 2
```

Hypotheses:

- `ha : 0 ≤ a`

### `PhyslibQuantumMechanics.Oscillator.integral_x_sq`

`⟨x²⟩ = ξ² (n + 1/2)`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.integral_x_sq
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (n : ℕ) :
  ∫ (x : ℝ), ↑x * Q.eigenfunction n x * (↑x * Q.eigenfunction n x) = ↑(Q.ξ ^ 2 * (↑n + 1 / 2))
```

### `PhyslibQuantumMechanics.Oscillator.integral_deriv_sq`

`∫ (ψₙ')² = (n + 1/2)/ξ²`, so `⟨p²⟩ = ħ² (n + 1/2)/ξ²`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.integral_deriv_sq
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (n : ℕ) :
  ∫ (x : ℝ), deriv (Q.eigenfunction n) x * deriv (Q.eigenfunction n) x =
    ↑(1 / Q.ξ ^ 2 * (↑n + 1 / 2))
```

### `PhyslibQuantumMechanics.Oscillator.uncertainty_product`

**Uncertainty product of a level**, `Δx Δp = (n + 1/2) ħ`. Both means are zero, so the spreads
are `ξ√(n+1/2)` and `(ħ/ξ)√(n+1/2)`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.uncertainty_product
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (n : ℕ) :
  √(Q.ξ ^ 2 * (↑n + 1 / 2)) * √(↑Constants.ℏ ^ 2 * (1 / Q.ξ ^ 2 * (↑n + 1 / 2))) =
    (↑n + 1 / 2) * ↑Constants.ℏ
```

### `PhyslibQuantumMechanics.Oscillator.mean_kinetic`

**Mean kinetic energy**, `⟨T⟩ = Eₙ/2`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.mean_kinetic
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (n : ℕ) :
  ↑Constants.ℏ ^ 2 / (2 * Q.m) * (1 / Q.ξ ^ 2 * (↑n + 1 / 2)) = Q.eigenValue n / 2
```

### `PhyslibQuantumMechanics.Oscillator.mean_potential`

**Mean potential energy**, `⟨V⟩ = Eₙ/2`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.mean_potential
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (n : ℕ) :
  1 / 2 * Q.m * Q.ω ^ 2 * (Q.ξ ^ 2 * (↑n + 1 / 2)) = Q.eigenValue n / 2
```

## C. Motion

### `PhyslibQuantumMechanics.Oscillator.evolve`

`Ψ(x,t) = ∑_{n<N} cₙ e^{-i(n+1/2)ωt} ψₙ(x)`.

```lean
def PhyslibQuantumMechanics.Oscillator.evolve (Q : QuantumMechanics.OneDimension.HarmonicOscillator)
  (N : ℕ) (c : ℕ → ℂ) (t x : ℝ) : ℂ
```

Definition:

```lean
noncomputable def evolve (N : ℕ) (c : ℕ → ℂ) (t x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N, c n * Complex.exp ((-((n + 1 / 2) * Q.ω * t) : ℝ) * Complex.I) *
    Q.eigenfunction n x
```

### `PhyslibQuantumMechanics.Oscillator.link`

The complex number that carries the motion, `z = ∑ √((n+1)/2) cₙ* cₙ₊₁`.

```lean
def PhyslibQuantumMechanics.Oscillator.link (N : ℕ) (c : ℕ → ℂ) : ℂ
```

Definition:

```lean
noncomputable def link (N : ℕ) (c : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Finset.range (N - 1), (√(((n : ℝ) + 1) / 2) : ℝ) * (conj (c n) * c (n + 1))
```

### `PhyslibQuantumMechanics.Oscillator.mean_position_superposition`

**Every superposition swings at `ω`.** For any finite superposition of levels,
`⟨x⟩ = 2ξ Re(z e^{-iωt}) = 2ξ|z| cos(ωt - arg z)`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.mean_position_superposition
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (N : ℕ) (c : ℕ → ℂ) (t : ℝ) :
  ∫ (x : ℝ),
      (starRingEnd ℂ) (PhyslibQuantumMechanics.Oscillator.evolve Q N c t x) *
        (↑x * PhyslibQuantumMechanics.Oscillator.evolve Q N c t x) =
    ↑(2 * Q.ξ * ‖PhyslibQuantumMechanics.Oscillator.link N c‖ *
        Real.cos (Q.ω * t - (PhyslibQuantumMechanics.Oscillator.link N c).arg))
```

### `PhyslibQuantumMechanics.Oscillator.integral_x_sq_one_three`

`⟨3|x²|1⟩ = ξ² √6/2`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.integral_x_sq_one_three
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) :
  ∫ (x : ℝ), ↑x * Q.eigenfunction 1 x * (↑x * Q.eigenfunction 3 x) = ↑(Q.ξ ^ 2 * (√6 / 2))
```

### `PhyslibQuantumMechanics.Oscillator.mean_x_sq_one_three`

**Levels 1 and 3 with equal weights.** With relative phase `θ = 2ωt`,
`⟨x²⟩ = ξ² (5/2 + (√6/2) cos θ)`: half of `ξ²·3/2`, half of `ξ²·7/2`, and the cross term.

```lean
theorem PhyslibQuantumMechanics.Oscillator.mean_x_sq_one_three
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (θ : ℝ) :
  1 / 2 * (Q.ξ ^ 2 * (↑1 + 1 / 2)) + 1 / 2 * (Q.ξ ^ 2 * (↑3 + 1 / 2)) +
      2 * (1 / 2) * Real.cos θ * (Q.ξ ^ 2 * (√6 / 2)) =
    Q.ξ ^ 2 * (5 / 2 + √6 / 2 * Real.cos θ)
```

## D. Estimates and shifts

### `PhyslibQuantumMechanics.Oscillator.zero_point_estimate`

**Zero-point estimate.** `ħ²/(8ms²) + mω²s²/2 ≥ ħω/2` for every spread `s > 0`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.zero_point_estimate {ħ m ω s : ℝ} (hm : 0 < m) (hs : 0 < s) :
  ħ * ω / 2 ≤ ħ ^ 2 / (8 * m * s ^ 2) + m * ω ^ 2 * s ^ 2 / 2
```

Hypotheses:

- `hm : 0 < m`
- `hs : 0 < s`

### `PhyslibQuantumMechanics.Oscillator.zero_point_minimum`

The lowest value `ħω/2` is reached at `s² = ħ/(2mω)`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.zero_point_minimum {ħ m ω s : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0)
  (hω : ω ≠ 0) (hs : s ^ 2 = ħ / (2 * m * ω)) :
  ħ ^ 2 / (8 * m * s ^ 2) + m * ω ^ 2 * s ^ 2 / 2 = ħ * ω / 2
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hm : m ≠ 0`
- `hω : ω ≠ 0`
- `hs : s ^ 2 = ħ / (2 * m * ω)`

### `PhyslibQuantumMechanics.Oscillator.linear_force_potential`

**A constant force.** The potential `mω²x²/2 - Fx` is the same parabola moved to
`x₀ = F/(mω²)` and lowered by `F²/(2mω²)`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.linear_force_potential {m ω : ℝ} (hm : m ≠ 0) (hω : ω ≠ 0)
  (F x : ℝ) :
  1 / 2 * m * ω ^ 2 * x ^ 2 - F * x =
    1 / 2 * m * ω ^ 2 * (x - F / (m * ω ^ 2)) ^ 2 - F ^ 2 / (2 * m * ω ^ 2)
```

Hypotheses:

- `hm : m ≠ 0`
- `hω : ω ≠ 0`

### `PhyslibQuantumMechanics.Oscillator.linear_force_levels`

**Levels in a constant force.** The moved wave `ψₙ(x - x₀)` has energy `Eₙ - F²/(2mω²)`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.linear_force_levels
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (F : ℝ) (n : ℕ) (x : ℝ) :
  -↑↑Constants.ℏ ^ 2 / (2 * ↑Q.m) *
        deriv (deriv fun y => Q.eigenfunction n (y - F / (Q.m * Q.ω ^ 2))) x +
      ↑(1 / 2 * Q.m * Q.ω ^ 2 * x ^ 2 - F * x) * Q.eigenfunction n (x - F / (Q.m * Q.ω ^ 2)) =
    ↑(Q.eigenValue n - F ^ 2 / (2 * Q.m * Q.ω ^ 2)) * Q.eigenfunction n (x - F / (Q.m * Q.ω ^ 2))
```
