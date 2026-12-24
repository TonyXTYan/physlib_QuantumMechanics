# Bound states of the finite square well

Module `PhyslibQuantumMechanics.OneDimension.FiniteWell`, source [`PhyslibQuantumMechanics/OneDimension/FiniteWell.lean`](../../../PhyslibQuantumMechanics/OneDimension/FiniteWell.lean).

## Overview

The potential is `0` for `|x| < b` and `V₀` outside. A bound state of energy `0 < E < V₀` has wave
number `k` inside and decay constant `κ` outside. The two numbers `u = kb`, `v = κb` obey
`u² + v² = D²` with `D² = 2mV₀b²/ħ²`, and matching value and slope at `b` gives a second equation.

## Key results

* `circle_condition` : `(kb)² + (κb)² = D²`.
* `even_matching`, `odd_matching` : a nonzero even wave matches at `b` exactly when
  `κ = k tan kb`, an odd one exactly when `κ = -k cot kb`.
* `isLevel_iff_cos` : on the `n`-th quarter wave, `nπ/2 < u < (n+1)π/2`, the condition reads
  `u = D cos(u - nπ/2)`.
* `exists_unique_level`, `ncard_levels` : there is one level on the `n`-th quarter wave when
  `nπ/2 < D`, none otherwise, so **the number of bound states is `⌈2D/π⌉`**, at least one.
* `level_lt_hardBox` : each level lies below the matching level of the box with hard walls.
* `odd_normalisation`, `even_normalisation` : the wave with inner amplitude `C` is normalised
  when `C² (b + 1/κ) = 1`.
* `tail_probability` : given that the particle is outside, the distance `s` from the edge has
  density `2κ e^{-2κs}`, and lies in `[l, l+w]` with probability `e^{-2κl}(1 - e^{-2κw})`.

## Hypotheses

`D > 0`. Level counting is stated for the matching equations; the edge `u = D` (a wave that does
not decay) is excluded.

## A. Matching

### `PhyslibQuantumMechanics.FiniteWell.circle_condition`

`(kb)² + (κb)² = D²` with `D² = 2mV₀b²/ħ²`, `E = ħ²k²/2m` and `V₀ - E = ħ²κ²/2m`.

```lean
theorem PhyslibQuantumMechanics.FiniteWell.circle_condition {ħ m E V₀ k κ b : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0)
  (hk : E = ħ ^ 2 * k ^ 2 / (2 * m)) (hκ : V₀ - E = ħ ^ 2 * κ ^ 2 / (2 * m)) :
  (k * b) ^ 2 + (κ * b) ^ 2 = 2 * m * V₀ * b ^ 2 / ħ ^ 2
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hm : m ≠ 0`
- `hk : E = ħ ^ 2 * k ^ 2 / (2 * m)`
- `hκ : V₀ - E = ħ ^ 2 * κ ^ 2 / (2 * m)`

### `PhyslibQuantumMechanics.FiniteWell.even_matching`

**Even states.** `A cos kx` inside and `B e^{-κ(x-b)}` outside match in value and slope at `b`,
with a nonzero wave, exactly when `κ cos kb = k sin kb`.

```lean
theorem PhyslibQuantumMechanics.FiniteWell.even_matching (k κ b : ℝ) :
  (∃ A B, (A ≠ 0 ∨ B ≠ 0) ∧ A * Real.cos (k * b) = B ∧ -(A * (k * Real.sin (k * b))) = -(κ * B)) ↔
    κ * Real.cos (k * b) = k * Real.sin (k * b)
```

### `PhyslibQuantumMechanics.FiniteWell.odd_matching`

**Odd states.** `A sin kx` inside and `B e^{-κ(x-b)}` outside match exactly when
`κ sin kb = -k cos kb`.

```lean
theorem PhyslibQuantumMechanics.FiniteWell.odd_matching (k κ b : ℝ) :
  (∃ A B, (A ≠ 0 ∨ B ≠ 0) ∧ A * Real.sin (k * b) = B ∧ A * (k * Real.cos (k * b)) = -(κ * B)) ↔
    κ * Real.sin (k * b) = -(k * Real.cos (k * b))
```

### `PhyslibQuantumMechanics.FiniteWell.IsLevel`

`u = kb` is a level of the well of strength `D`: `0 < u < D` and, with `v = √(D² - u²)`,
`v cos u = u sin u` (even) or `v sin u = -u cos u` (odd).

```lean
def PhyslibQuantumMechanics.FiniteWell.IsLevel (D u : ℝ) : Prop
```

Definition:

```lean
def IsLevel (D u : ℝ) : Prop :=
  0 < u ∧ u < D ∧ (√(D ^ 2 - u ^ 2) * cos u = u * sin u ∨ √(D ^ 2 - u ^ 2) * sin u = -(u * cos u))
```

### `PhyslibQuantumMechanics.FiniteWell.isLevel_iff_tan`

Where the tangent exists, the even condition is `u tan u = √(D² - u²)` and the odd one is
`-u cot u = √(D² - u²)`.

```lean
theorem PhyslibQuantumMechanics.FiniteWell.isLevel_iff_tan {D u : ℝ} (hc : Real.cos u ≠ 0)
  (hs : Real.sin u ≠ 0) :
  PhyslibQuantumMechanics.FiniteWell.IsLevel D u ↔
    0 < u ∧
      u < D ∧
        (u * Real.tan u = √(D ^ 2 - u ^ 2) ∨ -(u * (Real.cos u / Real.sin u)) = √(D ^ 2 - u ^ 2))
```

Hypotheses:

- `hc : Real.cos u ≠ 0`
- `hs : Real.sin u ≠ 0`

### `PhyslibQuantumMechanics.FiniteWell.sqrt_mul_cos_iff`

With `a = u - nπ/2` between 0 and `π/2`, both conditions become `√(D² - u²) cos a = u sin a`,
and this says `u = D cos a`.

```lean
theorem PhyslibQuantumMechanics.FiniteWell.sqrt_mul_cos_iff {D u a : ℝ} (hu : 0 < u) (huD : u < D)
  (h0 : 0 < a) (h1 : a < Real.pi / 2) :
  √(D ^ 2 - u ^ 2) * Real.cos a = u * Real.sin a ↔ u = D * Real.cos a
```

Hypotheses:

- `hu : 0 < u`
- `huD : u < D`
- `h0 : 0 < a`
- `h1 : a < Real.pi / 2`

### `PhyslibQuantumMechanics.FiniteWell.quarter_cases`

```lean
theorem PhyslibQuantumMechanics.FiniteWell.quarter_cases (n : ℕ) (u : ℝ) :
  Real.cos u =
      Real.cos (↑n * (Real.pi / 2)) * Real.cos (u - ↑n * (Real.pi / 2)) -
        Real.sin (↑n * (Real.pi / 2)) * Real.sin (u - ↑n * (Real.pi / 2)) ∧
    Real.sin u =
      Real.sin (↑n * (Real.pi / 2)) * Real.cos (u - ↑n * (Real.pi / 2)) +
        Real.cos (↑n * (Real.pi / 2)) * Real.sin (u - ↑n * (Real.pi / 2))
```

### `PhyslibQuantumMechanics.FiniteWell.isLevel_iff_cos`

**One condition for both kinds of state.** On the `n`-th quarter wave, `u` is a level exactly
when `u = D cos(u - nπ/2)`. Even `n` gives the even states and odd `n` the odd ones.

```lean
theorem PhyslibQuantumMechanics.FiniteWell.isLevel_iff_cos {D u : ℝ} (hu : 0 < u) (huD : u < D) {n : ℕ}
  (h0 : ↑n * (Real.pi / 2) < u) (h1 : u < (↑n + 1) * (Real.pi / 2)) :
  PhyslibQuantumMechanics.FiniteWell.IsLevel D u ↔ u = D * Real.cos (u - ↑n * (Real.pi / 2))
```

Hypotheses:

- `hu : 0 < u`
- `huD : u < D`
- `h0 : ↑n * (Real.pi / 2) < u`
- `h1 : u < (↑n + 1) * (Real.pi / 2)`

## B. Counting

### `PhyslibQuantumMechanics.FiniteWell.exists_unique_level`

**One level on each quarter wave** that starts below `D`.

```lean
theorem PhyslibQuantumMechanics.FiniteWell.exists_unique_level {D : ℝ} {n : ℕ}
  (hn : ↑n * (Real.pi / 2) < D) :
  ∃! u,
    PhyslibQuantumMechanics.FiniteWell.IsLevel D u ∧
      ↑n * (Real.pi / 2) < u ∧ u < (↑n + 1) * (Real.pi / 2)
```

Hypotheses:

- `hn : ↑n * (Real.pi / 2) < D`

### `PhyslibQuantumMechanics.FiniteWell.not_isLevel_quarter`

No level sits exactly on a multiple of `π/2`.

```lean
theorem PhyslibQuantumMechanics.FiniteWell.not_isLevel_quarter {D : ℝ} (n : ℕ) :
  ¬PhyslibQuantumMechanics.FiniteWell.IsLevel D (↑n * (Real.pi / 2))
```

### `PhyslibQuantumMechanics.FiniteWell.level_quarter`

Every level lies strictly inside one quarter wave, numbered by `⌊2u/π⌋`.

```lean
theorem PhyslibQuantumMechanics.FiniteWell.level_quarter {D u : ℝ}
  (h : PhyslibQuantumMechanics.FiniteWell.IsLevel D u) :
  ↑⌊2 * u / Real.pi⌋₊ * (Real.pi / 2) < u ∧ u < (↑⌊2 * u / Real.pi⌋₊ + 1) * (Real.pi / 2)
```

Hypotheses:

- `h : PhyslibQuantumMechanics.FiniteWell.IsLevel D u`

### `PhyslibQuantumMechanics.FiniteWell.ncard_levels`

**The number of bound states is `⌈2D/π⌉`.**

```lean
theorem PhyslibQuantumMechanics.FiniteWell.ncard_levels (D : ℝ) :
  {u | PhyslibQuantumMechanics.FiniteWell.IsLevel D u}.ncard = ⌈2 * D / Real.pi⌉₊
```

### `PhyslibQuantumMechanics.FiniteWell.one_le_ncard_levels`

There is always at least one bound state.

```lean
theorem PhyslibQuantumMechanics.FiniteWell.one_le_ncard_levels {D : ℝ} (hD : 0 < D) :
  1 ≤ {u | PhyslibQuantumMechanics.FiniteWell.IsLevel D u}.ncard
```

Hypotheses:

- `hD : 0 < D`

### `PhyslibQuantumMechanics.FiniteWell.level_lt_hardBox`

**Below the hard box.** The level on the `n`-th quarter wave (`n = 0, 1, …`) has `u` below
`(n+1)π/2`, the value for level `n + 1` of a box of width `2b` with hard walls.

```lean
theorem PhyslibQuantumMechanics.FiniteWell.level_lt_hardBox {D u : ℝ}
  (h : PhyslibQuantumMechanics.FiniteWell.IsLevel D u) :
  u < ↑(⌊2 * u / Real.pi⌋₊ + 1) * (Real.pi / 2)
```

Hypotheses:

- `h : PhyslibQuantumMechanics.FiniteWell.IsLevel D u`

### `PhyslibQuantumMechanics.FiniteWell.energy_lt_hardBox`

In terms of energy, `E = ħ²u²/(2mb²)` is below `ħ²((n+1)π/2)²/(2mb²)`.

```lean
theorem PhyslibQuantumMechanics.FiniteWell.energy_lt_hardBox {ħ m b D u : ℝ} (hħ : ħ ≠ 0) (hm : 0 < m)
  (hb : b ≠ 0) (h : PhyslibQuantumMechanics.FiniteWell.IsLevel D u) :
  ħ ^ 2 * u ^ 2 / (2 * m * b ^ 2) <
    ħ ^ 2 * (↑(⌊2 * u / Real.pi⌋₊ + 1) * (Real.pi / 2)) ^ 2 / (2 * m * b ^ 2)
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hm : 0 < m`
- `hb : b ≠ 0`
- `h : PhyslibQuantumMechanics.FiniteWell.IsLevel D u`

## C. Normalisation and tails

### `PhyslibQuantumMechanics.FiniteWell.integral_sin_sq_mul`

```lean
theorem PhyslibQuantumMechanics.FiniteWell.integral_sin_sq_mul {k : ℝ} (hk : k ≠ 0) (b : ℝ) :
  ∫ (x : ℝ) in -b..b, Real.sin (k * x) ^ 2 = b - Real.sin (k * b) * Real.cos (k * b) / k
```

Hypotheses:

- `hk : k ≠ 0`

### `PhyslibQuantumMechanics.FiniteWell.integral_cos_sq_mul`

```lean
theorem PhyslibQuantumMechanics.FiniteWell.integral_cos_sq_mul {k : ℝ} (hk : k ≠ 0) (b : ℝ) :
  ∫ (x : ℝ) in -b..b, Real.cos (k * x) ^ 2 = b + Real.sin (k * b) * Real.cos (k * b) / k
```

Hypotheses:

- `hk : k ≠ 0`

### `PhyslibQuantumMechanics.FiniteWell.integral_tail`

`∫_b^∞ e^{-2κ(x-b)} dx = 1/(2κ)`.

```lean
theorem PhyslibQuantumMechanics.FiniteWell.integral_tail {κ : ℝ} (hκ : 0 < κ) (b : ℝ) :
  ∫ (x : ℝ) in Set.Ioi b, Real.exp (-(2 * κ) * (x - b)) = 1 / (2 * κ)
```

Hypotheses:

- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.FiniteWell.odd_normalisation`

**Normalisation of an odd state.** With `C sin kx` inside and tails that start at
`±C sin kb`, the total is `C² (b + 1/κ)`. The two tails have the same weight.

```lean
theorem PhyslibQuantumMechanics.FiniteWell.odd_normalisation {k κ b C : ℝ} (hk : k ≠ 0) (hκ : 0 < κ)
  (h : κ * Real.sin (k * b) = -(k * Real.cos (k * b))) :
  (∫ (x : ℝ) in -b..b, (C * Real.sin (k * x)) ^ 2) +
      2 * ∫ (x : ℝ) in Set.Ioi b, (C * Real.sin (k * b)) ^ 2 * Real.exp (-(2 * κ) * (x - b)) =
    C ^ 2 * (b + 1 / κ)
```

Hypotheses:

- `hk : k ≠ 0`
- `hκ : 0 < κ`
- `h : κ * Real.sin (k * b) = -(k * Real.cos (k * b))`

### `PhyslibQuantumMechanics.FiniteWell.even_normalisation`

**Normalisation of an even state**, again `C² (b + 1/κ)`.

```lean
theorem PhyslibQuantumMechanics.FiniteWell.even_normalisation {k κ b C : ℝ} (hk : k ≠ 0) (hκ : 0 < κ)
  (h : κ * Real.cos (k * b) = k * Real.sin (k * b)) :
  (∫ (x : ℝ) in -b..b, (C * Real.cos (k * x)) ^ 2) +
      2 * ∫ (x : ℝ) in Set.Ioi b, (C * Real.cos (k * b)) ^ 2 * Real.exp (-(2 * κ) * (x - b)) =
    C ^ 2 * (b + 1 / κ)
```

Hypotheses:

- `hk : k ≠ 0`
- `hκ : 0 < κ`
- `h : κ * Real.cos (k * b) = k * Real.sin (k * b)`

### `PhyslibQuantumMechanics.FiniteWell.tail_density_normalised`

The density `2κ e^{-2κs}` of the distance outside the well is normalised.

```lean
theorem PhyslibQuantumMechanics.FiniteWell.tail_density_normalised {κ : ℝ} (hκ : 0 < κ) :
  ∫ (s : ℝ) in Set.Ioi 0, 2 * κ * Real.exp (-(2 * κ) * s) = 1
```

Hypotheses:

- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.FiniteWell.tail_probability`

**Probability of a window outside the well**, `e^{-2κl}(1 - e^{-2κw})`.

```lean
theorem PhyslibQuantumMechanics.FiniteWell.tail_probability (κ l w : ℝ) :
  ∫ (s : ℝ) in l..l + w, 2 * κ * Real.exp (-(2 * κ) * s) =
    Real.exp (-(2 * κ) * l) * (1 - Real.exp (-(2 * κ) * w))
```
