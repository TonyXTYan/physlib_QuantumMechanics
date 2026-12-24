# Means and spreads of simple shapes

Module `PhyslibQuantumMechanics.OneDimension.SimpleShapes`, source [`PhyslibQuantumMechanics/OneDimension/SimpleShapes.lean`](../../../PhyslibQuantumMechanics/OneDimension/SimpleShapes.lean).

## Overview

Normalisation, mean and spread of the densities `|ψ|²` that are used as first examples: a flat
density, an arc, a triangle, a cusp and a power.

## Key results

* `uniform_mean`, `uniform_variance`, `uniform_spread` : a flat density on `[0, L]` has mean `L/2`
  and spread `L/√12`.
* `arc_*` : `(√3/2) √(1-x²)` on `[-1, 1]` is normalised, has variance `1/5` and
  `P(-d, d) = (3/2)(d - d³/3)`.
* `triangle_*` : a triangular amplitude on `[0, 1]` with its apex at `a` has probability `a` to the
  left of the apex and mean `1/4 + a/2`.
* `cusp_*` : `√λ e^{-λ|x|}` is normalised, has mean zero and spread `1/(√2 λ)`.
* `power_*` : a density proportional to `p²` on `[0, b]` has `|A|² = 3/b³` and variance `3b²/80`.
* `mean_quadratic_force` : for `F(x) = -3x²`, `⟨F⟩ - F(⟨x⟩) = -3(Δx)²`.

## A. Flat density

### `PhyslibQuantumMechanics.SimpleShapes.uniform_mean`

A flat density on `[0, L]` has mean `L/2`.

```lean
theorem PhyslibQuantumMechanics.SimpleShapes.uniform_mean {L : ℝ} (hL : L ≠ 0) :
  ∫ (x : ℝ) in 0..L, x * (1 / L) = L / 2
```

Hypotheses:

- `hL : L ≠ 0`

### `PhyslibQuantumMechanics.SimpleShapes.uniform_variance`

A flat density on `[0, L]` has variance `L²/12`.

```lean
theorem PhyslibQuantumMechanics.SimpleShapes.uniform_variance {L : ℝ} (hL : L ≠ 0) :
  ∫ (x : ℝ) in 0..L, (x - L / 2) ^ 2 * (1 / L) = L ^ 2 / 12
```

Hypotheses:

- `hL : L ≠ 0`

### `PhyslibQuantumMechanics.SimpleShapes.uniform_spread`

Its spread is `L/√12`.

```lean
theorem PhyslibQuantumMechanics.SimpleShapes.uniform_spread {L : ℝ} (hL : 0 < L) :
  √(∫ (x : ℝ) in 0..L, (x - L / 2) ^ 2 * (1 / L)) = L / √12
```

Hypotheses:

- `hL : 0 < L`

## B. An arc

### `PhyslibQuantumMechanics.SimpleShapes.arc_density`

The density of `(√3/2) √(1-x²)` is `(3/4)(1-x²)`.

```lean
theorem PhyslibQuantumMechanics.SimpleShapes.arc_density {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
  (√3 / 2 * √(1 - x ^ 2)) ^ 2 = 3 / 4 * (1 - x ^ 2)
```

Hypotheses:

- `hx : x ∈ Set.Icc (-1) 1`

### `PhyslibQuantumMechanics.SimpleShapes.arc_upTo`

```lean
theorem PhyslibQuantumMechanics.SimpleShapes.arc_upTo (d : ℝ) :
  ∫ (x : ℝ) in -d..d, 3 / 4 * (1 - x ^ 2) = 3 / 2 * (d - d ^ 3 / 3)
```

### `PhyslibQuantumMechanics.SimpleShapes.arc_normalised`

The arc is normalised by `A = √3/2`.

```lean
theorem PhyslibQuantumMechanics.SimpleShapes.arc_normalised :
  ∫ (x : ℝ) in -1..1, (√3 / 2 * √(1 - x ^ 2)) ^ 2 = 1
```

### `PhyslibQuantumMechanics.SimpleShapes.arc_probability`

The arc has `P(-d, d) = (3/2)(d - d³/3)` for `0 ≤ d ≤ 1`.

```lean
theorem PhyslibQuantumMechanics.SimpleShapes.arc_probability {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) :
  ∫ (x : ℝ) in -d..d, (√3 / 2 * √(1 - x ^ 2)) ^ 2 = 3 / 2 * (d - d ^ 3 / 3)
```

Hypotheses:

- `h0 : 0 ≤ d`
- `h1 : d ≤ 1`

### `PhyslibQuantumMechanics.SimpleShapes.arc_variance`

The arc has variance `1/5` (its mean is zero by symmetry).

```lean
theorem PhyslibQuantumMechanics.SimpleShapes.arc_variance :
  ∫ (x : ℝ) in -1..1, x ^ 2 * (√3 / 2 * √(1 - x ^ 2)) ^ 2 = 1 / 5
```

## C. A triangle with its apex at `a`

### `PhyslibQuantumMechanics.SimpleShapes.triangle_left`

The rising side `√3 x/a` on `[0, a]`: probability, first and second moments.

```lean
theorem PhyslibQuantumMechanics.SimpleShapes.triangle_left {a : ℝ} (ha : a ≠ 0) :
  ∫ (x : ℝ) in 0..a, (√3 * (x / a)) ^ 2 = a ∧
    ∫ (x : ℝ) in 0..a, x * (√3 * (x / a)) ^ 2 = 3 / 4 * a ^ 2 ∧
      ∫ (x : ℝ) in 0..a, x ^ 2 * (√3 * (x / a)) ^ 2 = 3 / 5 * a ^ 3
```

Hypotheses:

- `ha : a ≠ 0`

### `PhyslibQuantumMechanics.SimpleShapes.triangle_right`

The falling side `√3 (1-x)/(1-a)` on `[a, 1]`: probability, first and second moments.

```lean
theorem PhyslibQuantumMechanics.SimpleShapes.triangle_right {a : ℝ} (ha : a ≠ 1) :
  ∫ (x : ℝ) in a..1, (√3 * ((1 - x) / (1 - a))) ^ 2 = 1 - a ∧
    ∫ (x : ℝ) in a..1, x * (√3 * ((1 - x) / (1 - a))) ^ 2 = 1 - a - 3 / 4 * (1 - a) ^ 2 ∧
      ∫ (x : ℝ) in a..1, x ^ 2 * (√3 * ((1 - x) / (1 - a))) ^ 2 =
        1 - a - 3 / 2 * (1 - a) ^ 2 + 3 / 5 * (1 - a) ^ 3
```

Hypotheses:

- `ha : a ≠ 1`

### `PhyslibQuantumMechanics.SimpleShapes.triangle_moments`

**The triangle**: total probability one, probability `a` to the left of the apex, mean
`1/4 + a/2`, and second moment `(1 + 2a + 3a²)/10`.

```lean
theorem PhyslibQuantumMechanics.SimpleShapes.triangle_moments {a : ℝ} (h0 : a ≠ 0) (h1 : a ≠ 1) :
  (∫ (x : ℝ) in 0..a, (√3 * (x / a)) ^ 2) + ∫ (x : ℝ) in a..1, (√3 * ((1 - x) / (1 - a))) ^ 2 = 1 ∧
    (∫ (x : ℝ) in 0..a, x * (√3 * (x / a)) ^ 2) +
          ∫ (x : ℝ) in a..1, x * (√3 * ((1 - x) / (1 - a))) ^ 2 =
        1 / 4 + a / 2 ∧
      (∫ (x : ℝ) in 0..a, x ^ 2 * (√3 * (x / a)) ^ 2) +
          ∫ (x : ℝ) in a..1, x ^ 2 * (√3 * ((1 - x) / (1 - a))) ^ 2 =
        (1 + 2 * a + 3 * a ^ 2) / 10
```

Hypotheses:

- `h0 : a ≠ 0`
- `h1 : a ≠ 1`

## D. A cusp

### `PhyslibQuantumMechanics.SimpleShapes.integrableOn_pow_mul_exp`

```lean
theorem PhyslibQuantumMechanics.SimpleShapes.integrableOn_pow_mul_exp {c : ℝ} (hc : 0 < c) (n : ℕ) :
  MeasureTheory.IntegrableOn (fun x => x ^ n * Real.exp (-c * x)) (Set.Ioi 0) MeasureTheory.volume
```

Hypotheses:

- `hc : 0 < c`

### `PhyslibQuantumMechanics.SimpleShapes.integral_exp_half`

`∫₀^∞ e^{-cx} dx = 1/c`.

```lean
theorem PhyslibQuantumMechanics.SimpleShapes.integral_exp_half {c : ℝ} (hc : 0 < c) :
  ∫ (x : ℝ) in Set.Ioi 0, Real.exp (-c * x) = 1 / c
```

Hypotheses:

- `hc : 0 < c`

### `PhyslibQuantumMechanics.SimpleShapes.integral_sq_mul_exp_half`

`∫₀^∞ x² e^{-cx} dx = 2/c³`.

```lean
theorem PhyslibQuantumMechanics.SimpleShapes.integral_sq_mul_exp_half {c : ℝ} (hc : 0 < c) :
  ∫ (x : ℝ) in Set.Ioi 0, x ^ 2 * Real.exp (-c * x) = 2 / c ^ 3
```

Hypotheses:

- `hc : 0 < c`

### `PhyslibQuantumMechanics.SimpleShapes.cusp_density`

The density of the cusp `√λ e^{-λ|x|}`.

```lean
theorem PhyslibQuantumMechanics.SimpleShapes.cusp_density {l : ℝ} (hl : 0 < l) (x : ℝ) :
  (√l * Real.exp (-l * |x|)) ^ 2 = l * Real.exp (-(2 * l) * |x|)
```

Hypotheses:

- `hl : 0 < l`

### `PhyslibQuantumMechanics.SimpleShapes.cusp_normalised`

**The cusp is normalised**, `∫ λ e^{-2λ|x|} = 1`.

```lean
theorem PhyslibQuantumMechanics.SimpleShapes.cusp_normalised {l : ℝ} (hl : 0 < l) :
  ∫ (x : ℝ), (√l * Real.exp (-l * |x|)) ^ 2 = 1
```

Hypotheses:

- `hl : 0 < l`

### `PhyslibQuantumMechanics.SimpleShapes.cusp_mean`

The mean position of the cusp is zero.

```lean
theorem PhyslibQuantumMechanics.SimpleShapes.cusp_mean (l : ℝ) :
  ∫ (x : ℝ), x * (√l * Real.exp (-l * |x|)) ^ 2 = 0
```

### `PhyslibQuantumMechanics.SimpleShapes.cusp_variance`

**The spread of the cusp**: `⟨x²⟩ = 1/(2λ²)`, so `Δx = 1/(√2 λ)`.

```lean
theorem PhyslibQuantumMechanics.SimpleShapes.cusp_variance {l : ℝ} (hl : 0 < l) :
  ∫ (x : ℝ), x ^ 2 * (√l * Real.exp (-l * |x|)) ^ 2 = 1 / (2 * l ^ 2)
```

Hypotheses:

- `hl : 0 < l`

### `PhyslibQuantumMechanics.SimpleShapes.cusp_spread`

`√(1/(2λ²)) = 1/(√2 λ)`.

```lean
theorem PhyslibQuantumMechanics.SimpleShapes.cusp_spread {l : ℝ} (hl : 0 < l) :
  √(1 / (2 * l ^ 2)) = 1 / (√2 * l)
```

Hypotheses:

- `hl : 0 < l`

## E. A power

### `PhyslibQuantumMechanics.SimpleShapes.power_normalised`

The amplitude `A p e^{-ip}` on `[0, b]` is normalised by `|A|² = 3/b³`. The phase plays no
part.

```lean
theorem PhyslibQuantumMechanics.SimpleShapes.power_normalised {b : ℝ} (hb : b ≠ 0) (A : ℂ)
  (hA : Complex.normSq A = 3 / b ^ 3) :
  ∫ (p : ℝ) in 0..b, Complex.normSq (A * ↑p * Complex.exp (↑(-p) * Complex.I)) = 1
```

Hypotheses:

- `hb : b ≠ 0`
- `hA : Complex.normSq A = 3 / b ^ 3`

### `PhyslibQuantumMechanics.SimpleShapes.power_moments`

For the density `3p²/b³` on `[0, b]`: mean `3b/4` and variance `3b²/80`.

```lean
theorem PhyslibQuantumMechanics.SimpleShapes.power_moments {b : ℝ} (hb : b ≠ 0) :
  ∫ (p : ℝ) in 0..b, p * (3 / b ^ 3 * p ^ 2) = 3 / 4 * b ∧
    (∫ (p : ℝ) in 0..b, p ^ 2 * (3 / b ^ 3 * p ^ 2)) - (3 / 4 * b) ^ 2 = 3 * b ^ 2 / 80
```

Hypotheses:

- `hb : b ≠ 0`

## F. A force that is not linear

### `PhyslibQuantumMechanics.SimpleShapes.mean_quadratic_force`

**The mean force is not the force at the mean.** For `F(x) = -3x²` and a normalised density `ρ`
with mean `X`, `⟨F⟩ - F(X) = -3 ∫ (x-X)² ρ`.

```lean
theorem PhyslibQuantumMechanics.SimpleShapes.mean_quadratic_force {ρ : ℝ → ℝ} {X : ℝ}
  (h0 : MeasureTheory.Integrable ρ MeasureTheory.volume)
  (h1 : MeasureTheory.Integrable (fun x => x * ρ x) MeasureTheory.volume)
  (h2 : MeasureTheory.Integrable (fun x => x ^ 2 * ρ x) MeasureTheory.volume)
  (hn : ∫ (x : ℝ), ρ x = 1) (hX : ∫ (x : ℝ), x * ρ x = X) :
  (∫ (x : ℝ), -3 * x ^ 2 * ρ x) - -3 * X ^ 2 = -3 * ∫ (x : ℝ), (x - X) ^ 2 * ρ x
```

Hypotheses:

- `h0 : MeasureTheory.Integrable ρ MeasureTheory.volume`
- `h1 : MeasureTheory.Integrable (fun x => x * ρ x) MeasureTheory.volume`
- `h2 : MeasureTheory.Integrable (fun x => x ^ 2 * ρ x) MeasureTheory.volume`
- `hn : ∫ (x : ℝ), ρ x = 1`
- `hX : ∫ (x : ℝ), x * ρ x = X`
