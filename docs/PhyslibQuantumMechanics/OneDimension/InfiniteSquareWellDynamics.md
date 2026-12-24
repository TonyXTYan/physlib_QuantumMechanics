# Superpositions of levels in the infinite square well: beats and revivals

Module `PhyslibQuantumMechanics.OneDimension.InfiniteSquareWellDynamics`, source [`PhyslibQuantumMechanics/OneDimension/InfiniteSquareWellDynamics.lean`](../../../PhyslibQuantumMechanics/OneDimension/InfiniteSquareWellDynamics.lean).

## Overview

A superposition `Ψ(x,t) = ∑ cₙ e^{-iEₙt/ħ} ψₙ(x)` of finitely many levels of the well `0 ≤ x ≤ L`.
For two levels only the relative phase `θ` matters, and it grows as `(E₂ - E₁)t/ħ`.

## Key results

* `integral_x_two`, `mean_x_one_two` : with weights `c₁²`, `c₂²` on levels 1 and 2 and relative
  phase `θ`, `⟨x⟩ = L/2 - (32L/9π²) c₁c₂ cos θ`.
* `probability_left_one_two` : the left half has probability `1/2 + 2c₁c₂ cos θ · 4/(3π)`.
* `mean_p_one_two`, `abs_mean_p_one_two_le` : `⟨p⟩ = (16ħ/3L) c₁c₂ sin θ`, at most `8ħ/(3L)`.
* `evolve_revival` : every superposition returns to itself after `T = 2πħ/E₁`.
* `evolve_half_revival` : at `T/2` it is minus its mirror image about the centre.
* `evolve_odd_levels` : with odd levels only, the state returns up to a phase after `T/8`.

## Hypotheses

`L > 0`, finitely many levels. Amplitudes of the two-level state are real numbers `c₁`, `c₂` and the
phase is written separately, which is the general case up to a common phase.

## A. Two levels

### `PhyslibQuantumMechanics.InfiniteSquareWell.twoLevel`

The state `c₁ ψₘ + c₂ e^{-iθ} ψₙ`.

```lean
def PhyslibQuantumMechanics.InfiniteSquareWell.twoLevel (L : ℝ) (m n : ℕ) (c₁ c₂ θ x : ℝ) : ℂ
```

Definition:

```lean
noncomputable def twoLevel (L : ℝ) (m n : ℕ) (c₁ c₂ θ x : ℝ) : ℂ :=
  c₁ * (eigenfunction L m x : ℂ) + c₂ * Complex.exp (-(θ * Complex.I)) * (eigenfunction L n x : ℂ)
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.twoLevelDeriv`

Its derivative `c₁ ψₘ' + c₂ e^{-iθ} ψₙ'`.

```lean
def PhyslibQuantumMechanics.InfiniteSquareWell.twoLevelDeriv (L : ℝ) (m n : ℕ) (c₁ c₂ θ x : ℝ) : ℂ
```

Definition:

```lean
noncomputable def twoLevelDeriv (L : ℝ) (m n : ℕ) (c₁ c₂ θ x : ℝ) : ℂ :=
  c₁ * (eigenfunctionDeriv L m x : ℂ) +
    c₂ * Complex.exp (-(θ * Complex.I)) * (eigenfunctionDeriv L n x : ℂ)
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.hasDerivAt_twoLevel`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.hasDerivAt_twoLevel {L : ℝ} (m n : ℕ) (c₁ c₂ θ x : ℝ) :
  HasDerivAt (PhyslibQuantumMechanics.InfiniteSquareWell.twoLevel L m n c₁ c₂ θ)
    (PhyslibQuantumMechanics.InfiniteSquareWell.twoLevelDeriv L m n c₁ c₂ θ x) x
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.exp_neg_phase`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.exp_neg_phase (θ : ℝ) :
  Complex.exp (-(↑θ * Complex.I)) = ↑(Real.cos θ) - ↑(Real.sin θ) * Complex.I
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.norm_sq_twoLevel`

The density of two levels: `c₁²ψₘ² + c₂²ψₙ² + 2c₁c₂ cos θ ψₘψₙ`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.norm_sq_twoLevel {L : ℝ} (m n : ℕ) (c₁ c₂ θ x : ℝ) :
  ‖PhyslibQuantumMechanics.InfiniteSquareWell.twoLevel L m n c₁ c₂ θ x‖ ^ 2 =
    c₁ ^ 2 * PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L m x ^ 2 +
        c₂ ^ 2 * PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n x ^ 2 +
      2 * c₁ * c₂ * Real.cos θ *
        (PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L m x *
          PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n x)
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.integral_norm_sq_twoLevel`

The state is normalised when `c₁² + c₂² = 1`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.integral_norm_sq_twoLevel {L : ℝ} (hL : 0 < L) {m n : ℕ}
  (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≠ n) (c₁ c₂ θ : ℝ) :
  ∫ (x : ℝ) in 0..L, ‖PhyslibQuantumMechanics.InfiniteSquareWell.twoLevel L m n c₁ c₂ θ x‖ ^ 2 =
    c₁ ^ 2 + c₂ ^ 2
```

Hypotheses:

- `hL : 0 < L`
- `hm : 1 ≤ m`
- `hn : 1 ≤ n`
- `hmn : m ≠ n`

### `PhyslibQuantumMechanics.InfiniteSquareWell.integral_x_two`

**Mean position of two levels**: `⟨x⟩ = (c₁² + c₂²) L/2 + 2c₁c₂ cos θ ⟨m|x|n⟩`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.integral_x_two {L : ℝ} (hL : 0 < L) {m n : ℕ}
  (hm : 1 ≤ m) (hn : 1 ≤ n) (c₁ c₂ θ : ℝ) :
  ∫ (x : ℝ) in 0..L, x * ‖PhyslibQuantumMechanics.InfiniteSquareWell.twoLevel L m n c₁ c₂ θ x‖ ^ 2 =
    (c₁ ^ 2 + c₂ ^ 2) * (L / 2) +
      2 * c₁ * c₂ * Real.cos θ * PhyslibQuantumMechanics.InfiniteSquareWell.positionElement L m n
```

Hypotheses:

- `hL : 0 < L`
- `hm : 1 ≤ m`
- `hn : 1 ≤ n`

### `PhyslibQuantumMechanics.InfiniteSquareWell.mean_x_one_two`

**Beats of levels 1 and 2.** `⟨x⟩ = L/2 - (32L/9π²) c₁c₂ cos θ`. With `c₁c₂ = √(p(1-p))` this
swings by `32√(p(1-p))/9π²` of the width on each side of the centre.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.mean_x_one_two {L : ℝ} (hL : 0 < L) {c₁ c₂ : ℝ}
  (hc : c₁ ^ 2 + c₂ ^ 2 = 1) (θ : ℝ) :
  ∫ (x : ℝ) in 0..L, x * ‖PhyslibQuantumMechanics.InfiniteSquareWell.twoLevel L 1 2 c₁ c₂ θ x‖ ^ 2 =
    L / 2 - 32 * L / (9 * Real.pi ^ 2) * (c₁ * c₂) * Real.cos θ
```

Hypotheses:

- `hL : 0 < L`
- `hc : c₁ ^ 2 + c₂ ^ 2 = 1`

### `PhyslibQuantumMechanics.InfiniteSquareWell.probability_left_one_two`

**Probability in the left half** for levels 1 and 2: `1/2 + 2c₁c₂ cos θ · 4/(3π)`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.probability_left_one_two {L : ℝ} (hL : 0 < L) {c₁ c₂ : ℝ}
  (hc : c₁ ^ 2 + c₂ ^ 2 = 1) (θ : ℝ) :
  ∫ (x : ℝ) in 0..L / 2, ‖PhyslibQuantumMechanics.InfiniteSquareWell.twoLevel L 1 2 c₁ c₂ θ x‖ ^ 2 =
    1 / 2 + 2 * c₁ * c₂ * Real.cos θ * (4 / (3 * Real.pi))
```

Hypotheses:

- `hL : 0 < L`
- `hc : c₁ ^ 2 + c₂ ^ 2 = 1`

### `PhyslibQuantumMechanics.InfiniteSquareWell.min_probability_left`

With equal weights the left-half probability never drops below `1/2 - 4/(3π)`, which lies
between `0.0755` and `0.0757`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.min_probability_left :
  755e-4 < 1 / 2 - 4 / (3 * Real.pi) ∧ 1 / 2 - 4 / (3 * Real.pi) < 757e-4
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.integral_p_two`

**Mean momentum of two levels**, `⟨p⟩ = ∫ conj Ψ (-iħ Ψ')`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.integral_p_two {L : ℝ} (hL : 0 < L) (ħ : ℝ) {m n : ℕ}
  (c₁ c₂ θ : ℝ) :
  ∫ (x : ℝ) in 0..L,
      (starRingEnd ℂ) (PhyslibQuantumMechanics.InfiniteSquareWell.twoLevel L m n c₁ c₂ θ x) *
        (-(Complex.I * ↑ħ) *
          PhyslibQuantumMechanics.InfiniteSquareWell.twoLevelDeriv L m n c₁ c₂ θ x) =
    ↑c₁ * ↑c₂ *
      (Complex.exp (-(↑θ * Complex.I)) *
          PhyslibQuantumMechanics.InfiniteSquareWell.momentumElement ħ L m n +
        Complex.exp (↑θ * Complex.I) *
          PhyslibQuantumMechanics.InfiniteSquareWell.momentumElement ħ L n m)
```

Hypotheses:

- `hL : 0 < L`

### `PhyslibQuantumMechanics.InfiniteSquareWell.mean_p_one_two`

For levels 1 and 2, `⟨p⟩ = (16ħ/3L) c₁c₂ sin θ`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.mean_p_one_two {L : ℝ} (hL : 0 < L) (ħ c₁ c₂ θ : ℝ) :
  ∫ (x : ℝ) in 0..L,
      (starRingEnd ℂ) (PhyslibQuantumMechanics.InfiniteSquareWell.twoLevel L 1 2 c₁ c₂ θ x) *
        (-(Complex.I * ↑ħ) *
          PhyslibQuantumMechanics.InfiniteSquareWell.twoLevelDeriv L 1 2 c₁ c₂ θ x) =
    ↑(16 * ħ / (3 * L) * (c₁ * c₂) * Real.sin θ)
```

Hypotheses:

- `hL : 0 < L`

### `PhyslibQuantumMechanics.InfiniteSquareWell.abs_mean_p_one_two_le`

**The largest mean momentum** of levels 1 and 2 is `8ħ/(3L)`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.abs_mean_p_one_two_le {L : ℝ} (hL : 0 < L) {ħ c₁ c₂ : ℝ}
  (hħ : 0 ≤ ħ) (hc : c₁ ^ 2 + c₂ ^ 2 = 1) (θ : ℝ) :
  |16 * ħ / (3 * L) * (c₁ * c₂) * Real.sin θ| ≤ 8 * ħ / (3 * L)
```

Hypotheses:

- `hL : 0 < L`
- `hħ : 0 ≤ ħ`
- `hc : c₁ ^ 2 + c₂ ^ 2 = 1`

### `PhyslibQuantumMechanics.InfiniteSquareWell.mean_p_one_two_max`

The bound is reached with equal weights at `θ = π/2`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.mean_p_one_two_max {L : ℝ} (hL : 0 < L) (ħ : ℝ) :
  16 * ħ / (3 * L) * (√(1 / 2) * √(1 / 2)) * Real.sin (Real.pi / 2) = 8 * ħ / (3 * L)
```

Hypotheses:

- `hL : 0 < L`

## B. Real amplitudes on many levels

### `PhyslibQuantumMechanics.InfiniteSquareWell.integral_x_mul_sum_sq`

**Mean position of a real superposition**: `⟨x⟩ = ∑ₘ ∑ₙ cₘ cₙ ⟨m|x|n⟩`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.integral_x_mul_sum_sq (L : ℝ) (s : Finset ℕ)
  (c : ℕ → ℝ) :
  ∫ (x : ℝ) in 0..L,
      x * (∑ n ∈ s, c n * PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n x) ^ 2 =
    ∑ m ∈ s, ∑ n ∈ s, c m * c n * PhyslibQuantumMechanics.InfiniteSquareWell.positionElement L m n
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.mean_x_equal_one_two_three`

Levels 1, 2 and 3 with equal amplitudes: `⟨x⟩ = L (1/2 - 1664/(675π²))`, about a quarter of
the width.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.mean_x_equal_one_two_three {L : ℝ} (hL : 0 < L) :
  ∫ (x : ℝ) in 0..L,
      x *
        (∑ n ∈ {1, 2, 3},
            √(1 / 3) * PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n x) ^
          2 =
    L * (1 / 2 - 1664 / (675 * Real.pi ^ 2))
```

Hypotheses:

- `hL : 0 < L`

## C. Revivals

### `PhyslibQuantumMechanics.InfiniteSquareWell.evolveBox`

`Ψ(x,t) = ∑_{n ∈ s} cₙ e^{-iEₙt/ħ} ψₙ(x)`.

```lean
def PhyslibQuantumMechanics.InfiniteSquareWell.evolveBox (ħ m L : ℝ) (s : Finset ℕ) (c : ℕ → ℂ)
  (t x : ℝ) : ℂ
```

Definition:

```lean
noncomputable def evolveBox (ħ m L : ℝ) (s : Finset ℕ) (c : ℕ → ℂ) (t x : ℝ) : ℂ :=
  ∑ n ∈ s, c n * Complex.exp (-(Complex.I * energy ħ m L n / ħ) * t) * (eigenfunction L n x : ℂ)
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.revivalTime`

The revival time `T = 2πħ/E₁ = h/E₁`.

```lean
def PhyslibQuantumMechanics.InfiniteSquareWell.revivalTime (ħ m L : ℝ) : ℝ
```

Definition:

```lean
noncomputable def revivalTime (ħ m L : ℝ) : ℝ := 2 * π * ħ / energy ħ m L 1
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.revivalTime_eq`

`T = 4mL²/(πħ)`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.revivalTime_eq {ħ L m : ℝ} (hħ : ħ ≠ 0) (hL : L ≠ 0)
  (hm : m ≠ 0) :
  PhyslibQuantumMechanics.InfiniteSquareWell.revivalTime ħ m L = 4 * m * L ^ 2 / (Real.pi * ħ)
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hL : L ≠ 0`
- `hm : m ≠ 0`

### `PhyslibQuantumMechanics.InfiniteSquareWell.phase_revival`

After the fraction `r` of the revival time level `n` has turned by `2πn²r`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.phase_revival {ħ L m : ℝ} (hħ : ħ ≠ 0) (hL : L ≠ 0)
  (hm : m ≠ 0) (r : ℝ) (n : ℕ) :
  -(Complex.I * ↑(PhyslibQuantumMechanics.InfiniteSquareWell.energy ħ m L n) / ↑ħ) *
      ↑(r * PhyslibQuantumMechanics.InfiniteSquareWell.revivalTime ħ m L) =
    -(↑(2 * Real.pi * ↑n ^ 2 * r) * Complex.I)
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hL : L ≠ 0`
- `hm : m ≠ 0`

### `PhyslibQuantumMechanics.InfiniteSquareWell.evolve_revival`

**Revival.** Every superposition of levels returns to itself after `T = h/E₁`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.evolve_revival {ħ L m : ℝ} (hħ : ħ ≠ 0) (hL : L ≠ 0)
  (hm : m ≠ 0) (s : Finset ℕ) (c : ℕ → ℂ) (x : ℝ) :
  PhyslibQuantumMechanics.InfiniteSquareWell.evolveBox ħ m L s c
      (PhyslibQuantumMechanics.InfiniteSquareWell.revivalTime ħ m L) x =
    PhyslibQuantumMechanics.InfiniteSquareWell.evolveBox ħ m L s c 0 x
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hL : L ≠ 0`
- `hm : m ≠ 0`

### `PhyslibQuantumMechanics.InfiniteSquareWell.evolve_half_revival`

**Mirror image at half the revival time.** `Ψ(x, T/2) = -Ψ(L - x, 0)`, so the density is
reflected about the centre.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.evolve_half_revival {ħ L m : ℝ} (hħ : ħ ≠ 0) (hL : L ≠ 0)
  (hm : m ≠ 0) (s : Finset ℕ) (c : ℕ → ℂ) (x : ℝ) :
  PhyslibQuantumMechanics.InfiniteSquareWell.evolveBox ħ m L s c
      (1 / 2 * PhyslibQuantumMechanics.InfiniteSquareWell.revivalTime ħ m L) x =
    -PhyslibQuantumMechanics.InfiniteSquareWell.evolveBox ħ m L s c 0 (L - x)
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hL : L ≠ 0`
- `hm : m ≠ 0`

### `PhyslibQuantumMechanics.InfiniteSquareWell.evolve_odd_levels`

**Odd levels only.** After `T/8` the state is back up to the common phase `e^{-iπ/4}`, so its
density repeats eight times per revival.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.evolve_odd_levels {ħ L m : ℝ} (hħ : ħ ≠ 0) (hL : L ≠ 0)
  (hm : m ≠ 0) {s : Finset ℕ} (hs : ∀ n ∈ s, Odd n) (c : ℕ → ℂ) (x : ℝ) :
  PhyslibQuantumMechanics.InfiniteSquareWell.evolveBox ħ m L s c
      (1 / 8 * PhyslibQuantumMechanics.InfiniteSquareWell.revivalTime ħ m L) x =
    Complex.exp (-(↑Real.pi / 4 * Complex.I)) *
      PhyslibQuantumMechanics.InfiniteSquareWell.evolveBox ħ m L s c 0 x
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hL : L ≠ 0`
- `hm : m ≠ 0`
- `hs : ∀ n ∈ s, Odd n`

### `PhyslibQuantumMechanics.InfiniteSquareWell.norm_evolve_odd_levels`

With odd levels only the density repeats after `T/8 = h/(8E₁)`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.norm_evolve_odd_levels {ħ L m : ℝ} (hħ : ħ ≠ 0)
  (hL : L ≠ 0) (hm : m ≠ 0) {s : Finset ℕ} (hs : ∀ n ∈ s, Odd n) (c : ℕ → ℂ) (x : ℝ) :
  ‖PhyslibQuantumMechanics.InfiniteSquareWell.evolveBox ħ m L s c
        (1 / 8 * PhyslibQuantumMechanics.InfiniteSquareWell.revivalTime ħ m L) x‖ =
    ‖PhyslibQuantumMechanics.InfiniteSquareWell.evolveBox ħ m L s c 0 x‖
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hL : L ≠ 0`
- `hm : m ≠ 0`
- `hs : ∀ n ∈ s, Odd n`
