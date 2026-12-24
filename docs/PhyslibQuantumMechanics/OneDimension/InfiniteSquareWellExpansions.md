# Expanding shapes in the levels of the infinite square well

Module `PhyslibQuantumMechanics.OneDimension.InfiniteSquareWellExpansions`, source [`PhyslibQuantumMechanics/OneDimension/InfiniteSquareWellExpansions.lean`](../../../PhyslibQuantumMechanics/OneDimension/InfiniteSquareWellExpansions.lean).

## Overview

Amplitudes `cₙ = ⟨ψₙ, f⟩` for a few shapes in the well `0 ≤ x ≤ 1`, and for a level of a narrow well
after the well has been widened suddenly.

## Key results

* `triangle_coeff`, `triangle_first`, `triangle_energy` : the triangle with its apex in the
  middle has `cₙ = 4√6 sin(nπ/2)/(nπ)²`, `|c₁|² = 96/π⁴` and mean energy `(12/π²) E₁`.
* `plateau_coeff`, `plateau_first`, `plateau_energy_diverges` : a flat wave on the middle third
  has `cₙ = (√6/nπ)(cos(nπ/3) - cos(2nπ/3))`, `|c₁|² = 6/π²`, and no finite mean energy.
* `sine_squared_first`, `sine_squared_energy` : `√(8/3) sin²(πx)` has `|c₁|² = 256/(27π²)` and
  mean energy `(4/3) E₁`.
* `widening_coeff` : level `j` of the well `[0, 1]` has amplitude
  `[S(j - n/R) - S(j + n/R)]/√R` on level `n` of `[0, R]`, with `S(u) = sin(πu)/(πu)`.
* `widening_matching`, `widening_two_to_one` : the matching level `n = Rj` has probability `1/R`;
  from level 2 to a well of double width, level 1 has probability `128/(225π²)`.
* `widening_mean_energy` : the mean energy does not change in the sudden widening.

## A. Integrals

### `PhyslibQuantumMechanics.InfiniteSquareWell.wavenumber_one`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.wavenumber_one (n : ℕ) :
  PhyslibQuantumMechanics.InfiniteSquareWell.wavenumber 1 n = ↑n * Real.pi
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction_one`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction_one (n : ℕ) (x : ℝ) :
  PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction 1 n x = √2 * Real.sin (↑n * Real.pi * x)
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.integral_x_mul_sin`

`∫ₐᵇ x sin(cx) dx` by its antiderivative `sin(cx)/c² - x cos(cx)/c`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.integral_x_mul_sin {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
  ∫ (x : ℝ) in a..b, x * Real.sin (c * x) =
    Real.sin (c * b) / c ^ 2 - b * Real.cos (c * b) / c -
      (Real.sin (c * a) / c ^ 2 - a * Real.cos (c * a) / c)
```

Hypotheses:

- `hc : c ≠ 0`

### `PhyslibQuantumMechanics.InfiniteSquareWell.integral_sin_mul_ab`

`∫ₐᵇ sin(cx) dx = (cos(ca) - cos(cb))/c`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.integral_sin_mul_ab {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
  ∫ (x : ℝ) in a..b, Real.sin (c * x) = (Real.cos (c * a) - Real.cos (c * b)) / c
```

Hypotheses:

- `hc : c ≠ 0`

## B. A triangle

### `PhyslibQuantumMechanics.InfiniteSquareWell.triangle`

The triangle `√12 min(x, 1-x)`.

```lean
def PhyslibQuantumMechanics.InfiniteSquareWell.triangle (x : ℝ) : ℝ
```

Definition:

```lean
noncomputable def triangle (x : ℝ) : ℝ := √12 * min x (1 - x)
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.triangle_left`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.triangle_left {x : ℝ} (hx : x ≤ 1 / 2) :
  PhyslibQuantumMechanics.InfiniteSquareWell.triangle x = √12 * x
```

Hypotheses:

- `hx : x ≤ 1 / 2`

### `PhyslibQuantumMechanics.InfiniteSquareWell.triangle_right`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.triangle_right {x : ℝ} (hx : 1 / 2 ≤ x) :
  PhyslibQuantumMechanics.InfiniteSquareWell.triangle x = √12 * (1 - x)
```

Hypotheses:

- `hx : 1 / 2 ≤ x`

### `PhyslibQuantumMechanics.InfiniteSquareWell.continuous_triangle`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.continuous_triangle :
  Continuous PhyslibQuantumMechanics.InfiniteSquareWell.triangle
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.triangle_coeff`

`cₙ = 4√6 sin(nπ/2)/(nπ)²`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.triangle_coeff {n : ℕ} (hn : 1 ≤ n) :
  ∫ (x : ℝ) in 0..1,
      PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction 1 n x *
        PhyslibQuantumMechanics.InfiniteSquareWell.triangle x =
    4 * √6 * Real.sin (↑n * Real.pi / 2) / (↑n * Real.pi) ^ 2
```

Hypotheses:

- `hn : 1 ≤ n`

### `PhyslibQuantumMechanics.InfiniteSquareWell.triangle_first`

`|c₁|² = 96/π⁴`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.triangle_first :
  (∫ (x : ℝ) in 0..1,
        PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction 1 1 x *
          PhyslibQuantumMechanics.InfiniteSquareWell.triangle x) ^
      2 =
    96 / Real.pi ^ 4
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.triangle_energy`

**Mean energy of the triangle**: `∑ Eₙ |cₙ|² = (12/π²) E₁`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.triangle_energy (ħ m : ℝ) :
  HasSum
    (fun n =>
      PhyslibQuantumMechanics.InfiniteSquareWell.energy ħ m 1 n *
        (∫ (x : ℝ) in 0..1,
            PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction 1 n x *
              PhyslibQuantumMechanics.InfiniteSquareWell.triangle x) ^
          2)
    (12 / Real.pi ^ 2 * PhyslibQuantumMechanics.InfiniteSquareWell.energy ħ m 1 1)
```

## C. A plateau

### `PhyslibQuantumMechanics.InfiniteSquareWell.plateau_coeff`

The flat wave `√3` on the middle third: `cₙ = (√6/nπ)(cos(nπ/3) - cos(2nπ/3))`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.plateau_coeff {n : ℕ} (hn : 1 ≤ n) :
  ∫ (x : ℝ) in 1 / 3..2 / 3, PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction 1 n x * √3 =
    √6 / (↑n * Real.pi) * (Real.cos (↑n * Real.pi / 3) - Real.cos (2 * ↑n * Real.pi / 3))
```

Hypotheses:

- `hn : 1 ≤ n`

### `PhyslibQuantumMechanics.InfiniteSquareWell.cos_diff_first`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.cos_diff_first :
  Real.cos (Real.pi / 3) - Real.cos (2 * Real.pi / 3) = 1
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.plateau_first`

`|c₁|² = 6/π²`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.plateau_first :
  (∫ (x : ℝ) in 1 / 3..2 / 3, PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction 1 1 x * √3) ^
      2 =
    6 / Real.pi ^ 2
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.plateau_energy_diverges`

**The plateau has no finite mean energy**: the terms `n² |cₙ|²` of the energy sum do not tend to
zero, because of the jumps at the edges.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.plateau_energy_diverges :
  ¬Summable fun n =>
      ↑n ^ 2 *
        (∫ (x : ℝ) in 1 / 3..2 / 3,
            PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction 1 n x * √3) ^
          2
```

## D. A squared sine

### `PhyslibQuantumMechanics.InfiniteSquareWell.sineSquared`

The wave `√(8/3) sin²(πx)`.

```lean
def PhyslibQuantumMechanics.InfiniteSquareWell.sineSquared (x : ℝ) : ℝ
```

Definition:

```lean
noncomputable def sineSquared (x : ℝ) : ℝ := √(8 / 3) * sin (π * x) ^ 2
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.continuous_sineSquared`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.continuous_sineSquared :
  Continuous PhyslibQuantumMechanics.InfiniteSquareWell.sineSquared
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.sineSquared_eq`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.sineSquared_eq (x : ℝ) :
  PhyslibQuantumMechanics.InfiniteSquareWell.sineSquared x =
    √(8 / 3) / 2 * (1 - Real.cos (2 * Real.pi * x))
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.sine_squared_first`

`|c₁|² = 256/(27π²)`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.sine_squared_first :
  (∫ (x : ℝ) in 0..1,
        PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction 1 1 x *
          PhyslibQuantumMechanics.InfiniteSquareWell.sineSquared x) ^
      2 =
    256 / (27 * Real.pi ^ 2)
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.sine_squared_energy`

**Mean energy of the squared sine**: `(4/3) E₁`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.sine_squared_energy (ħ m : ℝ) :
  HasSum
    (fun n =>
      PhyslibQuantumMechanics.InfiniteSquareWell.energy ħ m 1 n *
        (∫ (x : ℝ) in 0..1,
            PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction 1 n x *
              PhyslibQuantumMechanics.InfiniteSquareWell.sineSquared x) ^
          2)
    (4 / 3 * PhyslibQuantumMechanics.InfiniteSquareWell.energy ħ m 1 1)
```

## E. A sudden widening

### `PhyslibQuantumMechanics.InfiniteSquareWell.S`

`S(u) = sin(πu)/(πu)`, with `S(0) = 1`.

```lean
def PhyslibQuantumMechanics.InfiniteSquareWell.S (u : ℝ) : ℝ
```

Definition:

```lean
noncomputable def S (u : ℝ) : ℝ := sinc (π * u)
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.integral_cos_eq_S`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.integral_cos_eq_S (u : ℝ) :
  ∫ (x : ℝ) in 0..1, Real.cos (Real.pi * u * x) = PhyslibQuantumMechanics.InfiniteSquareWell.S u
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.widening_coeff`

**Amplitudes after a sudden widening.** Level `j` of the well `[0, 1]`, zero beyond `1`, has the
amplitude `[S(j - n/R) - S(j + n/R)]/√R` on level `n` of the well `[0, R]`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.widening_coeff (R : ℝ) (j n : ℕ) :
  ∫ (x : ℝ) in 0..1,
      PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction 1 j x *
        PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction R n x =
    (PhyslibQuantumMechanics.InfiniteSquareWell.S (↑j - ↑n / R) -
        PhyslibQuantumMechanics.InfiniteSquareWell.S (↑j + ↑n / R)) /
      √R
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.S_zero`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.S_zero :
  PhyslibQuantumMechanics.InfiniteSquareWell.S 0 = 1
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.S_int`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.S_int {k : ℤ} (hk : k ≠ 0) :
  PhyslibQuantumMechanics.InfiniteSquareWell.S ↑k = 0
```

Hypotheses:

- `hk : k ≠ 0`

### `PhyslibQuantumMechanics.InfiniteSquareWell.widening_matching`

**The matching level.** If the width grows by a whole factor `R`, the level `n = Rj` with the same
wave number has probability `1/R`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.widening_matching {R j : ℕ} (hR : 1 ≤ R) (hj : 1 ≤ j) :
  (∫ (x : ℝ) in 0..1,
        PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction 1 j x *
          PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction (↑R) (R * j) x) ^
      2 =
    1 / ↑R
```

Hypotheses:

- `hR : 1 ≤ R`
- `hj : 1 ≤ j`

### `PhyslibQuantumMechanics.InfiniteSquareWell.widening_two_to_one`

From level 2 to a well of double width, level 1 has probability `128/(225π²)`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.widening_two_to_one :
  (∫ (x : ℝ) in 0..1,
        PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction 1 2 x *
          PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction 2 1 x) ^
      2 =
    128 / (225 * Real.pi ^ 2)
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.narrow`

Level `j` of the well `[0, 1]`, continued by zero.

```lean
def PhyslibQuantumMechanics.InfiniteSquareWell.narrow (j : ℕ) (x : ℝ) : ℝ
```

Definition:

```lean
noncomputable def narrow (j : ℕ) (x : ℝ) : ℝ := if x ≤ 1 then eigenfunction 1 j x else 0
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.continuous_narrow`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.continuous_narrow (j : ℕ) :
  Continuous (PhyslibQuantumMechanics.InfiniteSquareWell.narrow j)
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.widening_mean_energy`

**The mean energy does not change** when the well is suddenly widened to `[0, R]`: the energies
of the new levels, weighted with the new probabilities, add up to the old level `Eⱼ`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.widening_mean_energy {R : ℝ} (hR : 1 ≤ R) (ħ m : ℝ)
  {j : ℕ} (hj : 1 ≤ j) :
  HasSum
    (fun n =>
      PhyslibQuantumMechanics.InfiniteSquareWell.energy ħ m R n *
        (∫ (x : ℝ) in 0..1,
            PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction R n x *
              PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction 1 j x) ^
          2)
    (PhyslibQuantumMechanics.InfiniteSquareWell.energy ħ m 1 j)
```

Hypotheses:

- `hR : 1 ≤ R`
- `hj : 1 ≤ j`
