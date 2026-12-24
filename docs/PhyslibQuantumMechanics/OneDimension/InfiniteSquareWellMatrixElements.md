# Position and momentum in the infinite square well

Module `PhyslibQuantumMechanics.OneDimension.InfiniteSquareWellMatrixElements`, source [`PhyslibQuantumMechanics/OneDimension/InfiniteSquareWellMatrixElements.lean`](../../../PhyslibQuantumMechanics/OneDimension/InfiniteSquareWellMatrixElements.lean).

## Overview

Averages, spreads and matrix elements of `x` and `p = -iħ d/dx` between the levels
`ψₙ(x) = √(2/L) sin(nπx/L)` of the well `0 ≤ x ≤ L`.

## Key results

* `eigenfunction_reflect` : `ψₙ(L - x) = (-1)ⁿ⁺¹ ψₙ(x)`.
* `nodes_eq`, `ncard_nodes` : the interior zeros are `jL/n`, and there are `n - 1` of them.
* `integral_x_sq_eigenfunction`, `variance_x` : `⟨x⟩ = L/2`, `⟨x²⟩ = L²(1/3 - 1/(2n²π²))`.
* `momentumElement_self`, `integral_deriv_sq` : `⟨p⟩ = 0` and `⟨p²⟩ = (nπħ/L)²`.
* `variance_x_mul_p`, `uncertainty`, `uncertainty_ground` : `Δx Δp = ħ √(n²π²/12 - 1/2) ≥ ħ/2`,
  and it lies between `0.567 ħ` and `0.568 ħ` for `n = 1`.
* `positionElement_of_odd`, `positionElement_of_even` : `⟨m|x|n⟩ = -8mnL/(π²(m² - n²)²)` when
  `m + n` is odd and `0` when `m ≠ n` have equal parity.
* `momentumElement_of_odd`, `momentumElement_of_even` : `⟨m|p|n⟩ = -4iħmn/(L(m² - n²))` or `0`.
* `momentumElement_eq_position` : `⟨m|p|n⟩ = i M (Eₘ - Eₙ) ⟨m|x|n⟩ / ħ`.
* `integral_overlap_upTo`, `integral_sq_upTo` : overlaps and probabilities on `[0, c]`.
* `energy_add_floor` : raising the floor of the well by `V₀` raises every level by `V₀`.

## Hypotheses

`L > 0` and level numbers `n ≥ 1`. The momentum is the differential expression `-iħ d/dx` applied
to the smooth functions `ψₙ`; no operator domain is used.

## A. Integrals of `x cos`, `x² cos` and `sin`

### `PhyslibQuantumMechanics.InfiniteSquareWell.hasDerivAt_const_mul'`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.hasDerivAt_const_mul' (a x : ℝ) :
  HasDerivAt (fun y => a * y) a x
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.integral_x_mul_cos`

`∫₀ᴸ x cos(ax) dx = (cos(aL) - 1)/a²` when `sin(aL) = 0`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.integral_x_mul_cos {L a : ℝ} (ha : a ≠ 0)
  (hs : Real.sin (a * L) = 0) :
  ∫ (x : ℝ) in 0..L, x * Real.cos (a * x) = (Real.cos (a * L) - 1) / a ^ 2
```

Hypotheses:

- `ha : a ≠ 0`
- `hs : Real.sin (a * L) = 0`

### `PhyslibQuantumMechanics.InfiniteSquareWell.integral_x_sq_mul_cos`

`∫₀ᴸ x² cos(ax) dx = 2L cos(aL)/a²` when `sin(aL) = 0`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.integral_x_sq_mul_cos {L a : ℝ} (ha : a ≠ 0)
  (hs : Real.sin (a * L) = 0) :
  ∫ (x : ℝ) in 0..L, x ^ 2 * Real.cos (a * x) = 2 * L * Real.cos (a * L) / a ^ 2
```

Hypotheses:

- `ha : a ≠ 0`
- `hs : Real.sin (a * L) = 0`

### `PhyslibQuantumMechanics.InfiniteSquareWell.integral_sin_mul`

`∫₀ᶜ sin(ax) dx = (1 - cos(ac))/a`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.integral_sin_mul {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
  ∫ (x : ℝ) in 0..c, Real.sin (a * x) = (1 - Real.cos (a * c)) / a
```

Hypotheses:

- `ha : a ≠ 0`

### `PhyslibQuantumMechanics.InfiniteSquareWell.integral_cos_mul`

`∫₀ᶜ cos(ax) dx = sin(ac)/a`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.integral_cos_mul {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
  ∫ (x : ℝ) in 0..c, Real.cos (a * x) = Real.sin (a * c) / a
```

Hypotheses:

- `ha : a ≠ 0`

### `PhyslibQuantumMechanics.InfiniteSquareWell.cos_int_wave`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.cos_int_wave {L : ℝ} (hL : L ≠ 0) (k : ℤ) :
  Real.cos (↑k * Real.pi / L * L) = (-1) ^ k
```

Hypotheses:

- `hL : L ≠ 0`

### `PhyslibQuantumMechanics.InfiniteSquareWell.sin_int_wave`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.sin_int_wave {L : ℝ} (hL : L ≠ 0) (k : ℤ) :
  Real.sin (↑k * Real.pi / L * L) = 0
```

Hypotheses:

- `hL : L ≠ 0`

### `PhyslibQuantumMechanics.InfiniteSquareWell.int_wave_ne_zero`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.int_wave_ne_zero {L : ℝ} (hL : L ≠ 0) {k : ℤ}
  (hk : k ≠ 0) : ↑k * Real.pi / L ≠ 0
```

Hypotheses:

- `hL : L ≠ 0`
- `hk : k ≠ 0`

### `PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction_mul_eq`

Product of two levels as a difference of cosines.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction_mul_eq {L : ℝ} (hL : 0 < L) (m n : ℕ)
  (x : ℝ) :
  PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L m x *
      PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n x =
    1 / L * (Real.cos (↑(↑m - ↑n) * Real.pi / L * x) - Real.cos (↑(↑m + ↑n) * Real.pi / L * x))
```

Hypotheses:

- `hL : 0 < L`

### `PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction_sq_eq`

The square of one level.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction_sq_eq {L : ℝ} (hL : 0 < L) (n : ℕ)
  (x : ℝ) :
  PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n x ^ 2 =
    1 / L * (1 - Real.cos (↑(2 * ↑n) * Real.pi / L * x))
```

Hypotheses:

- `hL : 0 < L`

### `PhyslibQuantumMechanics.InfiniteSquareWell.continuous_eigenfunction`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.continuous_eigenfunction {L : ℝ} (n : ℕ) :
  Continuous (PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n)
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunctionDeriv`

The derivative `ψₙ'(x) = √(2/L) kₙ cos(kₙx)`.

```lean
def PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunctionDeriv (L : ℝ) (n : ℕ) (x : ℝ) : ℝ
```

Definition:

```lean
noncomputable def eigenfunctionDeriv (L : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  √(2 / L) * (wavenumber L n * cos (wavenumber L n * x))
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.continuous_eigenfunctionDeriv`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.continuous_eigenfunctionDeriv {L : ℝ} (n : ℕ) :
  Continuous (PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunctionDeriv L n)
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.hasDerivAt_eigenfunction'`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.hasDerivAt_eigenfunction' {L : ℝ} (n : ℕ) (x : ℝ) :
  HasDerivAt (PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n)
    (PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunctionDeriv L n x) x
```

## B. Reflection and nodes

### `PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction_reflect`

**Reflection about the centre.** `ψₙ(L - x) = (-1)ⁿ⁺¹ ψₙ(x)`: odd levels are even about the
centre and even levels are odd.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction_reflect {L : ℝ} (hL : L ≠ 0) (n : ℕ)
  (x : ℝ) :
  PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n (L - x) =
    (-1) ^ (n + 1) * PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n x
```

Hypotheses:

- `hL : L ≠ 0`

### `PhyslibQuantumMechanics.InfiniteSquareWell.nodes_eq`

The interior zeros of `ψₙ` are the points `jL/n` with `0 < j < n`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.nodes_eq {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) :
  {x | x ∈ Set.Ioo 0 L ∧ PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n x = 0} =
    (fun j => ↑j * L / ↑n) '' Set.Ioo 0 n
```

Hypotheses:

- `hL : 0 < L`
- `hn : 1 ≤ n`

### `PhyslibQuantumMechanics.InfiniteSquareWell.ncard_nodes`

**Node count.** `ψₙ` has `n - 1` zeros strictly inside the well.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.ncard_nodes {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) :
  {x | x ∈ Set.Ioo 0 L ∧ PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n x = 0}.ncard =
    n - 1
```

Hypotheses:

- `hL : 0 < L`
- `hn : 1 ≤ n`

## C. Position in one level

### `PhyslibQuantumMechanics.InfiniteSquareWell.positionElement`

The matrix element `⟨m|x|n⟩ = ∫₀ᴸ ψₘ(x) x ψₙ(x) dx`.

```lean
def PhyslibQuantumMechanics.InfiniteSquareWell.positionElement (L : ℝ) (m n : ℕ) : ℝ
```

Definition:

```lean
noncomputable def positionElement (L : ℝ) (m n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..L, eigenfunction L m x * (x * eigenfunction L n x)
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.positionElement_comm`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.positionElement_comm {L : ℝ} (m n : ℕ) :
  PhyslibQuantumMechanics.InfiniteSquareWell.positionElement L m n =
    PhyslibQuantumMechanics.InfiniteSquareWell.positionElement L n m
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.positionElement_self`

`⟨x⟩ = L/2` in every level.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.positionElement_self {L : ℝ} (hL : 0 < L) {n : ℕ}
  (hn : 1 ≤ n) : PhyslibQuantumMechanics.InfiniteSquareWell.positionElement L n n = L / 2
```

Hypotheses:

- `hL : 0 < L`
- `hn : 1 ≤ n`

### `PhyslibQuantumMechanics.InfiniteSquareWell.integral_x_sq_eigenfunction`

`⟨x²⟩ = L² (1/3 - 1/(2n²π²))`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.integral_x_sq_eigenfunction {L : ℝ} (hL : 0 < L) {n : ℕ}
  (hn : 1 ≤ n) :
  ∫ (x : ℝ) in 0..L, x ^ 2 * PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n x ^ 2 =
    L ^ 2 * (1 / 3 - 1 / (2 * ↑n ^ 2 * Real.pi ^ 2))
```

Hypotheses:

- `hL : 0 < L`
- `hn : 1 ≤ n`

### `PhyslibQuantumMechanics.InfiniteSquareWell.variance_x`

`(Δx)² = L² (1/12 - 1/(2n²π²))`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.variance_x {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) :
  (∫ (x : ℝ) in 0..L, x ^ 2 * PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n x ^ 2) -
      PhyslibQuantumMechanics.InfiniteSquareWell.positionElement L n n ^ 2 =
    L ^ 2 * (1 / 12 - 1 / (2 * ↑n ^ 2 * Real.pi ^ 2))
```

Hypotheses:

- `hL : 0 < L`
- `hn : 1 ≤ n`

## D. Position between two levels

### `PhyslibQuantumMechanics.InfiniteSquareWell.positionElement_of_ne`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.positionElement_of_ne {L : ℝ} (hL : 0 < L) {m n : ℕ}
  (hn : 1 ≤ n) (hmn : m ≠ n) :
  PhyslibQuantumMechanics.InfiniteSquareWell.positionElement L m n =
    L / Real.pi ^ 2 * ((-1) ^ (↑m + ↑n) - 1) * (1 / (↑m - ↑n) ^ 2 - 1 / (↑m + ↑n) ^ 2)
```

Hypotheses:

- `hL : 0 < L`
- `hn : 1 ≤ n`
- `hmn : m ≠ n`

### `PhyslibQuantumMechanics.InfiniteSquareWell.positionElement_of_even`

**Equal parity.** `⟨m|x|n⟩ = 0` when `m ≠ n` and `m + n` is even.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.positionElement_of_even {L : ℝ} (hL : 0 < L) {m n : ℕ}
  (hn : 1 ≤ n) (hmn : m ≠ n) (h : Even (m + n)) :
  PhyslibQuantumMechanics.InfiniteSquareWell.positionElement L m n = 0
```

Hypotheses:

- `hL : 0 < L`
- `hn : 1 ≤ n`
- `hmn : m ≠ n`
- `h : Even (m + n)`

### `PhyslibQuantumMechanics.InfiniteSquareWell.positionElement_of_odd`

**Opposite parity.** `⟨m|x|n⟩ = -8mnL/(π²(m² - n²)²)` when `m + n` is odd.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.positionElement_of_odd {L : ℝ} (hL : 0 < L) {m n : ℕ}
  (hn : 1 ≤ n) (h : Odd (m + n)) :
  PhyslibQuantumMechanics.InfiniteSquareWell.positionElement L m n =
    -(8 * ↑m * ↑n * L) / (Real.pi ^ 2 * (↑m ^ 2 - ↑n ^ 2) ^ 2)
```

Hypotheses:

- `hL : 0 < L`
- `hn : 1 ≤ n`
- `h : Odd (m + n)`

### `PhyslibQuantumMechanics.InfiniteSquareWell.positionElement_one_two`

`⟨1|x|2⟩ = -16L/(9π²)`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.positionElement_one_two {L : ℝ} (hL : 0 < L) :
  PhyslibQuantumMechanics.InfiniteSquareWell.positionElement L 1 2 = -(16 * L) / (9 * Real.pi ^ 2)
```

Hypotheses:

- `hL : 0 < L`

## E. Momentum

### `PhyslibQuantumMechanics.InfiniteSquareWell.derivElement`

`∫₀ᴸ ψₘ ψₙ' dx`.

```lean
def PhyslibQuantumMechanics.InfiniteSquareWell.derivElement (L : ℝ) (m n : ℕ) : ℝ
```

Definition:

```lean
noncomputable def derivElement (L : ℝ) (m n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..L, eigenfunction L m x * eigenfunctionDeriv L n x
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.momentumElement`

The matrix element `⟨m|p|n⟩ = ∫₀ᴸ ψₘ (-iħ ψₙ') dx`.

```lean
def PhyslibQuantumMechanics.InfiniteSquareWell.momentumElement (ħ L : ℝ) (m n : ℕ) : ℂ
```

Definition:

```lean
noncomputable def momentumElement (ħ L : ℝ) (m n : ℕ) : ℂ :=
  ∫ x in (0 : ℝ)..L, (eigenfunction L m x : ℂ) *
    (-(Complex.I * ħ) * (eigenfunctionDeriv L n x : ℂ))
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.momentumElement_eq`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.momentumElement_eq (ħ L : ℝ) (m n : ℕ) :
  PhyslibQuantumMechanics.InfiniteSquareWell.momentumElement ħ L m n =
    -(Complex.I * ↑ħ) * ↑(PhyslibQuantumMechanics.InfiniteSquareWell.derivElement L m n)
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.derivElement_self`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.derivElement_self {L : ℝ} (hL : L ≠ 0) (n : ℕ) :
  PhyslibQuantumMechanics.InfiniteSquareWell.derivElement L n n = 0
```

Hypotheses:

- `hL : L ≠ 0`

### `PhyslibQuantumMechanics.InfiniteSquareWell.derivElement_of_ne`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.derivElement_of_ne {L : ℝ} (hL : 0 < L) {m n : ℕ}
  (hn : 1 ≤ n) (hmn : m ≠ n) :
  PhyslibQuantumMechanics.InfiniteSquareWell.derivElement L m n =
    ↑n / L * (1 - (-1) ^ (↑m + ↑n)) * (1 / (↑m + ↑n) + 1 / (↑m - ↑n))
```

Hypotheses:

- `hL : 0 < L`
- `hn : 1 ≤ n`
- `hmn : m ≠ n`

### `PhyslibQuantumMechanics.InfiniteSquareWell.derivElement_of_even`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.derivElement_of_even {L : ℝ} (hL : 0 < L) {m n : ℕ}
  (hn : 1 ≤ n) (h : Even (m + n)) :
  PhyslibQuantumMechanics.InfiniteSquareWell.derivElement L m n = 0
```

Hypotheses:

- `hL : 0 < L`
- `hn : 1 ≤ n`
- `h : Even (m + n)`

### `PhyslibQuantumMechanics.InfiniteSquareWell.derivElement_of_odd`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.derivElement_of_odd {L : ℝ} (hL : 0 < L) {m n : ℕ}
  (hn : 1 ≤ n) (h : Odd (m + n)) :
  PhyslibQuantumMechanics.InfiniteSquareWell.derivElement L m n =
    4 * ↑m * ↑n / (L * (↑m ^ 2 - ↑n ^ 2))
```

Hypotheses:

- `hL : 0 < L`
- `hn : 1 ≤ n`
- `h : Odd (m + n)`

### `PhyslibQuantumMechanics.InfiniteSquareWell.momentumElement_self`

`⟨p⟩ = 0` in every level.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.momentumElement_self {L : ℝ} (hL : L ≠ 0) (ħ : ℝ)
  (n : ℕ) : PhyslibQuantumMechanics.InfiniteSquareWell.momentumElement ħ L n n = 0
```

Hypotheses:

- `hL : L ≠ 0`

### `PhyslibQuantumMechanics.InfiniteSquareWell.momentumElement_of_even`

`⟨m|p|n⟩ = 0` when `m + n` is even.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.momentumElement_of_even {L : ℝ} (hL : 0 < L) (ħ : ℝ)
  {m n : ℕ} (hn : 1 ≤ n) (h : Even (m + n)) :
  PhyslibQuantumMechanics.InfiniteSquareWell.momentumElement ħ L m n = 0
```

Hypotheses:

- `hL : 0 < L`
- `hn : 1 ≤ n`
- `h : Even (m + n)`

### `PhyslibQuantumMechanics.InfiniteSquareWell.momentumElement_of_odd`

`⟨m|p|n⟩ = -4iħmn/(L(m² - n²))` when `m + n` is odd.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.momentumElement_of_odd {L : ℝ} (hL : 0 < L) (ħ : ℝ)
  {m n : ℕ} (hn : 1 ≤ n) (h : Odd (m + n)) :
  PhyslibQuantumMechanics.InfiniteSquareWell.momentumElement ħ L m n =
    -(4 * Complex.I * ↑ħ * ↑m * ↑n) / (↑L * (↑m ^ 2 - ↑n ^ 2))
```

Hypotheses:

- `hL : 0 < L`
- `hn : 1 ≤ n`
- `h : Odd (m + n)`

### `PhyslibQuantumMechanics.InfiniteSquareWell.momentumElement_eq_position`

**Momentum from position.** `⟨m|p|n⟩ = i M (Eₘ - Eₙ) ⟨m|x|n⟩ / ħ` for every pair of levels.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.momentumElement_eq_position {ħ L : ℝ} (hL : 0 < L)
  (hħ : ħ ≠ 0) {M : ℝ} (hM : M ≠ 0) {m n : ℕ} (hn : 1 ≤ n) :
  PhyslibQuantumMechanics.InfiniteSquareWell.momentumElement ħ L m n =
    Complex.I * ↑M *
          ↑(PhyslibQuantumMechanics.InfiniteSquareWell.energy ħ M L m -
              PhyslibQuantumMechanics.InfiniteSquareWell.energy ħ M L n) *
        ↑(PhyslibQuantumMechanics.InfiniteSquareWell.positionElement L m n) /
      ↑ħ
```

Hypotheses:

- `hL : 0 < L`
- `hħ : ħ ≠ 0`
- `hM : M ≠ 0`
- `hn : 1 ≤ n`

### `PhyslibQuantumMechanics.InfiniteSquareWell.integral_deriv_sq`

`⟨p²⟩ = ħ² ∫ |ψₙ'|² = (nπħ/L)²`: here `∫₀ᴸ (ψₙ')² = (nπ/L)²`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.integral_deriv_sq {L : ℝ} (hL : 0 < L) {n : ℕ}
  (hn : 1 ≤ n) :
  ∫ (x : ℝ) in 0..L, PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunctionDeriv L n x ^ 2 =
    PhyslibQuantumMechanics.InfiniteSquareWell.wavenumber L n ^ 2
```

Hypotheses:

- `hL : 0 < L`
- `hn : 1 ≤ n`

### `PhyslibQuantumMechanics.InfiniteSquareWell.integral_eigenfunction_p_sq`

`⟨p²⟩` computed with the second derivative, `∫₀ᴸ ψₙ (-ħ² ψₙ'') dx = (nπħ/L)²`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.integral_eigenfunction_p_sq {L : ℝ} (hL : 0 < L) (ħ : ℝ)
  {n : ℕ} (hn : 1 ≤ n) :
  ∫ (x : ℝ) in 0..L,
      PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n x *
        (-ħ ^ 2 *
          (-PhyslibQuantumMechanics.InfiniteSquareWell.wavenumber L n ^ 2 *
            PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n x)) =
    (↑n * Real.pi * ħ / L) ^ 2
```

Hypotheses:

- `hL : 0 < L`
- `hn : 1 ≤ n`

## F. The uncertainty product

### `PhyslibQuantumMechanics.InfiniteSquareWell.variance_x_mul_p`

`(Δx)² (Δp)² = ħ² (n²π²/12 - 1/2)`, with `(Δp)² = ⟨p²⟩ = (nπħ/L)²`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.variance_x_mul_p {L : ℝ} (hL : 0 < L) (ħ : ℝ) {n : ℕ}
  (hn : 1 ≤ n) :
  ((∫ (x : ℝ) in 0..L, x ^ 2 * PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n x ^ 2) -
        PhyslibQuantumMechanics.InfiniteSquareWell.positionElement L n n ^ 2) *
      (↑n * Real.pi * ħ / L) ^ 2 =
    ħ ^ 2 * (↑n ^ 2 * Real.pi ^ 2 / 12 - 1 / 2)
```

Hypotheses:

- `hL : 0 < L`
- `hn : 1 ≤ n`

### `PhyslibQuantumMechanics.InfiniteSquareWell.uncertainty`

The product is above the minimum `ħ²/4` for every level.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.uncertainty {L : ℝ} (hL : 0 < L) (ħ : ℝ) {n : ℕ}
  (hn : 1 ≤ n) :
  ħ ^ 2 / 4 ≤
    ((∫ (x : ℝ) in 0..L,
          x ^ 2 * PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n x ^ 2) -
        PhyslibQuantumMechanics.InfiniteSquareWell.positionElement L n n ^ 2) *
      (↑n * Real.pi * ħ / L) ^ 2
```

Hypotheses:

- `hL : 0 < L`
- `hn : 1 ≤ n`

### `PhyslibQuantumMechanics.InfiniteSquareWell.uncertainty_ground`

For `n = 1`, `Δx Δp / ħ` lies between `0.567` and `0.568`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.uncertainty_ground :
  0.567 < √(↑1 ^ 2 * Real.pi ^ 2 / 12 - 1 / 2) ∧ √(↑1 ^ 2 * Real.pi ^ 2 / 12 - 1 / 2) < 0.568
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.uncertainty_second`

For `n = 2`, `Δx Δp / ħ` lies between `1.670` and `1.671`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.uncertainty_second :
  1.670 < √(↑2 ^ 2 * Real.pi ^ 2 / 12 - 1 / 2) ∧ √(↑2 ^ 2 * Real.pi ^ 2 / 12 - 1 / 2) < 1.671
```

## G. Part of the well

### `PhyslibQuantumMechanics.InfiniteSquareWell.integral_overlap_upTo`

**Partial overlap.** For `m ≠ n`,
`∫₀ᶜ ψₘψₙ = sin((m-n)πc/L)/((m-n)π) - sin((m+n)πc/L)/((m+n)π)`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.integral_overlap_upTo {L : ℝ} (hL : 0 < L) {m n : ℕ}
  (hn : 1 ≤ n) (hmn : m ≠ n) (c : ℝ) :
  ∫ (x : ℝ) in 0..c,
      PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L m x *
        PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n x =
    Real.sin ((↑m - ↑n) * Real.pi / L * c) / ((↑m - ↑n) * Real.pi) -
      Real.sin ((↑m + ↑n) * Real.pi / L * c) / ((↑m + ↑n) * Real.pi)
```

Hypotheses:

- `hL : 0 < L`
- `hn : 1 ≤ n`
- `hmn : m ≠ n`

### `PhyslibQuantumMechanics.InfiniteSquareWell.integral_sq_upTo`

`∫₀ᶜ ψₙ² = c/L - sin(2nπc/L)/(2nπ)`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.integral_sq_upTo {L : ℝ} (hL : 0 < L) {n : ℕ}
  (hn : 1 ≤ n) (c : ℝ) :
  ∫ (x : ℝ) in 0..c, PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n x ^ 2 =
    c / L - Real.sin (2 * ↑n * Real.pi / L * c) / (2 * ↑n * Real.pi)
```

Hypotheses:

- `hL : 0 < L`
- `hn : 1 ≤ n`

### `PhyslibQuantumMechanics.InfiniteSquareWell.integral_sq_left_half`

Each level has probability one half in the left half of the well.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.integral_sq_left_half {L : ℝ} (hL : 0 < L) {n : ℕ}
  (hn : 1 ≤ n) :
  ∫ (x : ℝ) in 0..L / 2, PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n x ^ 2 = 1 / 2
```

Hypotheses:

- `hL : 0 < L`
- `hn : 1 ≤ n`

### `PhyslibQuantumMechanics.InfiniteSquareWell.integral_overlap_left_half`

Levels 1 and 2 overlap by `4/(3π)` on the left half of the well.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.integral_overlap_left_half {L : ℝ} (hL : 0 < L) :
  ∫ (x : ℝ) in 0..L / 2,
      PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L 1 x *
        PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L 2 x =
    4 / (3 * Real.pi)
```

Hypotheses:

- `hL : 0 < L`

### `PhyslibQuantumMechanics.InfiniteSquareWell.integral_sq_middle_third`

In the ground state the middle third holds probability `1/3 + √3/(2π)`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.integral_sq_middle_third {L : ℝ} (hL : 0 < L) :
  ∫ (x : ℝ) in L / 3..2 * L / 3,
      PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L 1 x ^ 2 =
    1 / 3 + √3 / (2 * Real.pi)
```

Hypotheses:

- `hL : 0 < L`

## H. Raising the floor

### `PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction_tise_floor`

With a constant potential `V₀` inside the well, `ψₙ` has energy `Eₙ + V₀`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction_tise_floor {ħ L m : ℝ} (hm : m ≠ 0)
  (V₀ : ℝ) (n : ℕ) (x : ℝ) :
  -(ħ ^ 2 / (2 * m)) *
        (-PhyslibQuantumMechanics.InfiniteSquareWell.wavenumber L n ^ 2 *
          PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n x) +
      V₀ * PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n x =
    (PhyslibQuantumMechanics.InfiniteSquareWell.energy ħ m L n + V₀) *
      PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n x
```

Hypotheses:

- `hm : m ≠ 0`

### `PhyslibQuantumMechanics.InfiniteSquareWell.energy_add_floor`

**Raising the floor.** If the potential inside the well is the constant `V₀`, the only
energies are `Eₙ + V₀`. All gaps are those of the well with zero floor.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.energy_add_floor {ħ L m : ℝ} (hħ : ħ ≠ 0) (hm : 0 < m)
  (hL : 0 < L) {V₀ E : ℝ} {ψ ψ' ψ'' : ℝ → ℝ} (cψ : ContinuousOn ψ (Set.Icc 0 L))
  (cψ' : ContinuousOn ψ' (Set.Icc 0 L)) (dψ : ∀ x ∈ Set.Ioo 0 L, HasDerivAt ψ (ψ' x) x)
  (dψ' : ∀ x ∈ Set.Ioo 0 L, HasDerivAt ψ' (ψ'' x) x)
  (tise : ∀ x ∈ Set.Ioo 0 L, -(ħ ^ 2 / (2 * m)) * ψ'' x + V₀ * ψ x = E * ψ x) (h0 : ψ 0 = 0)
  (hL0 : ψ L = 0) (hne : ∃ x ∈ Set.Icc 0 L, ψ x ≠ 0) :
  ∃ n, 1 ≤ n ∧ E = PhyslibQuantumMechanics.InfiniteSquareWell.energy ħ m L n + V₀
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hm : 0 < m`
- `hL : 0 < L`
- `cψ : ContinuousOn ψ (Set.Icc 0 L)`
- `cψ' : ContinuousOn ψ' (Set.Icc 0 L)`
- `dψ : ∀ x ∈ Set.Ioo 0 L, HasDerivAt ψ (ψ' x) x`
- `dψ' : ∀ x ∈ Set.Ioo 0 L, HasDerivAt ψ' (ψ'' x) x`
- `tise : ∀ x ∈ Set.Ioo 0 L, -(ħ ^ 2 / (2 * m)) * ψ'' x + V₀ * ψ x = E * ψ x`
- `h0 : ψ 0 = 0`
- `hL0 : ψ L = 0`
- `hne : ∃ x ∈ Set.Icc 0 L, ψ x ≠ 0`
