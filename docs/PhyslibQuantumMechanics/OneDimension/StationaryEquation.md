# The time-independent Schrödinger equation on a line

Module `PhyslibQuantumMechanics.OneDimension.StationaryEquation`, source [`PhyslibQuantumMechanics/OneDimension/StationaryEquation.lean`](../../../PhyslibQuantumMechanics/OneDimension/StationaryEquation.lean).

## Overview

The equation `-(ħ²/2m) ψ'' + V ψ = E ψ` is written as `ψ'' = κ (V - E) ψ` with `κ = 2m/ħ²`, for
complex `ψ` and real `V`, `E`.

## Key results

* `IsSolution.reflect`, `IsSolution.conj` : the reflected wave solves the reflected potential, and
  the complex conjugate of a solution is a solution.
* `solution_above`, `solution_level`, `solution_below` : for a constant potential every solution is
  a sum of a sine and a cosine (`E > V`), a straight line (`E = V`), or a sum of two exponentials
  (`E < V`).
* `eq_zero_of_initial`, `wronskian_const`, `proportional_of_wronskian_eq_zero` : for continuous `V`
  a solution is fixed by its value and slope at one point, the Wronskian of two solutions with the
  same energy is constant, and if it is zero the two are multiples of each other. Thus a common vanishing wall
  fixes the wave up to scale at a given energy.
* `parity_of_level` : in an even potential, a level whose wave vanishes at `±a` is even or odd.
* `energy_diff_mul_integral`, `orthogonal_of_walls` : `(E_v - E_u) ∫ u* v` equals the end terms
  `-(1/κ)[u* v' - u*' v]`, so waves of different energies are orthogonal when both vanish at both walls.
* `integral_kinetic_eq`, `integral_energy_eq` : `∫ ψ* (-ψ'') = ∫ |ψ'|²` between walls.
* `kinetic_end_terms`, `momentum_end_terms` : the end terms that decide if `p` and `p²` are
  symmetric on an interval.
* `virial` : `2 ∫ |ψ'|² - κ ∫ x V' |ψ|²` equals an end term, and `virial_line` : it is zero when the
  end term dies out, so `2⟨T⟩ = ⟨x V'⟩`.

## Hypotheses

Solutions are twice differentiable functions on the whole line. `V` is continuous where uniqueness
is used, and continuously differentiable in the virial theorem.

### `PhyslibQuantumMechanics.Stationary.IsSolution`

`ψ` with derivative `ψ'` solves `ψ'' = κ (V - E) ψ`. With `κ = 2m/ħ²` this is
`-(ħ²/2m) ψ'' + V ψ = E ψ`.

```lean
structure PhyslibQuantumMechanics.Stationary.IsSolution (κ : ℝ) (V : ℝ → ℝ) (E : ℝ) (ψ ψ' : ℝ → ℂ) : Prop
```

Definition:

```lean
structure IsSolution (κ : ℝ) (V : ℝ → ℝ) (E : ℝ) (ψ ψ' : ℝ → ℂ) : Prop where
  /-- `ψ'` is the derivative of `ψ`. -/
  deriv₁ : ∀ x, HasDerivAt ψ (ψ' x) x
  /-- The equation for the second derivative. -/
  deriv₂ : ∀ x, HasDerivAt ψ' (((κ * (V x - E) : ℝ) : ℂ) * ψ x) x
```

### `PhyslibQuantumMechanics.Stationary.schrodinger_iff`

With `κ = 2m/ħ²`, `ψ'' = κ(V - E)ψ` is the Schrödinger equation.

```lean
theorem PhyslibQuantumMechanics.Stationary.schrodinger_iff {ħ m : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (v e : ℝ)
  (y y₂ : ℂ) : y₂ = ↑(2 * m / ħ ^ 2 * (v - e)) * y ↔ -↑(ħ ^ 2 / (2 * m)) * y₂ + ↑v * y = ↑e * y
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hm : m ≠ 0`

## A. New solutions from old

### `PhyslibQuantumMechanics.Stationary.IsSolution.reflect`

**Reflection.** `ψ(-x)` solves the equation with potential `V(-x)`.

```lean
theorem PhyslibQuantumMechanics.Stationary.IsSolution.reflect {κ : ℝ} {V : ℝ → ℝ} {E : ℝ} {ψ ψ' : ℝ → ℂ}
  (h : PhyslibQuantumMechanics.Stationary.IsSolution κ V E ψ ψ') :
  PhyslibQuantumMechanics.Stationary.IsSolution κ (fun x => V (-x)) E (fun x => ψ (-x)) fun x =>
    -ψ' (-x)
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Stationary.IsSolution κ V E ψ ψ'`

### `PhyslibQuantumMechanics.Stationary.IsSolution.reflect_of_even`

In an even potential `ψ(-x)` solves the same equation.

```lean
theorem PhyslibQuantumMechanics.Stationary.IsSolution.reflect_of_even {κ : ℝ} {V : ℝ → ℝ} {E : ℝ}
  {ψ ψ' : ℝ → ℂ} (h : PhyslibQuantumMechanics.Stationary.IsSolution κ V E ψ ψ')
  (hV : ∀ (x : ℝ), V (-x) = V x) :
  PhyslibQuantumMechanics.Stationary.IsSolution κ V E (fun x => ψ (-x)) fun x => -ψ' (-x)
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Stationary.IsSolution κ V E ψ ψ'`
- `hV : ∀ (x : ℝ), V (-x) = V x`

### `PhyslibQuantumMechanics.Stationary.hasDerivAt_conj`

```lean
theorem PhyslibQuantumMechanics.Stationary.hasDerivAt_conj {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
  (h : HasDerivAt f f' x) : HasDerivAt (fun x => (starRingEnd ℂ) (f x)) ((starRingEnd ℂ) f') x
```

Hypotheses:

- `h : HasDerivAt f f' x`

### `PhyslibQuantumMechanics.Stationary.IsSolution.conj`

**Conjugation.** For real `V` and `E` the complex conjugate of a solution is a solution.

```lean
theorem PhyslibQuantumMechanics.Stationary.IsSolution.conj {κ : ℝ} {V : ℝ → ℝ} {E : ℝ} {ψ ψ' : ℝ → ℂ}
  (h : PhyslibQuantumMechanics.Stationary.IsSolution κ V E ψ ψ') :
  PhyslibQuantumMechanics.Stationary.IsSolution κ V E (fun x => (starRingEnd ℂ) (ψ x)) fun x =>
    (starRingEnd ℂ) (ψ' x)
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Stationary.IsSolution κ V E ψ ψ'`

### `PhyslibQuantumMechanics.Stationary.IsSolution.linear`

Sums and multiples of solutions are solutions.

```lean
theorem PhyslibQuantumMechanics.Stationary.IsSolution.linear {κ : ℝ} {V : ℝ → ℝ} {E : ℝ} {ψ ψ' φ φ' : ℝ → ℂ}
  (h : PhyslibQuantumMechanics.Stationary.IsSolution κ V E ψ ψ')
  (h' : PhyslibQuantumMechanics.Stationary.IsSolution κ V E φ φ') (a b : ℂ) :
  PhyslibQuantumMechanics.Stationary.IsSolution κ V E (fun x => a * ψ x + b * φ x) fun x =>
    a * ψ' x + b * φ' x
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Stationary.IsSolution κ V E ψ ψ'`
- `h' : PhyslibQuantumMechanics.Stationary.IsSolution κ V E φ φ'`

### `PhyslibQuantumMechanics.Stationary.IsSolution.continuous`

```lean
theorem PhyslibQuantumMechanics.Stationary.IsSolution.continuous {κ : ℝ} {V : ℝ → ℝ} {E : ℝ} {ψ ψ' : ℝ → ℂ}
  (h : PhyslibQuantumMechanics.Stationary.IsSolution κ V E ψ ψ') : Continuous ψ
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Stationary.IsSolution κ V E ψ ψ'`

### `PhyslibQuantumMechanics.Stationary.IsSolution.continuous'`

```lean
theorem PhyslibQuantumMechanics.Stationary.IsSolution.continuous' {κ : ℝ} {V : ℝ → ℝ} {E : ℝ} {ψ ψ' : ℝ → ℂ}
  (h : PhyslibQuantumMechanics.Stationary.IsSolution κ V E ψ ψ') : Continuous ψ'
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Stationary.IsSolution κ V E ψ ψ'`

## B. A constant potential

### `PhyslibQuantumMechanics.Stationary.eq_const`

```lean
theorem PhyslibQuantumMechanics.Stationary.eq_const {f : ℝ → ℂ} (h : ∀ (x : ℝ), HasDerivAt f 0 x) (x : ℝ) :
  f x = f 0
```

Hypotheses:

- `h : ∀ (x : ℝ), HasDerivAt f 0 x`

### `PhyslibQuantumMechanics.Stationary.solution_above`

**Energy above the potential.** If `κ(V - E) = -k²` with `k ≠ 0`, every solution is
`ψ(0) cos kx + (ψ'(0)/k) sin kx`.

```lean
theorem PhyslibQuantumMechanics.Stationary.solution_above {κ E : ℝ} {ψ ψ' : ℝ → ℂ} {V₀ k : ℝ} (hk : k ≠ 0)
  (hE : κ * (V₀ - E) = -k ^ 2)
  (h : PhyslibQuantumMechanics.Stationary.IsSolution κ (fun x => V₀) E ψ ψ') (x : ℝ) :
  ψ x = ψ 0 * ↑(Real.cos (k * x)) + ψ' 0 / ↑k * ↑(Real.sin (k * x))
```

Hypotheses:

- `hk : k ≠ 0`
- `hE : κ * (V₀ - E) = -k ^ 2`
- `h : PhyslibQuantumMechanics.Stationary.IsSolution κ (fun x => V₀) E ψ ψ'`

### `PhyslibQuantumMechanics.Stationary.solution_level`

**Energy equal to the potential.** Every solution is the straight line `ψ(0) + ψ'(0) x`.

```lean
theorem PhyslibQuantumMechanics.Stationary.solution_level {κ E : ℝ} {ψ ψ' : ℝ → ℂ}
  (h : PhyslibQuantumMechanics.Stationary.IsSolution κ (fun x => E) E ψ ψ') (x : ℝ) :
  ψ x = ψ 0 + ψ' 0 * ↑x
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Stationary.IsSolution κ (fun x => E) E ψ ψ'`

### `PhyslibQuantumMechanics.Stationary.solution_below`

**Energy below the potential.** If `κ(V - E) = q²` with `q ≠ 0`, every solution is
`A e^{qx} + B e^{-qx}` with `A, B = (ψ(0) ± ψ'(0)/q)/2`.

```lean
theorem PhyslibQuantumMechanics.Stationary.solution_below {κ E : ℝ} {ψ ψ' : ℝ → ℂ} {V₀ q : ℝ} (hq : q ≠ 0)
  (hE : κ * (V₀ - E) = q ^ 2)
  (h : PhyslibQuantumMechanics.Stationary.IsSolution κ (fun x => V₀) E ψ ψ') (x : ℝ) :
  ψ x = (ψ 0 + ψ' 0 / ↑q) / 2 * ↑(Real.exp (q * x)) + (ψ 0 - ψ' 0 / ↑q) / 2 * ↑(Real.exp (-q * x))
```

Hypotheses:

- `hq : q ≠ 0`
- `hE : κ * (V₀ - E) = q ^ 2`
- `h : PhyslibQuantumMechanics.Stationary.IsSolution κ (fun x => V₀) E ψ ψ'`

## C. Uniqueness and the Wronskian

### `PhyslibQuantumMechanics.Stationary.eq_zero_of_initial`

**A solution is fixed by its value and slope at one point.** For continuous `V`, a solution with
`ψ(x₀) = ψ'(x₀) = 0` is zero everywhere.

```lean
theorem PhyslibQuantumMechanics.Stationary.eq_zero_of_initial {κ : ℝ} {V : ℝ → ℝ} {E : ℝ} {ψ ψ' : ℝ → ℂ}
  (hV : Continuous V) (h : PhyslibQuantumMechanics.Stationary.IsSolution κ V E ψ ψ') {x₀ : ℝ}
  (h0 : ψ x₀ = 0) (h0' : ψ' x₀ = 0) (x : ℝ) : ψ x = 0
```

Hypotheses:

- `hV : Continuous V`
- `h : PhyslibQuantumMechanics.Stationary.IsSolution κ V E ψ ψ'`
- `h0 : ψ x₀ = 0`
- `h0' : ψ' x₀ = 0`

### `PhyslibQuantumMechanics.Stationary.wronskian`

The Wronskian `ψ' φ - ψ φ'`.

```lean
def PhyslibQuantumMechanics.Stationary.wronskian (ψ ψ' φ φ' : ℝ → ℂ) (x : ℝ) : ℂ
```

Definition:

```lean
def wronskian (ψ ψ' φ φ' : ℝ → ℂ) (x : ℝ) : ℂ := ψ' x * φ x - ψ x * φ' x
```

### `PhyslibQuantumMechanics.Stationary.wronskian_const`

**The Wronskian of two solutions with the same energy is constant.**

```lean
theorem PhyslibQuantumMechanics.Stationary.wronskian_const {κ : ℝ} {V : ℝ → ℝ} {E : ℝ} {ψ ψ' φ φ' : ℝ → ℂ}
  (h : PhyslibQuantumMechanics.Stationary.IsSolution κ V E ψ ψ')
  (h' : PhyslibQuantumMechanics.Stationary.IsSolution κ V E φ φ') (x : ℝ) :
  PhyslibQuantumMechanics.Stationary.wronskian ψ ψ' φ φ' x =
    PhyslibQuantumMechanics.Stationary.wronskian ψ ψ' φ φ' 0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Stationary.IsSolution κ V E ψ ψ'`
- `h' : PhyslibQuantumMechanics.Stationary.IsSolution κ V E φ φ'`

### `PhyslibQuantumMechanics.Stationary.proportional_of_wronskian_eq_zero`

**One wave per level.** Two solutions with the same energy and zero Wronskian at one point are
multiples of each other: if `φ` is not identically zero, `ψ = c φ`.

```lean
theorem PhyslibQuantumMechanics.Stationary.proportional_of_wronskian_eq_zero {κ : ℝ} {V : ℝ → ℝ} {E : ℝ}
  {ψ ψ' φ φ' : ℝ → ℂ} (hV : Continuous V)
  (h : PhyslibQuantumMechanics.Stationary.IsSolution κ V E ψ ψ')
  (h' : PhyslibQuantumMechanics.Stationary.IsSolution κ V E φ φ') {x₀ : ℝ}
  (hW : PhyslibQuantumMechanics.Stationary.wronskian ψ ψ' φ φ' x₀ = 0) (hφ : ∃ x, φ x ≠ 0) :
  ∃ c, ∀ (x : ℝ), ψ x = c * φ x
```

Hypotheses:

- `hV : Continuous V`
- `h : PhyslibQuantumMechanics.Stationary.IsSolution κ V E ψ ψ'`
- `h' : PhyslibQuantumMechanics.Stationary.IsSolution κ V E φ φ'`
- `hW : PhyslibQuantumMechanics.Stationary.wronskian ψ ψ' φ φ' x₀ = 0`
- `hφ : ∃ x, φ x ≠ 0`

### `PhyslibQuantumMechanics.Stationary.proportional_of_common_zero`

Two solutions that vanish at a common point are multiples of each other.

```lean
theorem PhyslibQuantumMechanics.Stationary.proportional_of_common_zero {κ : ℝ} {V : ℝ → ℝ} {E : ℝ}
  {ψ ψ' φ φ' : ℝ → ℂ} (hV : Continuous V)
  (h : PhyslibQuantumMechanics.Stationary.IsSolution κ V E ψ ψ')
  (h' : PhyslibQuantumMechanics.Stationary.IsSolution κ V E φ φ') {a : ℝ} (hψ : ψ a = 0)
  (hφ0 : φ a = 0) (hφ : ∃ x, φ x ≠ 0) : ∃ c, ∀ (x : ℝ), ψ x = c * φ x
```

Hypotheses:

- `hV : Continuous V`
- `h : PhyslibQuantumMechanics.Stationary.IsSolution κ V E ψ ψ'`
- `h' : PhyslibQuantumMechanics.Stationary.IsSolution κ V E φ φ'`
- `hψ : ψ a = 0`
- `hφ0 : φ a = 0`
- `hφ : ∃ x, φ x ≠ 0`

### `PhyslibQuantumMechanics.Stationary.proportional_of_tendsto_zero`

Two solutions that die out at `+∞` with bounded slopes are multiples of each other.

```lean
theorem PhyslibQuantumMechanics.Stationary.proportional_of_tendsto_zero {κ : ℝ} {V : ℝ → ℝ} {E : ℝ}
  {ψ ψ' φ φ' : ℝ → ℂ} (hV : Continuous V)
  (h : PhyslibQuantumMechanics.Stationary.IsSolution κ V E ψ ψ')
  (h' : PhyslibQuantumMechanics.Stationary.IsSolution κ V E φ φ')
  (hψ : Filter.Tendsto ψ Filter.atTop (nhds 0)) (hφ0 : Filter.Tendsto φ Filter.atTop (nhds 0))
  {C : ℝ} (bψ : ∀ (x : ℝ), ‖ψ' x‖ ≤ C) (bφ : ∀ (x : ℝ), ‖φ' x‖ ≤ C) (hφ : ∃ x, φ x ≠ 0) :
  ∃ c, ∀ (x : ℝ), ψ x = c * φ x
```

Hypotheses:

- `hV : Continuous V`
- `h : PhyslibQuantumMechanics.Stationary.IsSolution κ V E ψ ψ'`
- `h' : PhyslibQuantumMechanics.Stationary.IsSolution κ V E φ φ'`
- `hψ : Filter.Tendsto ψ Filter.atTop (nhds 0)`
- `hφ0 : Filter.Tendsto φ Filter.atTop (nhds 0)`
- `bψ : ∀ (x : ℝ), ‖ψ' x‖ ≤ C`
- `bφ : ∀ (x : ℝ), ‖φ' x‖ ≤ C`
- `hφ : ∃ x, φ x ≠ 0`

### `PhyslibQuantumMechanics.Stationary.even_or_odd_of_proportional`

A wave that is a multiple of its own reflection is even or odd.

```lean
theorem PhyslibQuantumMechanics.Stationary.even_or_odd_of_proportional {ψ : ℝ → ℂ} {c : ℂ}
  (h : ∀ (x : ℝ), ψ (-x) = c * ψ x) (hψ : ∃ x, ψ x ≠ 0) :
  (∀ (x : ℝ), ψ (-x) = ψ x) ∨ ∀ (x : ℝ), ψ (-x) = -ψ x
```

Hypotheses:

- `h : ∀ (x : ℝ), ψ (-x) = c * ψ x`
- `hψ : ∃ x, ψ x ≠ 0`

### `PhyslibQuantumMechanics.Stationary.parity_of_level`

**Levels of an even potential are even or odd.** Here the wave vanishes at `a` and `-a`.

```lean
theorem PhyslibQuantumMechanics.Stationary.parity_of_level {κ : ℝ} {V : ℝ → ℝ} {E : ℝ} {ψ ψ' : ℝ → ℂ}
  (hV : Continuous V) (hVe : ∀ (x : ℝ), V (-x) = V x)
  (h : PhyslibQuantumMechanics.Stationary.IsSolution κ V E ψ ψ') {a : ℝ} (ha : ψ a = 0)
  (ha' : ψ (-a) = 0) (hψ : ∃ x, ψ x ≠ 0) : (∀ (x : ℝ), ψ (-x) = ψ x) ∨ ∀ (x : ℝ), ψ (-x) = -ψ x
```

Hypotheses:

- `hV : Continuous V`
- `hVe : ∀ (x : ℝ), V (-x) = V x`
- `h : PhyslibQuantumMechanics.Stationary.IsSolution κ V E ψ ψ'`
- `ha : ψ a = 0`
- `ha' : ψ (-a) = 0`
- `hψ : ∃ x, ψ x ≠ 0`

## D. Orthogonality, energy and end terms

### `PhyslibQuantumMechanics.Stationary.energy_diff_mul_integral`

**Different energies.** `(E_v - E_u) κ ∫ u* v = -[u* v' - u*' v]`, for `u`, `v` with energies
`E`, `E'` in the same potential.

```lean
theorem PhyslibQuantumMechanics.Stationary.energy_diff_mul_integral {κ : ℝ} {V : ℝ → ℝ} {E : ℝ}
  {ψ ψ' φ φ' : ℝ → ℂ} {a b E' : ℝ} (hu : PhyslibQuantumMechanics.Stationary.IsSolution κ V E φ φ')
  (hv : PhyslibQuantumMechanics.Stationary.IsSolution κ V E' ψ ψ') :
  ↑(κ * (E' - E)) * ∫ (x : ℝ) in a..b, (starRingEnd ℂ) (φ x) * ψ x =
    -((starRingEnd ℂ) (φ b) * ψ' b - (starRingEnd ℂ) (φ' b) * ψ b -
        ((starRingEnd ℂ) (φ a) * ψ' a - (starRingEnd ℂ) (φ' a) * ψ a))
```

Hypotheses:

- `hu : PhyslibQuantumMechanics.Stationary.IsSolution κ V E φ φ'`
- `hv : PhyslibQuantumMechanics.Stationary.IsSolution κ V E' ψ ψ'`

### `PhyslibQuantumMechanics.Stationary.orthogonal_of_walls`

**Orthogonality.** Waves with different energies that vanish at both walls are orthogonal.

```lean
theorem PhyslibQuantumMechanics.Stationary.orthogonal_of_walls {κ : ℝ} {V : ℝ → ℝ} {E : ℝ}
  {ψ ψ' φ φ' : ℝ → ℂ} {a b E' : ℝ} (hκ : κ ≠ 0) (hE : E ≠ E')
  (hu : PhyslibQuantumMechanics.Stationary.IsSolution κ V E φ φ')
  (hv : PhyslibQuantumMechanics.Stationary.IsSolution κ V E' ψ ψ') (hua : φ a = 0) (hub : φ b = 0)
  (hva : ψ a = 0) (hvb : ψ b = 0) : ∫ (x : ℝ) in a..b, (starRingEnd ℂ) (φ x) * ψ x = 0
```

Hypotheses:

- `hκ : κ ≠ 0`
- `hE : E ≠ E'`
- `hu : PhyslibQuantumMechanics.Stationary.IsSolution κ V E φ φ'`
- `hv : PhyslibQuantumMechanics.Stationary.IsSolution κ V E' ψ ψ'`
- `hua : φ a = 0`
- `hub : φ b = 0`
- `hva : ψ a = 0`
- `hvb : ψ b = 0`

### `PhyslibQuantumMechanics.Stationary.integral_by_parts`

`∫ f* (-g'') = ∫ f*' g' - [f* g']` for any smooth waves.

```lean
theorem PhyslibQuantumMechanics.Stationary.integral_by_parts {a b : ℝ} {f f' g' g'' : ℝ → ℂ}
  (df : ∀ (x : ℝ), HasDerivAt f (f' x) x) (dg' : ∀ (x : ℝ), HasDerivAt g' (g'' x) x)
  (cf' : Continuous f') (cg'' : Continuous g'') :
  ∫ (x : ℝ) in a..b, (starRingEnd ℂ) (f x) * -g'' x =
    (∫ (x : ℝ) in a..b, (starRingEnd ℂ) (f' x) * g' x) -
      ((starRingEnd ℂ) (f b) * g' b - (starRingEnd ℂ) (f a) * g' a)
```

Hypotheses:

- `df : ∀ (x : ℝ), HasDerivAt f (f' x) x`
- `dg' : ∀ (x : ℝ), HasDerivAt g' (g'' x) x`
- `cf' : Continuous f'`
- `cg'' : Continuous g''`

### `PhyslibQuantumMechanics.Stationary.integral_kinetic_eq`

**Kinetic energy between walls.** If `ψ(a) = ψ(b) = 0`, then `∫ ψ* (-ψ'') = ∫ |ψ'|²`.

```lean
theorem PhyslibQuantumMechanics.Stationary.integral_kinetic_eq {a b : ℝ} {f f' f'' : ℝ → ℂ}
  (df : ∀ (x : ℝ), HasDerivAt f (f' x) x) (df' : ∀ (x : ℝ), HasDerivAt f' (f'' x) x)
  (cf'' : Continuous f'') (ha : f a = 0) (hb : f b = 0) :
  ∫ (x : ℝ) in a..b, (starRingEnd ℂ) (f x) * -f'' x = ↑(∫ (x : ℝ) in a..b, ‖f' x‖ ^ 2)
```

Hypotheses:

- `df : ∀ (x : ℝ), HasDerivAt f (f' x) x`
- `df' : ∀ (x : ℝ), HasDerivAt f' (f'' x) x`
- `cf'' : Continuous f''`
- `ha : f a = 0`
- `hb : f b = 0`

### `PhyslibQuantumMechanics.Stationary.integral_energy_eq`

**Mean energy between walls**, `⟨E⟩ = (ħ²/2m) ∫ |ψ'|² + ∫ V |ψ|²`.

```lean
theorem PhyslibQuantumMechanics.Stationary.integral_energy_eq {V : ℝ → ℝ} {a b : ℝ} (ħ m : ℝ)
  (cV : Continuous V) {f f' f'' : ℝ → ℂ} (df : ∀ (x : ℝ), HasDerivAt f (f' x) x)
  (df' : ∀ (x : ℝ), HasDerivAt f' (f'' x) x) (cf'' : Continuous f'') (ha : f a = 0) (hb : f b = 0) :
  ∫ (x : ℝ) in a..b, (starRingEnd ℂ) (f x) * (-↑(ħ ^ 2 / (2 * m)) * f'' x + ↑(V x) * f x) =
    ↑((ħ ^ 2 / (2 * m) * ∫ (x : ℝ) in a..b, ‖f' x‖ ^ 2) + ∫ (x : ℝ) in a..b, V x * ‖f x‖ ^ 2)
```

Hypotheses:

- `cV : Continuous V`
- `df : ∀ (x : ℝ), HasDerivAt f (f' x) x`
- `df' : ∀ (x : ℝ), HasDerivAt f' (f'' x) x`
- `cf'' : Continuous f''`
- `ha : f a = 0`
- `hb : f b = 0`

### `PhyslibQuantumMechanics.Stationary.momentum_end_terms`

**End terms of the momentum.** `∫ f* (-iħ g') - ∫ (-iħ f')* g = -iħ [f* g]`.

```lean
theorem PhyslibQuantumMechanics.Stationary.momentum_end_terms {a b : ℝ} (ħ : ℝ) {f f' g g' : ℝ → ℂ}
  (df : ∀ (x : ℝ), HasDerivAt f (f' x) x) (dg : ∀ (x : ℝ), HasDerivAt g (g' x) x)
  (cf' : Continuous f') (cg' : Continuous g') :
  (∫ (x : ℝ) in a..b, (starRingEnd ℂ) (f x) * (-(Complex.I * ↑ħ) * g' x)) -
      ∫ (x : ℝ) in a..b, (starRingEnd ℂ) (-(Complex.I * ↑ħ) * f' x) * g x =
    -(Complex.I * ↑ħ) * ((starRingEnd ℂ) (f b) * g b - (starRingEnd ℂ) (f a) * g a)
```

Hypotheses:

- `df : ∀ (x : ℝ), HasDerivAt f (f' x) x`
- `dg : ∀ (x : ℝ), HasDerivAt g (g' x) x`
- `cf' : Continuous f'`
- `cg' : Continuous g'`

### `PhyslibQuantumMechanics.Stationary.kinetic_end_terms`

**End terms of the kinetic energy.**
`∫ f* T g - ∫ (T f)* g = -(ħ²/2M) [f* g' - f*' g]` with `T = -(ħ²/2M) d²/dx²`.

```lean
theorem PhyslibQuantumMechanics.Stationary.kinetic_end_terms {a b : ℝ} (ħ M : ℝ) {f f' f'' g g' g'' : ℝ → ℂ}
  (df : ∀ (x : ℝ), HasDerivAt f (f' x) x) (df' : ∀ (x : ℝ), HasDerivAt f' (f'' x) x)
  (dg : ∀ (x : ℝ), HasDerivAt g (g' x) x) (dg' : ∀ (x : ℝ), HasDerivAt g' (g'' x) x)
  (cf'' : Continuous f'') (cg'' : Continuous g'') :
  (∫ (x : ℝ) in a..b, (starRingEnd ℂ) (f x) * (-↑(ħ ^ 2 / (2 * M)) * g'' x)) -
      ∫ (x : ℝ) in a..b, (starRingEnd ℂ) (-↑(ħ ^ 2 / (2 * M)) * f'' x) * g x =
    -↑(ħ ^ 2 / (2 * M)) *
      ((starRingEnd ℂ) (f b) * g' b - (starRingEnd ℂ) (f' b) * g b -
        ((starRingEnd ℂ) (f a) * g' a - (starRingEnd ℂ) (f' a) * g a))
```

Hypotheses:

- `df : ∀ (x : ℝ), HasDerivAt f (f' x) x`
- `df' : ∀ (x : ℝ), HasDerivAt f' (f'' x) x`
- `dg : ∀ (x : ℝ), HasDerivAt g (g' x) x`
- `dg' : ∀ (x : ℝ), HasDerivAt g' (g'' x) x`
- `cf'' : Continuous f''`
- `cg'' : Continuous g''`

## E. The virial theorem

### `PhyslibQuantumMechanics.Stationary.virialTerm`

The end term `x |ψ'|² - κ x (V - E) |ψ|² + Re(ψ* ψ')` of the virial theorem.

```lean
def PhyslibQuantumMechanics.Stationary.virialTerm (κ : ℝ) (V : ℝ → ℝ) (E : ℝ) (ψ ψ' : ℝ → ℂ) (x : ℝ) : ℝ
```

Definition:

```lean
noncomputable def virialTerm (κ : ℝ) (V : ℝ → ℝ) (E : ℝ) (ψ ψ' : ℝ → ℂ) (x : ℝ) : ℝ :=
  x * Complex.normSq (ψ' x) - x * (κ * (V x - E)) * Complex.normSq (ψ x) +
    (conj (ψ x) * ψ' x).re
```

### `PhyslibQuantumMechanics.Stationary.hasDerivAt_virialTerm`

```lean
theorem PhyslibQuantumMechanics.Stationary.hasDerivAt_virialTerm {κ : ℝ} {V : ℝ → ℝ} {E : ℝ} {ψ ψ' : ℝ → ℂ}
  {V' : ℝ → ℝ} (dV : ∀ (x : ℝ), HasDerivAt V (V' x) x)
  (h : PhyslibQuantumMechanics.Stationary.IsSolution κ V E ψ ψ') (x : ℝ) :
  HasDerivAt (PhyslibQuantumMechanics.Stationary.virialTerm κ V E ψ ψ')
    (2 * Complex.normSq (ψ' x) - κ * (x * V' x * Complex.normSq (ψ x))) x
```

Hypotheses:

- `dV : ∀ (x : ℝ), HasDerivAt V (V' x) x`
- `h : PhyslibQuantumMechanics.Stationary.IsSolution κ V E ψ ψ'`

### `PhyslibQuantumMechanics.Stationary.virial`

**Virial theorem on an interval.** `2 ∫ |ψ'|² - κ ∫ x V' |ψ|²` is the change of the end
term.

```lean
theorem PhyslibQuantumMechanics.Stationary.virial {κ : ℝ} {V : ℝ → ℝ} {E : ℝ} {ψ ψ' : ℝ → ℂ} {a b : ℝ}
  {V' : ℝ → ℝ} (dV : ∀ (x : ℝ), HasDerivAt V (V' x) x) (cV' : Continuous V')
  (h : PhyslibQuantumMechanics.Stationary.IsSolution κ V E ψ ψ') :
  (2 * ∫ (x : ℝ) in a..b, Complex.normSq (ψ' x)) -
      κ * ∫ (x : ℝ) in a..b, x * V' x * Complex.normSq (ψ x) =
    PhyslibQuantumMechanics.Stationary.virialTerm κ V E ψ ψ' b -
      PhyslibQuantumMechanics.Stationary.virialTerm κ V E ψ ψ' a
```

Hypotheses:

- `dV : ∀ (x : ℝ), HasDerivAt V (V' x) x`
- `cV' : Continuous V'`
- `h : PhyslibQuantumMechanics.Stationary.IsSolution κ V E ψ ψ'`

### `PhyslibQuantumMechanics.Stationary.virial_line`

**Virial theorem on the line.** If the end term dies out at both ends, then
`2 ∫ |ψ'|² = κ ∫ x V' |ψ|²`. With `κ = 2m/ħ²` and `⟨T⟩ = (ħ²/2m) ∫ |ψ'|²` this is
`2⟨T⟩ = ⟨x V'⟩`.

```lean
theorem PhyslibQuantumMechanics.Stationary.virial_line {κ : ℝ} {V : ℝ → ℝ} {E : ℝ} {ψ ψ' : ℝ → ℂ}
  {V' : ℝ → ℝ} (dV : ∀ (x : ℝ), HasDerivAt V (V' x) x) (cV' : Continuous V')
  (h : PhyslibQuantumMechanics.Stationary.IsSolution κ V E ψ ψ')
  (hT : MeasureTheory.Integrable (fun x => Complex.normSq (ψ' x)) MeasureTheory.volume)
  (hU : MeasureTheory.Integrable (fun x => x * V' x * Complex.normSq (ψ x)) MeasureTheory.volume)
  (h1 :
    Filter.Tendsto (PhyslibQuantumMechanics.Stationary.virialTerm κ V E ψ ψ') Filter.atTop (nhds 0))
  (h2 :
    Filter.Tendsto (PhyslibQuantumMechanics.Stationary.virialTerm κ V E ψ ψ') Filter.atBot
      (nhds 0)) :
  2 * ∫ (x : ℝ), Complex.normSq (ψ' x) = κ * ∫ (x : ℝ), x * V' x * Complex.normSq (ψ x)
```

Hypotheses:

- `dV : ∀ (x : ℝ), HasDerivAt V (V' x) x`
- `cV' : Continuous V'`
- `h : PhyslibQuantumMechanics.Stationary.IsSolution κ V E ψ ψ'`
- `hT : MeasureTheory.Integrable (fun x => Complex.normSq (ψ' x)) MeasureTheory.volume`
- `hU : MeasureTheory.Integrable (fun x => x * V' x * Complex.normSq (ψ x)) MeasureTheory.volume`
- `h1 : Filter.Tendsto (PhyslibQuantumMechanics.Stationary.virialTerm κ V E ψ ψ') Filter.atTop (nhds 0)`
- `h2 : Filter.Tendsto (PhyslibQuantumMechanics.Stationary.virialTerm κ V E ψ ψ') Filter.atBot (nhds 0)`
