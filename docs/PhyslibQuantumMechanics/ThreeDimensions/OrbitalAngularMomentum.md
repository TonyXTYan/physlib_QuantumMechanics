# Orbital angular momentum and the first spherical harmonics

Module `PhyslibQuantumMechanics.ThreeDimensions.OrbitalAngularMomentum`, source [`PhyslibQuantumMechanics/ThreeDimensions/OrbitalAngularMomentum.lean`](../../../PhyslibQuantumMechanics/ThreeDimensions/OrbitalAngularMomentum.lean).

## Overview

`Lz = -iħ(x ∂/∂y - y ∂/∂x)` and its cyclic versions act on functions of position. In polar angles
`Lz = -iħ ∂/∂φ` and `L₋ = ħ e^{-iφ}(-∂/∂θ + i cot θ ∂/∂φ)`.

## Key results

* `small_turn` : turning the argument of a wave by a small angle `ε` about `z` multiplies the wave by
  `1 - iεLz/ħ` to first order; `lz_polar` : `Lz = -iħ ∂/∂φ`.
* `single_valued` : `e^{imφ}` has period `2π` exactly when `m` is a whole number.
* `lower_half`, `lower_half_twice` : `√(sin θ) e^{iφ/2}`, a candidate for `l = m = 1/2`, is not sent
  to zero by two steps down.
* `top_state`, `lower_top` : `(x + iy)ˡ` has `Lz = lħ` and `L₊ = 0`; `L₋ (x + iy) = -2ħz`.
* `spinOne_commutators`, `spinOne_total` : the `l = 1` matrices.
* `no_zero_x`, `spinOne_probabilities` : for `l = 1` the state `Lz = 0` never gives `Lx = 0`, and
  the state `Lz = ħ` gives `Lx = ħ, 0, -ħ` with probabilities `1/4, 1/2, 1/4`.
* `harmonics_orthonormal`, `harmonics_sum_rule` : `Y₀₀, Y₁₀, Y₁₁, Y₁₋₁` are orthonormal on the
  sphere, and `∑ₘ |Yₗₘ|² = (2l+1)/4π` for `l = 0, 1`; `harmonics_dipole` : the angular factor
  `1/√3` between `Y₀₀` and `Y₁₀`.

## A. Small turns

### `PhyslibQuantumMechanics.Orbital.lz`

`Lz ψ = -iħ (x ∂ψ/∂y - y ∂ψ/∂x)` at `(x, y)`, for a wave with derivative `D`.

```lean
def PhyslibQuantumMechanics.Orbital.lz (ħ : ℝ) (D : ℝ × ℝ →L[ℝ] ℂ) (x y : ℝ) : ℂ
```

Definition:

```lean
noncomputable def lz (ħ : ℝ) (D : ℝ × ℝ →L[ℝ] ℂ) (x y : ℝ) : ℂ :=
  -(I * ħ) * (x * D (0, 1) - y * D (1, 0))
```

### `PhyslibQuantumMechanics.Orbital.small_turn`

**A small turn of a wave.** The wave turned by `ε` about `z` has at `(x, y)` the value of the old
wave at the point turned back by `ε`; its derivative in `ε` at `0` is `-(i/ħ) Lz ψ`.

```lean
theorem PhyslibQuantumMechanics.Orbital.small_turn {ħ : ℝ} (hħ : ħ ≠ 0) {ψ : ℝ × ℝ → ℂ} {D : ℝ × ℝ →L[ℝ] ℂ}
  {x y : ℝ} (h : HasFDerivAt ψ D (x, y)) :
  HasDerivAt (fun ε => ψ (x * Real.cos ε + y * Real.sin ε, -(x * Real.sin ε) + y * Real.cos ε))
    (-(Complex.I / ↑ħ) * PhyslibQuantumMechanics.Orbital.lz ħ D x y) 0
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `h : HasFDerivAt ψ D (x, y)`

### `PhyslibQuantumMechanics.Orbital.lz_polar`

**`Lz = -iħ ∂/∂φ`** in polar coordinates `x = r cos φ`, `y = r sin φ`.

```lean
theorem PhyslibQuantumMechanics.Orbital.lz_polar (ħ : ℝ) {ψ : ℝ × ℝ → ℂ} {D : ℝ × ℝ →L[ℝ] ℂ} {r φ : ℝ}
  (h : HasFDerivAt ψ D (r * Real.cos φ, r * Real.sin φ)) :
  PhyslibQuantumMechanics.Orbital.lz ħ D (r * Real.cos φ) (r * Real.sin φ) =
    -(Complex.I * ↑ħ) * deriv (fun φ => ψ (r * Real.cos φ, r * Real.sin φ)) φ
```

Hypotheses:

- `h : HasFDerivAt ψ D (r * Real.cos φ, r * Real.sin φ)`

## B. Whole numbers

### `PhyslibQuantumMechanics.Orbital.single_valued`

**Single-valued waves.** `e^{imφ}` returns to itself after a full turn, for every `φ`, exactly
when `m` is a whole number.

```lean
theorem PhyslibQuantumMechanics.Orbital.single_valued (m : ℝ) :
  (∀ (φ : ℝ),
      Complex.exp (Complex.I * ↑m * ↑(φ + 2 * Real.pi)) = Complex.exp (Complex.I * ↑m * ↑φ)) ↔
    ∃ k, m = ↑k
```

### `PhyslibQuantumMechanics.Orbital.lower`

`L₋ F = ħ e^{-iφ} (-∂F/∂θ + i cot θ ∂F/∂φ)`.

```lean
def PhyslibQuantumMechanics.Orbital.lower (ħ : ℝ) (F : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ
```

Definition:

```lean
noncomputable def lower (ħ : ℝ) (F : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ :=
  ħ * exp (-(I * φ)) * (-deriv (fun θ => F θ φ) θ +
    I * (Real.cos θ / Real.sin θ : ℝ) * deriv (fun φ => F θ φ) φ)
```

### `PhyslibQuantumMechanics.Orbital.lower_separated`

On `f(θ) e^{imφ}`, one step down gives `ħ (-f' - m cot θ f) e^{i(m-1)φ}`. The wave needs this
form only near `θ`.

```lean
theorem PhyslibQuantumMechanics.Orbital.lower_separated (ħ m : ℝ) {F : ℝ → ℝ → ℂ} {f : ℝ → ℝ} {f' θ : ℝ}
  (φ : ℝ) (hF : ∀ᶠ (t : ℝ) in nhds θ, ∀ (φ : ℝ), F t φ = ↑(f t) * Complex.exp (Complex.I * ↑m * ↑φ))
  (hf : HasDerivAt f f' θ) :
  PhyslibQuantumMechanics.Orbital.lower ħ F θ φ =
    ↑(ħ * (-f' - m * (Real.cos θ / Real.sin θ) * f θ)) * Complex.exp (Complex.I * ↑(m - 1) * ↑φ)
```

Hypotheses:

- `hF : ∀ᶠ (t : ℝ) in nhds θ, ∀ (φ : ℝ), F t φ = ↑(f t) * Complex.exp (Complex.I * ↑m * ↑φ)`
- `hf : HasDerivAt f f' θ`

### `PhyslibQuantumMechanics.Orbital.lower_half`

The candidate `√(sin θ) e^{iφ/2}` for `l = m = 1/2`, one step down:
`-ħ cos θ (sin θ)^{-1/2} e^{-iφ/2}`.

```lean
theorem PhyslibQuantumMechanics.Orbital.lower_half (ħ : ℝ) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) (φ : ℝ) :
  PhyslibQuantumMechanics.Orbital.lower ħ
      (fun θ φ => ↑√(Real.sin θ) * Complex.exp (Complex.I * ↑(1 / 2) * ↑φ)) θ φ =
    ↑(-(ħ * Real.cos θ / √(Real.sin θ))) * Complex.exp (Complex.I * ↑(-(1 / 2)) * ↑φ)
```

Hypotheses:

- `h0 : 0 < θ`
- `hπ : θ < Real.pi`

### `PhyslibQuantumMechanics.Orbital.lower_half_twice`

**Two steps down do not give zero**, as they must for `l = 1/2`: the result is
`-ħ² (sin θ)^{-3/2} e^{-3iφ/2}`. So `√(sin θ) e^{iφ/2}` is not part of an `l = 1/2` pair.

```lean
theorem PhyslibQuantumMechanics.Orbital.lower_half_twice (ħ : ℝ) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi)
  (φ : ℝ) :
  PhyslibQuantumMechanics.Orbital.lower ħ
      (PhyslibQuantumMechanics.Orbital.lower ħ fun θ φ =>
        ↑√(Real.sin θ) * Complex.exp (Complex.I * ↑(1 / 2) * ↑φ))
      θ φ =
    ↑(-(ħ ^ 2 / √(Real.sin θ) ^ 3)) * Complex.exp (Complex.I * ↑(-(1 / 2) - 1) * ↑φ)
```

Hypotheses:

- `h0 : 0 < θ`
- `hπ : θ < Real.pi`

## C. The top states `(x + iy)ˡ`

### `PhyslibQuantumMechanics.Orbital.dx`

`∂f/∂x`, `∂f/∂y`, `∂f/∂z` of a function of position.

```lean
def PhyslibQuantumMechanics.Orbital.dx (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : ℂ
```

Definition:

```lean
noncomputable def dx (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : ℂ := deriv (fun s => f s y z) x
```

### `PhyslibQuantumMechanics.Orbital.dy`

`∂f/∂y`

```lean
def PhyslibQuantumMechanics.Orbital.dy (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : ℂ
```

Definition:

```lean
noncomputable def dy (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : ℂ := deriv (fun s => f x s z) y
```

### `PhyslibQuantumMechanics.Orbital.dz`

`∂f/∂z`

```lean
def PhyslibQuantumMechanics.Orbital.dz (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : ℂ
```

Definition:

```lean
noncomputable def dz (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : ℂ := deriv (fun s => f x y s) z
```

### `PhyslibQuantumMechanics.Orbital.Lx`

`Lx = -iħ (y ∂/∂z - z ∂/∂y)`.

```lean
def PhyslibQuantumMechanics.Orbital.Lx (ħ : ℝ) (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : ℂ
```

Definition:

```lean
noncomputable def Lx (ħ : ℝ) (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : ℂ :=
  -(I * ħ) * (y * dz f x y z - z * dy f x y z)
```

### `PhyslibQuantumMechanics.Orbital.Ly`

`Ly = -iħ (z ∂/∂x - x ∂/∂z)`.

```lean
def PhyslibQuantumMechanics.Orbital.Ly (ħ : ℝ) (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : ℂ
```

Definition:

```lean
noncomputable def Ly (ħ : ℝ) (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : ℂ :=
  -(I * ħ) * (z * dx f x y z - x * dz f x y z)
```

### `PhyslibQuantumMechanics.Orbital.Lz`

`Lz = -iħ (x ∂/∂y - y ∂/∂x)`.

```lean
def PhyslibQuantumMechanics.Orbital.Lz (ħ : ℝ) (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : ℂ
```

Definition:

```lean
noncomputable def Lz (ħ : ℝ) (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : ℂ :=
  -(I * ħ) * (x * dy f x y z - y * dx f x y z)
```

### `PhyslibQuantumMechanics.Orbital.top`

`(x + iy)ˡ`.

```lean
def PhyslibQuantumMechanics.Orbital.top (l : ℕ) (x y _z : ℝ) : ℂ
```

Definition:

```lean
noncomputable def top (l : ℕ) (x y _z : ℝ) : ℂ := ((x : ℂ) + I * y) ^ l
```

### `PhyslibQuantumMechanics.Orbital.dx_top`

```lean
theorem PhyslibQuantumMechanics.Orbital.dx_top (l : ℕ) (x y z : ℝ) :
  PhyslibQuantumMechanics.Orbital.dx (PhyslibQuantumMechanics.Orbital.top l) x y z =
    ↑l * (↑x + Complex.I * ↑y) ^ (l - 1)
```

### `PhyslibQuantumMechanics.Orbital.dy_top`

```lean
theorem PhyslibQuantumMechanics.Orbital.dy_top (l : ℕ) (x y z : ℝ) :
  PhyslibQuantumMechanics.Orbital.dy (PhyslibQuantumMechanics.Orbital.top l) x y z =
    ↑l * (↑x + Complex.I * ↑y) ^ (l - 1) * Complex.I
```

### `PhyslibQuantumMechanics.Orbital.dz_top`

```lean
theorem PhyslibQuantumMechanics.Orbital.dz_top (l : ℕ) (x y z : ℝ) :
  PhyslibQuantumMechanics.Orbital.dz (PhyslibQuantumMechanics.Orbital.top l) x y z = 0
```

### `PhyslibQuantumMechanics.Orbital.top_state`

**`(x + iy)ˡ` has `Lz = lħ` and is sent to zero by `L₊ = Lx + iLy`.**

```lean
theorem PhyslibQuantumMechanics.Orbital.top_state (ħ : ℝ) (l : ℕ) (x y z : ℝ) :
  PhyslibQuantumMechanics.Orbital.Lz ħ (PhyslibQuantumMechanics.Orbital.top l) x y z =
      ↑(↑l * ħ) * PhyslibQuantumMechanics.Orbital.top l x y z ∧
    PhyslibQuantumMechanics.Orbital.Lx ħ (PhyslibQuantumMechanics.Orbital.top l) x y z +
        Complex.I *
          PhyslibQuantumMechanics.Orbital.Ly ħ (PhyslibQuantumMechanics.Orbital.top l) x y z =
      0
```

### `PhyslibQuantumMechanics.Orbital.lower_top`

**One step down from `x + iy`** gives `-2ħ z`.

```lean
theorem PhyslibQuantumMechanics.Orbital.lower_top (ħ x y z : ℝ) :
  PhyslibQuantumMechanics.Orbital.Lx ħ (PhyslibQuantumMechanics.Orbital.top 1) x y z -
      Complex.I *
        PhyslibQuantumMechanics.Orbital.Ly ħ (PhyslibQuantumMechanics.Orbital.top 1) x y z =
    -2 * ↑ħ * ↑z
```

## D. The matrices for `l = 1`

### `PhyslibQuantumMechanics.Orbital.X`

`Lx/ħ` for `l = 1` in the basis `Lz = ħ, 0, -ħ`.

```lean
def PhyslibQuantumMechanics.Orbital.X : Matrix (Fin 3) (Fin 3) ℂ
```

Definition:

```lean
noncomputable def X : Matrix (Fin 3) (Fin 3) ℂ :=
  ((1 / √2 : ℝ) : ℂ) • !![0, 1, 0; 1, 0, 1; 0, 1, 0]
```

### `PhyslibQuantumMechanics.Orbital.Y`

`Ly/ħ` for `l = 1`.

```lean
def PhyslibQuantumMechanics.Orbital.Y : Matrix (Fin 3) (Fin 3) ℂ
```

Definition:

```lean
noncomputable def Y : Matrix (Fin 3) (Fin 3) ℂ :=
  ((1 / √2 : ℝ) : ℂ) • !![0, -I, 0; I, 0, -I; 0, I, 0]
```

### `PhyslibQuantumMechanics.Orbital.Z`

`Lz/ħ` for `l = 1`.

```lean
def PhyslibQuantumMechanics.Orbital.Z : Matrix (Fin 3) (Fin 3) ℂ
```

Definition:

```lean
def Z : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 0; 0, 0, -1]
```

### `PhyslibQuantumMechanics.Orbital.half`

```lean
theorem PhyslibQuantumMechanics.Orbital.half : ↑(1 / √2) * ↑(1 / √2) = 1 / 2
```

### `PhyslibQuantumMechanics.Orbital.spinOne_commutators`

**The `l = 1` matrices** obey `[Lx, Ly] = iħ Lz` and its cyclic versions.

```lean
theorem PhyslibQuantumMechanics.Orbital.spinOne_commutators :
  PhyslibQuantumMechanics.Orbital.X * PhyslibQuantumMechanics.Orbital.Y -
        PhyslibQuantumMechanics.Orbital.Y * PhyslibQuantumMechanics.Orbital.X =
      Complex.I • PhyslibQuantumMechanics.Orbital.Z ∧
    PhyslibQuantumMechanics.Orbital.Y * PhyslibQuantumMechanics.Orbital.Z -
          PhyslibQuantumMechanics.Orbital.Z * PhyslibQuantumMechanics.Orbital.Y =
        Complex.I • PhyslibQuantumMechanics.Orbital.X ∧
      PhyslibQuantumMechanics.Orbital.Z * PhyslibQuantumMechanics.Orbital.X -
          PhyslibQuantumMechanics.Orbital.X * PhyslibQuantumMechanics.Orbital.Z =
        Complex.I • PhyslibQuantumMechanics.Orbital.Y
```

### `PhyslibQuantumMechanics.Orbital.spinOne_total`

`Lx² + Ly² + Lz² = l(l+1)ħ² = 2ħ²`.

```lean
theorem PhyslibQuantumMechanics.Orbital.spinOne_total :
  PhyslibQuantumMechanics.Orbital.X * PhyslibQuantumMechanics.Orbital.X +
        PhyslibQuantumMechanics.Orbital.Y * PhyslibQuantumMechanics.Orbital.Y +
      PhyslibQuantumMechanics.Orbital.Z * PhyslibQuantumMechanics.Orbital.Z =
    2 • 1
```

### `PhyslibQuantumMechanics.Orbital.xState`

The states with `Lx = ħ, 0, -ħ`: `(1, √2, 1)/2`, `(1, 0, -1)/√2`, `(1, -√2, 1)/2`.

```lean
def PhyslibQuantumMechanics.Orbital.xState : Fin 3 → Fin 3 → ℝ
```

Definition:

```lean
noncomputable def xState : Fin 3 → Fin 3 → ℝ :=
  ![![1 / 2, √2 / 2, 1 / 2], ![1 / √2, 0, -(1 / √2)], ![1 / 2, -(√2 / 2), 1 / 2]]
```

### `PhyslibQuantumMechanics.Orbital.xState_eigen`

They are eigenstates of `Lx`, with values `1, 0, -1`.

```lean
theorem PhyslibQuantumMechanics.Orbital.xState_eigen (k : Fin 3) :
  (PhyslibQuantumMechanics.Orbital.X.mulVec fun i =>
      ↑(PhyslibQuantumMechanics.Orbital.xState k i)) =
    ↑(![1, 0, -1] k) • fun i => ↑(PhyslibQuantumMechanics.Orbital.xState k i)
```

### `PhyslibQuantumMechanics.Orbital.no_zero_x`

**`Lz = 0` never gives `Lx = 0`**, although the mean of `Lx` is zero.

```lean
theorem PhyslibQuantumMechanics.Orbital.no_zero_x :
  (∑ i, PhyslibQuantumMechanics.Orbital.xState 1 i * ![0, 1, 0] i) ^ 2 = 0
```

### `PhyslibQuantumMechanics.Orbital.spinOne_probabilities`

**From `Lz = ħ`** the results `Lx = ħ, 0, -ħ` have probabilities `1/4, 1/2, 1/4`.

```lean
theorem PhyslibQuantumMechanics.Orbital.spinOne_probabilities :
  (∑ i, PhyslibQuantumMechanics.Orbital.xState 0 i * ![1, 0, 0] i) ^ 2 = 1 / 4 ∧
    (∑ i, PhyslibQuantumMechanics.Orbital.xState 1 i * ![1, 0, 0] i) ^ 2 = 1 / 2 ∧
      (∑ i, PhyslibQuantumMechanics.Orbital.xState 2 i * ![1, 0, 0] i) ^ 2 = 1 / 4
```

### `PhyslibQuantumMechanics.Orbital.mean_x`

**A mean value.** For real amplitudes `(a, b, 0)` on `Lz = ħ, 0, -ħ`, `⟨Lx⟩ = √2 ab ħ`. For
`a = 0.8`, `b = 0.6` it is `0.48 √2 ħ ≈ 0.679 ħ`.

```lean
theorem PhyslibQuantumMechanics.Orbital.mean_x (a b : ℝ) :
  star ![↑a, ↑b, 0] ⬝ᵥ PhyslibQuantumMechanics.Orbital.X.mulVec ![↑a, ↑b, 0] = ↑(√2 * a * b)
```

### `PhyslibQuantumMechanics.Orbital.mean_x_value`

`0.678 < 0.48 √2 < 0.680`.

```lean
theorem PhyslibQuantumMechanics.Orbital.mean_x_value : 0.678 < √2 * 0.8 * 0.6 ∧ √2 * 0.8 * 0.6 < 0.680
```

## E. The first spherical harmonics

### `PhyslibQuantumMechanics.Orbital.N`

The four functions `Y₀₀, Y₁₀, Y₁₁, Y₁₋₁` as `Nₖ Θₖ(θ) e^{imₖφ}`: the constants.

```lean
def PhyslibQuantumMechanics.Orbital.N : Fin 4 → ℝ
```

Definition:

```lean
noncomputable def N : Fin 4 → ℝ :=
  ![√(1 / (4 * Real.pi)), √(3 / (4 * Real.pi)), -√(3 / (8 * Real.pi)), √(3 / (8 * Real.pi))]
```

### `PhyslibQuantumMechanics.Orbital.Θ`

The dependence on `θ`.

```lean
def PhyslibQuantumMechanics.Orbital.Θ : Fin 4 → ℝ → ℝ
```

Definition:

```lean
noncomputable def Θ : Fin 4 → ℝ → ℝ := ![fun _ => 1, Real.cos, Real.sin, Real.sin]
```

### `PhyslibQuantumMechanics.Orbital.μ`

The number `m`.

```lean
def PhyslibQuantumMechanics.Orbital.μ : Fin 4 → ℤ
```

Definition:

```lean
def μ : Fin 4 → ℤ := ![0, 0, 1, -1]
```

### `PhyslibQuantumMechanics.Orbital.harmonic`

`Y₀₀, Y₁₀, Y₁₁, Y₁₋₁`.

```lean
def PhyslibQuantumMechanics.Orbital.harmonic (k : Fin 4) (θ φ : ℝ) : ℂ
```

Definition:

```lean
noncomputable def harmonic (k : Fin 4) (θ φ : ℝ) : ℂ := (N k * Θ k θ : ℝ) * exp (μ k * φ * I)
```

### `PhyslibQuantumMechanics.Orbital.integral_phase`

`∫₀^{2π} e^{i(m'-m)φ} dφ = 2π δ`.

```lean
theorem PhyslibQuantumMechanics.Orbital.integral_phase (m m' : ℤ) :
  ∫ (φ : ℝ) in 0..2 * Real.pi,
      (starRingEnd ℂ) (Complex.exp (↑m * ↑φ * Complex.I)) * Complex.exp (↑m' * ↑φ * Complex.I) =
    if m = m' then ↑(2 * Real.pi) else 0
```

### `PhyslibQuantumMechanics.Orbital.integral_theta`

```lean
theorem PhyslibQuantumMechanics.Orbital.integral_theta (g G : ℝ → ℝ) (hG : ∀ (θ : ℝ), HasDerivAt G (g θ) θ)
  (hg : Continuous g) : ∫ (θ : ℝ) in 0..Real.pi, g θ = G Real.pi - G 0
```

Hypotheses:

- `hG : ∀ (θ : ℝ), HasDerivAt G (g θ) θ`
- `hg : Continuous g`

### `PhyslibQuantumMechanics.Orbital.integral_theta_values`

The integrals over `θ` that are needed when `m = m'`.

```lean
theorem PhyslibQuantumMechanics.Orbital.integral_theta_values :
  ∫ (θ : ℝ) in 0..Real.pi, Real.sin θ = 2 ∧
    ∫ (θ : ℝ) in 0..Real.pi, Real.cos θ * Real.sin θ = 0 ∧
      ∫ (θ : ℝ) in 0..Real.pi, Real.cos θ * Real.cos θ * Real.sin θ = 2 / 3 ∧
        ∫ (θ : ℝ) in 0..Real.pi, Real.sin θ * Real.sin θ * Real.sin θ = 4 / 3
```

### `PhyslibQuantumMechanics.Orbital.harmonics_orthonormal`

**Orthonormality on the sphere**: `∫₀^π ∫₀^{2π} Yₐ* Y_b sin θ dφ dθ = δ`.

```lean
theorem PhyslibQuantumMechanics.Orbital.harmonics_orthonormal (a b : Fin 4) :
  ∫ (θ : ℝ) in 0..Real.pi,
      ∫ (φ : ℝ) in 0..2 * Real.pi,
        (starRingEnd ℂ) (PhyslibQuantumMechanics.Orbital.harmonic a θ φ) *
            PhyslibQuantumMechanics.Orbital.harmonic b θ φ *
          ↑(Real.sin θ) =
    if a = b then 1 else 0
```

### `PhyslibQuantumMechanics.Orbital.harmonics_dipole`

**The angular factor of a dipole along `z`**: `∫∫ Y₀₀* cos θ Y₁₀ sin θ dφ dθ = 1/√3`.

```lean
theorem PhyslibQuantumMechanics.Orbital.harmonics_dipole :
  ∫ (θ : ℝ) in 0..Real.pi,
      ∫ (φ : ℝ) in 0..2 * Real.pi,
        (starRingEnd ℂ) (PhyslibQuantumMechanics.Orbital.harmonic 0 θ φ) * ↑(Real.cos θ) *
            PhyslibQuantumMechanics.Orbital.harmonic 1 θ φ *
          ↑(Real.sin θ) =
    ↑(1 / √3)
```

### `PhyslibQuantumMechanics.Orbital.harmonics_sum_rule`

**Sum rule**: `|Y₀₀|² = 1/4π` and `|Y₁₀|² + |Y₁₁|² + |Y₁₋₁|² = 3/4π` in every direction.

```lean
theorem PhyslibQuantumMechanics.Orbital.harmonics_sum_rule (θ φ : ℝ) :
  ‖PhyslibQuantumMechanics.Orbital.harmonic 0 θ φ‖ ^ 2 = 1 / (4 * Real.pi) ∧
    ‖PhyslibQuantumMechanics.Orbital.harmonic 1 θ φ‖ ^ 2 +
          ‖PhyslibQuantumMechanics.Orbital.harmonic 2 θ φ‖ ^ 2 +
        ‖PhyslibQuantumMechanics.Orbital.harmonic 3 θ φ‖ ^ 2 =
      3 / (4 * Real.pi)
```
