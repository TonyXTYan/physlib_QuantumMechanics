# Plane waves

Module `PhyslibQuantumMechanics.OneDimension.PlaneWaves`, source [`PhyslibQuantumMechanics/OneDimension/PlaneWaves.lean`](../../../PhyslibQuantumMechanics/OneDimension/PlaneWaves.lean).

## Overview

The differential expressions `p = -iħ d/dx` and `T = -(ħ²/2m) d²/dx²` acting on plane waves and
standing waves. Everything is pointwise, so no normalisation is needed.

## Key results

* `momentum_planeWave` : `p e^{ikx} = ħk e^{ikx}`.
* `kinetic_planeWave`, `kinetic_sin` : `e^{ikx}` and `sin(kx)` have kinetic energy `ħ²k²/2m`.
* `sin_not_momentum_eigenfunction` : for `k ≠ 0` and `ħ ≠ 0`, `sin(kx)` is not an eigenfunction of
  `p` for any complex eigenvalue.
* `free_schrodinger` : `e^{i(kx - ωt)}` solves the free equation when `ħω = ħ²k²/2m`, and
  `free_schrodinger_iff` says that it does so for no other `ω`.
* `groupVelocity_eq_two_mul_phaseVelocity` : for `ω(k) = ħk²/2m`, `dω/dk = 2 ω/k = ħk/m`.

### `PhyslibQuantumMechanics.PlaneWaves.planeWave`

`e^{ikx}`.

```lean
def PhyslibQuantumMechanics.PlaneWaves.planeWave (k x : ℝ) : ℂ
```

Definition:

```lean
noncomputable def planeWave (k x : ℝ) : ℂ := exp (I * k * x)
```

### `PhyslibQuantumMechanics.PlaneWaves.momentum`

The momentum expression `-iħ dψ/dx`.

```lean
def PhyslibQuantumMechanics.PlaneWaves.momentum (ħ : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ
```

Definition:

```lean
noncomputable def momentum (ħ : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ := -(I * ħ) * deriv ψ x
```

### `PhyslibQuantumMechanics.PlaneWaves.kinetic`

The kinetic energy expression `-(ħ²/2m) d²ψ/dx²`.

```lean
def PhyslibQuantumMechanics.PlaneWaves.kinetic (ħ m : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ
```

Definition:

```lean
noncomputable def kinetic (ħ m : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((ħ : ℂ) ^ 2 / (2 * m)) * deriv (deriv ψ) x
```

### `PhyslibQuantumMechanics.PlaneWaves.hasDerivAt_exp_mul`

```lean
theorem PhyslibQuantumMechanics.PlaneWaves.hasDerivAt_exp_mul (a : ℂ) (x : ℝ) :
  HasDerivAt (fun y => Complex.exp (a * ↑y)) (a * Complex.exp (a * ↑x)) x
```

### `PhyslibQuantumMechanics.PlaneWaves.deriv_planeWave`

```lean
theorem PhyslibQuantumMechanics.PlaneWaves.deriv_planeWave (k : ℝ) :
  deriv (PhyslibQuantumMechanics.PlaneWaves.planeWave k) = fun x =>
    Complex.I * ↑k * PhyslibQuantumMechanics.PlaneWaves.planeWave k x
```

### `PhyslibQuantumMechanics.PlaneWaves.momentum_planeWave`

**A plane wave has a definite momentum**, `-iħ d/dx e^{ikx} = ħk e^{ikx}`.

```lean
theorem PhyslibQuantumMechanics.PlaneWaves.momentum_planeWave (ħ k x : ℝ) :
  PhyslibQuantumMechanics.PlaneWaves.momentum ħ (PhyslibQuantumMechanics.PlaneWaves.planeWave k) x =
    ↑(ħ * k) * PhyslibQuantumMechanics.PlaneWaves.planeWave k x
```

### `PhyslibQuantumMechanics.PlaneWaves.kinetic_planeWave`

A plane wave has kinetic energy `ħ²k²/2m`.

```lean
theorem PhyslibQuantumMechanics.PlaneWaves.kinetic_planeWave (ħ m k x : ℝ) :
  PhyslibQuantumMechanics.PlaneWaves.kinetic ħ m (PhyslibQuantumMechanics.PlaneWaves.planeWave k)
      x =
    ↑(ħ ^ 2 * k ^ 2 / (2 * m)) * PhyslibQuantumMechanics.PlaneWaves.planeWave k x
```

### `PhyslibQuantumMechanics.PlaneWaves.hasDerivAt_sin`

```lean
theorem PhyslibQuantumMechanics.PlaneWaves.hasDerivAt_sin (k x : ℝ) :
  HasDerivAt (fun y => ↑(Real.sin (k * y))) (↑(k * Real.cos (k * x))) x
```

### `PhyslibQuantumMechanics.PlaneWaves.hasDerivAt_cos`

```lean
theorem PhyslibQuantumMechanics.PlaneWaves.hasDerivAt_cos (k x : ℝ) :
  HasDerivAt (fun y => ↑(k * Real.cos (k * y))) (↑(-k ^ 2 * Real.sin (k * x))) x
```

### `PhyslibQuantumMechanics.PlaneWaves.kinetic_sin`

A standing wave `sin(kx)` has kinetic energy `ħ²k²/2m`.

```lean
theorem PhyslibQuantumMechanics.PlaneWaves.kinetic_sin (ħ m k x : ℝ) :
  PhyslibQuantumMechanics.PlaneWaves.kinetic ħ m (fun y => ↑(Real.sin (k * y))) x =
    ↑(ħ ^ 2 * k ^ 2 / (2 * m)) * ↑(Real.sin (k * x))
```

### `PhyslibQuantumMechanics.PlaneWaves.sin_not_momentum_eigenfunction`

**A standing wave has no definite momentum.** For `ħ, k ≠ 0` there is no number `p₀` with
`-iħ d/dx sin(kx) = p₀ sin(kx)` for all `x`.

```lean
theorem PhyslibQuantumMechanics.PlaneWaves.sin_not_momentum_eigenfunction {ħ k : ℝ} (hħ : ħ ≠ 0)
  (hk : k ≠ 0) :
  ¬∃ p₀,
      ∀ (x : ℝ),
        PhyslibQuantumMechanics.PlaneWaves.momentum ħ (fun y => ↑(Real.sin (k * y))) x =
          p₀ * ↑(Real.sin (k * x))
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hk : k ≠ 0`

## Time dependence

### `PhyslibQuantumMechanics.PlaneWaves.travelling`

`e^{i(kx - ωt)}`.

```lean
def PhyslibQuantumMechanics.PlaneWaves.travelling (k ω x t : ℝ) : ℂ
```

Definition:

```lean
noncomputable def travelling (k ω : ℝ) (x t : ℝ) : ℂ := exp (I * k * x) * exp (-(I * ω) * t)
```

### `PhyslibQuantumMechanics.PlaneWaves.time_deriv`

```lean
theorem PhyslibQuantumMechanics.PlaneWaves.time_deriv (k ω x t : ℝ) :
  deriv (fun s => PhyslibQuantumMechanics.PlaneWaves.travelling k ω x s) t =
    -(Complex.I * ↑ω) * PhyslibQuantumMechanics.PlaneWaves.travelling k ω x t
```

### `PhyslibQuantumMechanics.PlaneWaves.kinetic_travelling`

```lean
theorem PhyslibQuantumMechanics.PlaneWaves.kinetic_travelling (ħ m k ω x t : ℝ) :
  PhyslibQuantumMechanics.PlaneWaves.kinetic ħ m
      (fun y => PhyslibQuantumMechanics.PlaneWaves.travelling k ω y t) x =
    ↑(ħ ^ 2 * k ^ 2 / (2 * m)) * PhyslibQuantumMechanics.PlaneWaves.travelling k ω x t
```

### `PhyslibQuantumMechanics.PlaneWaves.free_schrodinger_iff`

The travelling wave solves `iħ ∂ψ/∂t = -(ħ²/2m) ∂²ψ/∂x²` exactly when `ħω = ħ²k²/2m`.

```lean
theorem PhyslibQuantumMechanics.PlaneWaves.free_schrodinger_iff (ħ m k ω : ℝ) :
  (∀ (x t : ℝ),
      Complex.I * ↑ħ * deriv (fun s => PhyslibQuantumMechanics.PlaneWaves.travelling k ω x s) t =
        PhyslibQuantumMechanics.PlaneWaves.kinetic ħ m
          (fun y => PhyslibQuantumMechanics.PlaneWaves.travelling k ω y t) x) ↔
    ħ * ω = ħ ^ 2 * k ^ 2 / (2 * m)
```

### `PhyslibQuantumMechanics.PlaneWaves.free_schrodinger`

With `ω = ħk²/2m` the travelling wave solves the free equation.

```lean
theorem PhyslibQuantumMechanics.PlaneWaves.free_schrodinger (ħ m k x t : ℝ) :
  Complex.I * ↑ħ *
      deriv (fun s => PhyslibQuantumMechanics.PlaneWaves.travelling k (ħ * k ^ 2 / (2 * m)) x s) t =
    PhyslibQuantumMechanics.PlaneWaves.kinetic ħ m
      (fun y => PhyslibQuantumMechanics.PlaneWaves.travelling k (ħ * k ^ 2 / (2 * m)) y t) x
```

### `PhyslibQuantumMechanics.PlaneWaves.hasDerivAt_dispersion`

For `ω(k) = ħk²/2m` the group velocity is `ħk/m`.

```lean
theorem PhyslibQuantumMechanics.PlaneWaves.hasDerivAt_dispersion (ħ m k : ℝ) :
  HasDerivAt (fun q => ħ * q ^ 2 / (2 * m)) (ħ * k / m) k
```

### `PhyslibQuantumMechanics.PlaneWaves.groupVelocity_eq_two_mul_phaseVelocity`

**The group velocity is twice the phase velocity** for a free particle.

```lean
theorem PhyslibQuantumMechanics.PlaneWaves.groupVelocity_eq_two_mul_phaseVelocity (ħ m : ℝ) {k : ℝ}
  (hk : k ≠ 0) : deriv (fun q => ħ * q ^ 2 / (2 * m)) k = 2 * (ħ * k ^ 2 / (2 * m) / k)
```

Hypotheses:

- `hk : k ≠ 0`
