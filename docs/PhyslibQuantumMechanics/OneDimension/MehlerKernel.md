# Mehler's formula: the harmonic oscillator in thermal equilibrium

Module `PhyslibQuantumMechanics.OneDimension.MehlerKernel`, source [`PhyslibQuantumMechanics/OneDimension/MehlerKernel.lean`](../../../PhyslibQuantumMechanics/OneDimension/MehlerKernel.lean).

## Overview

The sum of `tⁿ ψₙ(x) ψₙ(y)` over all levels of a harmonic oscillator is a Gaussian:

  `∑ₙ tⁿ ψₙ(x) ψₙ(y) = exp(-((1-t)/(1+t) (x+y)² + (1+t)/(1-t) (x-y)²)/4ξ²)/(ξ √(π(1-t²)))`

for `|t| < 1`. With `t = e^{-βħω}` this is the density matrix of a particle in a harmonic trap at
temperature `1/β`. Read the other way it is the Schmidt decomposition of a Gaussian of two variables.

The proof writes each Hermite polynomial as the mean of `(2(x + iu))ⁿ` over a Gaussian `e^{-u²}`, so
the sum over `n` becomes an exponential series under the integral.

## Key results

* `integral_hermite` : `Hₙ(x) = (1/√π) ∫ (2(x + iu))ⁿ e^{-u²} du`.
* `hasSum_generating` : `∑ Hₙ(y) zⁿ/n! = e^{2yz - z²}` for complex `z`.
* `hasSum_hermite` : `∑ (t/2)ⁿ/n! Hₙ(x) Hₙ(y) = e^{(2xyt - t²(x²+y²))/(1-t²)}/√(1-t²)`.
* `hasSum_hermiteWave` : **Mehler's formula** for the normalised Hermite functions of any length `ξ`,
  which are orthonormal, `integral_hermiteWave_mul`; `hasSum_mehler` : the same for the levels of
  Physlib's harmonic oscillator.
* `mehler_self`, `mehler_ratio` : the density, and
  `K(x, y)/√(K(x, x)K(y, y)) = e^{-(x-y)² t/((1-t²)ξ²)}`: the coherence between two points depends only
  on their distance.

## A. Gaussian integrals

### `PhyslibQuantumMechanics.Oscillator.integrable_exp_abs`

`e^{s|u| - cu²}` can be integrated for `c > 0`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.integrable_exp_abs {c : ℝ} (hc : 0 < c) (s : ℝ) :
  MeasureTheory.Integrable (fun u => Real.exp (s * |u| - c * u ^ 2)) MeasureTheory.volume
```

Hypotheses:

- `hc : 0 < c`

### `PhyslibQuantumMechanics.Oscillator.integral_exp_abs_le`

`∫ e^{s|u| - u²} du ≤ 2√π e^{s²/4}`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.integral_exp_abs_le (s : ℝ) :
  ∫ (u : ℝ), Real.exp (s * |u| - 1 * u ^ 2) ≤ 2 * √Real.pi * Real.exp (s ^ 2 / 4)
```

## B. Hermite polynomials as Gaussian means

### `PhyslibQuantumMechanics.Oscillator.hermiteKernel`

The integrand `(2(x + iu))ⁿ e^{-u²}`.

```lean
def PhyslibQuantumMechanics.Oscillator.hermiteKernel (n : ℕ) (x u : ℝ) : ℂ
```

Definition:

```lean
noncomputable def hermiteKernel (n : ℕ) (x u : ℝ) : ℂ :=
  (2 * ((x : ℂ) + u * I)) ^ n * ((Real.exp (-u ^ 2) : ℝ) : ℂ)
```

### `PhyslibQuantumMechanics.Oscillator.norm_base_le`

```lean
theorem PhyslibQuantumMechanics.Oscillator.norm_base_le (x u : ℝ) :
  ‖2 * (↑x + ↑u * Complex.I)‖ ≤ 2 * (|x| + |u|)
```

### `PhyslibQuantumMechanics.Oscillator.continuous_hermiteKernel`

```lean
theorem PhyslibQuantumMechanics.Oscillator.continuous_hermiteKernel (n : ℕ) (x : ℝ) :
  Continuous (PhyslibQuantumMechanics.Oscillator.hermiteKernel n x)
```

### `PhyslibQuantumMechanics.Oscillator.pow_div_factorial_le`

`yⁿ/n! ≤ e^y` for `y ≥ 0`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.pow_div_factorial_le {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
  y ^ n / ↑n.factorial ≤ Real.exp y
```

Hypotheses:

- `hy : 0 ≤ y`

### `PhyslibQuantumMechanics.Oscillator.sum_exp_le`

Partial sums of the exponential series.

```lean
theorem PhyslibQuantumMechanics.Oscillator.sum_exp_le {y : ℝ} (hy : 0 ≤ y) (T : Finset ℕ) :
  ∑ n ∈ T, y ^ n / ↑n.factorial ≤ Real.exp y
```

Hypotheses:

- `hy : 0 ≤ y`

### `PhyslibQuantumMechanics.Oscillator.tsum_cexp`

```lean
theorem PhyslibQuantumMechanics.Oscillator.tsum_cexp (w : ℂ) :
  ∑' (n : ℕ), w ^ n / ↑n.factorial = Complex.exp w
```

### `PhyslibQuantumMechanics.Oscillator.integrable_hermiteKernel`

```lean
theorem PhyslibQuantumMechanics.Oscillator.integrable_hermiteKernel (n : ℕ) (x : ℝ) :
  MeasureTheory.Integrable (PhyslibQuantumMechanics.Oscillator.hermiteKernel n x)
    MeasureTheory.volume
```

### `PhyslibQuantumMechanics.Oscillator.integral_hermiteKernel_succ`

`∫ 2iu (2(x + iu))ⁿ e^{-u²} du = -2n ∫ (2(x + iu))ⁿ⁻¹ e^{-u²} du`, by parts.

```lean
theorem PhyslibQuantumMechanics.Oscillator.integral_hermiteKernel_succ (n : ℕ) (x : ℝ) :
  ∫ (u : ℝ), PhyslibQuantumMechanics.Oscillator.hermiteKernel (n + 1) x u =
    (2 * ↑x * ∫ (u : ℝ), PhyslibQuantumMechanics.Oscillator.hermiteKernel n x u) -
      2 * ↑n * ∫ (u : ℝ), PhyslibQuantumMechanics.Oscillator.hermiteKernel (n - 1) x u
```

### `PhyslibQuantumMechanics.Oscillator.integral_hermite`

**A Hermite polynomial is a Gaussian mean**: `√π Hₙ(x) = ∫ (2(x + iu))ⁿ e^{-u²} du`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.integral_hermite (n : ℕ) (x : ℝ) :
  ∫ (u : ℝ), PhyslibQuantumMechanics.Oscillator.hermiteKernel n x u =
    ↑(√Real.pi * ↑(Polynomial.physHermite n) x)
```

## C. The generating function

### `PhyslibQuantumMechanics.Oscillator.hasSum_generating`

**The generating function of the Hermite polynomials**, for complex `z`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.hasSum_generating (y : ℝ) (z : ℂ) :
  HasSum (fun n => ↑(↑(Polynomial.physHermite n) y) * (z ^ n / ↑n.factorial))
    (Complex.exp (2 * ↑y * z - z ^ 2))
```

### `PhyslibQuantumMechanics.Oscillator.sum_abs_hermite_le`

The same series with absolute values: `∑ |Hₙ(y)| sⁿ/n! ≤ 2 e^{2s|y| + s²}`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.sum_abs_hermite_le (y : ℝ) {s : ℝ} (hs : 0 ≤ s) (T : Finset ℕ) :
  ∑ n ∈ T, |↑(Polynomial.physHermite n) y| * (s ^ n / ↑n.factorial) ≤
    2 * Real.exp (2 * s * |y| + s ^ 2)
```

Hypotheses:

- `hs : 0 ≤ s`

## D. Mehler's formula

### `PhyslibQuantumMechanics.Oscillator.hasSum_hermite`

**Mehler's formula for the Hermite polynomials.**

```lean
theorem PhyslibQuantumMechanics.Oscillator.hasSum_hermite {t : ℝ} (ht : |t| < 1) (x y : ℝ) :
  HasSum
    (fun n =>
      (t / 2) ^ n / ↑n.factorial * (↑(Polynomial.physHermite n) x * ↑(Polynomial.physHermite n) y))
    ((√(1 - t ^ 2))⁻¹ * Real.exp ((2 * x * y * t - t ^ 2 * (x ^ 2 + y ^ 2)) / (1 - t ^ 2)))
```

Hypotheses:

- `ht : |t| < 1`

### `PhyslibQuantumMechanics.Oscillator.mehler`

**Mehler's kernel**: the Gaussian that the sum over all levels gives, for a trap of length `ξ`.

```lean
def PhyslibQuantumMechanics.Oscillator.mehler (ξ t x y : ℝ) : ℝ
```

Definition:

```lean
noncomputable def mehler (ξ t x y : ℝ) : ℝ := (ξ * √(Real.pi * (1 - t ^ 2)))⁻¹ *
  Real.exp (-((1 - t) / (1 + t) * (x + y) ^ 2 + (1 + t) / (1 - t) * (x - y) ^ 2) / (4 * ξ ^ 2))
```

### `PhyslibQuantumMechanics.Oscillator.hermiteWave`

The Hermite functions of length `ξ`: `ψₙ(x) = Hₙ(x/ξ) e^{-x²/2ξ²}/√(2ⁿ n! √π ξ)`.

```lean
def PhyslibQuantumMechanics.Oscillator.hermiteWave (ξ : ℝ) (n : ℕ) (x : ℝ) : ℝ
```

Definition:

```lean
noncomputable def hermiteWave (ξ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  1 / √(2 ^ n * (n ! : ℕ)) * (1 / √(√Real.pi * ξ)) * physHermite n (x / ξ) *
    Real.exp (-x ^ 2 / (2 * ξ ^ 2))
```

### `PhyslibQuantumMechanics.Oscillator.hasSum_hermiteWave`

**Mehler's formula** for the Hermite functions of any length `ξ`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.hasSum_hermiteWave {ξ : ℝ} (hξ : 0 < ξ) {t : ℝ} (ht : |t| < 1)
  (x y : ℝ) :
  HasSum
    (fun n =>
      t ^ n *
        (PhyslibQuantumMechanics.Oscillator.hermiteWave ξ n x *
          PhyslibQuantumMechanics.Oscillator.hermiteWave ξ n y))
    (PhyslibQuantumMechanics.Oscillator.mehler ξ t x y)
```

Hypotheses:

- `hξ : 0 < ξ`
- `ht : |t| < 1`

### `PhyslibQuantumMechanics.Oscillator.eigenfunction_eq_hermiteWave`

The levels of Physlib's harmonic oscillator are the Hermite functions of length `ξ = √(ħ/mω)`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.eigenfunction_eq_hermiteWave
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (n : ℕ) (x : ℝ) :
  Q.eigenfunction n x = ↑(PhyslibQuantumMechanics.Oscillator.hermiteWave Q.ξ n x)
```

### `PhyslibQuantumMechanics.Oscillator.hasSum_mehler`

**Mehler's formula**: `∑ₙ tⁿ ψ̄ₙ(x) ψₙ(y)` over all levels of the harmonic oscillator is a
Gaussian. For `t = e^{-βħω}` this is the density matrix at temperature `1/β`, times the partition
sum.

```lean
theorem PhyslibQuantumMechanics.Oscillator.hasSum_mehler
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) {t : ℝ} (ht : |t| < 1) (x y : ℝ) :
  HasSum (fun n => ↑(t ^ n) * ((starRingEnd ℂ) (Q.eigenfunction n x) * Q.eigenfunction n y))
    ↑(PhyslibQuantumMechanics.Oscillator.mehler Q.ξ t x y)
```

Hypotheses:

- `ht : |t| < 1`

### `PhyslibQuantumMechanics.Oscillator.integral_hermiteWave_mul`

The Hermite functions of one length are orthonormal.

```lean
theorem PhyslibQuantumMechanics.Oscillator.integral_hermiteWave_mul {ξ : ℝ} (hξ : 0 < ξ) (n k : ℕ) :
  ∫ (x : ℝ),
      PhyslibQuantumMechanics.Oscillator.hermiteWave ξ n x *
        PhyslibQuantumMechanics.Oscillator.hermiteWave ξ k x =
    if n = k then 1 else 0
```

Hypotheses:

- `hξ : 0 < ξ`

## E. Density and coherence

### `PhyslibQuantumMechanics.Oscillator.mehler_pos`

```lean
theorem PhyslibQuantumMechanics.Oscillator.mehler_pos {ξ t : ℝ} (hξ : 0 < ξ) (ht : |t| < 1) (x y : ℝ) :
  0 < PhyslibQuantumMechanics.Oscillator.mehler ξ t x y
```

Hypotheses:

- `hξ : 0 < ξ`
- `ht : |t| < 1`

### `PhyslibQuantumMechanics.Oscillator.mehler_self`

The density `K(x, x) = e^{-x²(1-t)/((1+t)ξ²)}/(ξ√(π(1-t²)))`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.mehler_self (ξ : ℝ) {t : ℝ} (ht : |t| < 1) (x : ℝ) :
  PhyslibQuantumMechanics.Oscillator.mehler ξ t x x =
    (ξ * √(Real.pi * (1 - t ^ 2)))⁻¹ * Real.exp (-((1 - t) / (1 + t) * x ^ 2) / ξ ^ 2)
```

Hypotheses:

- `ht : |t| < 1`

### `PhyslibQuantumMechanics.Oscillator.mehler_ratio`

**The coherence between two points depends only on their distance**:
`K(x, y) = √(K(x, x) K(y, y)) e^{-(x-y)² t/((1-t²)ξ²)}`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.mehler_ratio {ξ t : ℝ} (hξ : 0 < ξ) (ht : |t| < 1) (x y : ℝ) :
  PhyslibQuantumMechanics.Oscillator.mehler ξ t x y /
      √(PhyslibQuantumMechanics.Oscillator.mehler ξ t x x *
          PhyslibQuantumMechanics.Oscillator.mehler ξ t y y) =
    Real.exp (-(t / (1 - t ^ 2) * (x - y) ^ 2) / ξ ^ 2)
```

Hypotheses:

- `hξ : 0 < ξ`
- `ht : |t| < 1`
