# The free Gaussian packet

Module `PhyslibQuantumMechanics.OneDimension.GaussianPacket`, source [`PhyslibQuantumMechanics/OneDimension/GaussianPacket.lean`](../../../PhyslibQuantumMechanics/OneDimension/GaussianPacket.lean).

## Overview

The packet with spread `s` and carrier `k₀` is
`ψ(x) = (2πs²)^{-1/4} e^{-x²/4s²} e^{ik₀x}`. Its spectrum is a Gaussian about `k₀`, and its free
evolution is known in closed form.

## Key results

* `integral_gaussian_density`, `gaussian_mean`, `gaussian_variance` : the normal density with
  parameters `X`, `σ` is normalised, with mean `X` and variance `σ²`.
* `gaussian_spread_of_exponent` : a density proportional to `e^{-b(x-X)²}` has variance `1/(2b)`.
* `spectrum_packet`, `norm_sq_spectrum` : the spectrum of the packet is
  `(2s²/π)^{1/4} e^{-s²(k-k₀)²}`; its square is the normal density with mean `k₀` and spread
  `1/(2s)`, so `Δx Δk = 1/2`.
* `packet_solves` : the explicit `Ψ(x,t)` solves `iħ ∂Ψ/∂t = -(ħ²/2m) ∂²Ψ/∂x²`, with
  `Ψ(x,0) = ψ(x)`.
* `norm_sq_packet` : `|Ψ(x,t)|²` is the normal density with mean `ħk₀t/m` and spread
  `s√(1+τ²)`, `τ = ħt/(2ms²)`.
* `norm_phase_spectrum`, `packet_product` : multiplying a spectral amplitude by a phase preserves its modulus.
  The product with the initial `Δk = 1/(2s)` grows as `√(1+τ²)/2`. Identifying the Fourier transform
  of the evolved packet with this phase evolution remains a separate step.

## Hypotheses

`s > 0`, `ħ` and `m` nonzero.

## A. The normal density

### `PhyslibQuantumMechanics.GaussianPacket.normal`

The normal density with mean `X` and spread `σ`.

```lean
def PhyslibQuantumMechanics.GaussianPacket.normal (X σ x : ℝ) : ℝ
```

Definition:

```lean
noncomputable def normal (X σ x : ℝ) : ℝ := 1 / (√(2 * π) * σ) * exp (-((x - X) ^ 2 / (2 * σ ^ 2)))
```

### `PhyslibQuantumMechanics.GaussianPacket.integrable_pow_mul_gaussian`

```lean
theorem PhyslibQuantumMechanics.GaussianPacket.integrable_pow_mul_gaussian {b : ℝ} (hb : 0 < b) (n : ℕ) :
  MeasureTheory.Integrable (fun x => x ^ n * Real.exp (-b * x ^ 2)) MeasureTheory.volume
```

Hypotheses:

- `hb : 0 < b`

### `PhyslibQuantumMechanics.GaussianPacket.integral_mul_gaussian`

`∫ x e^{-bx²} = 0`.

```lean
theorem PhyslibQuantumMechanics.GaussianPacket.integral_mul_gaussian (b : ℝ) :
  ∫ (x : ℝ), x * Real.exp (-b * x ^ 2) = 0
```

### `PhyslibQuantumMechanics.GaussianPacket.integral_sq_mul_gaussian`

`∫ x² e^{-bx²} = (1/2b) ∫ e^{-bx²}`.

```lean
theorem PhyslibQuantumMechanics.GaussianPacket.integral_sq_mul_gaussian {b : ℝ} (hb : 0 < b) :
  ∫ (x : ℝ), x ^ 2 * Real.exp (-b * x ^ 2) = 1 / (2 * b) * √(Real.pi / b)
```

Hypotheses:

- `hb : 0 < b`

### `PhyslibQuantumMechanics.GaussianPacket.normal_eq`

```lean
theorem PhyslibQuantumMechanics.GaussianPacket.normal_eq (X : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
  PhyslibQuantumMechanics.GaussianPacket.normal X σ x =
    1 / (√(2 * Real.pi) * σ) * Real.exp (-(1 / (2 * σ ^ 2)) * (x - X) ^ 2)
```

Hypotheses:

- `hσ : σ ≠ 0`

### `PhyslibQuantumMechanics.GaussianPacket.sqrt_normal`

```lean
theorem PhyslibQuantumMechanics.GaussianPacket.sqrt_normal {σ : ℝ} (hσ : 0 < σ) :
  √(Real.pi / (1 / (2 * σ ^ 2))) = √(2 * Real.pi) * σ
```

Hypotheses:

- `hσ : 0 < σ`

### `PhyslibQuantumMechanics.GaussianPacket.integral_gaussian_density`

The normal density is normalised.

```lean
theorem PhyslibQuantumMechanics.GaussianPacket.integral_gaussian_density (X : ℝ) {σ : ℝ} (hσ : 0 < σ) :
  ∫ (x : ℝ), PhyslibQuantumMechanics.GaussianPacket.normal X σ x = 1
```

Hypotheses:

- `hσ : 0 < σ`

### `PhyslibQuantumMechanics.GaussianPacket.integrable_normal`

```lean
theorem PhyslibQuantumMechanics.GaussianPacket.integrable_normal (X : ℝ) {σ : ℝ} (hσ : 0 < σ) :
  MeasureTheory.Integrable (PhyslibQuantumMechanics.GaussianPacket.normal X σ) MeasureTheory.volume
```

Hypotheses:

- `hσ : 0 < σ`

### `PhyslibQuantumMechanics.GaussianPacket.gaussian_mean`

The normal density has mean `X`.

```lean
theorem PhyslibQuantumMechanics.GaussianPacket.gaussian_mean (X : ℝ) {σ : ℝ} (hσ : 0 < σ) :
  ∫ (x : ℝ), x * PhyslibQuantumMechanics.GaussianPacket.normal X σ x = X
```

Hypotheses:

- `hσ : 0 < σ`

### `PhyslibQuantumMechanics.GaussianPacket.gaussian_variance`

The normal density has variance `σ²`.

```lean
theorem PhyslibQuantumMechanics.GaussianPacket.gaussian_variance (X : ℝ) {σ : ℝ} (hσ : 0 < σ) :
  ∫ (x : ℝ), (x - X) ^ 2 * PhyslibQuantumMechanics.GaussianPacket.normal X σ x = σ ^ 2
```

Hypotheses:

- `hσ : 0 < σ`

### `PhyslibQuantumMechanics.GaussianPacket.gaussian_spread_of_exponent`

**Reading a spread from an exponent.** A normal density proportional to `e^{-b(x-X)²}` has
`σ² = 1/(2b)`.

```lean
theorem PhyslibQuantumMechanics.GaussianPacket.gaussian_spread_of_exponent (X : ℝ) {b : ℝ} (hb : 0 < b)
  (x : ℝ) :
  PhyslibQuantumMechanics.GaussianPacket.normal X (√(1 / (2 * b))) x =
    √(b / Real.pi) * Real.exp (-b * (x - X) ^ 2)
```

Hypotheses:

- `hb : 0 < b`

## B. The spectrum

### `PhyslibQuantumMechanics.GaussianPacket.amplitude`

The real normalisation `(2πs²)^{-1/4}`.

```lean
def PhyslibQuantumMechanics.GaussianPacket.amplitude (s : ℝ) : ℝ
```

Definition:

```lean
noncomputable def amplitude (s : ℝ) : ℝ := √(1 / (√(2 * π) * s))
```

### `PhyslibQuantumMechanics.GaussianPacket.amplitude_sq`

```lean
theorem PhyslibQuantumMechanics.GaussianPacket.amplitude_sq {s : ℝ} (hs : 0 < s) :
  PhyslibQuantumMechanics.GaussianPacket.amplitude s ^ 2 = 1 / (√(2 * Real.pi) * s)
```

Hypotheses:

- `hs : 0 < s`

### `PhyslibQuantumMechanics.GaussianPacket.packet₀`

The packet `ψ(x) = (2πs²)^{-1/4} e^{-x²/4s²} e^{ik₀x}`.

```lean
def PhyslibQuantumMechanics.GaussianPacket.packet₀ (s k₀ x : ℝ) : ℂ
```

Definition:

```lean
noncomputable def packet₀ (s k₀ x : ℝ) : ℂ :=
  amplitude s * Complex.exp (-(1 / (4 * s ^ 2) : ℝ) * x ^ 2 + Complex.I * k₀ * x)
```

### `PhyslibQuantumMechanics.GaussianPacket.spectrum_packet`

**The spectrum of a Gaussian packet** is a Gaussian about the carrier, `∝ e^{-s²(k-k₀)²}`.

```lean
theorem PhyslibQuantumMechanics.GaussianPacket.spectrum_packet {s : ℝ} (hs : 0 < s) (k₀ k : ℝ) :
  PhyslibQuantumMechanics.Spectrum.spectrum (PhyslibQuantumMechanics.GaussianPacket.packet₀ s k₀)
      k =
    ↑(PhyslibQuantumMechanics.GaussianPacket.amplitude s * (√2 * s) *
        Real.exp (-s ^ 2 * (k - k₀) ^ 2))
```

Hypotheses:

- `hs : 0 < s`

### `PhyslibQuantumMechanics.GaussianPacket.norm_sq_spectrum`

**The weight of the spectrum** is the normal density with mean `k₀` and spread `1/(2s)`.

```lean
theorem PhyslibQuantumMechanics.GaussianPacket.norm_sq_spectrum {s : ℝ} (hs : 0 < s) (k₀ k : ℝ) :
  ‖PhyslibQuantumMechanics.Spectrum.spectrum (PhyslibQuantumMechanics.GaussianPacket.packet₀ s k₀)
          k‖ ^
      2 =
    PhyslibQuantumMechanics.GaussianPacket.normal k₀ (1 / (2 * s)) k
```

Hypotheses:

- `hs : 0 < s`

### `PhyslibQuantumMechanics.GaussianPacket.packet_product_initial`

**A Gaussian packet has the smallest product**, `Δx Δk = 1/2`.

```lean
theorem PhyslibQuantumMechanics.GaussianPacket.packet_product_initial {s : ℝ} (hs : 0 < s) :
  s * (1 / (2 * s)) = 1 / 2
```

Hypotheses:

- `hs : 0 < s`

## C. Free evolution

### `PhyslibQuantumMechanics.GaussianPacket.width`

`D(t) = s² + iħt/(2m) = s²(1 + iτ)`.

```lean
def PhyslibQuantumMechanics.GaussianPacket.width (ħ m s t : ℝ) : ℂ
```

Definition:

```lean
noncomputable def width (ħ m s t : ℝ) : ℂ := (s ^ 2 : ℝ) + Complex.I * (ħ * t / (2 * m) : ℝ)
```

### `PhyslibQuantumMechanics.GaussianPacket.packet`

The free evolution of the packet,
`Ψ = (2πs²)^{-1/4} (D/s²)^{-1/2} exp(-(x-vt)²/4D + ik₀x - iħk₀²t/2m)` with `v = ħk₀/m`.

```lean
def PhyslibQuantumMechanics.GaussianPacket.packet (ħ m s k₀ x t : ℝ) : ℂ
```

Definition:

```lean
noncomputable def packet (ħ m s k₀ x t : ℝ) : ℂ :=
  amplitude s * Complex.exp (-(1 / 2) * Complex.log (width ħ m s t / (s ^ 2 : ℝ)) -
    ((x - ħ * k₀ / m * t : ℝ) : ℂ) ^ 2 / (4 * width ħ m s t) + Complex.I * k₀ * x -
      Complex.I * (ħ * k₀ ^ 2 / (2 * m) * t : ℝ))
```

### `PhyslibQuantumMechanics.GaussianPacket.width_re`

```lean
theorem PhyslibQuantumMechanics.GaussianPacket.width_re (ħ m s t : ℝ) :
  (PhyslibQuantumMechanics.GaussianPacket.width ħ m s t).re = s ^ 2
```

### `PhyslibQuantumMechanics.GaussianPacket.width_im`

```lean
theorem PhyslibQuantumMechanics.GaussianPacket.width_im (ħ m s t : ℝ) :
  (PhyslibQuantumMechanics.GaussianPacket.width ħ m s t).im = ħ * t / (2 * m)
```

### `PhyslibQuantumMechanics.GaussianPacket.width_ne_zero`

```lean
theorem PhyslibQuantumMechanics.GaussianPacket.width_ne_zero {s : ℝ} (hs : 0 < s) (ħ m t : ℝ) :
  PhyslibQuantumMechanics.GaussianPacket.width ħ m s t ≠ 0
```

Hypotheses:

- `hs : 0 < s`

### `PhyslibQuantumMechanics.GaussianPacket.packet_zero`

At `t = 0` the packet is `packet₀`.

```lean
theorem PhyslibQuantumMechanics.GaussianPacket.packet_zero {s : ℝ} (hs : 0 < s) (ħ m k₀ x : ℝ) :
  PhyslibQuantumMechanics.GaussianPacket.packet ħ m s k₀ x 0 =
    PhyslibQuantumMechanics.GaussianPacket.packet₀ s k₀ x
```

Hypotheses:

- `hs : 0 < s`

### `PhyslibQuantumMechanics.GaussianPacket.packet_solves`

**The packet solves the free equation**: `∂ₜΨ = (iħ/2m) ∂ₓ²Ψ`, with the two `x` derivatives
given explicitly.

```lean
theorem PhyslibQuantumMechanics.GaussianPacket.packet_solves {ħ m s : ℝ} (hm : m ≠ 0) (hs : 0 < s)
  (k₀ x t : ℝ) :
  ∃ Ψ₁ Ψ₂,
    (∀ (y : ℝ),
        HasDerivAt (fun y => PhyslibQuantumMechanics.GaussianPacket.packet ħ m s k₀ y t) (Ψ₁ y) y) ∧
      (∀ (y : ℝ), HasDerivAt Ψ₁ (Ψ₂ y) y) ∧
        HasDerivAt (fun u => PhyslibQuantumMechanics.GaussianPacket.packet ħ m s k₀ x u)
          (Complex.I * ↑ħ / (2 * ↑m) * Ψ₂ x) t
```

Hypotheses:

- `hm : m ≠ 0`
- `hs : 0 < s`

### `PhyslibQuantumMechanics.GaussianPacket.spreadAt`

The spread at time `t`: `s√(1+τ²)` with `τ = ħt/(2ms²)`.

```lean
def PhyslibQuantumMechanics.GaussianPacket.spreadAt (ħ m s t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def spreadAt (ħ m s t : ℝ) : ℝ := s * √(1 + (ħ * t / (2 * m * s ^ 2)) ^ 2)
```

### `PhyslibQuantumMechanics.GaussianPacket.spreadAt_pos`

```lean
theorem PhyslibQuantumMechanics.GaussianPacket.spreadAt_pos {s : ℝ} (hs : 0 < s) (ħ m t : ℝ) :
  0 < PhyslibQuantumMechanics.GaussianPacket.spreadAt ħ m s t
```

Hypotheses:

- `hs : 0 < s`

### `PhyslibQuantumMechanics.GaussianPacket.normSq_width`

```lean
theorem PhyslibQuantumMechanics.GaussianPacket.normSq_width {m s : ℝ} (hm : m ≠ 0) (hs : 0 < s) (ħ t : ℝ) :
  Complex.normSq (PhyslibQuantumMechanics.GaussianPacket.width ħ m s t) =
    s ^ 2 * PhyslibQuantumMechanics.GaussianPacket.spreadAt ħ m s t ^ 2
```

Hypotheses:

- `hm : m ≠ 0`
- `hs : 0 < s`

### `PhyslibQuantumMechanics.GaussianPacket.norm_sq_packet`

**The spreading packet.** `|Ψ(x,t)|²` is the normal density with mean `ħk₀t/m` and spread
`s√(1+τ²)`.

```lean
theorem PhyslibQuantumMechanics.GaussianPacket.norm_sq_packet {ħ m s : ℝ} (hm : m ≠ 0) (hs : 0 < s)
  (k₀ x t : ℝ) :
  ‖PhyslibQuantumMechanics.GaussianPacket.packet ħ m s k₀ x t‖ ^ 2 =
    PhyslibQuantumMechanics.GaussianPacket.normal (ħ * k₀ / m * t)
      (PhyslibQuantumMechanics.GaussianPacket.spreadAt ħ m s t) x
```

Hypotheses:

- `hm : m ≠ 0`
- `hs : 0 < s`

### `PhyslibQuantumMechanics.GaussianPacket.packet_moments`

**Mean and spread of the free packet**: total one, mean `ħk₀t/m`, variance `s²(1+τ²)`.

```lean
theorem PhyslibQuantumMechanics.GaussianPacket.packet_moments {ħ m s : ℝ} (hm : m ≠ 0) (hs : 0 < s)
  (k₀ t : ℝ) :
  ∫ (x : ℝ), ‖PhyslibQuantumMechanics.GaussianPacket.packet ħ m s k₀ x t‖ ^ 2 = 1 ∧
    ∫ (x : ℝ), x * ‖PhyslibQuantumMechanics.GaussianPacket.packet ħ m s k₀ x t‖ ^ 2 =
        ħ * k₀ / m * t ∧
      ∫ (x : ℝ),
          (x - ħ * k₀ / m * t) ^ 2 *
            ‖PhyslibQuantumMechanics.GaussianPacket.packet ħ m s k₀ x t‖ ^ 2 =
        s ^ 2 * (1 + (ħ * t / (2 * m * s ^ 2)) ^ 2)
```

Hypotheses:

- `hm : m ≠ 0`
- `hs : 0 < s`

### `PhyslibQuantumMechanics.GaussianPacket.norm_phase_spectrum`

A spectral amplitude multiplied by a unit phase keeps its modulus.

```lean
theorem PhyslibQuantumMechanics.GaussianPacket.norm_phase_spectrum (φ : ℂ) (ω t : ℝ) :
  ‖φ * Complex.exp (-(Complex.I * ↑(ω * t)))‖ = ‖φ‖
```

### `PhyslibQuantumMechanics.GaussianPacket.packet_product`

The product of the time-dependent position spread and the initial momentum wave-number spread grows as `√(1+τ²)/2`.

```lean
theorem PhyslibQuantumMechanics.GaussianPacket.packet_product {s : ℝ} (hs : 0 < s) (ħ m t : ℝ) :
  PhyslibQuantumMechanics.GaussianPacket.spreadAt ħ m s t * (1 / (2 * s)) =
    √(1 + (ħ * t / (2 * m * s ^ 2)) ^ 2) / 2
```

Hypotheses:

- `hs : 0 < s`
