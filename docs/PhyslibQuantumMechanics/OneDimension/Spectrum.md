# Spectra of simple waves

Module `PhyslibQuantumMechanics.OneDimension.Spectrum`, source [`PhyslibQuantumMechanics/OneDimension/Spectrum.lean`](../../../PhyslibQuantumMechanics/OneDimension/Spectrum.lean).

## Overview

The spectrum of a wave is `φ(k) = (1/√2π) ∫ ψ(x) e^{-ikx} dx`. With this choice `|φ(k)|²` is the
density of the wave number `k = p/ħ`.

## Key results

* `spectrum_carrier` : a carrier `e^{ik₀x}` shifts the spectrum by `k₀`.
* `spectrum_flat` : a flat packet of length `d` has `φ(k) = √(d/2π) sinc((k-k₀)d/2)`, and
  `spectrum_flat_zero` : its first zeros are at `k - k₀ = ±2π/d`. For a slit of width `d` this is
  the direction `sin α = λ/d`, `slit_first_zero`.
* `flat_infinite_spread` : for a hard-edged packet `∫ k² |φ|²` does not converge, so `Δk` is
  infinite.
* `constant_not_normalisable` : a wave of constant modulus cannot be normalised on the line.
* `spectrum_box_level` : the momentum density of a level of the infinite square well.
* `spectrum_cusp`, `cusp_probability` : `√λ e^{-λ|x|}` has `|φ|² = 2λ³/(π(λ²+k²)²)`, and
  `P(|k| < λ) = 1/2 + 1/π`.
* `decay_amplitude`, `lorentzian_half_width` : an amplitude that decays with lifetime `T` has a
  Lorentzian energy distribution of full width `ħ/T`.

### `PhyslibQuantumMechanics.Spectrum.spectrum`

The spectrum `(1/√2π) ∫ ψ(x) e^{-ikx} dx`.

```lean
def PhyslibQuantumMechanics.Spectrum.spectrum (ψ : ℝ → ℂ) (k : ℝ) : ℂ
```

Definition:

```lean
noncomputable def spectrum (ψ : ℝ → ℂ) (k : ℝ) : ℂ :=
  (1 / √(2 * π) : ℝ) * ∫ x : ℝ, ψ x * Complex.exp (-(I * k * x))
```

## A. Carrier and flat packets

### `PhyslibQuantumMechanics.Spectrum.spectrum_carrier`

**A carrier shifts the spectrum.**

```lean
theorem PhyslibQuantumMechanics.Spectrum.spectrum_carrier (ψ : ℝ → ℂ) (k₀ k : ℝ) :
  PhyslibQuantumMechanics.Spectrum.spectrum (fun x => ψ x * Complex.exp (Complex.I * ↑k₀ * ↑x)) k =
    PhyslibQuantumMechanics.Spectrum.spectrum ψ (k - k₀)
```

### `PhyslibQuantumMechanics.Spectrum.integral_exp_symm`

`∫_{-d/2}^{d/2} e^{-iqx} dx = d sinc(qd/2)`.

```lean
theorem PhyslibQuantumMechanics.Spectrum.integral_exp_symm (q d : ℝ) :
  ∫ (x : ℝ) in -(d / 2)..d / 2, Complex.exp (-(Complex.I * ↑q * ↑x)) = ↑(d * Real.sinc (q * d / 2))
```

### `PhyslibQuantumMechanics.Spectrum.flat`

The flat packet `(1/√d) e^{ik₀x}` on `(-d/2, d/2]`, zero elsewhere.

```lean
def PhyslibQuantumMechanics.Spectrum.flat (d k₀ : ℝ) : ℝ → ℂ
```

Definition:

```lean
noncomputable def flat (d k₀ : ℝ) : ℝ → ℂ :=
  (Ioc (-(d / 2)) (d / 2)).indicator fun x => (1 / √d : ℝ) * Complex.exp (I * k₀ * x)
```

### `PhyslibQuantumMechanics.Spectrum.spectrum_flat`

**Spectrum of a flat packet**: `√(d/2π) sinc((k-k₀)d/2)`.

```lean
theorem PhyslibQuantumMechanics.Spectrum.spectrum_flat {d : ℝ} (hd : 0 < d) (k₀ k : ℝ) :
  PhyslibQuantumMechanics.Spectrum.spectrum (PhyslibQuantumMechanics.Spectrum.flat d k₀) k =
    ↑(√(d / (2 * Real.pi)) * Real.sinc ((k - k₀) * d / 2))
```

Hypotheses:

- `hd : 0 < d`

### `PhyslibQuantumMechanics.Spectrum.spectrum_flat_zero`

The first zeros of the flat spectrum lie at `k = k₀ ± 2π/d`.

```lean
theorem PhyslibQuantumMechanics.Spectrum.spectrum_flat_zero {d : ℝ} (hd : 0 < d) (k₀ : ℝ) :
  PhyslibQuantumMechanics.Spectrum.spectrum (PhyslibQuantumMechanics.Spectrum.flat d k₀)
        (k₀ + 2 * Real.pi / d) =
      0 ∧
    PhyslibQuantumMechanics.Spectrum.spectrum (PhyslibQuantumMechanics.Spectrum.flat d k₀)
        (k₀ - 2 * Real.pi / d) =
      0
```

Hypotheses:

- `hd : 0 < d`

### `PhyslibQuantumMechanics.Spectrum.spectrum_flat_ne_zero`

There is no zero closer to `k₀` than `2π/d`.

```lean
theorem PhyslibQuantumMechanics.Spectrum.spectrum_flat_ne_zero {d : ℝ} (hd : 0 < d) {k₀ k : ℝ}
  (h : |k - k₀| < 2 * Real.pi / d) :
  PhyslibQuantumMechanics.Spectrum.spectrum (PhyslibQuantumMechanics.Spectrum.flat d k₀) k ≠ 0
```

Hypotheses:

- `hd : 0 < d`
- `h : |k - k₀| < 2 * Real.pi / d`

### `PhyslibQuantumMechanics.Spectrum.slit_first_zero`

**The first dark direction of a slit.** With `k = 2π/λ`, the sideways wave number
`k sin α = 2π/d` means `sin α = λ/d`.

```lean
theorem PhyslibQuantumMechanics.Spectrum.slit_first_zero {l d s : ℝ} (hl : l ≠ 0) (hd : d ≠ 0) :
  2 * Real.pi / l * s = 2 * Real.pi / d ↔ s = l / d
```

Hypotheses:

- `hl : l ≠ 0`
- `hd : d ≠ 0`

### `PhyslibQuantumMechanics.Spectrum.not_integrable_sin_sq`

```lean
theorem PhyslibQuantumMechanics.Spectrum.not_integrable_sin_sq {a : ℝ} (ha : a ≠ 0) :
  ¬MeasureTheory.Integrable (fun x => Real.sin (a * x) ^ 2) MeasureTheory.volume
```

Hypotheses:

- `ha : a ≠ 0`

### `PhyslibQuantumMechanics.Spectrum.flat_infinite_spread`

**A hard-edged packet has infinite `Δk`**: `k² |φ(k)|²` is not integrable, here for the flat
packet without carrier.

```lean
theorem PhyslibQuantumMechanics.Spectrum.flat_infinite_spread {d : ℝ} (hd : 0 < d) :
  ¬MeasureTheory.Integrable
      (fun k =>
        k ^ 2 *
          ‖PhyslibQuantumMechanics.Spectrum.spectrum (PhyslibQuantumMechanics.Spectrum.flat d 0)
                k‖ ^
            2)
      MeasureTheory.volume
```

Hypotheses:

- `hd : 0 < d`

### `PhyslibQuantumMechanics.Spectrum.constant_not_normalisable`

**A wave of constant modulus cannot be normalised on the line.**

```lean
theorem PhyslibQuantumMechanics.Spectrum.constant_not_normalisable {ψ : ℝ → ℂ} {c : ℝ} (hc : c ≠ 0)
  (h : ∀ (x : ℝ), ‖ψ x‖ = c) : ¬MeasureTheory.Integrable (fun x => ‖ψ x‖ ^ 2) MeasureTheory.volume
```

Hypotheses:

- `hc : c ≠ 0`
- `h : ∀ (x : ℝ), ‖ψ x‖ = c`

## B. A level of the infinite square well

### `PhyslibQuantumMechanics.Spectrum.integral_sin_mul_exp`

`∫₀ᴸ sin(nπx/L) e^{-ikx} dx = a (1 - (-1)ⁿ e^{-ikL})/(a² - k²)` with `a = nπ/L`.

```lean
theorem PhyslibQuantumMechanics.Spectrum.integral_sin_mul_exp {L : ℝ} (hL : L ≠ 0) (n : ℕ) {k : ℝ}
  (hk : (↑n * Real.pi / L) ^ 2 ≠ k ^ 2) :
  ∫ (x : ℝ) in 0..L, ↑(Real.sin (↑n * Real.pi / L * x)) * Complex.exp (-(Complex.I * ↑k * ↑x)) =
    ↑(↑n * Real.pi / L) * (1 - (-1) ^ n * Complex.exp (-(Complex.I * ↑k * ↑L))) /
      ↑((↑n * Real.pi / L) ^ 2 - k ^ 2)
```

Hypotheses:

- `hL : L ≠ 0`
- `hk : (↑n * Real.pi / L) ^ 2 ≠ k ^ 2`

### `PhyslibQuantumMechanics.Spectrum.spectrum_box_level`

**Momentum density of a level of the infinite square well.** With `k = πq/L` and `q² ≠ n²`,
`(π/L) |φₙ(k)|² = 2n² (1 - (-1)ⁿ cos πq)/(π² (n² - q²)²)`, the density in the variable `q`.

```lean
theorem PhyslibQuantumMechanics.Spectrum.spectrum_box_level {L : ℝ} (hL : 0 < L) (n : ℕ) {q : ℝ}
  (hq : ↑n ^ 2 ≠ q ^ 2) :
  Real.pi / L *
      ‖↑(1 / √(2 * Real.pi)) *
            ∫ (x : ℝ) in 0..L,
              ↑(√(2 / L) * Real.sin (↑n * Real.pi / L * x)) *
                Complex.exp (-(Complex.I * ↑(Real.pi * q / L) * ↑x))‖ ^
        2 =
    2 * ↑n ^ 2 * (1 - (-1) ^ n * Real.cos (Real.pi * q)) / (Real.pi ^ 2 * (↑n ^ 2 - q ^ 2) ^ 2)
```

Hypotheses:

- `hL : 0 < L`
- `hq : ↑n ^ 2 ≠ q ^ 2`

## C. The cusp

### `PhyslibQuantumMechanics.Spectrum.spectrum_cusp`

**Spectrum of the cusp** `√λ e^{-λ|x|}`: `(1/√2π) √λ 2λ/(λ²+k²)`.

```lean
theorem PhyslibQuantumMechanics.Spectrum.spectrum_cusp {l : ℝ} (hl : 0 < l) (k : ℝ) :
  PhyslibQuantumMechanics.Spectrum.spectrum (fun x => ↑(√l * Real.exp (-l * |x|))) k =
    ↑(1 / √(2 * Real.pi) * (√l * (2 * l / (l ^ 2 + k ^ 2))))
```

Hypotheses:

- `hl : 0 < l`

### `PhyslibQuantumMechanics.Spectrum.norm_sq_spectrum_cusp`

`|φ(k)|² = 2λ³/(π(λ²+k²)²)`.

```lean
theorem PhyslibQuantumMechanics.Spectrum.norm_sq_spectrum_cusp {l : ℝ} (hl : 0 < l) (k : ℝ) :
  ‖PhyslibQuantumMechanics.Spectrum.spectrum (fun x => ↑(√l * Real.exp (-l * |x|))) k‖ ^ 2 =
    2 * l ^ 3 / (Real.pi * (l ^ 2 + k ^ 2) ^ 2)
```

Hypotheses:

- `hl : 0 < l`

### `PhyslibQuantumMechanics.Spectrum.cusp_probability`

**Weight near the centre**: `P(|k| < λ) = 1/2 + 1/π`.

```lean
theorem PhyslibQuantumMechanics.Spectrum.cusp_probability {l : ℝ} (hl : 0 < l) :
  ∫ (k : ℝ) in -l..l, 2 * l ^ 3 / (Real.pi * (l ^ 2 + k ^ 2) ^ 2) = 1 / 2 + 1 / Real.pi
```

Hypotheses:

- `hl : 0 < l`

## D. A finite lifetime

### `PhyslibQuantumMechanics.Spectrum.decay_amplitude`

**Energy amplitude of a decaying state.** For the amplitude `e^{-iE₀t/ħ} e^{-t/2T}`, `t > 0`,
whose probability decays as `e^{-t/T}`, `∫₀^∞ e^{iEt/ħ} a(t) dt = 1/(1/(2T) - i(E-E₀)/ħ)`.

```lean
theorem PhyslibQuantumMechanics.Spectrum.decay_amplitude (ħ E E₀ : ℝ) {T : ℝ} (hT : 0 < T) :
  ∫ (t : ℝ) in Set.Ioi 0,
      Complex.exp (Complex.I * ↑(E / ħ) * ↑t) *
        (Complex.exp (-(Complex.I * ↑(E₀ / ħ) * ↑t)) * Complex.exp (-↑(t / (2 * T)))) =
    1 / (↑(1 / (2 * T)) - Complex.I * ↑((E - E₀) / ħ))
```

Hypotheses:

- `hT : 0 < T`

### `PhyslibQuantumMechanics.Spectrum.lorentzian`

**The Lorentzian.** `|1/(1/(2T) - i(E-E₀)/ħ)|² = 1/((E-E₀)²/ħ² + 1/(4T²))`.

```lean
theorem PhyslibQuantumMechanics.Spectrum.lorentzian (ħ E E₀ T : ℝ) :
  ‖1 / (↑(1 / (2 * T)) - Complex.I * ↑((E - E₀) / ħ))‖ ^ 2 =
    1 / (((E - E₀) / ħ) ^ 2 + (1 / (2 * T)) ^ 2)
```

### `PhyslibQuantumMechanics.Spectrum.lorentzian_half_width`

**Full width at half maximum `ħ/T`**: the curve is at half its top value exactly when
`|E - E₀| = ħ/(2T)`.

```lean
theorem PhyslibQuantumMechanics.Spectrum.lorentzian_half_width {ħ T : ℝ} (hħ : 0 < ħ) (hT : 0 < T)
  (E E₀ : ℝ) :
  1 / (((E - E₀) / ħ) ^ 2 + (1 / (2 * T)) ^ 2) = 1 / 2 * (1 / (0 + (1 / (2 * T)) ^ 2)) ↔
    |E - E₀| = ħ / T / 2
```

Hypotheses:

- `hħ : 0 < ħ`
- `hT : 0 < T`
