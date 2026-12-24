# Scattering from a step, a slab and a barrier

Module `PhyslibQuantumMechanics.OneDimension.Scattering`, source [`PhyslibQuantumMechanics/OneDimension/Scattering.lean`](../../../PhyslibQuantumMechanics/OneDimension/Scattering.lean).

## Overview

A wave `e^{ikx} + r e^{-ikx}` arrives from the left. Matching the value and the slope at each edge
gives linear equations for the amplitudes. The wave number in the second region is `qk`, where `q`
is real above the potential and imaginary, `q = iη`, below it.

## Key results

* `step_matching_iff`, `slab_matching_iff` : value and slope are continuous at the edges exactly
  when the amplitudes obey the matching equations.
* `step_iff`, `step_flux` : `r = (1-q)/(1+q)`, `t = 2/(1+q)`, and `|r|² + q|t|² = 1`.
* `step_total_reflection` : below the top of a step `|r| = 1`, and the wave behind it carries no
  current.
* `slab_amplitude` : `1/t = cos θ - (i/2)(q + 1/q) sin θ` with `θ = qkd`, for complex `q`.
* `slab_flux`, `slab_transmission` : `R + T = 1` and `1/T = 1 + (q - 1/q)² sin²θ/4` for real `q`.
* `slab_transparent`, `slab_transmission_ge` : `T = 1` when `θ = nπ`, and never less than
  `1/(1 + (q - 1/q)²/4)`.
* `barrier_below`, `barrier_top`, `barrier_above` : the transmission of a barrier with `y = E/V₀`
  and strength `γ = √(2mV₀) d/ħ`.
* `barrier_continuous_below`, `barrier_continuous_above` : both formulas tend to the value at the
  top.
* `barrier_thick` : `T / (16 y(1-y) e^{-2x}) → 1` for `x = κd → ∞`.

## Hypotheses

Steady waves of one energy, incident from the left. The amplitudes are fixed by the matching
equations, which is where the potential enters.

## A. The step

### `PhyslibQuantumMechanics.Scattering.wave`

The wave `A e^{iKx} + B e^{-iKx}`.

```lean
def PhyslibQuantumMechanics.Scattering.wave (A B K : ℂ) (x : ℝ) : ℂ
```

Definition:

```lean
noncomputable def wave (A B K : ℂ) (x : ℝ) : ℂ := A * exp (I * K * x) + B * exp (-(I * K) * x)
```

### `PhyslibQuantumMechanics.Scattering.slope`

The slope of `wave`.

```lean
def PhyslibQuantumMechanics.Scattering.slope (A B K : ℂ) (x : ℝ) : ℂ
```

Definition:

```lean
noncomputable def slope (A B K : ℂ) (x : ℝ) : ℂ :=
  I * K * (A * exp (I * K * x) - B * exp (-(I * K) * x))
```

### `PhyslibQuantumMechanics.Scattering.hasDerivAt_wave`

```lean
theorem PhyslibQuantumMechanics.Scattering.hasDerivAt_wave (A B K : ℂ) (x : ℝ) :
  HasDerivAt (PhyslibQuantumMechanics.Scattering.wave A B K)
    (PhyslibQuantumMechanics.Scattering.slope A B K x) x
```

### `PhyslibQuantumMechanics.Scattering.StepMatching`

The matching equations at a step.

```lean
def PhyslibQuantumMechanics.Scattering.StepMatching (q r t : ℂ) : Prop
```

Definition:

```lean
def StepMatching (q r t : ℂ) : Prop := 1 + r = t ∧ 1 - r = q * t
```

### `PhyslibQuantumMechanics.Scattering.step_matching_iff`

**Matching at a step.** The waves `e^{ikx} + r e^{-ikx}` for `x < 0` and `t e^{iqkx}` for
`x > 0` have the same value and slope at `0` exactly when `StepMatching` holds.

```lean
theorem PhyslibQuantumMechanics.Scattering.step_matching_iff {k : ℂ} (hk : k ≠ 0) (q r t : ℂ) :
  PhyslibQuantumMechanics.Scattering.wave 1 r k 0 =
        PhyslibQuantumMechanics.Scattering.wave t 0 (q * k) 0 ∧
      PhyslibQuantumMechanics.Scattering.slope 1 r k 0 =
        PhyslibQuantumMechanics.Scattering.slope t 0 (q * k) 0 ↔
    PhyslibQuantumMechanics.Scattering.StepMatching q r t
```

Hypotheses:

- `hk : k ≠ 0`

### `PhyslibQuantumMechanics.Scattering.step_iff`

**The amplitudes of a step**: `r = (1-q)/(1+q)` and `t = 2/(1+q)`.

```lean
theorem PhyslibQuantumMechanics.Scattering.step_iff {q : ℂ} (hq : 1 + q ≠ 0) (r t : ℂ) :
  PhyslibQuantumMechanics.Scattering.StepMatching q r t ↔ r = (1 - q) / (1 + q) ∧ t = 2 / (1 + q)
```

Hypotheses:

- `hq : 1 + q ≠ 0`

### `PhyslibQuantumMechanics.Scattering.step_flux`

**Flux at a step.** For real `q` with `1 + q ≠ 0`, `|r|² + q|t|² = 1`. The factor `q` is the
ratio of the speeds.

```lean
theorem PhyslibQuantumMechanics.Scattering.step_flux {q : ℝ} (hq : 1 + q ≠ 0) {r t : ℂ}
  (h : PhyslibQuantumMechanics.Scattering.StepMatching (↑q) r t) :
  Complex.normSq r + q * Complex.normSq t = 1
```

Hypotheses:

- `hq : 1 + q ≠ 0`
- `h : PhyslibQuantumMechanics.Scattering.StepMatching (↑q) r t`

### `PhyslibQuantumMechanics.Scattering.step_total_reflection`

**Below the top of a step** (`q = iη`) everything is reflected, `|r| = 1`.

```lean
theorem PhyslibQuantumMechanics.Scattering.step_total_reflection {η : ℝ} {r t : ℂ}
  (h : PhyslibQuantumMechanics.Scattering.StepMatching (Complex.I * ↑η) r t) : ‖r‖ = 1
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Scattering.StepMatching (Complex.I * ↑η) r t`

### `PhyslibQuantumMechanics.Scattering.step_no_current`

The wave `t e^{-ηkx}` behind the step carries no current: `Im(ψ* ψ') = 0`.

```lean
theorem PhyslibQuantumMechanics.Scattering.step_no_current (t : ℂ) (η k x : ℝ) :
  ((starRingEnd ℂ) (PhyslibQuantumMechanics.Scattering.wave t 0 (Complex.I * ↑η * ↑k) x) *
        PhyslibQuantumMechanics.Scattering.slope t 0 (Complex.I * ↑η * ↑k) x).im =
    0
```

## B. The slab

### `PhyslibQuantumMechanics.Scattering.SlabMatching`

The matching equations of a slab with inner amplitudes `A`, `B` and phase `θ = qkd`. The wave
behind the slab is `t e^{ik(x-d)}`.

```lean
def PhyslibQuantumMechanics.Scattering.SlabMatching (q θ r A B t : ℂ) : Prop
```

Definition:

```lean
def SlabMatching (q θ r A B t : ℂ) : Prop :=
  1 + r = A + B ∧ 1 - r = q * (A - B) ∧ A * exp (I * θ) + B * exp (-(I * θ)) = t ∧
    q * (A * exp (I * θ) - B * exp (-(I * θ))) = t
```

### `PhyslibQuantumMechanics.Scattering.slab_matching_iff`

**Matching at a slab** `0 ≤ x ≤ d`: value and slope are continuous at both edges exactly when
`SlabMatching` holds with `θ = qkd`.

```lean
theorem PhyslibQuantumMechanics.Scattering.slab_matching_iff {k : ℂ} (hk : k ≠ 0) (q r A B t : ℂ) (d : ℝ) :
  (PhyslibQuantumMechanics.Scattering.wave 1 r k 0 =
          PhyslibQuantumMechanics.Scattering.wave A B (q * k) 0 ∧
        PhyslibQuantumMechanics.Scattering.slope 1 r k 0 =
          PhyslibQuantumMechanics.Scattering.slope A B (q * k) 0) ∧
      PhyslibQuantumMechanics.Scattering.wave A B (q * k) d =
          PhyslibQuantumMechanics.Scattering.wave t 0 k 0 ∧
        PhyslibQuantumMechanics.Scattering.slope A B (q * k) d =
          PhyslibQuantumMechanics.Scattering.slope t 0 k 0 ↔
    PhyslibQuantumMechanics.Scattering.SlabMatching q (q * k * ↑d) r A B t
```

Hypotheses:

- `hk : k ≠ 0`

### `PhyslibQuantumMechanics.Scattering.slab_amplitude`

**Transmission amplitude of a slab.** `t (cos θ - (i/2)(q + 1/q) sin θ) = 1`, for any complex
`q ≠ 0`.

```lean
theorem PhyslibQuantumMechanics.Scattering.slab_amplitude {q : ℂ} (hq : q ≠ 0) {θ r A B t : ℂ}
  (h : PhyslibQuantumMechanics.Scattering.SlabMatching q θ r A B t) :
  t * (Complex.cos θ - Complex.I / 2 * (q + 1 / q) * Complex.sin θ) = 1
```

Hypotheses:

- `hq : q ≠ 0`
- `h : PhyslibQuantumMechanics.Scattering.SlabMatching q θ r A B t`

### `PhyslibQuantumMechanics.Scattering.normSq_slab`

The size of the slab denominator for real `q`, `θ`.

```lean
theorem PhyslibQuantumMechanics.Scattering.normSq_slab {q : ℝ} (hq : q ≠ 0) (θ : ℝ) :
  Complex.normSq (Complex.cos ↑θ - Complex.I / 2 * (↑q + 1 / ↑q) * Complex.sin ↑θ) =
    1 + (q - 1 / q) ^ 2 * Real.sin θ ^ 2 / 4
```

Hypotheses:

- `hq : q ≠ 0`

### `PhyslibQuantumMechanics.Scattering.slab_transmission`

**Transmission of a slab**, `1/T = 1 + (q - 1/q)² sin²θ/4`.

```lean
theorem PhyslibQuantumMechanics.Scattering.slab_transmission {q θ : ℝ} (hq : q ≠ 0) {r A B t : ℂ}
  (h : PhyslibQuantumMechanics.Scattering.SlabMatching (↑q) (↑θ) r A B t) :
  Complex.normSq t = 1 / (1 + (q - 1 / q) ^ 2 * Real.sin θ ^ 2 / 4)
```

Hypotheses:

- `hq : q ≠ 0`
- `h : PhyslibQuantumMechanics.Scattering.SlabMatching (↑q) (↑θ) r A B t`

### `PhyslibQuantumMechanics.Scattering.slab_flux`

**Flux through a slab**: `R + T = 1` for real `q`, `θ`.

```lean
theorem PhyslibQuantumMechanics.Scattering.slab_flux {q θ : ℝ} (hq : q ≠ 0) {r A B t : ℂ}
  (h : PhyslibQuantumMechanics.Scattering.SlabMatching (↑q) (↑θ) r A B t) :
  Complex.normSq r + Complex.normSq t = 1
```

Hypotheses:

- `hq : q ≠ 0`
- `h : PhyslibQuantumMechanics.Scattering.SlabMatching (↑q) (↑θ) r A B t`

### `PhyslibQuantumMechanics.Scattering.slab_transparent`

**A transparent slab.** `T = 1` when `θ = nπ`, a whole number of half waves inside.

```lean
theorem PhyslibQuantumMechanics.Scattering.slab_transparent {q : ℝ} (hq : q ≠ 0) (n : ℤ) {r A B t : ℂ}
  (h : PhyslibQuantumMechanics.Scattering.SlabMatching (↑q) (↑(↑n * Real.pi)) r A B t) :
  Complex.normSq t = 1
```

Hypotheses:

- `hq : q ≠ 0`
- `h : PhyslibQuantumMechanics.Scattering.SlabMatching (↑q) (↑(↑n * Real.pi)) r A B t`

### `PhyslibQuantumMechanics.Scattering.slab_transmission_ge`

**The worst case** is `T = 1/(1 + (q - 1/q)²/4)`.

```lean
theorem PhyslibQuantumMechanics.Scattering.slab_transmission_ge {q θ : ℝ} (hq : q ≠ 0) {r A B t : ℂ}
  (h : PhyslibQuantumMechanics.Scattering.SlabMatching (↑q) (↑θ) r A B t) :
  1 / (1 + (q - 1 / q) ^ 2 / 4) ≤ Complex.normSq t
```

Hypotheses:

- `hq : q ≠ 0`
- `h : PhyslibQuantumMechanics.Scattering.SlabMatching (↑q) (↑θ) r A B t`

### `PhyslibQuantumMechanics.Scattering.slab_transmission_quarter`

The worst case is reached at an odd number of quarter waves.

```lean
theorem PhyslibQuantumMechanics.Scattering.slab_transmission_quarter {q : ℝ} (hq : q ≠ 0) {r A B t : ℂ}
  (h : PhyslibQuantumMechanics.Scattering.SlabMatching (↑q) (↑(Real.pi / 2)) r A B t) :
  Complex.normSq t = 1 / (1 + (q - 1 / q) ^ 2 / 4)
```

Hypotheses:

- `hq : q ≠ 0`
- `h : PhyslibQuantumMechanics.Scattering.SlabMatching (↑q) (↑(Real.pi / 2)) r A B t`

## C. The barrier

### `PhyslibQuantumMechanics.Scattering.slab_tunnelling`

**Below the top.** With `q = iη` and `x = κd`, `1/T = 1 + (η + 1/η)² sinh² x/4`.

```lean
theorem PhyslibQuantumMechanics.Scattering.slab_tunnelling {η x : ℝ} (hη : η ≠ 0) {r A B t : ℂ}
  (h : PhyslibQuantumMechanics.Scattering.SlabMatching (Complex.I * ↑η) (Complex.I * ↑x) r A B t) :
  Complex.normSq t = 1 / (1 + (η + 1 / η) ^ 2 * Real.sinh x ^ 2 / 4)
```

Hypotheses:

- `hη : η ≠ 0`
- `h : PhyslibQuantumMechanics.Scattering.SlabMatching (Complex.I * ↑η) (Complex.I * ↑x) r A B t`

### `PhyslibQuantumMechanics.Scattering.barrier_below`

**A barrier below the top.** With `y = E/V₀` between 0 and 1, `η² = (1-y)/y` and
`κd = γ√(1-y)`: `1/T = 1 + sinh²(γ√(1-y))/(4y(1-y))`.

```lean
theorem PhyslibQuantumMechanics.Scattering.barrier_below {y γ : ℝ} (h0 : 0 < y) (h1 : y < 1) {r A B t : ℂ}
  (h :
    PhyslibQuantumMechanics.Scattering.SlabMatching (Complex.I * ↑√((1 - y) / y))
      (Complex.I * ↑(γ * √(1 - y))) r A B t) :
  Complex.normSq t = 1 / (1 + Real.sinh (γ * √(1 - y)) ^ 2 / (4 * y * (1 - y)))
```

Hypotheses:

- `h0 : 0 < y`
- `h1 : y < 1`
- `h : PhyslibQuantumMechanics.Scattering.SlabMatching (Complex.I * ↑√((1 - y) / y)) (Complex.I * ↑(γ * √(1 - y))) r A B t`

### `PhyslibQuantumMechanics.Scattering.barrier_above`

**A barrier above the top.** With `y = E/V₀ > 1`, `q² = (y-1)/y` and `θ = γ√(y-1)`:
`1/T = 1 + sin²(γ√(y-1))/(4y(y-1))`.

```lean
theorem PhyslibQuantumMechanics.Scattering.barrier_above {y γ : ℝ} (h1 : 1 < y) {r A B t : ℂ}
  (h :
    PhyslibQuantumMechanics.Scattering.SlabMatching (↑√((y - 1) / y)) (↑(γ * √(y - 1))) r A B t) :
  Complex.normSq t = 1 / (1 + Real.sin (γ * √(y - 1)) ^ 2 / (4 * y * (y - 1)))
```

Hypotheses:

- `h1 : 1 < y`
- `h : PhyslibQuantumMechanics.Scattering.SlabMatching (↑√((y - 1) / y)) (↑(γ * √(y - 1))) r A B t`

### `PhyslibQuantumMechanics.Scattering.barrier_top`

**At the top** the wave inside is the straight line `A + Bx`. Matching value and slope at `0`
and `d` gives `1/T = 1 + (kd)²/4`, and `kd = γ` when `E = V₀`.

```lean
theorem PhyslibQuantumMechanics.Scattering.barrier_top {k d : ℝ} (hk : k ≠ 0) {r A B t : ℂ} (h1 : 1 + r = A)
  (h2 : Complex.I * ↑k * (1 - r) = B) (h3 : A + B * ↑d = t) (h4 : B = Complex.I * ↑k * t) :
  Complex.normSq t = 1 / (1 + (k * d) ^ 2 / 4)
```

Hypotheses:

- `hk : k ≠ 0`
- `h1 : 1 + r = A`
- `h2 : Complex.I * ↑k * (1 - r) = B`
- `h3 : A + B * ↑d = t`
- `h4 : B = Complex.I * ↑k * t`

### `PhyslibQuantumMechanics.Scattering.tendsto_div_self_of_hasDerivAt`

```lean
theorem PhyslibQuantumMechanics.Scattering.tendsto_div_self_of_hasDerivAt {f : ℝ → ℝ} (h0 : f 0 = 0)
  (hf : HasDerivAt f 1 0) (γ : ℝ) :
  Filter.Tendsto (fun s => f (γ * s) / s) (nhdsWithin 0 {0}ᶜ) (nhds γ)
```

Hypotheses:

- `h0 : f 0 = 0`
- `hf : HasDerivAt f 1 0`

### `PhyslibQuantumMechanics.Scattering.tendsto_sqrt_below`

```lean
theorem PhyslibQuantumMechanics.Scattering.tendsto_sqrt_below :
  Filter.Tendsto (fun y => √(1 - y)) (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 {0}ᶜ)
```

### `PhyslibQuantumMechanics.Scattering.tendsto_sqrt_above`

```lean
theorem PhyslibQuantumMechanics.Scattering.tendsto_sqrt_above :
  Filter.Tendsto (fun y => √(y - 1)) (nhdsWithin 1 (Set.Ioi 1)) (nhdsWithin 0 {0}ᶜ)
```

### `PhyslibQuantumMechanics.Scattering.barrier_continuous_below`

**Continuity at the top, from below**: the tunnelling formula tends to `1 + γ²/4`.

```lean
theorem PhyslibQuantumMechanics.Scattering.barrier_continuous_below (γ : ℝ) :
  Filter.Tendsto (fun y => 1 + Real.sinh (γ * √(1 - y)) ^ 2 / (4 * y * (1 - y)))
    (nhdsWithin 1 (Set.Iio 1)) (nhds (1 + γ ^ 2 / 4))
```

### `PhyslibQuantumMechanics.Scattering.barrier_continuous_above`

**Continuity at the top, from above.**

```lean
theorem PhyslibQuantumMechanics.Scattering.barrier_continuous_above (γ : ℝ) :
  Filter.Tendsto (fun y => 1 + Real.sin (γ * √(y - 1)) ^ 2 / (4 * y * (y - 1)))
    (nhdsWithin 1 (Set.Ioi 1)) (nhds (1 + γ ^ 2 / 4))
```

### `PhyslibQuantumMechanics.Scattering.barrier_thick`

**A thick barrier**: `T ≈ 16 y(1-y) e^{-2κd}`. With `x = κd`, the ratio of the exact `T` to this
value tends to one as `x → ∞`.

```lean
theorem PhyslibQuantumMechanics.Scattering.barrier_thick {y : ℝ} (h0 : 0 < y) (h1 : y < 1) :
  Filter.Tendsto
    (fun x =>
      1 / (1 + Real.sinh x ^ 2 / (4 * y * (1 - y))) / (16 * y * (1 - y) * Real.exp (-2 * x)))
    Filter.atTop (nhds 1)
```

Hypotheses:

- `h0 : 0 < y`
- `h1 : y < 1`
