# Optimising a fringe over a common phase shift

Module `PhyslibQuantumMechanics.Nonlocality.Fringe`, source [`PhyslibQuantumMechanics/Nonlocality/Fringe.lean`](../../../PhyslibQuantumMechanics/Nonlocality/Fringe.lean).

## Overview

A phase-independent background `B` contributes `2B` to signed CHSH.
The oscillating part contributes at most `2√2 ‖K‖`, where `K` is its
complex coefficient. Keep Alice's two settings fixed and shift both
of Bob's by the same amount. With each pair of settings separated
by `π/2`, this reaches the upper bound for arbitrary settings.

## Key results

* `fringe_recover` and `integrable_fringe_coefficients` recover both
  coefficients and their integrability from three settings.
* `integral_fringe` adds complex coefficients before taking a modulus.
* `bellS_fringe_le` applies to any settings and either sign of `B`.
* `bellS_fringe_fixed` evaluates the fixed quadrature settings.
* `bellS_fringe_optimal` gives an explicit optimising phase shift.
* `fringe_max` and `fringe_violation_iff` give the attained maximum
  and the criterion for exceeding two with that sign convention.

## Hypotheses

The phase dependence must have the form `B + Re(K exp(-i(a+b)))`
with fixed `B` and `K`. These claims include `K = 0`. For mixtures the
phases are common to every component and the coefficients integrable.
The functions can also represent unnormalised scores. A Bell test
requires normalisation to the intended trial ensemble.

### `PhyslibQuantumMechanics.Bell.fringe`

A constant background and one harmonic of the sum of the local phases.

```lean
def PhyslibQuantumMechanics.Bell.fringe (B : ℝ) (K : ℂ) (a b : ℝ) : ℝ
```

Definition:

```lean
def fringe (B : ℝ) (K : ℂ) (a b : ℝ) : ℝ :=
  B + (K * ph (-(a + b))).re
```

### `PhyslibQuantumMechanics.Bell.fringe_zero`

Zero visibility leaves only the background.

```lean
theorem PhyslibQuantumMechanics.Bell.fringe_zero (B a b : ℝ) :
  PhyslibQuantumMechanics.Bell.fringe B 0 a b = B
```

### `PhyslibQuantumMechanics.Bell.fringe_div`

Divide both coefficients by the same incident weight.

```lean
theorem PhyslibQuantumMechanics.Bell.fringe_div (B : ℝ) (K : ℂ) (T a b : ℝ) :
  PhyslibQuantumMechanics.Bell.fringe B K a b / T =
    PhyslibQuantumMechanics.Bell.fringe (B / T) (K / ↑T) a b
```

### `PhyslibQuantumMechanics.Bell.fringe_affine`

Affine changes of the score, for example from a phase-independent
contribution of missed detections, preserve the form of the fringe.

```lean
theorem PhyslibQuantumMechanics.Bell.fringe_affine (B : ℝ) (K : ℂ) (c d a b : ℝ) :
  c * PhyslibQuantumMechanics.Bell.fringe B K a b + d =
    PhyslibQuantumMechanics.Bell.fringe (c * B + d) (↑c * K) a b
```

### `PhyslibQuantumMechanics.Bell.fringe_recover`

Three phase pairs determine the background and both quadratures.
The last sign comes from `exp(-iπ/2) = -i`.

```lean
theorem PhyslibQuantumMechanics.Bell.fringe_recover (B : ℝ) (K : ℂ) :
  (PhyslibQuantumMechanics.Bell.fringe B K 0 0 +
          PhyslibQuantumMechanics.Bell.fringe B K 0 Real.pi) /
        2 =
      B ∧
    (PhyslibQuantumMechanics.Bell.fringe B K 0 0 -
            PhyslibQuantumMechanics.Bell.fringe B K 0 Real.pi) /
          2 =
        K.re ∧
      PhyslibQuantumMechanics.Bell.fringe B K 0 (Real.pi / 2) - B = K.im
```

### `PhyslibQuantumMechanics.Bell.integrable_fringe_coefficients`

Integrable samples at three phases suffice to integrate the background
and the complex coefficient independently.

```lean
theorem PhyslibQuantumMechanics.Bell.integrable_fringe_coefficients.{u_1} {X : Type u_1} [MeasurableSpace X]
  {μ : MeasureTheory.Measure X} {B : X → ℝ} {K : X → ℂ}
  (h₀ : MeasureTheory.Integrable (fun x => PhyslibQuantumMechanics.Bell.fringe (B x) (K x) 0 0) μ)
  (hπ :
    MeasureTheory.Integrable (fun x => PhyslibQuantumMechanics.Bell.fringe (B x) (K x) 0 Real.pi) μ)
  (hq :
    MeasureTheory.Integrable
      (fun x => PhyslibQuantumMechanics.Bell.fringe (B x) (K x) 0 (Real.pi / 2)) μ) :
  MeasureTheory.Integrable B μ ∧ MeasureTheory.Integrable K μ
```

Hypotheses:

- `h₀ : MeasureTheory.Integrable (fun x => PhyslibQuantumMechanics.Bell.fringe (B x) (K x) 0 0) μ`
- `hπ : MeasureTheory.Integrable (fun x => PhyslibQuantumMechanics.Bell.fringe (B x) (K x) 0 Real.pi) μ`
- `hq : MeasureTheory.Integrable (fun x => PhyslibQuantumMechanics.Bell.fringe (B x) (K x) 0 (Real.pi / 2)) μ`

### `PhyslibQuantumMechanics.Bell.integral_fringe`

Add raw scores across a distribution of inputs before optimising
a common pair of phases. The complex coefficients can cancel.

```lean
theorem PhyslibQuantumMechanics.Bell.integral_fringe.{u_1} {X : Type u_1} [MeasurableSpace X]
  {μ : MeasureTheory.Measure X} {B : X → ℝ} {K : X → ℂ} (hB : MeasureTheory.Integrable B μ)
  (hK : MeasureTheory.Integrable K μ) (a b : ℝ) :
  ∫ (x : X), PhyslibQuantumMechanics.Bell.fringe (B x) (K x) a b ∂μ =
    PhyslibQuantumMechanics.Bell.fringe (∫ (x : X), B x ∂μ) (∫ (x : X), K x ∂μ) a b
```

Hypotheses:

- `hB : MeasureTheory.Integrable B μ`
- `hK : MeasureTheory.Integrable K μ`

### `PhyslibQuantumMechanics.Bell.fringe_cos`

Rewrite a complex harmonic in the cosine convention of `bellS_affine`.
The argument of `-K` is defined even when the amplitude vanishes.

```lean
theorem PhyslibQuantumMechanics.Bell.fringe_cos (B : ℝ) (K : ℂ) (a b : ℝ) :
  PhyslibQuantumMechanics.Bell.fringe B K a b = ‖K‖ * -Real.cos (a + b - (-K).arg) + B
```

### `PhyslibQuantumMechanics.Bell.bellS_fringe_fixed`

At the fixed settings used for a real equal-amplitude pair with ideal
splitters, the imaginary part cancels out of the signed CHSH score.

```lean
theorem PhyslibQuantumMechanics.Bell.bellS_fringe_fixed (B : ℝ) (K : ℂ) :
  PhyslibQuantumMechanics.Bell.bellS (PhyslibQuantumMechanics.Bell.fringe B K) 0 (Real.pi / 2)
      (3 * Real.pi / 4) (5 * Real.pi / 4) =
    2 * B - 2 * √2 * K.re
```

### `PhyslibQuantumMechanics.Bell.bellS_fringe_le`

A bound on the signed CHSH value with unrestricted settings.
The background can have either sign.

```lean
theorem PhyslibQuantumMechanics.Bell.bellS_fringe_le (B : ℝ) (K : ℂ) (a₀ a₁ b₀ b₁ : ℝ) :
  PhyslibQuantumMechanics.Bell.bellS (PhyslibQuantumMechanics.Bell.fringe B K) a₀ a₁ b₀ b₁ ≤
    2 * B + 2 * √2 * ‖K‖
```

### `PhyslibQuantumMechanics.Bell.fringeShift`

A shift of both of Bob's phases that gives the maximum for Alice's
fixed settings `a`, `a + π/2` and Bob's starting settings `b`, `b + π/2`.

```lean
def PhyslibQuantumMechanics.Bell.fringeShift (K : ℂ) (a b : ℝ) : ℝ
```

Definition:

```lean
def fringeShift (K : ℂ) (a b : ℝ) : ℝ := (-K).arg + 3 * Real.pi / 4 - a - b
```

### `PhyslibQuantumMechanics.Bell.bellS_fringe_optimal`

Both pairs of settings are in quadrature. Bob's common shift alone
attains the upper bound.

```lean
theorem PhyslibQuantumMechanics.Bell.bellS_fringe_optimal (B : ℝ) (K : ℂ) (a b : ℝ) :
  have h := PhyslibQuantumMechanics.Bell.fringeShift K a b;
  PhyslibQuantumMechanics.Bell.bellS (PhyslibQuantumMechanics.Bell.fringe B K) a (a + Real.pi / 2)
      (b + h) (b + h + Real.pi / 2) =
    2 * B + 2 * √2 * ‖K‖
```

### `PhyslibQuantumMechanics.Bell.fringe_max`

Exact maximum over a common shift, including a constant fringe.

```lean
theorem PhyslibQuantumMechanics.Bell.fringe_max (B : ℝ) (K : ℂ) (a b : ℝ) :
  IsGreatest
    (Set.range fun h =>
      PhyslibQuantumMechanics.Bell.bellS (PhyslibQuantumMechanics.Bell.fringe B K) a
        (a + Real.pi / 2) (b + h) (b + h + Real.pi / 2))
    (2 * B + 2 * √2 * ‖K‖)
```

### `PhyslibQuantumMechanics.Bell.fringe_violation_iff`

A common shift can give a signed CHSH value above two precisely when
`B + √2 ‖K‖ > 1`.

```lean
theorem PhyslibQuantumMechanics.Bell.fringe_violation_iff (B : ℝ) (K : ℂ) (a b : ℝ) :
  (∃ h,
      2 <
        PhyslibQuantumMechanics.Bell.bellS (PhyslibQuantumMechanics.Bell.fringe B K) a
          (a + Real.pi / 2) (b + h) (b + h + Real.pi / 2)) ↔
    1 < B + √2 * ‖K‖
```
