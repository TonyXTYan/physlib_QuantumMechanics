# What a detuning does to a Bragg pulse of any shape

Module `PhyslibQuantumMechanics.Dynamics.PulseSensitivity`, source [`PhyslibQuantumMechanics/Dynamics/PulseSensitivity.lean`](../../../PhyslibQuantumMechanics/Dynamics/PulseSensitivity.lean).

## Overview

An atom that moves sees the laser with a detuning `Δ`. This file bounds what that changes for a pulse of any shape, with no closed
solution. The measurement after the pulse gives a vector `(b, c, d)`: the bias `b` between the two momenta and the turn `c + id` of the
coherence. Followed backwards from the end of the pulse it obeys

  `b' = Ω c`,  `c' = -Ω b + Δ d`,  `d' = -Δ c`.

With `Θ(t)`, the area that is left after the time `t`, it is `(cos Θ, sin Θ, 0)` on resonance. `sin Θ` is the sensitivity function of
atom interferometry.

## Key results

* `PulseShape.norm_stay_le` : **a `π` pulse misses at most the amplitude `|Δ| · missTime`**, `missTime = ½ ∫ sin Θ dt`.
* `PulseShape.abs_bias_le` : **the bias of a `π/2` pulse is of second order**, at most `Δ² · tipArea`.
* `PulseShape.norm_turn_sub_le`, `PulseShape.norm_turn_sub_one_le` : the turn changes by at most the change of `Δ` times the duration, and from
  resonance by at most `|Δ| ∫ sin Θ dt`.
* `PulseShape.missTime_sq_le`, `PulseShape.tipArea_le` : **both are at most `π²/8` times the mean square of the duration**, for every shape.
* `PulseShape.missTime_square`, `PulseShape.tipArea_square` : their values for a square pulse, `1/Ω` and `(1 - π/4)/Ω²`.
* `PulseShape.gaussian`, `PulseShape.meanSquare_gaussian_le` : a Gaussian pulse of width `w`, cut off at any two times, has a mean square
  duration of at most `w²`.

## Hypotheses

Those of `ShapedPulse`. The detuning stays the same during the pulse, and the area is exactly `π` or `π/2`.

## A. The vector of a pulse

### `PhyslibQuantumMechanics.Bragg.PulseShape.vecB`

The bias from the part of the pulse after the time `t`.

```lean
def PhyslibQuantumMechanics.Bragg.PulseShape.vecB (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def vecB (t : ℝ) : ℝ := normSq (S.later Δ t) - normSq (S.laterMove Δ t)
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.vecC`

The real part of the turn from the part of the pulse after `t`.

```lean
def PhyslibQuantumMechanics.Bragg.PulseShape.vecC (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def vecC (t : ℝ) : ℝ := -(2 * (S.later Δ t * S.laterMove Δ t).im)
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.vecD`

The imaginary part of the turn from the part of the pulse after `t`.

```lean
def PhyslibQuantumMechanics.Bragg.PulseShape.vecD (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def vecD (t : ℝ) : ℝ := -(2 * (S.later Δ t * S.laterMove Δ t).re)
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.normSq_later_add`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.normSq_later_add
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) (Δ : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 S.duration) :
  Complex.normSq (S.later Δ t) + Complex.normSq (S.laterMove Δ t) = 1
```

Hypotheses:

- `ht : t ∈ Set.Icc 0 S.duration`

### `PhyslibQuantumMechanics.Bragg.PulseShape.vec_unit`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.vec_unit (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 S.duration) :
  S.vecB Δ t ^ 2 + S.vecC Δ t ^ 2 + S.vecD Δ t ^ 2 = 1
```

Hypotheses:

- `ht : t ∈ Set.Icc 0 S.duration`

### `PhyslibQuantumMechanics.Bragg.PulseShape.vecB_end`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.vecB_end (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ : ℝ) : S.vecB Δ S.duration = 1
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.vecC_end`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.vecC_end (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ : ℝ) : S.vecC Δ S.duration = 0
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.vecD_end`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.vecD_end (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ : ℝ) : S.vecD Δ S.duration = 0
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.hasDerivAt_vec`

The equations of motion of the vector, backwards from the end of the pulse.

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.hasDerivAt_vec
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) (Δ : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 S.duration) :
  HasDerivAt (S.vecB Δ) (S.strength t * S.vecC Δ t) t ∧
    HasDerivAt (S.vecC Δ) (-(S.strength t * S.vecB Δ t) + Δ * S.vecD Δ t) t ∧
      HasDerivAt (S.vecD Δ) (-(Δ * S.vecC Δ t)) t
```

Hypotheses:

- `ht : t ∈ Set.Icc 0 S.duration`

### `PhyslibQuantumMechanics.Bragg.PulseShape.vec_zero`

On resonance the vector turns with the area.

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.vec_zero (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  {t : ℝ} (ht : t ∈ Set.Icc 0 S.duration) :
  S.vecB 0 t = Real.cos (S.after t) ∧ S.vecC 0 t = Real.sin (S.after t) ∧ S.vecD 0 t = 0
```

Hypotheses:

- `ht : t ∈ Set.Icc 0 S.duration`

### `PhyslibQuantumMechanics.Bragg.PulseShape.vec_sub_le`

**Two detunings**: the vectors part at most as fast as the part of one of them outside the axis allows.

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.vec_sub_le (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ Δ' : ℝ) {g : ℝ → ℝ} (cg : Continuous g) (g0 : ∀ (s : ℝ), 0 ≤ g s)
  (hg : ∀ s ∈ Set.Icc 0 S.duration, S.vecC Δ' s ^ 2 + S.vecD Δ' s ^ 2 ≤ g s ^ 2) {t : ℝ}
  (ht : t ∈ Set.Icc 0 S.duration) :
  √((S.vecB Δ t - S.vecB Δ' t) ^ 2 + (S.vecC Δ t - S.vecC Δ' t) ^ 2 +
        (S.vecD Δ t - S.vecD Δ' t) ^ 2) ≤
    |Δ - Δ'| * ∫ (s : ℝ) in t..S.duration, g s
```

Hypotheses:

- `cg : Continuous g`
- `g0 : ∀ (s : ℝ), 0 ≤ g s`
- `hg : ∀ s ∈ Set.Icc 0 S.duration, S.vecC Δ' s ^ 2 + S.vecD Δ' s ^ 2 ≤ g s ^ 2`
- `ht : t ∈ Set.Icc 0 S.duration`

## B. The whole pulse

### `PhyslibQuantumMechanics.Bragg.PulseShape.bias`

The bias after the pulse: the share of the atoms from the first momentum that stay there, less the one that moves.

```lean
def PhyslibQuantumMechanics.Bragg.PulseShape.bias (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def bias : ℝ := normSq (S.stay Δ S.duration) - normSq (S.move Δ S.duration)
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.turn`

The turn of the coherence, in units of the one of an ideal `π/2` pulse.

```lean
def PhyslibQuantumMechanics.Bragg.PulseShape.turn (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ : ℝ) : ℂ
```

Definition:

```lean
noncomputable def turn : ℂ := -(2 * I) * conj (S.stay Δ S.duration * S.move Δ S.duration)
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.start_mem`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.start_mem (S : PhyslibQuantumMechanics.Bragg.PulseShape) :
  0 ∈ Set.Icc 0 S.duration
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.vecB_start`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.vecB_start (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ : ℝ) : S.vecB Δ 0 = S.bias Δ
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.vecC_start`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.vecC_start (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ : ℝ) : S.vecC Δ 0 = (S.turn Δ).re
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.vecD_start`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.vecD_start (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ : ℝ) : S.vecD Δ 0 = (S.turn Δ).im
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.normSq_turn`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.normSq_turn (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ : ℝ) : Complex.normSq (S.turn Δ) = 1 - S.bias Δ ^ 2
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.norm_turn_le`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.norm_turn_le (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ : ℝ) : ‖S.turn Δ‖ ≤ 1
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.bias_neg`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.bias_neg (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ : ℝ) : S.bias (-Δ) = S.bias Δ
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.turn_neg`

The opposite detuning turns the coherence the other way.

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.turn_neg (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ : ℝ) : S.turn (-Δ) = (starRingEnd ℂ) (S.turn Δ)
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.norm_turn_sub_le`

**The turn changes by at most the change of the detuning times the duration.**

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.norm_turn_sub_le
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) (Δ Δ' : ℝ) :
  ‖S.turn Δ - S.turn Δ'‖ ≤ |Δ - Δ'| * S.duration
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.sin_after_nonneg`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.sin_after_nonneg
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) (hA : S.area ≤ Real.pi) {t : ℝ}
  (ht : t ∈ Set.Icc 0 S.duration) : 0 ≤ Real.sin (S.after t)
```

Hypotheses:

- `hA : S.area ≤ Real.pi`
- `ht : t ∈ Set.Icc 0 S.duration`

### `PhyslibQuantumMechanics.Bragg.PulseShape.continuous_sin_after`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.continuous_sin_after
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) : Continuous fun t => Real.sin (S.after t)
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.continuous_cos_after`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.continuous_cos_after
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) : Continuous fun t => Real.cos (S.after t)
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.vec_sub_zero_le`

From resonance to the detuning `Δ`.

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.vec_sub_zero_le
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) (Δ : ℝ) (hA : S.area ≤ Real.pi) {t : ℝ}
  (ht : t ∈ Set.Icc 0 S.duration) :
  √((S.vecB Δ t - Real.cos (S.after t)) ^ 2 + (S.vecC Δ t - Real.sin (S.after t)) ^ 2 +
        S.vecD Δ t ^ 2) ≤
    |Δ| * ∫ (s : ℝ) in t..S.duration, Real.sin (S.after s)
```

Hypotheses:

- `hA : S.area ≤ Real.pi`
- `ht : t ∈ Set.Icc 0 S.duration`

### `PhyslibQuantumMechanics.Bragg.PulseShape.norm_turn_sub_one_le`

**From resonance the turn of a `π/2` pulse changes by at most `|Δ| ∫ sin Θ dt`**, the detuning weighed with the sensitivity function.

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.norm_turn_sub_one_le
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) (Δ : ℝ) (hA : S.area = Real.pi / 2) :
  ‖S.turn Δ - 1‖ ≤ |Δ| * ∫ (s : ℝ) in 0..S.duration, Real.sin (S.after s)
```

Hypotheses:

- `hA : S.area = Real.pi / 2`

### `PhyslibQuantumMechanics.Bragg.PulseShape.missTime`

The time `½ ∫ sin Θ dt` that says how many atoms a `π` pulse misses.

```lean
def PhyslibQuantumMechanics.Bragg.PulseShape.missTime (S : PhyslibQuantumMechanics.Bragg.PulseShape) : ℝ
```

Definition:

```lean
noncomputable def missTime : ℝ := (∫ s in (0 : ℝ)..S.duration, Real.sin (S.after s)) / 2
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.missTime_nonneg`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.missTime_nonneg
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) (hA : S.area ≤ Real.pi) : 0 ≤ S.missTime
```

Hypotheses:

- `hA : S.area ≤ Real.pi`

### `PhyslibQuantumMechanics.Bragg.PulseShape.norm_stay_le`

**A `π` pulse of any shape misses at most the amplitude `|Δ| · missTime`.**

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.norm_stay_le (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ : ℝ) (hA : S.area = Real.pi) : ‖S.stay Δ S.duration‖ ≤ |Δ| * S.missTime
```

Hypotheses:

- `hA : S.area = Real.pi`

### `PhyslibQuantumMechanics.Bragg.PulseShape.tipArea`

The area in time `∫ cos Θ(t) ∫_t^T sin Θ(s) ds dt` that gives the bias of a `π/2` pulse.

```lean
def PhyslibQuantumMechanics.Bragg.PulseShape.tipArea (S : PhyslibQuantumMechanics.Bragg.PulseShape) : ℝ
```

Definition:

```lean
noncomputable def tipArea : ℝ := ∫ t in (0 : ℝ)..S.duration, Real.cos (S.after t) * ∫ s in t..S.duration, Real.sin (S.after s)
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.continuous_rest`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.continuous_rest
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) {f : ℝ → ℝ} (hf : Continuous f) :
  Continuous fun t => ∫ (s : ℝ) in t..S.duration, f s
```

Hypotheses:

- `hf : Continuous f`

### `PhyslibQuantumMechanics.Bragg.PulseShape.cos_after_nonneg`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.cos_after_nonneg
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) (hA : S.area ≤ Real.pi / 2) {t : ℝ}
  (ht : t ∈ Set.Icc 0 S.duration) : 0 ≤ Real.cos (S.after t)
```

Hypotheses:

- `hA : S.area ≤ Real.pi / 2`
- `ht : t ∈ Set.Icc 0 S.duration`

### `PhyslibQuantumMechanics.Bragg.PulseShape.tipArea_nonneg`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.tipArea_nonneg
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) (hA : S.area ≤ Real.pi / 2) : 0 ≤ S.tipArea
```

Hypotheses:

- `hA : S.area ≤ Real.pi / 2`

### `PhyslibQuantumMechanics.Bragg.PulseShape.abs_bias_le`

**The bias of a `π/2` pulse of any shape is of second order in the detuning.**

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.abs_bias_le (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ : ℝ) (hA : S.area = Real.pi / 2) : |S.bias Δ| ≤ Δ ^ 2 * S.tipArea
```

Hypotheses:

- `hA : S.area = Real.pi / 2`

### `PhyslibQuantumMechanics.Bragg.PulseShape.end_sub_le`

**The amplitudes at the end change by at most half the change of the detuning times the duration.**

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.end_sub_le (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ Δ' : ℝ) :
  √(Complex.normSq (S.stay Δ S.duration - S.stay Δ' S.duration) +
        Complex.normSq (S.move Δ S.duration - S.move Δ' S.duration)) ≤
    |Δ - Δ'| / 2 * S.duration
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.continuous_end`

The whole pulse changes continuously with the detuning.

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.continuous_end
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) :
  (Continuous fun Δ => S.stay Δ S.duration) ∧ Continuous fun Δ => S.move Δ S.duration
```

## C. Only the spread in time counts

### `PhyslibQuantumMechanics.Bragg.PulseShape.centre`

The mean time of the pulse, weighed with its strength.

```lean
def PhyslibQuantumMechanics.Bragg.PulseShape.centre (S : PhyslibQuantumMechanics.Bragg.PulseShape) : ℝ
```

Definition:

```lean
noncomputable def centre : ℝ := (∫ t in (0 : ℝ)..S.duration, t * S.strength t) / S.area
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.meanSquare`

**The mean square duration**: the spread of the pulse in time about its centre, weighed with its strength.

```lean
def PhyslibQuantumMechanics.Bragg.PulseShape.meanSquare (S : PhyslibQuantumMechanics.Bragg.PulseShape) :
  ℝ
```

Definition:

```lean
noncomputable def meanSquare : ℝ := (∫ t in (0 : ℝ)..S.duration, (t - S.centre) ^ 2 * S.strength t) / S.area
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.area_nonneg`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.area_nonneg
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) : 0 ≤ S.area
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.meanSquare_nonneg`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.meanSquare_nonneg
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) : 0 ≤ S.meanSquare
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.meanSquare_le`

The spread about any other time is larger.

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.meanSquare_le
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) (hA : 0 < S.area) (c : ℝ) :
  S.meanSquare ≤ (∫ (t : ℝ) in 0..S.duration, (t - c) ^ 2 * S.strength t) / S.area
```

Hypotheses:

- `hA : 0 < S.area`

### `PhyslibQuantumMechanics.Bragg.PulseShape.missTime_sq_le`

**`missTime² ≤ (π²/8) · meanSquare`** for a `π` pulse of any shape.

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.missTime_sq_le
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) (hA : S.area = Real.pi) :
  S.missTime ^ 2 ≤ Real.pi ^ 2 / 8 * S.meanSquare
```

Hypotheses:

- `hA : S.area = Real.pi`

### `PhyslibQuantumMechanics.Bragg.PulseShape.tipArea_le`

**`tipArea ≤ (π²/8) · meanSquare`** for a `π/2` pulse of any shape.

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.tipArea_le (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (hA : S.area = Real.pi / 2) : S.tipArea ≤ Real.pi ^ 2 / 8 * S.meanSquare
```

Hypotheses:

- `hA : S.area = Real.pi / 2`

## D. Square and Gaussian pulses

### `PhyslibQuantumMechanics.Bragg.PulseShape.area_square`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.area_square {Ω T : ℝ} (hΩ : 0 < Ω) (hT : 0 ≤ T) :
  (PhyslibQuantumMechanics.Bragg.PulseShape.square ⋯ hT).area = Ω * T
```

Hypotheses:

- `hΩ : 0 < Ω`
- `hT : 0 ≤ T`

### `PhyslibQuantumMechanics.Bragg.PulseShape.after_square`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.after_square {Ω T : ℝ} (hΩ : 0 < Ω) (hT : 0 ≤ T) (t : ℝ) :
  (PhyslibQuantumMechanics.Bragg.PulseShape.square ⋯ hT).after t = Ω * (T - t)
```

Hypotheses:

- `hΩ : 0 < Ω`
- `hT : 0 ≤ T`

### `PhyslibQuantumMechanics.Bragg.PulseShape.integral_sin_square`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.integral_sin_square {Ω T : ℝ} (hΩ : 0 < Ω) (t : ℝ) :
  ∫ (s : ℝ) in t..T, Real.sin (Ω * (T - s)) = (1 - Real.cos (Ω * (T - t))) / Ω
```

Hypotheses:

- `hΩ : 0 < Ω`

### `PhyslibQuantumMechanics.Bragg.PulseShape.missTime_square`

**A square `π` pulse has the time `1/Ω`.**

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.missTime_square {Ω T : ℝ} (hΩ : 0 < Ω) (hT : 0 ≤ T)
  (h : Ω * T = Real.pi) : (PhyslibQuantumMechanics.Bragg.PulseShape.square ⋯ hT).missTime = 1 / Ω
```

Hypotheses:

- `hΩ : 0 < Ω`
- `hT : 0 ≤ T`
- `h : Ω * T = Real.pi`

### `PhyslibQuantumMechanics.Bragg.PulseShape.tipArea_square`

**A square `π/2` pulse has `(1 - π/4)/Ω²`.**

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.tipArea_square {Ω T : ℝ} (hΩ : 0 < Ω) (hT : 0 ≤ T)
  (h : Ω * T = Real.pi / 2) :
  (PhyslibQuantumMechanics.Bragg.PulseShape.square ⋯ hT).tipArea = (1 - Real.pi / 4) / Ω ^ 2
```

Hypotheses:

- `hΩ : 0 < Ω`
- `hT : 0 ≤ T`
- `h : Ω * T = Real.pi / 2`

### `PhyslibQuantumMechanics.Bragg.PulseShape.bell`

The weight `e^{-(t - T/2)²/2w²}`.

```lean
def PhyslibQuantumMechanics.Bragg.PulseShape.bell (w T t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def bell (w T t : ℝ) : ℝ := Real.exp (-((t - T / 2) ^ 2 / (2 * w ^ 2)))
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.continuous_bell`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.continuous_bell (w T : ℝ) :
  Continuous (PhyslibQuantumMechanics.Bragg.PulseShape.bell w T)
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.bell_area_pos`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.bell_area_pos (w : ℝ) {T : ℝ} (hT : 0 < T) :
  0 < ∫ (t : ℝ) in 0..T, PhyslibQuantumMechanics.Bragg.PulseShape.bell w T t
```

Hypotheses:

- `hT : 0 < T`

### `PhyslibQuantumMechanics.Bragg.PulseShape.gaussian`

**A Gaussian pulse** of width `w` and area `A`, `Ω(t) ∝ e^{-(t - T/2)²/2w²}`, cut off at `0` and `T`.

```lean
def PhyslibQuantumMechanics.Bragg.PulseShape.gaussian (w : ℝ) {A T : ℝ} (hA : 0 ≤ A) (hT : 0 < T) :
  PhyslibQuantumMechanics.Bragg.PulseShape
```

Definition:

```lean
noncomputable def gaussian (w : ℝ) {A T : ℝ} (hA : 0 ≤ A) (hT : 0 < T) : PulseShape where
  duration := T
  strength := fun t => A / (∫ s in (0 : ℝ)..T, bell w T s) * bell w T t
  duration_nonneg := hT.le
  cont := (continuous_bell w T).const_mul _
  nonneg := fun _ => mul_nonneg (div_nonneg hA (bell_area_pos w hT).le) (Real.exp_pos _).le
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.area_gaussian`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.area_gaussian (w : ℝ) {A T : ℝ} (hA : 0 ≤ A) (hT : 0 < T) :
  (PhyslibQuantumMechanics.Bragg.PulseShape.gaussian w hA hT).area = A
```

Hypotheses:

- `hA : 0 ≤ A`
- `hT : 0 < T`

### `PhyslibQuantumMechanics.Bragg.PulseShape.isSymmetric_gaussian`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.isSymmetric_gaussian (w : ℝ) {A T : ℝ} (hA : 0 ≤ A)
  (hT : 0 < T) : (PhyslibQuantumMechanics.Bragg.PulseShape.gaussian w hA hT).IsSymmetric
```

Hypotheses:

- `hA : 0 ≤ A`
- `hT : 0 < T`

### `PhyslibQuantumMechanics.Bragg.PulseShape.meanSquare_gaussian_le`

**The mean square duration of a Gaussian pulse is at most `w²`**, wherever it is cut off.

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.meanSquare_gaussian_le (w : ℝ) {A T : ℝ} (hA : 0 ≤ A)
  (hT : 0 < T) (hw : 0 < w) (hA' : 0 < A) :
  (PhyslibQuantumMechanics.Bragg.PulseShape.gaussian w hA hT).meanSquare ≤ w ^ 2
```

Hypotheses:

- `hA : 0 ≤ A`
- `hT : 0 < T`
- `hw : 0 < w`
- `hA' : 0 < A`
