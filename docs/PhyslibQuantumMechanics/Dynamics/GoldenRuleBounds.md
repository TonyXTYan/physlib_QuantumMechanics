# The golden rule at finite time and at a band edge

Module `PhyslibQuantumMechanics.Dynamics.GoldenRuleBounds`, source [`PhyslibQuantumMechanics/Dynamics/GoldenRuleBounds.lean`](../../../PhyslibQuantumMechanics/Dynamics/GoldenRuleBounds.lean).

## Overview

The squared sinc kernel is even. At energy E₀ it sees only the mean of the
weights at E₀ + r and E₀ − r. At a jump the limiting rate therefore uses the
mean of the two one-sided limits. The value assigned at E₀ itself is immaterial.

Near resonance we control the error by the variation of this mean. Away from
resonance the first probability per unit weight is at most 4/r². This gives
an explicit error at each positive time and allows weights that grow with energy.

## Key results

* `firstRate_error_le` separates the local variation from the tails.
* `firstRate_error_le_of_bounded` bounds the tail term by 8C/(δt).
* `tendsto_firstRate_of_weighted` admits unbounded densities such as √E.
* `tendsto_firstRate_of_sides` gives half the interior rate at a sharp band edge.
* `bandEdge_error_le` gives an explicit error for a finite rectangular band.

## Hypotheses

Assume ħ > 0, W measurable and W(E)/(1 + E²) integrable on the real line.
The relevant local regularity is specified in each theorem. These rates
come from the first-order amplitude.

### `PhyslibQuantumMechanics.Dynamics.Transitions.meanWeight`

The mean spectral weight at equal detunings on either side of E₀.

```lean
def PhyslibQuantumMechanics.Dynamics.Transitions.meanWeight (E₀ : ℝ) (W : ℝ → ℝ) (r : ℝ) : ℝ
```

Definition:

```lean
def meanWeight (E₀ : ℝ) (W : ℝ → ℝ) (r : ℝ) : ℝ := (W (E₀ + r) + W (E₀ - r)) / 2
```

### `PhyslibQuantumMechanics.Dynamics.Transitions.integrable_firstProbability_of_weighted`

The integrated leading probability exists for a weight integrable after division
by 1 + E². The estimate also covers zero duration.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.integrable_firstProbability_of_weighted {W : ℝ → ℝ}
  (ħ t E₀ : ℝ) (hw : MeasureTheory.Integrable (fun E => W E / (1 + E ^ 2)) MeasureTheory.volume) :
  MeasureTheory.Integrable
    (fun E => PhyslibQuantumMechanics.Dynamics.Transitions.firstProbability ħ t (E - E₀) (W E))
    MeasureTheory.volume
```

Hypotheses:

- `hw : MeasureTheory.Integrable (fun E => W E / (1 + E ^ 2)) MeasureTheory.volume`

### `PhyslibQuantumMechanics.Dynamics.Transitions.rateTail`

The tail integral of the difference from the target weight A, with the
inverse square of the detuning as weight. The central interval has radius δ.

```lean
def PhyslibQuantumMechanics.Dynamics.Transitions.rateTail (E₀ A «δ» : ℝ) (W : ℝ → ℝ) : ℝ
```

Definition:

```lean
def rateTail (E₀ A δ : ℝ) (W : ℝ → ℝ) : ℝ :=
  ∫ r in {r : ℝ | δ ≤ |r|}, |meanWeight E₀ W r - A| / r ^ 2
```

### `PhyslibQuantumMechanics.Dynamics.Transitions.firstRate_error_le`

**Golden-rule error for a general spectral weight.** Within a distance δ
of resonance the mean of the two weights differs from A by at most η. Outside,
the effect of the spectral tails falls at least as fast as 1/t.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.firstRate_error_le {ħ t E₀ A «δ» η : ℝ} {W : ℝ → ℝ}
  (hħ : 0 < ħ) (ht : 0 < t) (hm : Measurable W)
  (hw : MeasureTheory.Integrable (fun E => W E / (1 + E ^ 2)) MeasureTheory.volume) (hδ : 0 < «δ»)
  (hη : 0 ≤ η)
  (hloc :
    ∀ (r : ℝ),
      0 < r → r < «δ» → |PhyslibQuantumMechanics.Dynamics.Transitions.meanWeight E₀ W r - A| ≤ η) :
  |PhyslibQuantumMechanics.Dynamics.Transitions.firstRate ħ E₀ W t - 2 * Real.pi / ħ * A| ≤
    2 * Real.pi / ħ * η + 4 * PhyslibQuantumMechanics.Dynamics.Transitions.rateTail E₀ A «δ» W / t
```

Hypotheses:

- `hħ : 0 < ħ`
- `ht : 0 < t`
- `hm : Measurable W`
- `hw : MeasureTheory.Integrable (fun E => W E / (1 + E ^ 2)) MeasureTheory.volume`
- `hδ : 0 < «δ»`
- `hη : 0 ≤ η`
- `hloc : ∀ (r : ℝ), 0 < r → r < «δ» → |PhyslibQuantumMechanics.Dynamics.Transitions.meanWeight E₀ W r - A| ≤ η`

### `PhyslibQuantumMechanics.Dynamics.Transitions.rateTail_le`

If the mean weight differs from A by at most C past the cutoff, integrating
the inverse-square tail on both sides costs at most 2C/δ.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.rateTail_le {E₀ A C «δ» : ℝ} {W : ℝ → ℝ}
  (hm : Measurable W)
  (hw : MeasureTheory.Integrable (fun E => W E / (1 + E ^ 2)) MeasureTheory.volume) (hδ : 0 < «δ»)
  (hb :
    ∀ (r : ℝ), «δ» < r → |PhyslibQuantumMechanics.Dynamics.Transitions.meanWeight E₀ W r - A| ≤ C) :
  PhyslibQuantumMechanics.Dynamics.Transitions.rateTail E₀ A «δ» W ≤ 2 * C / «δ»
```

Hypotheses:

- `hm : Measurable W`
- `hw : MeasureTheory.Integrable (fun E => W E / (1 + E ^ 2)) MeasureTheory.volume`
- `hδ : 0 < «δ»`
- `hb : ∀ (r : ℝ), «δ» < r → |PhyslibQuantumMechanics.Dynamics.Transitions.meanWeight E₀ W r - A| ≤ C`

### `PhyslibQuantumMechanics.Dynamics.Transitions.firstRate_error_le_of_bounded`

**Explicit error for a bounded nonnegative weight.** If the mean weight is
within η of A out to detuning δ and the density lies in [0,C], the rate differs
from 2πA/ħ by at most 2πη/ħ + 8C/(δt).

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.firstRate_error_le_of_bounded {ħ t E₀ A C «δ» η : ℝ}
  {W : ℝ → ℝ} (hħ : 0 < ħ) (ht : 0 < t) (hm : Measurable W) (hb : ∀ (E : ℝ), W E ∈ Set.Icc 0 C)
  (hA : A ∈ Set.Icc 0 C) (hδ : 0 < «δ») (hη : 0 ≤ η)
  (hloc :
    ∀ (r : ℝ),
      0 < r → r < «δ» → |PhyslibQuantumMechanics.Dynamics.Transitions.meanWeight E₀ W r - A| ≤ η) :
  |PhyslibQuantumMechanics.Dynamics.Transitions.firstRate ħ E₀ W t - 2 * Real.pi / ħ * A| ≤
    2 * Real.pi / ħ * η + 8 * C / («δ» * t)
```

Hypotheses:

- `hħ : 0 < ħ`
- `ht : 0 < t`
- `hm : Measurable W`
- `hb : ∀ (E : ℝ), W E ∈ Set.Icc 0 C`
- `hA : A ∈ Set.Icc 0 C`
- `hδ : 0 < «δ»`
- `hη : 0 ≤ η`
- `hloc : ∀ (r : ℝ), 0 < r → r < «δ» → |PhyslibQuantumMechanics.Dynamics.Transitions.meanWeight E₀ W r - A| ≤ η`

### `PhyslibQuantumMechanics.Dynamics.Transitions.tendsto_firstRate_of_mean`

**Limit for a symmetric mean.** Only the limit of the mean at positive
detuning matters, even if the individual one-sided limits do not exist.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.tendsto_firstRate_of_mean {ħ E₀ A : ℝ} {W : ℝ → ℝ}
  (hħ : 0 < ħ) (hm : Measurable W)
  (hw : MeasureTheory.Integrable (fun E => W E / (1 + E ^ 2)) MeasureTheory.volume)
  (hc :
    Filter.Tendsto (PhyslibQuantumMechanics.Dynamics.Transitions.meanWeight E₀ W)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds A)) :
  Filter.Tendsto (PhyslibQuantumMechanics.Dynamics.Transitions.firstRate ħ E₀ W) Filter.atTop
    (nhds (2 * Real.pi / ħ * A))
```

Hypotheses:

- `hħ : 0 < ħ`
- `hm : Measurable W`
- `hw : MeasureTheory.Integrable (fun E => W E / (1 + E ^ 2)) MeasureTheory.volume`
- `hc : Filter.Tendsto (PhyslibQuantumMechanics.Dynamics.Transitions.meanWeight E₀ W) (nhdsWithin 0 (Set.Ioi 0)) (nhds A)`

### `PhyslibQuantumMechanics.Dynamics.Transitions.tendsto_firstRate_of_sides`

**Golden rule at a jump.** The one-sided limits L and R enter with equal
weight. This gives half the usual rate at a step from zero.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.tendsto_firstRate_of_sides {ħ E₀ : ℝ} {W : ℝ → ℝ}
  (hħ : 0 < ħ) (hm : Measurable W)
  (hw : MeasureTheory.Integrable (fun E => W E / (1 + E ^ 2)) MeasureTheory.volume) {L R : ℝ}
  (hl : Filter.Tendsto W (nhdsWithin E₀ (Set.Iio E₀)) (nhds L))
  (hr : Filter.Tendsto W (nhdsWithin E₀ (Set.Ioi E₀)) (nhds R)) :
  Filter.Tendsto (PhyslibQuantumMechanics.Dynamics.Transitions.firstRate ħ E₀ W) Filter.atTop
    (nhds (Real.pi / ħ * (L + R)))
```

Hypotheses:

- `hħ : 0 < ħ`
- `hm : Measurable W`
- `hw : MeasureTheory.Integrable (fun E => W E / (1 + E ^ 2)) MeasureTheory.volume`
- `hl : Filter.Tendsto W (nhdsWithin E₀ (Set.Iio E₀)) (nhds L)`
- `hr : Filter.Tendsto W (nhdsWithin E₀ (Set.Ioi E₀)) (nhds R)`

### `PhyslibQuantumMechanics.Dynamics.Transitions.tendsto_firstRate_of_weighted`

**Weighted golden rule.** The density may grow at infinity. Integrability
after division by 1 + E² suffices, together with continuity at E₀.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.tendsto_firstRate_of_weighted {ħ E₀ : ℝ} {W : ℝ → ℝ}
  (hħ : 0 < ħ) (hm : Measurable W)
  (hw : MeasureTheory.Integrable (fun E => W E / (1 + E ^ 2)) MeasureTheory.volume)
  (hc : ContinuousAt W E₀) :
  Filter.Tendsto (PhyslibQuantumMechanics.Dynamics.Transitions.firstRate ħ E₀ W) Filter.atTop
    (nhds (2 * Real.pi / ħ * W E₀))
```

Hypotheses:

- `hħ : 0 < ħ`
- `hm : Measurable W`
- `hw : MeasureTheory.Integrable (fun E => W E / (1 + E ^ 2)) MeasureTheory.volume`
- `hc : ContinuousAt W E₀`

## A growing density

### `PhyslibQuantumMechanics.Dynamics.Transitions.integrable_sqrt_div_one_add_sq`

The square-root weight vanishes at negative energies and grows without bound
at positive energies. Its weighted tail is integrable by comparison with E^(-3/2).

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.integrable_sqrt_div_one_add_sq :
  MeasureTheory.Integrable (fun E => √E / (1 + E ^ 2)) MeasureTheory.volume
```

### `PhyslibQuantumMechanics.Dynamics.Transitions.tendsto_firstRate_sqrt`

For a density proportional to √E, with unit coefficient and the band starting
at zero, the rate tends to 2π√E₀/ħ. This includes the threshold E₀ = 0.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.tendsto_firstRate_sqrt {ħ : ℝ} (hħ : 0 < ħ) (E₀ : ℝ) :
  Filter.Tendsto (PhyslibQuantumMechanics.Dynamics.Transitions.firstRate ħ E₀ Real.sqrt)
    Filter.atTop (nhds (2 * Real.pi / ħ * √E₀))
```

Hypotheses:

- `hħ : 0 < ħ`

## A sharp band edge

### `PhyslibQuantumMechanics.Dynamics.Transitions.rectangularBand`

A band of height C and width δ with its lower edge at E₀.

```lean
def PhyslibQuantumMechanics.Dynamics.Transitions.rectangularBand (E₀ «δ» C : ℝ) : ℝ → ℝ
```

Definition:

```lean
def rectangularBand (E₀ δ C : ℝ) : ℝ → ℝ := (Icc E₀ (E₀ + δ)).indicator fun _ => C
```

### `PhyslibQuantumMechanics.Dynamics.Transitions.bandEdge_error_le`

**Half the interior rate at a band edge.** A rectangular band of height C
and width δ gives a leading rate within 4C/(δt) of πC/ħ at its lower edge.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.bandEdge_error_le {ħ t C «δ» : ℝ} (hħ : 0 < ħ)
  (ht : 0 < t) (E₀ : ℝ) (hδ : 0 < «δ») (hC : 0 ≤ C) :
  |PhyslibQuantumMechanics.Dynamics.Transitions.firstRate ħ E₀
          (PhyslibQuantumMechanics.Dynamics.Transitions.rectangularBand E₀ «δ» C) t -
        Real.pi / ħ * C| ≤
    4 * C / («δ» * t)
```

Hypotheses:

- `hħ : 0 < ħ`
- `ht : 0 < t`
- `hδ : 0 < «δ»`
- `hC : 0 ≤ C`

### `PhyslibQuantumMechanics.Dynamics.Transitions.tendsto_firstRate_bandEdge`

The long-time leading rate at a rectangular band's lower edge is πC/ħ,
although the weight at the edge itself is C.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.tendsto_firstRate_bandEdge {ħ C «δ» : ℝ} (hħ : 0 < ħ)
  (E₀ : ℝ) (hδ : 0 < «δ») (hC : 0 ≤ C) :
  Filter.Tendsto
    (PhyslibQuantumMechanics.Dynamics.Transitions.firstRate ħ E₀
      (PhyslibQuantumMechanics.Dynamics.Transitions.rectangularBand E₀ «δ» C))
    Filter.atTop (nhds (Real.pi / ħ * C))
```

Hypotheses:

- `hħ : 0 < ħ`
- `hδ : 0 < «δ»`
- `hC : 0 ≤ C`
