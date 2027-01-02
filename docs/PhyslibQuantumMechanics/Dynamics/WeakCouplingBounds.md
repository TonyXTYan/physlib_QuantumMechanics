# Finite-time error in the golden rule for exact evolution

Module `PhyslibQuantumMechanics.Dynamics.WeakCouplingBounds`, source [`PhyslibQuantumMechanics/Dynamics/WeakCouplingBounds.lean`](../../../PhyslibQuantumMechanics/Dynamics/WeakCouplingBounds.lean).

## Overview

Starting in an eigenstate of H₀, let P be the probability of leaving that state
after time t under H₀ + gV. The error in P/(g²t) splits into a term from the
Dyson remainder, a term from variation of the spectral density near resonance
and a term from energies outside that interval.

## Key results

* `scaled_departure_error_le` compares P/(g²t) to the leading rate.
* `goldenRule_error_le` compares it directly to the golden-rule coefficient.
* `goldenRule_exact_of_sides` allows a jump at the initial energy.

## Hypotheses

The operators H₀ and V are bounded and self-adjoint, x is a normalised
eigenvector of H₀, and V has zero expectation in x. The free correlation of Vx
has a measurable, bounded, integrable density W. We take ħ, t and g positive.
The limit assumes g(t)t → 0 as t grows, with g fixed throughout each run.

### `PhyslibQuantumMechanics.Dynamics.Transitions.scaled_departure_error_le`

**Exact departure versus first order.** Write B = 2πC/ħ for the rate
of a constant weight C and d = g t ‖V‖/ħ. The error in the scaled probability
is at most B d (2 + d), uniformly in the shape of the spectrum.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.scaled_departure_error_le.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ħ t g e C : ℝ}
  {H₀ V : E →L[ℂ] E} {x : E} {W : ℝ → ℝ} (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
  (hx : H₀ x = ↑e • x) (nx : ‖x‖ = 1) (hz : inner ℂ x (V x) = 0)
  (hw : PhyslibQuantumMechanics.Dynamics.Transitions.HasDensity ħ H₀ (V x) W)
  (hi : MeasureTheory.Integrable W MeasureTheory.volume) (hm : Measurable W)
  (hb : ∀ (E : ℝ), |W E| ≤ C) (ht : 0 < t) (hg : 0 < g) :
  have d := g * t * ‖V‖ / ħ;
  |PhyslibQuantumMechanics.Dynamics.Transitions.departure ħ H₀ V x g t / (g ^ 2 * t) -
        PhyslibQuantumMechanics.Dynamics.Transitions.firstRate ħ e W t| ≤
    2 * Real.pi / ħ * C * d * (2 + d)
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `hH : IsSelfAdjoint H₀`
- `hV : IsSelfAdjoint V`
- `hx : H₀ x = ↑e • x`
- `nx : ‖x‖ = 1`
- `hz : inner ℂ x (V x) = 0`
- `hw : PhyslibQuantumMechanics.Dynamics.Transitions.HasDensity ħ H₀ (V x) W`
- `hi : MeasureTheory.Integrable W MeasureTheory.volume`
- `hm : Measurable W`
- `hb : ∀ (E : ℝ), |W E| ≤ C`
- `ht : 0 < t`
- `hg : 0 < g`

### `PhyslibQuantumMechanics.Dynamics.Transitions.goldenRule_error_le`

**Explicit golden-rule error.** If 0 ≤ W ≤ C and the symmetric mean of W
lies within η of A out to detuning δ, the first two terms below bound the error
from the finite observation time. The last term bounds higher orders in g.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.goldenRule_error_le.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ħ t g e C A «δ» η : ℝ}
  {H₀ V : E →L[ℂ] E} {x : E} {W : ℝ → ℝ} (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
  (hx : H₀ x = ↑e • x) (nx : ‖x‖ = 1) (hz : inner ℂ x (V x) = 0)
  (hw : PhyslibQuantumMechanics.Dynamics.Transitions.HasDensity ħ H₀ (V x) W)
  (hi : MeasureTheory.Integrable W MeasureTheory.volume) (hm : Measurable W)
  (hb : ∀ (E : ℝ), W E ∈ Set.Icc 0 C) (ht : 0 < t) (hg : 0 < g) (hA : A ∈ Set.Icc 0 C)
  (hδ : 0 < «δ») (hη : 0 ≤ η)
  (hloc :
    ∀ (r : ℝ),
      0 < r → r < «δ» → |PhyslibQuantumMechanics.Dynamics.Transitions.meanWeight e W r - A| ≤ η) :
  have d := g * t * ‖V‖ / ħ;
  |PhyslibQuantumMechanics.Dynamics.Transitions.departure ħ H₀ V x g t / (g ^ 2 * t) -
        2 * Real.pi / ħ * A| ≤
    2 * Real.pi / ħ * η + 8 * C / («δ» * t) + 2 * Real.pi / ħ * C * d * (2 + d)
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `hH : IsSelfAdjoint H₀`
- `hV : IsSelfAdjoint V`
- `hx : H₀ x = ↑e • x`
- `nx : ‖x‖ = 1`
- `hz : inner ℂ x (V x) = 0`
- `hw : PhyslibQuantumMechanics.Dynamics.Transitions.HasDensity ħ H₀ (V x) W`
- `hi : MeasureTheory.Integrable W MeasureTheory.volume`
- `hm : Measurable W`
- `hb : ∀ (E : ℝ), W E ∈ Set.Icc 0 C`
- `ht : 0 < t`
- `hg : 0 < g`
- `hA : A ∈ Set.Icc 0 C`
- `hδ : 0 < «δ»`
- `hη : 0 ≤ η`
- `hloc : ∀ (r : ℝ), 0 < r → r < «δ» → |PhyslibQuantumMechanics.Dynamics.Transitions.meanWeight e W r - A| ≤ η`

### `PhyslibQuantumMechanics.Dynamics.Transitions.goldenRule_exact_of_sides`

**Exact weak-coupling limit at a band edge.** The left and right limits
enter with equal weight, independently of the value assigned at the jump.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.goldenRule_exact_of_sides.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ħ e C : ℝ} {H₀ V : E →L[ℂ] E}
  {x : E} {W : ℝ → ℝ} (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
  (hx : H₀ x = ↑e • x) (nx : ‖x‖ = 1) (hz : inner ℂ x (V x) = 0)
  (hw : PhyslibQuantumMechanics.Dynamics.Transitions.HasDensity ħ H₀ (V x) W)
  (hi : MeasureTheory.Integrable W MeasureTheory.volume) (hm : Measurable W)
  (hb : ∀ (E : ℝ), |W E| ≤ C) {L R : ℝ} (hl : Filter.Tendsto W (nhdsWithin e (Set.Iio e)) (nhds L))
  (hr : Filter.Tendsto W (nhdsWithin e (Set.Ioi e)) (nhds R)) {coupling : ℝ → ℝ}
  (hg : ∀ᶠ (t : ℝ) in Filter.atTop, 0 < coupling t)
  (hs : Filter.Tendsto (fun t => coupling t * t) Filter.atTop (nhds 0)) :
  Filter.Tendsto
    (fun t =>
      PhyslibQuantumMechanics.Dynamics.Transitions.departure ħ H₀ V x (coupling t) t /
        (coupling t ^ 2 * t))
    Filter.atTop (nhds (Real.pi / ħ * (L + R)))
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `hH : IsSelfAdjoint H₀`
- `hV : IsSelfAdjoint V`
- `hx : H₀ x = ↑e • x`
- `nx : ‖x‖ = 1`
- `hz : inner ℂ x (V x) = 0`
- `hw : PhyslibQuantumMechanics.Dynamics.Transitions.HasDensity ħ H₀ (V x) W`
- `hi : MeasureTheory.Integrable W MeasureTheory.volume`
- `hm : Measurable W`
- `hb : ∀ (E : ℝ), |W E| ≤ C`
- `hl : Filter.Tendsto W (nhdsWithin e (Set.Iio e)) (nhds L)`
- `hr : Filter.Tendsto W (nhdsWithin e (Set.Ioi e)) (nhds R)`
- `hg : ∀ᶠ (t : ℝ) in Filter.atTop, 0 < coupling t`
- `hs : Filter.Tendsto (fun t => coupling t * t) Filter.atTop (nhds 0)`
