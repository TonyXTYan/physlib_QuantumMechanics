# Fermi's golden rule for a continuum of final energies

Module `PhyslibQuantumMechanics.Dynamics.GoldenRule`, source [`PhyslibQuantumMechanics/Dynamics/GoldenRule.lean`](../../../PhyslibQuantumMechanics/Dynamics/GoldenRule.lean).

## Overview

Let W(E) be the density of final states times the squared transition matrix element.
For a perturbation acting for time t, integrate the leading probability over final
energies and divide by t. The squared sinc narrows around the initial energy E₀.
Its area after rescaling gives the factor 2π/ħ.

## Key results

* `rate_rescaled` changes from energy to dimensionless detuning.
* `rate_flat` gives the exact area at every positive time.
* `tendsto_firstRate` needs continuity of the spectral weight only at the initial energy.
* `goldenRule` gives the rate `(2π/ħ) ρ(E₀) |V(E₀)|²`.

## Hypotheses

The spectral weight is bounded, measurable and continuous at E₀, with ħ positive.
Extend a density by zero outside its band. The integral represents the leading
term in perturbation theory for a continuum of final states. At fixed coupling
the long-time limit here concerns this term alone.

### `PhyslibQuantumMechanics.Dynamics.Transitions.firstRate`

Leading transition probability, integrated over the final energy and divided
by the observation time. W includes the density of final states.

```lean
def PhyslibQuantumMechanics.Dynamics.Transitions.firstRate (ħ E₀ : ℝ) (W : ℝ → ℝ) (t : ℝ) : ℝ
```

Definition:

```lean
def firstRate (ħ E₀ : ℝ) (W : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ E, firstProbability ħ t (E - E₀) (W E)) / t
```

### `PhyslibQuantumMechanics.Dynamics.Transitions.integrable_firstProbability`

A bounded spectral weight gives a finite integral at each positive time.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.integrable_firstProbability {ħ t C : ℝ} {W : ℝ → ℝ}
  (hħ : 0 < ħ) (ht : 0 < t) (E₀ : ℝ) (hm : Measurable W) (hb : ∀ (E : ℝ), |W E| ≤ C) :
  MeasureTheory.Integrable
    (fun E => PhyslibQuantumMechanics.Dynamics.Transitions.firstProbability ħ t (E - E₀) (W E))
    MeasureTheory.volume
```

Hypotheses:

- `hħ : 0 < ħ`
- `ht : 0 < t`
- `hm : Measurable W`
- `hb : ∀ (E : ℝ), |W E| ≤ C`

### `PhyslibQuantumMechanics.Dynamics.Transitions.rate_rescaled`

Changing variables to u = (E − E₀)t/(2ħ) leaves a fixed, integrable kernel.
All time dependence is now in the argument of W.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.rate_rescaled {ħ t : ℝ} (hħ : 0 < ħ) (ht : 0 < t)
  (E₀ : ℝ) (W : ℝ → ℝ) :
  PhyslibQuantumMechanics.Dynamics.Transitions.firstRate ħ E₀ W t =
    2 / ħ * ∫ (u : ℝ), W (E₀ + 2 * ħ * u / t) * Real.sinc u ^ 2
```

Hypotheses:

- `hħ : 0 < ħ`
- `ht : 0 < t`

### `PhyslibQuantumMechanics.Dynamics.Transitions.rate_flat`

The rate for a constant spectral weight is independent of time.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.rate_flat {ħ t : ℝ} (hħ : 0 < ħ) (ht : 0 < t)
  (E₀ c : ℝ) :
  PhyslibQuantumMechanics.Dynamics.Transitions.firstRate ħ E₀ (fun x => c) t = 2 * Real.pi / ħ * c
```

Hypotheses:

- `hħ : 0 < ħ`
- `ht : 0 < t`

### `PhyslibQuantumMechanics.Dynamics.Transitions.tendsto_firstRate`

**Continuum limit.** Under the rescaled integral W approaches its value
at the initial energy and the squared sinc provides an integrable bound.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.tendsto_firstRate {ħ E₀ C : ℝ} {W : ℝ → ℝ} (hħ : 0 < ħ)
  (hm : Measurable W) (hb : ∀ (E : ℝ), |W E| ≤ C) (hc : ContinuousAt W E₀) :
  Filter.Tendsto (PhyslibQuantumMechanics.Dynamics.Transitions.firstRate ħ E₀ W) Filter.atTop
    (nhds (2 * Real.pi / ħ * W E₀))
```

Hypotheses:

- `hħ : 0 < ħ`
- `hm : Measurable W`
- `hb : ∀ (E : ℝ), |W E| ≤ C`
- `hc : ContinuousAt W E₀`

### `PhyslibQuantumMechanics.Dynamics.Transitions.goldenRule`

**Fermi's golden rule.** ρ counts final states per unit energy and V is
the transition matrix element. Only their combined weight needs to be bounded.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.goldenRule {ħ E₀ C : ℝ} (hħ : 0 < ħ) (ρ : ℝ → ℝ)
  (V : ℝ → ℂ) (hρ : Measurable ρ) (hV : Measurable V) (hpos : ∀ (E : ℝ), 0 ≤ ρ E)
  (hb : ∀ (E : ℝ), ρ E * ‖V E‖ ^ 2 ≤ C) (hc : ContinuousAt (fun E => ρ E * ‖V E‖ ^ 2) E₀) :
  Filter.Tendsto
    (PhyslibQuantumMechanics.Dynamics.Transitions.firstRate ħ E₀ fun E => ρ E * ‖V E‖ ^ 2)
    Filter.atTop (nhds (2 * Real.pi / ħ * ρ E₀ * ‖V E₀‖ ^ 2))
```

Hypotheses:

- `hħ : 0 < ħ`
- `hρ : Measurable ρ`
- `hV : Measurable V`
- `hpos : ∀ (E : ℝ), 0 ≤ ρ E`
- `hb : ∀ (E : ℝ), ρ E * ‖V E‖ ^ 2 ≤ C`
- `hc : ContinuousAt (fun E => ρ E * ‖V E‖ ^ 2) E₀`
