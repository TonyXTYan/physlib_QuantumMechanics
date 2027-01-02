# A weak-coupling limit for exact transition probabilities

Module `PhyslibQuantumMechanics.Dynamics.WeakCoupling`, source [`PhyslibQuantumMechanics/Dynamics/WeakCoupling.lean`](../../../PhyslibQuantumMechanics/Dynamics/WeakCoupling.lean).

## Overview

Start in a unit eigenvector x of H₀ and evolve with H₀ + gV. The probability
of leaving the initial state is one minus the survival probability. Its leading
term is determined by the spectral density of Vx under the free Hamiltonian.
The density bound controls the first correction by a constant times g√t.
Using this correction in the trial wave bounds the remaining error by a
constant times g²t√t.

## Key results

* `first_norm_sq` obtains the integrated line shape from a free autocorrelation.
* `first_norm_le` bounds the first correction by a constant times √t at unit coupling.
* `scaled_error_le` compares the exact and leading transition amplitudes in norm.
* `goldenRule_exact` gives the golden-rule coefficient for exact evolution in
  a joint long-time and weak-coupling limit.

## Hypotheses

H₀ and V are bounded and self-adjoint on a complex Hilbert space, ħ is positive
and the expectation of V in x vanishes. The free autocorrelation of Vx has an
integrable, bounded spectral density W continuous and nonnegative at the
initial energy.
For the limit, the coupling is positive and fixed throughout each run of
duration t. Across runs we require g(t) t → 0 as t → ∞. This sufficient
regime concerns small transition probabilities and makes no assumption of
exponential decay.

### `PhyslibQuantumMechanics.Dynamics.Transitions.HasDensity`

The free spectral density of a vector y, expressed by its autocorrelation.
The sign in the Fourier integral corresponds to free evolution at time −s.

```lean
def PhyslibQuantumMechanics.Dynamics.Transitions.HasDensity.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (ħ : ℝ) (H₀ : E →L[ℂ] E) (y : E) (W : ℝ → ℝ) : Prop
```

Definition:

```lean
def HasDensity (ħ : ℝ) (H₀ : E →L[ℂ] E) (y : E) (W : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, ⟪y, evol ħ H₀ (-s) y⟫_ℂ =
    ∫ E : ℝ, (W E : ℂ) * Complex.exp (I * (↑(E / ħ) : ℂ) * (s : ℂ))
```

### `PhyslibQuantumMechanics.Dynamics.Transitions.first_norm_sq`

The first Dyson correction has a squared norm given by the continuum
integral. This uses a spectral density for Vx, without continuum eigenvectors.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.first_norm_sq.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ħ t e : ℝ} {H₀ V : E →L[ℂ] E}
  {x : E} {W : ℝ → ℝ} (hħ : 0 < ħ) (ht : 0 ≤ t) (hH : IsSelfAdjoint H₀) (hx : H₀ x = ↑e • x)
  (hw : PhyslibQuantumMechanics.Dynamics.Transitions.HasDensity ħ H₀ (V x) W)
  (hi : MeasureTheory.Integrable W MeasureTheory.volume) :
  ‖PhyslibQuantumMechanics.Dynamics.Dyson.term ħ
          (PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V) x 1 t‖ ^
      2 =
    ∫ (E : ℝ), PhyslibQuantumMechanics.Dynamics.Transitions.firstProbability ħ t (E - e) (W E)
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `ht : 0 ≤ t`
- `hH : IsSelfAdjoint H₀`
- `hx : H₀ x = ↑e • x`
- `hw : PhyslibQuantumMechanics.Dynamics.Transitions.HasDensity ħ H₀ (V x) W`
- `hi : MeasureTheory.Integrable W MeasureTheory.volume`

### `PhyslibQuantumMechanics.Dynamics.Transitions.first_norm_le`

The norm of the first correction grows at most as √t for a bounded
spectral density. Compare the energy integral with the flat density C.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.first_norm_le.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ħ t e C : ℝ} {H₀ V : E →L[ℂ] E}
  {x : E} {W : ℝ → ℝ} (hħ : 0 < ħ) (ht : 0 ≤ t) (hH : IsSelfAdjoint H₀) (hx : H₀ x = ↑e • x)
  (hw : PhyslibQuantumMechanics.Dynamics.Transitions.HasDensity ħ H₀ (V x) W)
  (hi : MeasureTheory.Integrable W MeasureTheory.volume) (hm : Measurable W)
  (hb : ∀ (E : ℝ), |W E| ≤ C) :
  ‖PhyslibQuantumMechanics.Dynamics.Dyson.term ħ
        (PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V) x 1 t‖ ≤
    √(2 * Real.pi / ħ * C) * √t
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `ht : 0 ≤ t`
- `hH : IsSelfAdjoint H₀`
- `hx : H₀ x = ↑e • x`
- `hw : PhyslibQuantumMechanics.Dynamics.Transitions.HasDensity ħ H₀ (V x) W`
- `hi : MeasureTheory.Integrable W MeasureTheory.volume`
- `hm : Measurable W`
- `hb : ∀ (E : ℝ), |W E| ≤ C`

### `PhyslibQuantumMechanics.Dynamics.Transitions.departure`

Exact probability to leave the initial state x, for a unit vector x.

```lean
def PhyslibQuantumMechanics.Dynamics.Transitions.departure.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (ħ : ℝ) (H₀ V : E →L[ℂ] E) (x : E) (g t : ℝ) : ℝ
```

Definition:

```lean
def departure (ħ : ℝ) (H₀ V : E →L[ℂ] E) (x : E) (g t : ℝ) : ℝ :=
  1 - ‖⟪x, evol ħ (H₀ + g • V) t x⟫_ℂ‖ ^ 2
```

### `PhyslibQuantumMechanics.Dynamics.Transitions.scaled_error_le`

A finite-time estimate on the square roots of the scaled probabilities.
The factor g t controls the error in the joint limit.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.scaled_error_le.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ħ t g e C : ℝ}
  {H₀ V : E →L[ℂ] E} {x : E} {W : ℝ → ℝ} (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
  (hx : H₀ x = ↑e • x) (nx : ‖x‖ = 1) (hz : inner ℂ x (V x) = 0)
  (hw : PhyslibQuantumMechanics.Dynamics.Transitions.HasDensity ħ H₀ (V x) W)
  (hi : MeasureTheory.Integrable W MeasureTheory.volume) (hm : Measurable W)
  (hb : ∀ (E : ℝ), |W E| ≤ C) (ht : 0 < t) (hg : 0 < g) :
  |√(PhyslibQuantumMechanics.Dynamics.Transitions.departure ħ H₀ V x g t / (g ^ 2 * t)) -
        √(PhyslibQuantumMechanics.Dynamics.Transitions.firstRate ħ e W t)| ≤
    ‖V‖ / ħ * √(2 * Real.pi / ħ * C) * (g * t)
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

### `PhyslibQuantumMechanics.Dynamics.Transitions.goldenRule_exact`

**Fermi's golden rule for the exact departure probability.** For a positive
coupling g(t) with g(t) t → 0, divide the probability after time t by
g(t)² t. The limit is 2π times the spectral density at the initial energy
divided by ħ. In each evolution the coupling is constant.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.goldenRule_exact.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ħ e C : ℝ} {H₀ V : E →L[ℂ] E}
  {x : E} {W : ℝ → ℝ} (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
  (hx : H₀ x = ↑e • x) (nx : ‖x‖ = 1) (hz : inner ℂ x (V x) = 0)
  (hw : PhyslibQuantumMechanics.Dynamics.Transitions.HasDensity ħ H₀ (V x) W)
  (hi : MeasureTheory.Integrable W MeasureTheory.volume) (hm : Measurable W)
  (hb : ∀ (E : ℝ), |W E| ≤ C) (hc : ContinuousAt W e) (hp : 0 ≤ W e) {coupling : ℝ → ℝ}
  (hg : ∀ᶠ (t : ℝ) in Filter.atTop, 0 < coupling t)
  (hs : Filter.Tendsto (fun t => coupling t * t) Filter.atTop (nhds 0)) :
  Filter.Tendsto
    (fun t =>
      PhyslibQuantumMechanics.Dynamics.Transitions.departure ħ H₀ V x (coupling t) t /
        (coupling t ^ 2 * t))
    Filter.atTop (nhds (2 * Real.pi / ħ * W e))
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
- `hc : ContinuousAt W e`
- `hp : 0 ≤ W e`
- `hg : ∀ᶠ (t : ℝ) in Filter.atTop, 0 < coupling t`
- `hs : Filter.Tendsto (fun t => coupling t * t) Filter.atTop (nhds 0)`
