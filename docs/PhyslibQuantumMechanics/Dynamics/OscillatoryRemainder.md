# Cancellation in the first Dyson correction

Module `PhyslibQuantumMechanics.Dynamics.OscillatoryRemainder`, source [`PhyslibQuantumMechanics/Dynamics/OscillatoryRemainder.lean`](../../../PhyslibQuantumMechanics/Dynamics/OscillatoryRemainder.lean).

## Overview

Suppose a constant perturbation V sends a free eigenstate x to a finite
sum of free eigenvectors wⱼ. In the interaction picture each term oscillates
at the frequency given by its energy difference Δⱼ from x divided by ħ.
The first Dyson correction integrates these phases before the perturbation
acts again. At nonzero gap the integrated coefficient has norm bounded
by both t/ħ and 2/|Δⱼ|. At resonance the time bound remains valid.

Using the first correction as part of a trial state, we bound the error
by the integral of the residual. Its estimate involves the individual
norms ‖Vwⱼ‖, allowing for different strengths of coupling in each mode.
Integrating the time bound gives the weight t/(2ħ) after averaging
over the observation interval. At a nonzero gap one can use the smaller
of this weight and the inverse-gap bound.

## Key results

* `phaseBound` gives an envelope valid throughout the observation interval.
* `integral_phaseBound_le` bounds its average by its value at the midpoint.
* `firstTerm_modes` resolves the first Dyson correction into free eigenvectors.
* `interaction_error_modes_le` bounds the error by a weighted sum over modes.
* `transition_error_modes_le` bounds the error in the squared sinc formula.

## Hypotheses

Take bounded self-adjoint H₀ and V on a complex Hilbert space, positive ħ
and nonnegative observation time. The initial state and the summands of Vx
satisfy the free eigenvalue equations with real energies. The summands
can be zero, need not be orthogonal and may have repeated energies.
The transition estimate takes an orthogonal unit final eigenstate. The
usual probability interpretation assumes a unit initial state.

### `PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound`

Uniform bound up to time t on the coefficient of a mode of gap Δ.
The value at zero gap includes the full resonant growth.

```lean
def PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound (ħ t Δ : ℝ) : ℝ
```

Definition:

```lean
def phaseBound (ħ t Δ : ℝ) : ℝ :=
  if Δ = 0 then t / ħ else min (t / ħ) (2 / |Δ|)
```

### `PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound_zero`

At resonance the phase is constant.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound_zero (ħ t : ℝ) :
  PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t 0 = t / ħ
```

### `PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound_le_time`

The time bound applies at all gaps.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound_le_time (ħ t Δ : ℝ) :
  PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t Δ ≤ t / ħ
```

### `PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound_le_gap`

The inverse gap gives a time-independent bound away from resonance.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound_le_gap (ħ t : ℝ) {Δ : ℝ} (hΔ : Δ ≠ 0) :
  PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t Δ ≤ 2 / |Δ|
```

Hypotheses:

- `hΔ : Δ ≠ 0`

### `PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound_nonneg`

Both bounds are nonnegative for nonnegative times and positive ħ.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound_nonneg {ħ t : ℝ} (hħ : 0 < ħ) (ht : 0 ≤ t)
  (Δ : ℝ) : 0 ≤ PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t Δ
```

Hypotheses:

- `hħ : 0 < ħ`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Dynamics.Transitions.continuous_phaseBound`

For a fixed gap the envelope varies continuously in time.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.continuous_phaseBound (ħ Δ : ℝ) :
  Continuous fun s => PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ s Δ
```

### `PhyslibQuantumMechanics.Dynamics.Transitions.integral_phaseBound_le`

**Integrated phase bound.** The mean weight on the interval is at
most the midpoint value. The time bound averages to t/(2ħ) while the
inverse-gap bound stays constant.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.integral_phaseBound_le {t : ℝ} (ħ : ℝ) (ht : 0 ≤ t)
  (Δ : ℝ) :
  ∫ (s : ℝ) in 0..t, PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ s Δ ≤
    t * PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ (t / 2) Δ
```

Hypotheses:

- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Dynamics.Transitions.phaseIntegral`

The scalar multiplying a free eigenvector of energy gap Δ in the
first Dyson correction, including the factor −i/ħ from the generator.

```lean
def PhyslibQuantumMechanics.Dynamics.Transitions.phaseIntegral (ħ t Δ : ℝ) : ℂ
```

Definition:

```lean
def phaseIntegral (ħ t Δ : ℝ) : ℂ :=
  -(I / ħ) * ∫ u in (0 : ℝ)..t, Complex.exp (I * ((Δ / ħ : ℝ) : ℂ) * u)
```

### `PhyslibQuantumMechanics.Dynamics.Transitions.norm_phaseIntegral`

The absolute sinc envelope of the integrated phase.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.norm_phaseIntegral {ħ t : ℝ} (hħ : 0 < ħ) (ht : 0 ≤ t)
  (Δ : ℝ) :
  ‖PhyslibQuantumMechanics.Dynamics.Transitions.phaseIntegral ħ t Δ‖ =
    t / ħ * |Real.sinc (Δ * t / (2 * ħ))|
```

Hypotheses:

- `hħ : 0 < ħ`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Dynamics.Transitions.norm_phaseIntegral_le`

**Uniform cancellation at nonzero gap.** The estimate holds at every
intermediate time s, including zero, and also covers a vanishing gap.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.norm_phaseIntegral_le {ħ t s : ℝ} (hħ : 0 < ħ)
  (hs : s ∈ Set.Icc 0 t) (Δ : ℝ) :
  ‖PhyslibQuantumMechanics.Dynamics.Transitions.phaseIntegral ħ s Δ‖ ≤
    PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t Δ
```

Hypotheses:

- `hħ : 0 < ħ`
- `hs : s ∈ Set.Icc 0 t`

### `PhyslibQuantumMechanics.Dynamics.Transitions.firstTerm_modes`

**First correction resolved by energy gap.** Decomposing Vx into
free eigenvectors yields one integrated phase for each summand.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.firstTerm_modes.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {H₀ V : E →L[ℂ] E} {x : E}
  {e : ℝ} {ι : Type u_2} [Fintype ι] {w : ι → E} {energy : ι → ℝ} (hx : H₀ x = ↑e • x)
  (hw : ∀ (j : ι), H₀ (w j) = ↑(energy j) • w j) (hsum : V x = ∑ j, w j) (ħ t : ℝ) :
  PhyslibQuantumMechanics.Dynamics.Dyson.term ħ (PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V)
      x 1 t =
    ∑ j, PhyslibQuantumMechanics.Dynamics.Transitions.phaseIntegral ħ t (energy j - e) • w j
```

Hypotheses:

- `[CompleteSpace E]`
- `hx : H₀ x = ↑e • x`
- `hw : ∀ (j : ι), H₀ (w j) = ↑(energy j) • w j`
- `hsum : V x = ∑ j, w j`

### `PhyslibQuantumMechanics.Dynamics.Transitions.firstTerm_residual_le`

**Second application of the perturbation.** At any intermediate
time the bound retains the oscillatory cancellation in each mode before
estimating the norm of V applied to it.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.firstTerm_residual_le.{u_1, u_2} {ħ t s : ℝ}
  {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {H₀ V : E →L[ℂ] E}
  {x : E} {e : ℝ} {ι : Type u_2} [Fintype ι] {w : ι → E} {energy : ι → ℝ} (hħ : 0 < ħ)
  (hH : IsSelfAdjoint H₀) (hx : H₀ x = ↑e • x) (hw : ∀ (j : ι), H₀ (w j) = ↑(energy j) • w j)
  (hsum : V x = ∑ j, w j) (hs : s ∈ Set.Icc 0 t) :
  ‖(PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V s)
        (PhyslibQuantumMechanics.Dynamics.Dyson.term ħ
          (PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V) x 1 s)‖ ≤
    ∑ j, PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t (energy j - e) * ‖V (w j)‖
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `hH : IsSelfAdjoint H₀`
- `hx : H₀ x = ↑e • x`
- `hw : ∀ (j : ι), H₀ (w j) = ↑(energy j) • w j`
- `hsum : V x = ∑ j, w j`
- `hs : s ∈ Set.Icc 0 t`

### `PhyslibQuantumMechanics.Dynamics.Transitions.interaction_error_modes_le`

**Dyson remainder with energy gaps.** For any finite decomposition
of Vx into free eigenvectors, the error after the first correction is
bounded by t/ħ times a sum of norms weighted by the mean phase bounds.
Each nonzero gap Δ permits a weight at most 2/|Δ|, independently of
time. A resonant term uses the weight t/(2ħ).

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.interaction_error_modes_le.{u_1, u_2} {ħ t : ℝ}
  {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {H₀ V : E →L[ℂ] E}
  {x : E} {e : ℝ} {ι : Type u_2} [Fintype ι] {w : ι → E} {energy : ι → ℝ} (hħ : 0 < ħ)
  (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (hx : H₀ x = ↑e • x)
  (hw : ∀ (j : ι), H₀ (w j) = ↑(energy j) • w j) (hsum : V x = ∑ j, w j) (ht : 0 ≤ t) :
  ‖PhyslibQuantumMechanics.Dynamics.Transitions.interaction ħ H₀ V x t -
        (x +
          PhyslibQuantumMechanics.Dynamics.Dyson.term ħ
            (PhyslibQuantumMechanics.Dynamics.heisenberg ħ H₀ V) x 1 t)‖ ≤
    t / ħ *
      ∑ j,
        PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ (t / 2) (energy j - e) * ‖V (w j)‖
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `hH : IsSelfAdjoint H₀`
- `hV : IsSelfAdjoint V`
- `hx : H₀ x = ↑e • x`
- `hw : ∀ (j : ι), H₀ (w j) = ↑(energy j) • w j`
- `hsum : V x = ∑ j, w j`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Dynamics.Transitions.transition_error_modes_le`

**Transition error with energy gaps.** The squared sinc line shape
uses the energy difference of the chosen final and initial states. The
remainder estimate uses the gaps of all the summands of Vx.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.transition_error_modes_le.{u_1, u_2} {ħ t : ℝ}
  {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {H₀ V : E →L[ℂ] E}
  {x : E} {e : ℝ} {ι : Type u_2} [Fintype ι] {w : ι → E} {energy : ι → ℝ} {y : E} {e' : ℝ}
  (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (hx : H₀ x = ↑e • x)
  (hy : H₀ y = ↑e' • y) (ny : ‖y‖ = 1) (horth : inner ℂ y x = 0)
  (hw : ∀ (j : ι), H₀ (w j) = ↑(energy j) • w j) (hsum : V x = ∑ j, w j) (ht : 0 ≤ t) :
  have P₁ :=
    PhyslibQuantumMechanics.Dynamics.Transitions.firstProbability ħ t (e' - e)
      (‖inner ℂ y (V x)‖ ^ 2);
  have «δ» :=
    t / ħ *
      ∑ j,
        PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ (t / 2) (energy j - e) *
          ‖V (w j)‖;
  |‖inner ℂ y ((PhyslibQuantumMechanics.Dynamics.evol ħ (H₀ + V) t) x)‖ ^ 2 - P₁| ≤
    «δ» * (2 * √P₁ + «δ»)
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `hH : IsSelfAdjoint H₀`
- `hV : IsSelfAdjoint V`
- `hx : H₀ x = ↑e • x`
- `hy : H₀ y = ↑e' • y`
- `ny : ‖y‖ = 1`
- `horth : inner ℂ y x = 0`
- `hw : ∀ (j : ι), H₀ (w j) = ↑(energy j) • w j`
- `hsum : V x = ∑ j, w j`
- `ht : 0 ≤ t`
