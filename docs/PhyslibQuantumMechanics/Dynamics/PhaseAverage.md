# Phase weights from a rate bound

Module `PhyslibQuantumMechanics.Dynamics.PhaseAverage`, source [`PhyslibQuantumMechanics/Dynamics/PhaseAverage.lean`](../../../PhyslibQuantumMechanics/Dynamics/PhaseAverage.lean).

## Overview

The integrated phase for a transition of energy gap Δ is at most
the smaller of t/ħ and 2/|Δ|. At zero gap use t/ħ. A sum of these
bounds can overestimate the effect of a large group of modes close to
resonance. A bound on their total transition probability as a function
of time limits the number that can remain close.

For each gap the squared sinc stays at least 1/4 up to a time
proportional to its phase weight. Integrate the leading probability
divided by the square of time from r to t. The part before r costs
at most a constant times r per mode. If the sum of probabilities grows
at most linearly between r and t, the remaining cost is at most a
constant times log(t/r).

A complementary lower estimate uses the real part of the integrated
phase. For positive gaps the sign of this projection is fixed. The
projected contributions of many such modes can therefore add even
when their imaginary parts cancel.

## Key results

* `phaseBound_le_integral` recovers a phase weight from the line shape.
* `sum_phaseBound_le_of_rate` gives the logarithmic bound for a finite family.
* `neg_re_phaseIntegral_neg` computes the projection for a nonzero gap.
* `integral_neg_re_phaseIntegral_neg_ge` gives a lower bound for a positive gap.
* `integral_norm_sum_phaseIntegral_ge` includes all modes in the coherent sum,
  allowing a set of exceptional gaps of either sign.

## Hypotheses

Take ħ positive and real energy gaps. The rate bound uses unit squared
matrix elements for a finite family and is assumed throughout a time
interval with 0 < r ≤ t. The projection uses the phase at the negative
of the gap, as in free propagation back to the interaction. Its lower
estimate takes Δ positive with tΔ ≥ 2ħ.

### `PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound_le_integral`

**A phase weight controlled by squared amplitudes.** The estimate
includes resonance. The interval before the first sampled time r is
paid for by the term 2r/ħ.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound_le_integral {ħ t r : ℝ} (hħ : 0 < ħ)
  (hr : 0 < r) (hrt : r ≤ t) (Δ : ℝ) :
  PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t Δ ≤
    2 * r / ħ +
      8 * ħ *
        ∫ (s : ℝ) in r..t,
          PhyslibQuantumMechanics.Dynamics.Transitions.firstProbability ħ s Δ 1 / s ^ 2
```

Hypotheses:

- `hħ : 0 < ħ`
- `hr : 0 < r`
- `hrt : r ≤ t`

### `PhyslibQuantumMechanics.Dynamics.Transitions.sum_phaseBound_le_of_rate`

**A sum of phase weights from a rate bound.** If the sum of
leading probabilities with unit matrix element is at most M times
the observation time throughout [r,t], the cost beyond time r is
at most 8ħM log(t/r). No separation of the gaps is assumed.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.sum_phaseBound_le_of_rate.{u_1} {ħ t r : ℝ}
  {ι : Type u_1} (A : Finset ι) (gap : ι → ℝ) (hħ : 0 < ħ) (hr : 0 < r) (hrt : r ≤ t) {M : ℝ}
  (hM :
    ∀ s ∈ Set.Icc r t,
      ∑ j ∈ A, PhyslibQuantumMechanics.Dynamics.Transitions.firstProbability ħ s (gap j) 1 ≤
        M * s) :
  ∑ j ∈ A, PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t (gap j) ≤
    ↑A.card * (2 * r / ħ) + 8 * ħ * (M * Real.log (t / r))
```

Hypotheses:

- `hħ : 0 < ħ`
- `hr : 0 < r`
- `hrt : r ≤ t`
- `hM : ∀ s ∈ Set.Icc r t, ∑ j ∈ A, PhyslibQuantumMechanics.Dynamics.Transitions.firstProbability ħ s (gap j) 1 ≤ M * s`

### `PhyslibQuantumMechanics.Dynamics.Transitions.neg_re_phaseIntegral_neg`

**Real projection of the return phase.** For a positive excitation
energy Δ the negative real part is nonnegative at every time.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.neg_re_phaseIntegral_neg {ħ Δ : ℝ} (hħ : 0 < ħ) (t : ℝ)
  (hΔ : Δ ≠ 0) :
  -(PhyslibQuantumMechanics.Dynamics.Transitions.phaseIntegral ħ t (-Δ)).re =
    (1 - Real.cos (Δ / ħ * t)) / Δ
```

Hypotheses:

- `hħ : 0 < ħ`
- `hΔ : Δ ≠ 0`

### `PhyslibQuantumMechanics.Dynamics.Transitions.integral_neg_re_phaseIntegral_neg_ge`

**Projection after time averaging.** Each positive gap with
tΔ ≥ 2ħ contributes at least t/(2Δ) to the integrated projection.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.integral_neg_re_phaseIntegral_neg_ge {ħ t Δ : ℝ}
  (hħ : 0 < ħ) (hΔ : 0 < Δ) (h : 2 * ħ ≤ t * Δ) :
  t / (2 * Δ) ≤
    ∫ (s : ℝ) in 0..t, -(PhyslibQuantumMechanics.Dynamics.Transitions.phaseIntegral ħ s (-Δ)).re
```

Hypotheses:

- `hħ : 0 < ħ`
- `hΔ : 0 < Δ`
- `h : 2 * ħ ≤ t * Δ`

### `PhyslibQuantumMechanics.Dynamics.Transitions.integral_norm_sum_phaseIntegral_ge`

**A group of positive gaps in a coherent sum.** Outside the
exceptional set N all gaps are positive. Each mode in B contributes at
least t/(2Δ) to the integrated projection. The other positive gaps
cannot decrease this projection. The weights on N bound the possible
loss even when its gaps have either sign.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.integral_norm_sum_phaseIntegral_ge.{u_1} {ħ t : ℝ}
  {ι : Type u_1} [DecidableEq ι] {A N B : Finset ι} (gap : ι → ℝ) (hħ : 0 < ħ) (ht : 0 ≤ t)
  (hB : B ⊆ A \ N) (hp : ∀ j ∈ A \ N, 0 < gap j) (hlarge : ∀ j ∈ B, 2 * ħ ≤ t * gap j) :
  ∑ j ∈ B, t / (2 * gap j) ≤
    (∫ (s : ℝ) in 0..t,
        ‖∑ j ∈ A, PhyslibQuantumMechanics.Dynamics.Transitions.phaseIntegral ħ s (-gap j)‖) +
      t * ∑ j ∈ A ∩ N, PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ (t / 2) (gap j)
```

Hypotheses:

- `hħ : 0 < ħ`
- `ht : 0 ≤ t`
- `hB : B ⊆ A \ N`
- `hp : ∀ j ∈ A \ N, 0 < gap j`
- `hlarge : ∀ j ∈ B, 2 * ħ ≤ t * gap j`
