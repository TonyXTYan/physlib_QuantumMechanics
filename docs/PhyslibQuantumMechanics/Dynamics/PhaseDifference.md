# Differences of integrated phases

Module `PhyslibQuantumMechanics.Dynamics.PhaseDifference`, source [`PhyslibQuantumMechanics/Dynamics/PhaseDifference.lean`](../../../PhyslibQuantumMechanics/Dynamics/PhaseDifference.lean).

## Overview

In a transition through an intermediate mode, the outer time integral
compares the free and perturbed energies. Write φ(x) for the integral
of the phase at gap −x, including the factor −i/ħ. Multiplication by
x gives the phase at the endpoint minus one. Subtracting two such
identities exposes the oscillation at the difference of the gaps.

The resulting bound on φ(y) − φ(x) has an explicit factor |y − x|.
The other factors account for the three gaps y, x and y − x. Each
can be bounded by time divided by ħ, even at exact resonance.

## Key results

* `mul_phaseIntegral_neg` gives the endpoint identity without dividing
  by the energy gap.
* `norm_phaseIntegral_sub_le_half` bounds the difference using the
  three phase bounds, with a factor of one half.

## Hypotheses

Both gaps are real. The estimate takes positive ħ and nonnegative time.
It includes repeated gaps and gaps of either sign.

### `PhyslibQuantumMechanics.Dynamics.Transitions.mul_phaseIntegral_neg`

Multiplying an integrated return phase by the gap gives the change
in phase over the observation interval. This holds at zero gap too.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.mul_phaseIntegral_neg (ħ t Δ : ℝ) :
  ↑Δ * PhyslibQuantumMechanics.Dynamics.Transitions.phaseIntegral ħ t (-Δ) =
    Complex.exp (Complex.I * ↑(-Δ / ħ) * ↑t) - 1
```

### `PhyslibQuantumMechanics.Dynamics.Transitions.norm_phaseIntegral_sub_le_half`

**Bound for the divided difference.** The factor |y − x| is kept
on the right so that the estimate still applies when the gaps coincide.
Each phase bound retains the inverse-gap decay away from resonance.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.norm_phaseIntegral_sub_le_half {ħ t : ℝ} (hħ : 0 < ħ)
  (ht : 0 ≤ t) (y x : ℝ) :
  ‖PhyslibQuantumMechanics.Dynamics.Transitions.phaseIntegral ħ t (-y) -
        PhyslibQuantumMechanics.Dynamics.Transitions.phaseIntegral ħ t (-x)‖ ≤
    |y - x| *
        (PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t y *
          (PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t x +
            PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound ħ t (y - x))) /
      2
```

Hypotheses:

- `hħ : 0 < ħ`
- `ht : 0 ≤ t`
