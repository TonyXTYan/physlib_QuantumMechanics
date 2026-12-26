# The size of the finite ladder generator

Module `PhyslibQuantumMechanics.Dynamics.LadderGenerator`, source [`PhyslibQuantumMechanics/Dynamics/LadderGenerator.lean`](../../../PhyslibQuantumMechanics/Dynamics/LadderGenerator.lean).

## Overview

If the retained frequencies have magnitude at most `W`, the generator has Euclidean
operator norm at most `W + |Ω|`. Each of the two shifts costs at most `|Ω|/2`.
All norms here use the zero extension into the infinite ladder.

## Key results

* `norm_cutoff_gen_le` gives the frequency bound used in choosing a time step.
* `norm_sub_cutoff_evol_le` bounds the effect of an error in the pulse duration.

## Hypotheses

All frequencies, the drive and its phase are constant. The frequency bound is
needed only on the retained interval and uses the same energy reference as the pulse.

### `PhyslibQuantumMechanics.Bragg.norm_cutoff_gen_le`

The Euclidean norm of the finite generator is bounded by the largest absolute
diagonal frequency plus the absolute drive strength.

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_cutoff_gen_le {l u : ℤ} {ω : ℤ → ℝ} {W : ℝ} (Ω φ : ℝ)
  (hW : 0 ≤ W) (hw : ∀ n ∈ Set.Icc l u, |ω n| ≤ W)
  (x : PhyslibQuantumMechanics.Bragg.CutoffState l u) :
  ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed
        ((PhyslibQuantumMechanics.Dynamics.gen 1
            (PhyslibQuantumMechanics.Bragg.cutoffHamiltonian ω Ω φ))
          x)‖ ≤
    (W + |Ω|) * ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed x‖
```

Hypotheses:

- `hW : 0 ≤ W`
- `hw : ∀ n ∈ Set.Icc l u, |ω n| ≤ W`

### `PhyslibQuantumMechanics.Bragg.norm_sub_cutoff_evol_le`

An error in the duration costs at most the time error times the generator
bound and the initial norm. This also controls using a rational pulse duration.

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_sub_cutoff_evol_le {l u : ℤ} {ω : ℤ → ℝ} {W : ℝ} (Ω φ : ℝ)
  (hW : 0 ≤ W) (hw : ∀ n ∈ Set.Icc l u, |ω n| ≤ W)
  {a : ℝ → PhyslibQuantumMechanics.Bragg.CutoffState l u}
  (ha : PhyslibQuantumMechanics.Bragg.IsCutoffSolution ω Ω φ a) (s t : ℝ) :
  ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed (a s) -
        PhyslibQuantumMechanics.Bragg.cutoffEmbed (a t)‖ ≤
    (W + |Ω|) * ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed (a 0)‖ * |s - t|
```

Hypotheses:

- `hW : 0 ≤ W`
- `hw : ∀ n ∈ Set.Icc l u, |ω n| ≤ W`
- `ha : PhyslibQuantumMechanics.Bragg.IsCutoffSolution ω Ω φ a`
