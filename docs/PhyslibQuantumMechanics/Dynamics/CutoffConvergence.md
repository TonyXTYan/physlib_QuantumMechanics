# Choosing a momentum cutoff before the pulse

Module `PhyslibQuantumMechanics.Dynamics.CutoffConvergence`, source [`PhyslibQuantumMechanics/Dynamics/CutoffConvergence.lean`](../../../PhyslibQuantumMechanics/Dynamics/CutoffConvergence.lean).

## Overview

To reach the first omitted rung from a start with `d` empty rungs at each end,
the drive must take at least `d + 1` steps. Comparing each finite ladder with
the next smaller one gives one integration per step. This bounds the error
without first computing the finite solution.

## Key results

* `norm_sub_cutoff_le_factorial` bounds the state error by
  `(|Ω| t / 2)^(d + 1) / (d + 1)!` times the initial norm.
* `tendsto_cutoff` gives norm convergence as both ends recede.
* `mirror_cutoff` gives an error of at most `5 × 10⁻⁷` for a normalised start on
  rungs zero and one, a square pulse of area at most `π` and 24 retained rungs.

## Hypotheses

The drive, phase and diagonal frequencies are constant in time. The initial state
is supported in a finite interval of at least two sites. The cutoff is the exact
matrix exponential with the same phase and energy reference as the full ladder.
The estimate concerns truncation alone and needs no detuning or gap assumption.

### `PhyslibQuantumMechanics.Bragg.edgeNorm_le_factorial`

With `d` empty rungs on each side at the start, the two outer amplitudes
together are at most `(|Ω| t / 2)^d / d!` times the initial norm.

```lean
theorem PhyslibQuantumMechanics.Bragg.edgeNorm_le_factorial {ω : ℤ → ℝ} {Ω φ t : ℝ} {l u : ℤ}
  {a : ℝ → PhyslibQuantumMechanics.Bragg.CutoffState l u} (d : ℕ) (h : l + ↑d < u - ↑d)
  (ha : PhyslibQuantumMechanics.Bragg.IsCutoffSolution ω Ω φ a)
  (hi : ∀ n ∉ Set.Icc (l + ↑d) (u - ↑d), ↑(PhyslibQuantumMechanics.Bragg.cutoffEmbed (a 0)) n = 0)
  (ht : 0 ≤ t) :
  PhyslibQuantumMechanics.Bragg.edgeNorm (a t) ≤
    (|Ω| / 2 * t) ^ d / ↑d.factorial * ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed (a 0)‖
```

Hypotheses:

- `h : l + ↑d < u - ↑d`
- `ha : PhyslibQuantumMechanics.Bragg.IsCutoffSolution ω Ω φ a`
- `hi : ∀ n ∉ Set.Icc (l + ↑d) (u - ↑d), ↑(PhyslibQuantumMechanics.Bragg.cutoffEmbed (a 0)) n = 0`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Bragg.norm_sub_cutoff_le_factorial`

The first omitted momentum is at least `d + 1` steps away. This bound
applies before computing the edge amplitudes of the finite solution.

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_sub_cutoff_le_factorial {ω : ℤ → ℝ} {Ω φ t : ℝ} {l u : ℤ}
  {a : ℝ → PhyslibQuantumMechanics.Bragg.CutoffState l u}
  {ψ : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder} (d : ℕ) (h : l + ↑d < u - ↑d)
  (hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ)
  (ha : PhyslibQuantumMechanics.Bragg.IsCutoffSolution ω Ω φ a)
  (hi : ψ 0 = PhyslibQuantumMechanics.Bragg.cutoffEmbed (a 0))
  (hs : ∀ n ∉ Set.Icc (l + ↑d) (u - ↑d), ↑(ψ 0) n = 0) (ht : 0 ≤ t) :
  ‖ψ t - PhyslibQuantumMechanics.Bragg.cutoffEmbed (a t)‖ ≤
    (|Ω| / 2 * t) ^ (d + 1) / ↑(d + 1).factorial * ‖ψ 0‖
```

Hypotheses:

- `h : l + ↑d < u - ↑d`
- `hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ`
- `ha : PhyslibQuantumMechanics.Bragg.IsCutoffSolution ω Ω φ a`
- `hi : ψ 0 = PhyslibQuantumMechanics.Bragg.cutoffEmbed (a 0)`
- `hs : ∀ n ∉ Set.Icc (l + ↑d) (u - ↑d), ↑(ψ 0) n = 0`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Bragg.tendsto_cutoff`

For every finite start, enlarging the retained interval at both ends gives
convergence in the full ladder norm at every nonnegative time.

```lean
theorem PhyslibQuantumMechanics.Bragg.tendsto_cutoff {ω : ℤ → ℝ} {Ω φ t : ℝ} {l u : ℤ}
  {ψ : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder} (h : l < u)
  (hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ)
  (hs : ∀ n ∉ Set.Icc l u, ↑(ψ 0) n = 0)
  {b : (d : ℕ) → ℝ → PhyslibQuantumMechanics.Bragg.CutoffState (l - ↑d) (u + ↑d)}
  (hb : ∀ (d : ℕ), PhyslibQuantumMechanics.Bragg.IsCutoffSolution ω Ω φ (b d))
  (hi : ∀ (d : ℕ), ψ 0 = PhyslibQuantumMechanics.Bragg.cutoffEmbed (b d 0)) (ht : 0 ≤ t) :
  Filter.Tendsto (fun d => PhyslibQuantumMechanics.Bragg.cutoffEmbed (b d t)) Filter.atTop
    (nhds (ψ t))
```

Hypotheses:

- `h : l < u`
- `hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ`
- `hs : ∀ n ∉ Set.Icc l u, ↑(ψ 0) n = 0`
- `hb : ∀ (d : ℕ), PhyslibQuantumMechanics.Bragg.IsCutoffSolution ω Ω φ (b d)`
- `hi : ∀ (d : ℕ), ψ 0 = PhyslibQuantumMechanics.Bragg.cutoffEmbed (b d 0)`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Bragg.mirror_cutoff`

For a square mirror pulse of area at most `π`, the exact matrix exponential
on rungs `-11, …, 12` has state error at most five parts in ten million.

```lean
theorem PhyslibQuantumMechanics.Bragg.mirror_cutoff {ω : ℤ → ℝ} {Ω φ t : ℝ}
  {ψ : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder}
  (hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ)
  (hs : ∀ n ∉ Set.Icc 0 1, ↑(ψ 0) n = 0) (hn : ‖ψ 0‖ = 1) (ht : 0 ≤ t) (hπ : |Ω| * t ≤ Real.pi) :
  ‖ψ t -
        PhyslibQuantumMechanics.Bragg.cutoffEmbed
          ((PhyslibQuantumMechanics.Dynamics.evol 1
              (PhyslibQuantumMechanics.Bragg.cutoffHamiltonian ω Ω φ) t)
            fun i => ↑(ψ 0) ↑i)‖ ≤
    1 / 2000000
```

Hypotheses:

- `hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ`
- `hs : ∀ n ∉ Set.Icc 0 1, ↑(ψ 0) n = 0`
- `hn : ‖ψ 0‖ = 1`
- `ht : 0 ≤ t`
- `hπ : |Ω| * t ≤ Real.pi`
