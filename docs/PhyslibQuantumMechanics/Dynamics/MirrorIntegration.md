# Time integration of a square Bragg mirror pulse

Module `PhyslibQuantumMechanics.Dynamics.MirrorIntegration`, source [`PhyslibQuantumMechanics/Dynamics/MirrorIntegration.lean`](../../../PhyslibQuantumMechanics/Dynamics/MirrorIntegration.lean).

## Overview

Use units in which the shifted frequency at rung `n` is `4 n (n - 1)`. The drive is
`Ω = 2/5` and the duration is `5π/2`. Take 4096 equal steps using a rational
approximation to the duration. After each degree-24 Taylor polynomial, round the
real and imaginary parts down to multiples of `2⁻⁴⁸`. Only 32 rungs are retained.

## Key results

* `norm_sub_steps_le_of_budget` bounds the accumulated error without requiring a
  separate bound on the intermediate states.
* `mirror_time_error` bounds the distance to the exact finite evolution by `2 × 10⁻¹⁰`,
  including the error in the duration.
* `mirror_endpoint_error` encloses the time integration error of an independently computed endpoint.
* `mirror_integration` includes the cutoff error as well. The state is within
  `3 × 10⁻¹⁰` of the infinite ladder in the same frame.

## Hypotheses

The initial state is normalised and supported on rungs zero and one. The drive has
constant phase. The rounded algorithm evaluates each polynomial exactly before
rounding once. For a different implementation it suffices to bound the Euclidean
discrepancy at each step from the specified polynomial by `3 × 10⁻¹⁴`.

### `PhyslibQuantumMechanics.Bragg.norm_sub_steps_le_of_budget`

If the accumulated error budget for inputs of norm at most two is at most one,
all intermediate inputs stay in that ball for a normalised initial state.

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_sub_steps_le_of_budget {l u : ℤ} {ω : ℤ → ℝ} {Ω φ h K «δ» : ℝ}
  {p N : ℕ} {y : ℕ → PhyslibQuantumMechanics.Bragg.CutoffState l u} (hK₀ : 0 ≤ K)
  (hK :
    ∀ (x : PhyslibQuantumMechanics.Bragg.CutoffState l u),
      ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed
            ((PhyslibQuantumMechanics.Dynamics.gen 1
                (PhyslibQuantumMechanics.Bragg.cutoffHamiltonian ω Ω φ))
              x)‖ ≤
        K * ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed x‖)
  (hh : 0 ≤ h) (hδ : 0 ≤ «δ») (hn : ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed (y 0)‖ = 1)
  (hstep :
    ∀ n < N,
      ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed
            (y (n + 1) - PhyslibQuantumMechanics.Bragg.ladderTaylor ω Ω φ p h (y n))‖ ≤
        «δ»)
  (hb : ↑N * ((h * K) ^ (p + 1) / ↑(p + 1).factorial * 2 + «δ») ≤ 1) :
  ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed
          ((PhyslibQuantumMechanics.Dynamics.evol 1
              (PhyslibQuantumMechanics.Bragg.cutoffHamiltonian ω Ω φ) (↑N * h))
            (y 0)) -
        PhyslibQuantumMechanics.Bragg.cutoffEmbed (y N)‖ ≤
    ↑N * ((h * K) ^ (p + 1) / ↑(p + 1).factorial * 2 + «δ»)
```

Hypotheses:

- `hK₀ : 0 ≤ K`
- `hK : ∀ (x : PhyslibQuantumMechanics.Bragg.CutoffState l u), ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed ((PhyslibQuantumMechanics.Dynamics.gen 1 (PhyslibQuantumMechanics.Bragg.cutoffHamiltonian ω Ω φ)) x)‖ ≤ K * ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed x‖`
- `hh : 0 ≤ h`
- `hδ : 0 ≤ «δ»`
- `hn : ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed (y 0)‖ = 1`
- `hstep : ∀ n < N, ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed (y (n + 1) - PhyslibQuantumMechanics.Bragg.ladderTaylor ω Ω φ p h (y n))‖ ≤ «δ»`
- `hb : ↑N * ((h * K) ^ (p + 1) / ↑(p + 1).factorial * 2 + «δ») ≤ 1`

### `PhyslibQuantumMechanics.Bragg.mirrorFreq`

Shifted kinetic frequencies in recoil units on resonance.

```lean
def PhyslibQuantumMechanics.Bragg.mirrorFreq (n : ℤ) : ℝ
```

Definition:

```lean
noncomputable def mirrorFreq (n : ℤ) : ℝ := 4 * n * ((n : ℝ) - 1)
```

### `PhyslibQuantumMechanics.Bragg.mirrorStep`

The duration of one step, with π rounded down to twenty decimal places.

```lean
def PhyslibQuantumMechanics.Bragg.mirrorStep : ℝ
```

Definition:

```lean
noncomputable def mirrorStep : ℝ := 5 * 3.14159265358979323846 / (2 * 4096)
```

### `PhyslibQuantumMechanics.Bragg.mirror_time_error`

Compare a sequence of steps with the exact finite evolution at the exact mirror time.
Each step may deviate from the degree-24 polynomial by up to `3 × 10⁻¹⁴` in Euclidean norm.

```lean
theorem PhyslibQuantumMechanics.Bragg.mirror_time_error {l u : ℤ} {φ : ℝ}
  {y : ℕ → PhyslibQuantumMechanics.Bragg.CutoffState l u} (hl : -15 ≤ l) (hu : u ≤ 16)
  (hn : ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed (y 0)‖ = 1)
  (hs :
    ∀ n < 4096,
      ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed
            (y (n + 1) -
              PhyslibQuantumMechanics.Bragg.ladderTaylor PhyslibQuantumMechanics.Bragg.mirrorFreq
                (2 / 5) φ 24 PhyslibQuantumMechanics.Bragg.mirrorStep (y n))‖ ≤
        3 / 10 ^ 14) :
  ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed
          ((PhyslibQuantumMechanics.Dynamics.evol 1
              (PhyslibQuantumMechanics.Bragg.cutoffHamiltonian
                PhyslibQuantumMechanics.Bragg.mirrorFreq (2 / 5) φ)
              (5 * Real.pi / 2))
            (y 0)) -
        PhyslibQuantumMechanics.Bragg.cutoffEmbed (y 4096)‖ ≤
    2 / 10 ^ 10
```

Hypotheses:

- `hl : -15 ≤ l`
- `hu : u ≤ 16`
- `hn : ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed (y 0)‖ = 1`
- `hs : ∀ n < 4096, ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed (y (n + 1) - PhyslibQuantumMechanics.Bragg.ladderTaylor PhyslibQuantumMechanics.Bragg.mirrorFreq (2 / 5) φ 24 PhyslibQuantumMechanics.Bragg.mirrorStep (y n))‖ ≤ 3 / 10 ^ 14`

### `PhyslibQuantumMechanics.Bragg.mirror_endpoint_error`

On a fixed interval the rounded reference gives an enclosure for the
error of any other endpoint `z`. Both states must use the same energy reference.

```lean
theorem PhyslibQuantumMechanics.Bragg.mirror_endpoint_error {l u : ℤ} (φ : ℝ)
  (x : PhyslibQuantumMechanics.Bragg.CutoffState l u) (z : ↥PhyslibQuantumMechanics.Bragg.Ladder)
  (hl : -15 ≤ l) (hu : u ≤ 16) (hn : ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed x‖ = 1) :
  |‖z -
            PhyslibQuantumMechanics.Bragg.cutoffEmbed
              ((PhyslibQuantumMechanics.Dynamics.evol 1
                  (PhyslibQuantumMechanics.Bragg.cutoffHamiltonian
                    PhyslibQuantumMechanics.Bragg.mirrorFreq (2 / 5) φ)
                  (5 * Real.pi / 2))
                x)‖ -
        ‖z -
            PhyslibQuantumMechanics.Bragg.cutoffEmbed
              (PhyslibQuantumMechanics.Bragg.roundedLadderIterate
                PhyslibQuantumMechanics.Bragg.mirrorFreq (2 / 5) φ 24
                PhyslibQuantumMechanics.Bragg.mirrorStep x 4096)‖| ≤
    2 / 10 ^ 10
```

Hypotheses:

- `hl : -15 ≤ l`
- `hu : u ≤ 16`
- `hn : ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed x‖ = 1`

### `PhyslibQuantumMechanics.Bragg.mirrorReadout`

The approximation after the entire mirror pulse, with 48 fractional bits
after each completed step and the same phase convention as the exact ladder.

```lean
def PhyslibQuantumMechanics.Bragg.mirrorReadout (φ : ℝ) (x : ↥PhyslibQuantumMechanics.Bragg.Ladder) :
  ↥PhyslibQuantumMechanics.Bragg.Ladder
```

Definition:

```lean
noncomputable def mirrorReadout (φ : ℝ) (x : Ladder) : Ladder :=
  cutoffEmbed (roundedLadderIterate (l := -15) (u := 16) mirrorFreq (2 / 5) φ 24
    mirrorStep (fun i => x i.val) 4096)
```

### `PhyslibQuantumMechanics.Bragg.mirror_integration`

**Total state error**, including the neglected rungs, polynomial approximation,
rational duration and fixed-point rounding at the end of each time step.

```lean
theorem PhyslibQuantumMechanics.Bragg.mirror_integration {φ : ℝ}
  {ψ : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder}
  (hψ :
    PhyslibQuantumMechanics.Bragg.IsLadderSolution PhyslibQuantumMechanics.Bragg.mirrorFreq (2 / 5)
      φ ψ)
  (hs : ∀ n ∉ Set.Icc 0 1, ↑(ψ 0) n = 0) (hn : ‖ψ 0‖ = 1) :
  ‖ψ (5 * Real.pi / 2) - PhyslibQuantumMechanics.Bragg.mirrorReadout φ (ψ 0)‖ ≤ 3 / 10 ^ 10
```

Hypotheses:

- `hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution PhyslibQuantumMechanics.Bragg.mirrorFreq (2 / 5) φ ψ`
- `hs : ∀ n ∉ Set.Icc 0 1, ↑(ψ 0) n = 0`
- `hn : ‖ψ 0‖ = 1`

### `PhyslibQuantumMechanics.Bragg.exists_mirror_integration`

The initial plane wave on rung zero has an exact strong evolution with
the stated error guarantee for the rounded algorithm.

```lean
theorem PhyslibQuantumMechanics.Bragg.exists_mirror_integration (φ : ℝ) :
  ∃ ψ,
    PhyslibQuantumMechanics.Bragg.IsLadderSolution PhyslibQuantumMechanics.Bragg.mirrorFreq (2 / 5)
        φ ψ ∧
      ψ 0 = lp.single 2 0 1 ∧
        ‖ψ (5 * Real.pi / 2) - PhyslibQuantumMechanics.Bragg.mirrorReadout φ (ψ 0)‖ ≤ 3 / 10 ^ 10
```
