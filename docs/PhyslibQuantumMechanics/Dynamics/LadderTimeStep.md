# Taylor time steps for a finite Bragg ladder

Module `PhyslibQuantumMechanics.Dynamics.LadderTimeStep`, source [`PhyslibQuantumMechanics/Dynamics/LadderTimeStep.lean`](../../../PhyslibQuantumMechanics/Dynamics/LadderTimeStep.lean).

## Overview

One step applies the finite generator repeatedly to the input state and adds the
Taylor terms through degree `p`. For `p = 4` this is the classical fourth-order
Runge–Kutta polynomial for a constant linear system. Integrating the remainder
recursively gives the factorial in the error bound. Unitarity of the exact
evolution keeps errors from earlier steps from growing.

## Key results

* `norm_sub_ladderTaylor_le` bounds the local error of one step.
* `norm_sub_ladderTaylor_steps_le` bounds the accumulated error, including a
  possible discrepancy `δ` in each computed step.
* `norm_sub_ladderIterate_le` specialises the bound to exact polynomial steps.

## Hypotheses

The finite generator is constant in time and has Euclidean operator norm at most
`K`. The step size is non-negative. The global estimate assumes a bound `M` on
the norms of the inputs to the steps. Arithmetic in `ladderTaylor` is exact.
A bound on any implementation error must be supplied separately.

### `PhyslibQuantumMechanics.Bragg.ladderTaylor`

The Taylor polynomial through degree `p` applied to the state `x` for one time step.

```lean
def PhyslibQuantumMechanics.Bragg.ladderTaylor {l u : ℤ} (ω : ℤ → ℝ) (Ω φ : ℝ) (p : ℕ) (h : ℝ)
  (x : PhyslibQuantumMechanics.Bragg.CutoffState l u) :
  PhyslibQuantumMechanics.Bragg.CutoffState l u
```

Definition:

```lean
noncomputable def ladderTaylor (ω : ℤ → ℝ) (Ω φ : ℝ) (p : ℕ) (h : ℝ)
    (x : CutoffState l u) : CutoffState l u :=
  ∑ j ∈ Finset.range (p + 1), (h ^ j / (j.factorial : ℝ)) •
    ((gen 1 (cutoffHamiltonian ω Ω φ) ^ j) x)
```

### `PhyslibQuantumMechanics.Bragg.ladderIterate`

The sequence of states after successive polynomial steps of duration `h`.

```lean
def PhyslibQuantumMechanics.Bragg.ladderIterate {l u : ℤ} (ω : ℤ → ℝ) (Ω φ : ℝ) (p : ℕ) (h : ℝ)
  (x : PhyslibQuantumMechanics.Bragg.CutoffState l u) :
  ℕ → PhyslibQuantumMechanics.Bragg.CutoffState l u
```

Definition:

```lean
noncomputable def ladderIterate (ω : ℤ → ℝ) (Ω φ : ℝ) (p : ℕ) (h : ℝ)
    (x : CutoffState l u) : ℕ → CutoffState l u
  | 0 => x
  | n + 1 => ladderTaylor ω Ω φ p h (ladderIterate ω Ω φ p h x n)
```

### `PhyslibQuantumMechanics.Bragg.norm_sub_ladderTaylor_le`

One exact polynomial step has a Euclidean error at most
`(h K)^(p+1)/(p+1)!` times the input norm.

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_sub_ladderTaylor_le {l u : ℤ} {ω : ℤ → ℝ} {Ω φ h K : ℝ} (p : ℕ)
  (x : PhyslibQuantumMechanics.Bragg.CutoffState l u) (hK₀ : 0 ≤ K)
  (hK :
    ∀ (z : PhyslibQuantumMechanics.Bragg.CutoffState l u),
      ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed
            ((PhyslibQuantumMechanics.Dynamics.gen 1
                (PhyslibQuantumMechanics.Bragg.cutoffHamiltonian ω Ω φ))
              z)‖ ≤
        K * ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed z‖)
  (hh : 0 ≤ h) :
  ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed
          ((PhyslibQuantumMechanics.Dynamics.evol 1
              (PhyslibQuantumMechanics.Bragg.cutoffHamiltonian ω Ω φ) h)
            x) -
        PhyslibQuantumMechanics.Bragg.cutoffEmbed
          (PhyslibQuantumMechanics.Bragg.ladderTaylor ω Ω φ p h x)‖ ≤
    (h * K) ^ (p + 1) / ↑(p + 1).factorial * ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed x‖
```

Hypotheses:

- `hK₀ : 0 ≤ K`
- `hK : ∀ (z : PhyslibQuantumMechanics.Bragg.CutoffState l u), ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed ((PhyslibQuantumMechanics.Dynamics.gen 1 (PhyslibQuantumMechanics.Bragg.cutoffHamiltonian ω Ω φ)) z)‖ ≤ K * ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed z‖`
- `hh : 0 ≤ h`

### `PhyslibQuantumMechanics.Bragg.norm_sub_ladderTaylor_steps_le`

After `N` steps the Euclidean error is bounded by the sum of the local
Taylor error bounds and the per-step discrepancy bounds. The comparison starts
at the supplied initial state `y 0`.

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_sub_ladderTaylor_steps_le {l u : ℤ} {ω : ℤ → ℝ}
  {Ω φ h K M «δ» : ℝ} {p N : ℕ} {y : ℕ → PhyslibQuantumMechanics.Bragg.CutoffState l u}
  (hK₀ : 0 ≤ K)
  (hK :
    ∀ (x : PhyslibQuantumMechanics.Bragg.CutoffState l u),
      ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed
            ((PhyslibQuantumMechanics.Dynamics.gen 1
                (PhyslibQuantumMechanics.Bragg.cutoffHamiltonian ω Ω φ))
              x)‖ ≤
        K * ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed x‖)
  (hh : 0 ≤ h) (hM : ∀ n < N, ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed (y n)‖ ≤ M)
  (hstep :
    ∀ n < N,
      ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed
            (y (n + 1) - PhyslibQuantumMechanics.Bragg.ladderTaylor ω Ω φ p h (y n))‖ ≤
        «δ») :
  ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed
          ((PhyslibQuantumMechanics.Dynamics.evol 1
              (PhyslibQuantumMechanics.Bragg.cutoffHamiltonian ω Ω φ) (↑N * h))
            (y 0)) -
        PhyslibQuantumMechanics.Bragg.cutoffEmbed (y N)‖ ≤
    ↑N * ((h * K) ^ (p + 1) / ↑(p + 1).factorial * M + «δ»)
```

Hypotheses:

- `hK₀ : 0 ≤ K`
- `hK : ∀ (x : PhyslibQuantumMechanics.Bragg.CutoffState l u), ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed ((PhyslibQuantumMechanics.Dynamics.gen 1 (PhyslibQuantumMechanics.Bragg.cutoffHamiltonian ω Ω φ)) x)‖ ≤ K * ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed x‖`
- `hh : 0 ≤ h`
- `hM : ∀ n < N, ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed (y n)‖ ≤ M`
- `hstep : ∀ n < N, ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed (y (n + 1) - PhyslibQuantumMechanics.Bragg.ladderTaylor ω Ω φ p h (y n))‖ ≤ «δ»`

### `PhyslibQuantumMechanics.Bragg.norm_sub_ladderIterate_le`

Bound for `N` exact polynomial steps, given the norm bound on the input
to each step.

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_sub_ladderIterate_le {l u : ℤ} {ω : ℤ → ℝ} {Ω φ h K M : ℝ}
  {N : ℕ} (p : ℕ) (x : PhyslibQuantumMechanics.Bragg.CutoffState l u) (hK₀ : 0 ≤ K)
  (hK :
    ∀ (z : PhyslibQuantumMechanics.Bragg.CutoffState l u),
      ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed
            ((PhyslibQuantumMechanics.Dynamics.gen 1
                (PhyslibQuantumMechanics.Bragg.cutoffHamiltonian ω Ω φ))
              z)‖ ≤
        K * ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed z‖)
  (hh : 0 ≤ h)
  (hM :
    ∀ n < N,
      ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed
            (PhyslibQuantumMechanics.Bragg.ladderIterate ω Ω φ p h x n)‖ ≤
        M) :
  ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed
          ((PhyslibQuantumMechanics.Dynamics.evol 1
              (PhyslibQuantumMechanics.Bragg.cutoffHamiltonian ω Ω φ) (↑N * h))
            x) -
        PhyslibQuantumMechanics.Bragg.cutoffEmbed
          (PhyslibQuantumMechanics.Bragg.ladderIterate ω Ω φ p h x N)‖ ≤
    ↑N * ((h * K) ^ (p + 1) / ↑(p + 1).factorial * M)
```

Hypotheses:

- `hK₀ : 0 ≤ K`
- `hK : ∀ (z : PhyslibQuantumMechanics.Bragg.CutoffState l u), ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed ((PhyslibQuantumMechanics.Dynamics.gen 1 (PhyslibQuantumMechanics.Bragg.cutoffHamiltonian ω Ω φ)) z)‖ ≤ K * ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed z‖`
- `hh : 0 ≤ h`
- `hM : ∀ n < N, ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed (PhyslibQuantumMechanics.Bragg.ladderIterate ω Ω φ p h x n)‖ ≤ M`
