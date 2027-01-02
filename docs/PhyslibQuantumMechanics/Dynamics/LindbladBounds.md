# Stability of open quantum dynamics

Module `PhyslibQuantumMechanics.Dynamics.LindbladBounds`, source [`PhyslibQuantumMechanics/Dynamics/LindbladBounds.lean`](../../../PhyslibQuantumMechanics/Dynamics/LindbladBounds.lean).

## Overview

Two states subject to the same Markovian evolution become no more
distinguishable. A uniform bound on the residual in the master equation
also gives an error bound on a proposed trajectory. Propagate the
trajectory from time `s` to the final time `t` using the exact channel.
Its derivative with respect to `s` is the channel applied to the residual,
so the accumulated error grows at most linearly with the duration.

## Key results

* `traceNorm_map_le` gives trace-norm contraction for every quantum channel
  between finite spaces, including on non-Hermitian inputs.
* `traceNorm_evolve_sub_le` gives contraction for the Lindblad equation.
* `traceNorm_sub_evolve_le` bounds an approximate solution in terms of the
  initial error and a uniform bound on its residual.

## Hypotheses

The output space is nonempty. For the evolution, take a finite system, a
Hermitian Hamiltonian in angular-frequency units, a finite family of jumps
and a nonnegative time. The Hamiltonian and jumps are fixed. The error bounds
use the trace norm, twice the usual trace distance between density matrices.

### `PhyslibQuantumMechanics.Lindblad.norm_trace_mul_le`

Expectation against a bound on the operator norm of a measurement.

```lean
theorem PhyslibQuantumMechanics.Lindblad.norm_trace_mul_le.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (X ρ : Matrix ι ι ℂ) : ‖(X * ρ).trace‖ ≤ ‖X‖ * ρ.traceNorm
```

### `PhyslibQuantumMechanics.Lindblad.traceNorm_map_le`

The dual of a trace-preserving quantum channel is completely positive
and fixes the identity. Pulling a unitary test back through the dual can
therefore only decrease its operator norm.

```lean
theorem PhyslibQuantumMechanics.Lindblad.traceNorm_map_le.{u_1, u_3} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] {ο : Type u_3} [Fintype ο] [DecidableEq ο] [Nonempty ο] (Φ : CPTPMap ι ο ℂ)
  (ρ : Matrix ι ι ℂ) : ((((Φ.toPTPMap ℂ).toPMap ℂ).toHPMap ℂ).map ρ).traceNorm ≤ ρ.traceNorm
```

Hypotheses:

- `[Nonempty ο]`

### `PhyslibQuantumMechanics.Lindblad.traceNorm_evolve_le`

The forward evolution contracts the trace norm, even on
unnormalised or non-Hermitian inputs.

```lean
theorem PhyslibQuantumMechanics.Lindblad.traceNorm_evolve_le.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
  (J : κ → Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t) (ρ : Matrix ι ι ℂ) :
  ((PhyslibQuantumMechanics.Lindblad.evolve H J t) ρ).traceNorm ≤ ρ.traceNorm
```

Hypotheses:

- `[Nonempty ι]`
- `hH : H.IsHermitian`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Lindblad.traceNorm_evolve_sub_le`

Trace-distance contraction for two states under the same evolution.

```lean
theorem PhyslibQuantumMechanics.Lindblad.traceNorm_evolve_sub_le.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
  (J : κ → Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t) (ρ σ : Matrix ι ι ℂ) :
  ((PhyslibQuantumMechanics.Lindblad.evolve H J t) ρ -
        (PhyslibQuantumMechanics.Lindblad.evolve H J t) σ).traceNorm ≤
    (ρ - σ).traceNorm
```

Hypotheses:

- `[Nonempty ι]`
- `hH : H.IsHermitian`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Lindblad.expectation_evolve_sub_le`

Compare a measurement made on either of two initial matrices.

```lean
theorem PhyslibQuantumMechanics.Lindblad.expectation_evolve_sub_le.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
  (J : κ → Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t) (X ρ σ : Matrix ι ι ℂ) :
  ‖(X * (PhyslibQuantumMechanics.Lindblad.evolve H J t) ρ).trace -
        (X * (PhyslibQuantumMechanics.Lindblad.evolve H J t) σ).trace‖ ≤
    ‖X‖ * (ρ - σ).traceNorm
```

Hypotheses:

- `[Nonempty ι]`
- `hH : H.IsHermitian`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Lindblad.traceNorm_sub_evolve_le`

A uniform trace-norm residual `ε` and initial error `δ` give an error
at most `εt + δ` at the end of the interval. The candidate trajectory
need not stay positive.

```lean
theorem PhyslibQuantumMechanics.Lindblad.traceNorm_sub_evolve_le.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
  (J : κ → Matrix ι ι ℂ) {t ε : ℝ} (ht : 0 ≤ t) {f f' : ℝ → Matrix ι ι ℂ} (ρ : Matrix ι ι ℂ)
  (hd : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt f (f' s) (Set.Icc 0 t) s)
  (hb :
    ∀ s ∈ Set.Ico 0 t,
      (f' s - (PhyslibQuantumMechanics.Lindblad.generator H J) (f s)).traceNorm ≤ ε) :
  (f t - (PhyslibQuantumMechanics.Lindblad.evolve H J t) ρ).traceNorm ≤ ε * t + (f 0 - ρ).traceNorm
```

Hypotheses:

- `[Nonempty ι]`
- `hH : H.IsHermitian`
- `ht : 0 ≤ t`
- `hd : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt f (f' s) (Set.Icc 0 t) s`
- `hb : ∀ s ∈ Set.Ico 0 t, (f' s - (PhyslibQuantumMechanics.Lindblad.generator H J) (f s)).traceNorm ≤ ε`
