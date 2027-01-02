# A quantum channel for every forward time

Module `PhyslibQuantumMechanics.Dynamics.LindbladChannel`, source [`PhyslibQuantumMechanics/Dynamics/LindbladChannel.lean`](../../../PhyslibQuantumMechanics/Dynamics/LindbladChannel.lean).

## Overview

Write the Lindblad generator as `𝓛 ρ = Gρ + ρG† + ∑ₖ JₖρJₖ†`. A short step
`ρ ↦ (1 + hG)ρ(1 + hG)† + h ∑ₖ JₖρJₖ†` is completely positive. It differs from
`1 + h𝓛` by an explicit term of order `h²`. Subtract the identity, divide by
`h` and exponentiate for a time `t ≥ 0`. The subtraction becomes the positive
factor `exp(−t/h)`. The remaining exponential is a sum of completely positive
maps with nonnegative coefficients. Letting `h` decrease to zero gives the
exact channel, since the cone of positive Choi matrices is closed.

## Key results

* `isCompletelyPositive_exp_of_drift_gain` allows a general drift and completely
  positive gain, including conditional dynamics with loss of trace.
* `isCompletelyPositive_evolve` includes an untouched ancillary system of
  any finite size.
* `posSemidef_evolve` applies to a single input, normalised or otherwise.
* `channel` bundles the evolution as a `CPTPMap` from QuantumInfo.

## Hypotheses

The Hamiltonian is Hermitian, the state space and family of jumps are finite
and all coefficients are constant. Complete positivity is proved for forward
time. The auxiliary short step need not preserve trace.

### `PhyslibQuantumMechanics.Lindblad.exp_mem_of_step`

Correct a linear step in the cone by any fixed quadratic term.

```lean
theorem PhyslibQuantumMechanics.Lindblad.exp_mem_of_step.{u_1} {A : Type u_1} [NormedRing A]
  [NormedAlgebra ℂ A] [CompleteSpace A] (S : Subsemiring A) (hc : IsClosed ↑S)
  (hs : ∀ {r : ℝ}, 0 ≤ r → ∀ {x : A}, x ∈ S → ↑r • x ∈ S) (D K : A)
  (step : ∀ (h : ℝ), 0 < h → 1 + ↑h • (D + ↑h • K) ∈ S) {t : ℝ} (ht : 0 ≤ t) :
  NormedSpace.exp (↑t • D) ∈ S
```

Hypotheses:

- `[CompleteSpace A]`
- `hc : IsClosed ↑S`
- `hs : ∀ {r : ℝ}, 0 ≤ r → ∀ {x : A}, x ∈ S → ↑r • x ∈ S`
- `step : ∀ (h : ℝ), 0 < h → 1 + ↑h • (D + ↑h • K) ∈ S`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Lindblad.drift`

The term acting on a ket when no jump is recorded.

```lean
def PhyslibQuantumMechanics.Lindblad.drift.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [Fintype κ] (H : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ) : Matrix ι ι ℂ
```

Definition:

```lean
def drift (H : M) (J : κ → M) : M :=
  (-Complex.I) • H - (1 / 2 : ℂ) • ∑ k, (J k)ᴴ * J k
```

### `PhyslibQuantumMechanics.Lindblad.generator_eq_drift`

The master equation as two drift terms plus the gain from jumps.

```lean
theorem PhyslibQuantumMechanics.Lindblad.generator_eq_drift.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [DecidableEq ι] [Fintype κ] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
  (J : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
  (PhyslibQuantumMechanics.Lindblad.generator H J) ρ =
    PhyslibQuantumMechanics.Lindblad.drift H J * ρ +
        ρ * (PhyslibQuantumMechanics.Lindblad.drift H J).conjTranspose +
      ∑ k, J k * ρ * (J k).conjTranspose
```

Hypotheses:

- `hH : H.IsHermitian`

### `PhyslibQuantumMechanics.Lindblad.isCompletelyPositive_exp_of_drift_gain`

A drift on both sides and a completely positive gain generate a
completely positive evolution for nonnegative times. This also covers
conditional evolutions that lose trace on an observed event.

```lean
theorem PhyslibQuantumMechanics.Lindblad.isCompletelyPositive_exp_of_drift_gain.{u_1} {ι : Type u_1}
  [Fintype ι] [DecidableEq ι] (D : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) (G : Matrix ι ι ℂ)
  (A : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) (ha : MatrixMap.IsCompletelyPositive ↑A)
  (hd : ∀ (ρ : Matrix ι ι ℂ), D ρ = G * ρ + ρ * G.conjTranspose + A ρ) {t : ℝ} (ht : 0 ≤ t) :
  MatrixMap.IsCompletelyPositive ↑(NormedSpace.exp (↑t • D))
```

Hypotheses:

- `ha : MatrixMap.IsCompletelyPositive ↑A`
- `hd : ∀ (ρ : Matrix ι ι ℂ), D ρ = G * ρ + ρ * G.conjTranspose + A ρ`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Lindblad.isCompletelyPositive_evolve`

The exponential is completely positive for nonnegative time.

```lean
theorem PhyslibQuantumMechanics.Lindblad.isCompletelyPositive_evolve.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} [Fintype ι] [DecidableEq ι] [Fintype κ] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
  (J : κ → Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t) :
  MatrixMap.IsCompletelyPositive ↑(PhyslibQuantumMechanics.Lindblad.evolve H J t)
```

Hypotheses:

- `hH : H.IsHermitian`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Lindblad.posSemidef_evolve`

Every positive input remains positive for forward time.

```lean
theorem PhyslibQuantumMechanics.Lindblad.posSemidef_evolve.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [DecidableEq ι] [Fintype κ] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
  (J : κ → Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
  ((PhyslibQuantumMechanics.Lindblad.evolve H J t) ρ).PosSemidef
```

Hypotheses:

- `hH : H.IsHermitian`
- `ht : 0 ≤ t`
- `hρ : ρ.PosSemidef`

### `PhyslibQuantumMechanics.Lindblad.channel`

Evolution as a completely positive trace-preserving map.

```lean
def PhyslibQuantumMechanics.Lindblad.channel.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (J : κ → Matrix ι ι ℂ) {t : ℝ}
  (ht : 0 ≤ t) : CPTPMap ι ι ℂ
```

Definition:

```lean
def channel {H : M} (hH : H.IsHermitian) (J : κ → M) {t : ℝ} (ht : 0 ≤ t) :
    CPTPMap ι ι where
  toLinearMap := (evolve H J t).toLinearMap
  cp := isCompletelyPositive_evolve hH J ht
  TP := trace_evolve_of_matrix H J t
```

### `PhyslibQuantumMechanics.Lindblad.channel_map`

The underlying matrix map agrees with the exponential.

```lean
theorem PhyslibQuantumMechanics.Lindblad.channel_map.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (J : κ → Matrix ι ι ℂ) {t : ℝ}
  (ht : 0 ≤ t) (ρ : Matrix ι ι ℂ) :
  ((((PhyslibQuantumMechanics.Lindblad.channel hH J ht).toPTPMap ℂ).toPMap ℂ).toHPMap ℂ).map ρ =
    (PhyslibQuantumMechanics.Lindblad.evolve H J t) ρ
```

Hypotheses:

- `hH : H.IsHermitian`
- `ht : 0 ≤ t`
