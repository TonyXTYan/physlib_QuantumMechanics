# Motions whose generators come close to each other

Module `PhyslibQuantumMechanics.Dynamics.FlowLimit`, source [`PhyslibQuantumMechanics/Dynamics/FlowLimit.lean`](../../../PhyslibQuantumMechanics/Dynamics/FlowLimit.lean).

## Overview

An energy that isn't bounded is best known from its inverse `R`. This file shows that the motion in
time depends continuously on `R`: if the inverses converge in norm, so do the motions. That is how
a cut-off can be taken away in time as well.

## Key results

* `IsFlow` : the motion in time that belongs to `R`.
* `exists_isFlow` : there is one for each self-adjoint `R` with dense range.
* `IsFlow.norm_inner_sub_le` : how far two motions come apart.
* `IsFlow.tendsto` : **if the inverses converge, so do the motions.**

## Hypotheses

The limit `R` has dense range, and the other inverses are symmetric. The convergence is for each
state and each time.

### `PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow`

`U` is the motion in time whose generator has the inverse `R`.

```lean
structure PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (R : H →L[ℂ] H) (U : ℝ → H →L[ℂ] H) : Prop
```

Definition:

```lean
structure IsFlow (R : H →L[ℂ] H) (U : ℝ → H →L[ℂ] H) : Prop where
  /-- nothing has moved at the time zero -/
  zero : ∀ x, U 0 x = x
  /-- motions add up -/
  add : ∀ s t x, U s (U t x) = U (s + t) x
  /-- they keep the norm -/
  norm_map : ∀ t x, ‖U t x‖ = ‖x‖
  /-- they are continuous in time -/
  continuous : ∀ x, Continuous fun t => U t x
  /-- and keep what the generator measures -/
  comm : ∀ t x, R (U t x) = U t (R x)
  /-- Schrödinger's equation, written with the inverse of the generator -/
  deriv : ∀ x t, HasDerivAt (fun t => R (U t x)) (-Complex.I • U t x) t
```

### `PhyslibQuantumMechanics.Dynamics.UnitaryFlow.exists_isFlow`

There is a motion for each self-adjoint `R` whose values come close to every state.

```lean
theorem PhyslibQuantumMechanics.Dynamics.UnitaryFlow.exists_isFlow.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H}
  (hR : IsSelfAdjoint R) (hd : DenseRange ⇑R) :
  ∃ U, PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow R U
```

Hypotheses:

- `[CompleteSpace H]`
- `hR : IsSelfAdjoint R`
- `hd : DenseRange ⇑R`

### `PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow.norm_inner_sub_le`

Two motions stay close on a smooth state if the inverses of their generators are close.

```lean
theorem PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow.norm_inner_sub_le.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {R S : H →L[ℂ] H} {U W : ℝ → H →L[ℂ] H}
  (hU : PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow R U)
  (hW : PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow S W)
  (hS : ∀ (x y : H), inner ℂ (S x) y = inner ℂ x (S y)) (x : H) (t : ℝ) :
  ‖inner ℂ (S ((W t) x)) (R ((U t) x)) - inner ℂ (S x) (R x)‖ ≤ ‖R - S‖ * ‖x‖ ^ 2 * |t|
```

Hypotheses:

- `hU : PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow R U`
- `hW : PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow S W`
- `hS : ∀ (x y : H), inner ℂ (S x) y = inner ℂ x (S y)`

### `PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow.tendsto`

**If the inverses of the generators converge, so do the motions**, at every time and for every
state.

```lean
theorem PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow.tendsto.{u_1, u_2} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type u_2} {l : Filter ι} {R : H →L[ℂ] H}
  {S : ι → H →L[ℂ] H} {U : ℝ → H →L[ℂ] H} {W : ι → ℝ → H →L[ℂ] H}
  (hU : PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow R U)
  (hW : ∀ᶠ (i : ι) in l, PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow (S i) (W i))
  (hS : ∀ᶠ (i : ι) in l, ∀ (x y : H), inner ℂ ((S i) x) y = inner ℂ x ((S i) y))
  (hd : DenseRange ⇑R) (h : Filter.Tendsto S l (nhds R)) (x : H) (t : ℝ) :
  Filter.Tendsto (fun i => (W i t) x) l (nhds ((U t) x))
```

Hypotheses:

- `hU : PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow R U`
- `hW : ∀ᶠ (i : ι) in l, PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow (S i) (W i)`
- `hS : ∀ᶠ (i : ι) in l, ∀ (x y : H), inner ℂ ((S i) x) y = inner ℂ x ((S i) y)`
- `hd : DenseRange ⇑R`
- `h : Filter.Tendsto S l (nhds R)`
