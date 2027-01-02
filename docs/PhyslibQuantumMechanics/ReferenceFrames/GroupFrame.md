# Quantum reference frames for a group that doesn't commute

Module `PhyslibQuantumMechanics.ReferenceFrames.GroupFrame`, source [`PhyslibQuantumMechanics/ReferenceFrames/GroupFrame.lean`](../../../PhyslibQuantumMechanics/ReferenceFrames/GroupFrame.lean).

## Overview

`FrameChange` treats frames that differ by an element of a commutative group, such as a distance on a
line. Turns in space do not commute, and neither do boosts in different directions. Let A, B and the
laboratory each carry a full frame, an element of a group `G`. If the laboratory sees A at `a` and B at
`b`, then A sees B at `a⁻¹ b` and the laboratory at `a⁻¹`.

## Key results

* `groupPlace`, `groupPlace_three` : the rule, and **three changes in a row give the identity, without
  commutativity**.
* `measurePreserving_groupPlace`, `groupFrameChange`, `groupFrameChange_ae` : **the unitary**.
* `groupFrameChange_three` : round the three frames on states.
* `groupPlace_mul_left` : a change of the laboratory's own frame changes nothing that A sees of B.

## Hypotheses

The measure is s-finite, invariant under multiplication from the left and under `g ↦ g⁻¹`. The invariant
measure of any unimodular group qualifies, such as that of the rotations. The example at the end is a
finite group; the Lorentz group isn't worked out here. The frame is ideal: A carries a whole element of `G`. A particle without spin carries only a velocity, and
that case is not covered here.

### `PhyslibQuantumMechanics.ReferenceFrames.groupPlace`

From the laboratory's frame to that of A: `(a, b) ↦ (a⁻¹ b, a⁻¹)`.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.groupPlace.{u_1} {G : Type u_1} [Group G] : G × G ≃ G × G
```

Definition:

```lean
def groupPlace : G × G ≃ G × G where
  toFun p := (p.1⁻¹ * p.2, p.1⁻¹)
  invFun q := (q.2⁻¹, q.2⁻¹ * q.1)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
```

### `PhyslibQuantumMechanics.ReferenceFrames.groupPlace_apply`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.groupPlace_apply.{u_1} {G : Type u_1} [Group G]
  (p : G × G) : PhyslibQuantumMechanics.ReferenceFrames.groupPlace p = (p.1⁻¹ * p.2, p.1⁻¹)
```

### `PhyslibQuantumMechanics.ReferenceFrames.groupPlace_symm_apply`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.groupPlace_symm_apply.{u_1} {G : Type u_1} [Group G]
  (q : G × G) : PhyslibQuantumMechanics.ReferenceFrames.groupPlace.symm q = (q.2⁻¹, q.2⁻¹ * q.1)
```

### `PhyslibQuantumMechanics.ReferenceFrames.groupPlace_three`

**Round the three frames** C, A, B and back to C.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.groupPlace_three.{u_1} {G : Type u_1} [Group G]
  (p : G × G) :
  PhyslibQuantumMechanics.ReferenceFrames.groupPlace
      (PhyslibQuantumMechanics.ReferenceFrames.groupPlace
        (PhyslibQuantumMechanics.ReferenceFrames.groupPlace p)) =
    p
```

### `PhyslibQuantumMechanics.ReferenceFrames.groupPlace_symm_eq_swap`

The way back from A is the same rule with the two bodies exchanged.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.groupPlace_symm_eq_swap.{u_1} {G : Type u_1} [Group G]
  (q : G × G) :
  PhyslibQuantumMechanics.ReferenceFrames.groupPlace.symm q =
    (PhyslibQuantumMechanics.ReferenceFrames.groupPlace q.swap).swap
```

### `PhyslibQuantumMechanics.ReferenceFrames.groupPlace_mul_left`

If the laboratory changes its own frame by `g`, then A sees B as before, and only the laboratory
moves.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.groupPlace_mul_left.{u_1} {G : Type u_1} [Group G] (g : G)
  (p : G × G) :
  PhyslibQuantumMechanics.ReferenceFrames.groupPlace (g * p.1, g * p.2) =
    ((PhyslibQuantumMechanics.ReferenceFrames.groupPlace p).1,
      (PhyslibQuantumMechanics.ReferenceFrames.groupPlace p).2 * g⁻¹)
```

### `PhyslibQuantumMechanics.ReferenceFrames.groupPlaceEquiv`

`groupPlace` as a measurable equivalence.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.groupPlaceEquiv.{u_2} (G : Type u_2) [Group G]
  [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] : G × G ≃ᵐ G × G
```

Definition:

```lean
def groupPlaceEquiv (G : Type*) [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] :
    G × G ≃ᵐ G × G where
  toEquiv := groupPlace
  measurable_toFun := by
    change Measurable fun p : G × G => (p.1⁻¹ * p.2, p.1⁻¹)
    exact (measurable_fst.inv.mul measurable_snd).prodMk measurable_fst.inv
  measurable_invFun := by
    change Measurable fun q : G × G => (q.2⁻¹, q.2⁻¹ * q.1)
    exact measurable_snd.inv.prodMk (measurable_snd.inv.mul measurable_fst)
```

### `PhyslibQuantumMechanics.ReferenceFrames.measurePreserving_groupPlace`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.measurePreserving_groupPlace.{u_1} {G : Type u_1} [Group G]
  [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] (μ : MeasureTheory.Measure G)
  [MeasureTheory.SFinite μ] [μ.IsMulLeftInvariant] [μ.IsInvInvariant] :
  MeasureTheory.MeasurePreserving (⇑(PhyslibQuantumMechanics.ReferenceFrames.groupPlaceEquiv G))
    (μ.prod μ) (μ.prod μ)
```

Hypotheses:

- `[MeasurableMul₂ G]`
- `[MeasurableInv G]`
- `[MeasureTheory.SFinite μ]`
- `[μ.IsMulLeftInvariant]`
- `[μ.IsInvInvariant]`

### `PhyslibQuantumMechanics.ReferenceFrames.groupFrameChange`

**The change of frame** for a group that need not commute.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.groupFrameChange.{u_1, u_2} {G : Type u_1} [Group G]
  [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] (μ : MeasureTheory.Measure G)
  [MeasureTheory.SFinite μ] [μ.IsMulLeftInvariant] [μ.IsInvInvariant] {F : Type u_2}
  [NormedAddCommGroup F] [NormedSpace ℂ F] :
  ↥(MeasureTheory.Lp F 2 (μ.prod μ)) ≃ₗᵢ[ℂ] ↥(MeasureTheory.Lp F 2 (μ.prod μ))
```

Definition:

```lean
noncomputable def groupFrameChange : Lp F 2 (μ.prod μ) ≃ₗᵢ[ℂ] Lp F 2 (μ.prod μ) :=
  Relativistic.transport (groupPlaceEquiv G) (measurePreserving_groupPlace μ)
```

### `PhyslibQuantumMechanics.ReferenceFrames.groupFrameChange_ae`

The formula: `(S ψ)(b, c) = ψ(c⁻¹, c⁻¹ b)`.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.groupFrameChange_ae.{u_1, u_2} {G : Type u_1} [Group G]
  [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] (μ : MeasureTheory.Measure G)
  [MeasureTheory.SFinite μ] [μ.IsMulLeftInvariant] [μ.IsInvInvariant] {F : Type u_2}
  [NormedAddCommGroup F] [NormedSpace ℂ F] (ψ : ↥(MeasureTheory.Lp F 2 (μ.prod μ))) :
  ↑↑((PhyslibQuantumMechanics.ReferenceFrames.groupFrameChange μ) ψ) =ᵐ[μ.prod μ] fun q =>
    ↑↑ψ (q.2⁻¹, q.2⁻¹ * q.1)
```

Hypotheses:

- `[MeasurableMul₂ G]`
- `[MeasurableInv G]`
- `[MeasureTheory.SFinite μ]`
- `[μ.IsMulLeftInvariant]`
- `[μ.IsInvInvariant]`

### `PhyslibQuantumMechanics.ReferenceFrames.groupFrameChange_three`

**Round the three frames**: the state comes back.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.groupFrameChange_three.{u_1, u_2} {G : Type u_1} [Group G]
  [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] (μ : MeasureTheory.Measure G)
  [MeasureTheory.SFinite μ] [μ.IsMulLeftInvariant] [μ.IsInvInvariant] {F : Type u_2}
  [NormedAddCommGroup F] [NormedSpace ℂ F] (ψ : ↥(MeasureTheory.Lp F 2 (μ.prod μ))) :
  (PhyslibQuantumMechanics.ReferenceFrames.groupFrameChange μ)
      ((PhyslibQuantumMechanics.ReferenceFrames.groupFrameChange μ)
        ((PhyslibQuantumMechanics.ReferenceFrames.groupFrameChange μ) ψ)) =
    ψ
```

Hypotheses:

- `[MeasurableMul₂ G]`
- `[MeasurableInv G]`
- `[MeasureTheory.SFinite μ]`
- `[μ.IsMulLeftInvariant]`
- `[μ.IsInvInvariant]`
