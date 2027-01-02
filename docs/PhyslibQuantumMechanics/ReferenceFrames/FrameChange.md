# The change to the frame of a quantum particle

Module `PhyslibQuantumMechanics.ReferenceFrames.FrameChange`, source [`PhyslibQuantumMechanics/ReferenceFrames/FrameChange.lean`](../../../PhyslibQuantumMechanics/ReferenceFrames/FrameChange.lean).

## Overview

A laboratory C sees two particles at the positions `a` and `b`. Seen from the first particle A, the
second is at `b - a` and the laboratory at `-a`. For a quantum state the same rule moves the
amplitude: `(S ψ)(b, c) = ψ(-c, b - c)`. Here `S` is a unitary on the square-integrable functions of
two positions. It is `𝒫 exp(i x_A p_B / ħ)` in equation 2 of Giacomini, Castro-Ruiz and Brukner,
Nature Communications 10, 494 (2019), arXiv:1712.07207.

The positions may lie in any commutative group `G` with an invariant measure: the line, space, a
ring, or a ring of finitely many points. The values lie in any complex normed space `F`, so that
internal states such as spin are carried along unchanged.

## Key results

* `place`, `measurePreserving_place` : the map `(a, b) ↦ (b - a, -a)` is a bijection that keeps the
  measure.
* `frameChange`, `frameChange_ae` : **the unitary `S`** and its formula.
* `frameChange_three` : from C to A, on to B and back to C gives the state back.
* `frameChange_symm` : so one change is undone by two more.
* `exchange_frameChange_exchange` : the way back from A to C follows the same rule, with the
  laboratory in the role of the particle.
* `integral_frameChange`, `separations_kept` : where the probability goes, and **every mean that
  depends only on the three separations is the same in both frames**.

## Hypotheses

The measure `μ` on `G` is s-finite and invariant under translations and under `x ↦ -x`. Lebesgue
measure on the line or in space and the counting measure on a finite group qualify (see the
examples at the end). The frame is ideal: its position is the only property of A that is used.

## A. Where the positions go

### `PhyslibQuantumMechanics.ReferenceFrames.place`

From the laboratory's frame to the frame of A. The pair `(a, b)` of the positions of A and B
goes to `(b - a, -a)`, the positions of B and of the laboratory as A sees them.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.place.{u_1} {G : Type u_1} [AddCommGroup G] : G × G ≃ G × G
```

Definition:

```lean
def place : G × G ≃ G × G where
  toFun p := (p.2 - p.1, -p.1)
  invFun q := (-q.2, q.1 - q.2)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
```

### `PhyslibQuantumMechanics.ReferenceFrames.place_apply`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.place_apply.{u_1} {G : Type u_1} [AddCommGroup G]
  (p : G × G) : PhyslibQuantumMechanics.ReferenceFrames.place p = (p.2 - p.1, -p.1)
```

### `PhyslibQuantumMechanics.ReferenceFrames.place_symm_apply`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.place_symm_apply.{u_1} {G : Type u_1} [AddCommGroup G]
  (q : G × G) : PhyslibQuantumMechanics.ReferenceFrames.place.symm q = (-q.2, q.1 - q.2)
```

### `PhyslibQuantumMechanics.ReferenceFrames.place_three`

Round the three frames C, A, B and back to C.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.place_three.{u_1} {G : Type u_1} [AddCommGroup G]
  (p : G × G) :
  PhyslibQuantumMechanics.ReferenceFrames.place
      (PhyslibQuantumMechanics.ReferenceFrames.place
        (PhyslibQuantumMechanics.ReferenceFrames.place p)) =
    p
```

### `PhyslibQuantumMechanics.ReferenceFrames.place_symm_eq_swap`

The way back from A to C is the same rule with the laboratory in the role of A: exchange the
two entries, change the frame and exchange them again.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.place_symm_eq_swap.{u_1} {G : Type u_1} [AddCommGroup G]
  (q : G × G) :
  PhyslibQuantumMechanics.ReferenceFrames.place.symm q =
    (PhyslibQuantumMechanics.ReferenceFrames.place q.swap).swap
```

## B. The unitary

### `PhyslibQuantumMechanics.ReferenceFrames.placeEquiv`

`place` as a measurable equivalence.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.placeEquiv.{u_3} (G : Type u_3) [AddCommGroup G]
  [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] : G × G ≃ᵐ G × G
```

Definition:

```lean
def placeEquiv (G : Type*) [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
    [MeasurableNeg G] : G × G ≃ᵐ G × G where
  toEquiv := place
  measurable_toFun := by
    change Measurable fun p : G × G => (p.2 - p.1, -p.1)
    simp only [sub_eq_add_neg]
    exact (measurable_snd.add measurable_fst.neg).prodMk measurable_fst.neg
  measurable_invFun := by
    change Measurable fun q : G × G => (-q.2, q.1 - q.2)
    simp only [sub_eq_add_neg]
    exact measurable_snd.neg.prodMk (measurable_fst.add measurable_snd.neg)
```

### `PhyslibQuantumMechanics.ReferenceFrames.measurePreserving_place`

The change of frame keeps the measure on pairs of positions.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.measurePreserving_place.{u_1} {G : Type u_1}
  [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  (μ : MeasureTheory.Measure G) [MeasureTheory.SFinite μ] [μ.IsAddLeftInvariant]
  [μ.IsNegInvariant] :
  MeasureTheory.MeasurePreserving (⇑PhyslibQuantumMechanics.ReferenceFrames.place) (μ.prod μ)
    (μ.prod μ)
```

Hypotheses:

- `[MeasurableAdd₂ G]`
- `[MeasurableNeg G]`
- `[MeasureTheory.SFinite μ]`
- `[μ.IsAddLeftInvariant]`
- `[μ.IsNegInvariant]`

### `PhyslibQuantumMechanics.ReferenceFrames.measurePreserving_place_symm`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.measurePreserving_place_symm.{u_1} {G : Type u_1}
  [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  (μ : MeasureTheory.Measure G) [MeasureTheory.SFinite μ] [μ.IsAddLeftInvariant]
  [μ.IsNegInvariant] :
  MeasureTheory.MeasurePreserving (⇑PhyslibQuantumMechanics.ReferenceFrames.place.symm) (μ.prod μ)
    (μ.prod μ)
```

Hypotheses:

- `[MeasurableAdd₂ G]`
- `[MeasurableNeg G]`
- `[MeasureTheory.SFinite μ]`
- `[μ.IsAddLeftInvariant]`
- `[μ.IsNegInvariant]`

### `PhyslibQuantumMechanics.ReferenceFrames.frameChange`

**The change of frame.** The unitary from the states of A and B in the laboratory's frame to
the states of B and the laboratory in the frame of A.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.frameChange.{u_1, u_2} {G : Type u_1} [AddCommGroup G]
  [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] (μ : MeasureTheory.Measure G)
  [MeasureTheory.SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {F : Type u_2}
  [NormedAddCommGroup F] [NormedSpace ℂ F] :
  ↥(MeasureTheory.Lp F 2 (μ.prod μ)) ≃ₗᵢ[ℂ] ↥(MeasureTheory.Lp F 2 (μ.prod μ))
```

Definition:

```lean
noncomputable def frameChange : Lp F 2 (μ.prod μ) ≃ₗᵢ[ℂ] Lp F 2 (μ.prod μ) where
  toFun := Lp.compMeasurePreservingₗᵢ ℂ place.symm (measurePreserving_place_symm μ)
  map_add' := map_add _
  map_smul' := map_smul _
  invFun := Lp.compMeasurePreserving place (measurePreserving_place μ)
  left_inv ψ := by
    change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ ψ) = ψ
    rw [← Lp.compMeasurePreserving_comp_apply]
    exact comp_eq_self μ _ (funext place.symm_apply_apply) ψ
  right_inv ψ := by
    change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ ψ) = ψ
    rw [← Lp.compMeasurePreserving_comp_apply]
    exact comp_eq_self μ _ (funext place.apply_symm_apply) ψ
  norm_map' := LinearIsometry.norm_map _
```

### `PhyslibQuantumMechanics.ReferenceFrames.frameChange_ae`

**The formula.** The amplitude for B at `b` and the laboratory at `c`, seen from A, is the
amplitude that the laboratory gives to A at `-c` and B at `b - c`.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.frameChange_ae.{u_1, u_2} {G : Type u_1} [AddCommGroup G]
  [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] (μ : MeasureTheory.Measure G)
  [MeasureTheory.SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {F : Type u_2}
  [NormedAddCommGroup F] [NormedSpace ℂ F] (ψ : ↥(MeasureTheory.Lp F 2 (μ.prod μ))) :
  ↑↑((PhyslibQuantumMechanics.ReferenceFrames.frameChange μ) ψ) =ᵐ[μ.prod μ] fun q =>
    ↑↑ψ (-q.2, q.1 - q.2)
```

Hypotheses:

- `[MeasurableAdd₂ G]`
- `[MeasurableNeg G]`
- `[MeasureTheory.SFinite μ]`
- `[μ.IsAddLeftInvariant]`
- `[μ.IsNegInvariant]`

### `PhyslibQuantumMechanics.ReferenceFrames.frameChange_symm_ae`

The inverse, from the frame of A to the laboratory's.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.frameChange_symm_ae.{u_1, u_2} {G : Type u_1}
  [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  (μ : MeasureTheory.Measure G) [MeasureTheory.SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F] (ψ : ↥(MeasureTheory.Lp F 2 (μ.prod μ))) :
  ↑↑((PhyslibQuantumMechanics.ReferenceFrames.frameChange μ).symm ψ) =ᵐ[μ.prod μ] fun p =>
    ↑↑ψ (p.2 - p.1, -p.1)
```

Hypotheses:

- `[MeasurableAdd₂ G]`
- `[MeasurableNeg G]`
- `[MeasureTheory.SFinite μ]`
- `[μ.IsAddLeftInvariant]`
- `[μ.IsNegInvariant]`

### `PhyslibQuantumMechanics.ReferenceFrames.frameChange_toLp`

The same formula for a state that is given by a function.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.frameChange_toLp.{u_1, u_2} {G : Type u_1} [AddCommGroup G]
  [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] (μ : MeasureTheory.Measure G)
  [MeasureTheory.SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {F : Type u_2}
  [NormedAddCommGroup F] [NormedSpace ℂ F] {f : G × G → F}
  (hf : MeasureTheory.MemLp f 2 (μ.prod μ)) :
  (PhyslibQuantumMechanics.ReferenceFrames.frameChange μ) (MeasureTheory.MemLp.toLp f hf) =
    MeasureTheory.MemLp.toLp (f ∘ ⇑PhyslibQuantumMechanics.ReferenceFrames.place.symm) ⋯
```

Hypotheses:

- `[MeasurableAdd₂ G]`
- `[MeasurableNeg G]`
- `[MeasureTheory.SFinite μ]`
- `[μ.IsAddLeftInvariant]`
- `[μ.IsNegInvariant]`
- `hf : MeasureTheory.MemLp f 2 (μ.prod μ)`

### `PhyslibQuantumMechanics.ReferenceFrames.frameChange_three`

**Round the three frames.** From the laboratory to A, on to B and back to the laboratory gives
the state back.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.frameChange_three.{u_1, u_2} {G : Type u_1} [AddCommGroup G]
  [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] (μ : MeasureTheory.Measure G)
  [MeasureTheory.SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {F : Type u_2}
  [NormedAddCommGroup F] [NormedSpace ℂ F] (ψ : ↥(MeasureTheory.Lp F 2 (μ.prod μ))) :
  (PhyslibQuantumMechanics.ReferenceFrames.frameChange μ)
      ((PhyslibQuantumMechanics.ReferenceFrames.frameChange μ)
        ((PhyslibQuantumMechanics.ReferenceFrames.frameChange μ) ψ)) =
    ψ
```

Hypotheses:

- `[MeasurableAdd₂ G]`
- `[MeasurableNeg G]`
- `[MeasureTheory.SFinite μ]`
- `[μ.IsAddLeftInvariant]`
- `[μ.IsNegInvariant]`

### `PhyslibQuantumMechanics.ReferenceFrames.frameChange_symm`

One change is undone by two more.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.frameChange_symm.{u_1, u_2} {G : Type u_1} [AddCommGroup G]
  [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] (μ : MeasureTheory.Measure G)
  [MeasureTheory.SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {F : Type u_2}
  [NormedAddCommGroup F] [NormedSpace ℂ F] (ψ : ↥(MeasureTheory.Lp F 2 (μ.prod μ))) :
  (PhyslibQuantumMechanics.ReferenceFrames.frameChange μ).symm ψ =
    (PhyslibQuantumMechanics.ReferenceFrames.frameChange μ)
      ((PhyslibQuantumMechanics.ReferenceFrames.frameChange μ) ψ)
```

Hypotheses:

- `[MeasurableAdd₂ G]`
- `[MeasurableNeg G]`
- `[MeasureTheory.SFinite μ]`
- `[μ.IsAddLeftInvariant]`
- `[μ.IsNegInvariant]`

### `PhyslibQuantumMechanics.ReferenceFrames.exchange`

The exchange of the two bodies.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.exchange.{u_1, u_2} {G : Type u_1} [MeasurableSpace G]
  (μ : MeasureTheory.Measure G) [MeasureTheory.SFinite μ] {F : Type u_2} [NormedAddCommGroup F]
  (ψ : ↥(MeasureTheory.Lp F 2 (μ.prod μ))) : ↥(MeasureTheory.Lp F 2 (μ.prod μ))
```

Definition:

```lean
noncomputable def exchange (ψ : Lp F 2 (μ.prod μ)) : Lp F 2 (μ.prod μ) :=
  Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap ψ
```

### `PhyslibQuantumMechanics.ReferenceFrames.exchange_frameChange_exchange`

**The laboratory is a frame like any other.** From A back to the laboratory the rule is the
same, with the laboratory in the role of the particle.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.exchange_frameChange_exchange.{u_1, u_2} {G : Type u_1}
  [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  (μ : MeasureTheory.Measure G) [MeasureTheory.SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F] (ψ : ↥(MeasureTheory.Lp F 2 (μ.prod μ))) :
  PhyslibQuantumMechanics.ReferenceFrames.exchange μ
      ((PhyslibQuantumMechanics.ReferenceFrames.frameChange μ)
        (PhyslibQuantumMechanics.ReferenceFrames.exchange μ ψ)) =
    (PhyslibQuantumMechanics.ReferenceFrames.frameChange μ).symm ψ
```

Hypotheses:

- `[MeasurableAdd₂ G]`
- `[MeasurableNeg G]`
- `[MeasureTheory.SFinite μ]`
- `[μ.IsAddLeftInvariant]`
- `[μ.IsNegInvariant]`

## C. Where the probability goes

### `PhyslibQuantumMechanics.ReferenceFrames.integral_frameChange`

The mean of `f` in the frame of A is the mean of `f ∘ place` in the laboratory's frame.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.integral_frameChange.{u_1, u_2} {G : Type u_1}
  [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  (μ : MeasureTheory.Measure G) [MeasureTheory.SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F] (ψ : ↥(MeasureTheory.Lp F 2 (μ.prod μ)))
  (f : G × G → ℝ) :
  ∫ (q : G × G),
      f q * ‖↑↑((PhyslibQuantumMechanics.ReferenceFrames.frameChange μ) ψ) q‖ ^ 2 ∂μ.prod μ =
    ∫ (p : G × G), f (PhyslibQuantumMechanics.ReferenceFrames.place p) * ‖↑↑ψ p‖ ^ 2 ∂μ.prod μ
```

Hypotheses:

- `[MeasurableAdd₂ G]`
- `[MeasurableNeg G]`
- `[MeasureTheory.SFinite μ]`
- `[μ.IsAddLeftInvariant]`
- `[μ.IsNegInvariant]`

### `PhyslibQuantumMechanics.ReferenceFrames.separations_kept`

**Separations do not depend on the frame.** Take anything that depends only on the separations
from A to B, from B to the laboratory and from the laboratory to A. Its mean is the same in both
frames. The laboratory is at 0 in its own frame, and so is A in the frame of A.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.separations_kept.{u_1, u_2} {G : Type u_1} [AddCommGroup G]
  [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] (μ : MeasureTheory.Measure G)
  [MeasureTheory.SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {F : Type u_2}
  [NormedAddCommGroup F] [NormedSpace ℂ F] (ψ : ↥(MeasureTheory.Lp F 2 (μ.prod μ)))
  (f : G → G → G → ℝ) :
  ∫ (q : G × G),
      f q.1 (q.2 - q.1) (-q.2) *
        ‖↑↑((PhyslibQuantumMechanics.ReferenceFrames.frameChange μ) ψ) q‖ ^ 2 ∂μ.prod μ =
    ∫ (p : G × G), f (p.2 - p.1) (-p.2) p.1 * ‖↑↑ψ p‖ ^ 2 ∂μ.prod μ
```

Hypotheses:

- `[MeasurableAdd₂ G]`
- `[MeasurableNeg G]`
- `[MeasureTheory.SFinite μ]`
- `[μ.IsAddLeftInvariant]`
- `[μ.IsNegInvariant]`

## D. The hypotheses hold on the line, in space and on a ring of points
