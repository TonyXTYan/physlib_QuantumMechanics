# The invariant measure on velocities in space

Module `PhyslibQuantumMechanics.ReferenceFrames.VelocitySpace`, source [`PhyslibQuantumMechanics/ReferenceFrames/VelocitySpace.lean`](../../../PhyslibQuantumMechanics/ReferenceFrames/VelocitySpace.lean).

## Overview

The states of a free relativistic particle in space are square-integrable for `dᵈp / E`. In units of the
rest mass the momentum is the space part `p` of the four-velocity, and the measure is
`dᵈp / √(1 + p²)`. This file proves that Lorentz transformations keep it, in any number `d` of space
dimensions.

## Key results

* `velocityMeasure` : the measure `dᵈp / √(1 + p²)` on four-velocities.
* `lintegral_cone` : a mean over the region `0 < x·x ≤ 1` of spacetime that depends only on the
  direction of `x` is, up to a constant, a mean with this measure.
* `measurePreserving_move` : **proper orthochronous Lorentz transformations keep `dᵈp / E`.**
* `measurePreserving_reverse` : so does `p ↦ -p`.

## How

A Lorentz transformation has determinant `±1`, so it keeps the volume of spacetime and the region
`0 < x·x ≤ 1`. The directions in that region then have a measure that is invariant. With
`x = s (√(1 + p²), p)` the volume is `sᵈ ds dᵈp / √(1 + p²)`.

## A. Spacetime as time and space

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.instMeasurableSpaceVector_physlibQuantumMechanics`

```lean
instance PhyslibQuantumMechanics.ReferenceFrames.Relativistic.instMeasurableSpaceVector_physlibQuantumMechanics
  {d : ℕ} : MeasurableSpace (Lorentz.Vector d)
```

Definition:

```lean
noncomputable instance : MeasurableSpace (Lorentz.Vector d) := borel _
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.instBorelSpaceVector_physlibQuantumMechanics`

```lean
instance PhyslibQuantumMechanics.ReferenceFrames.Relativistic.instBorelSpaceVector_physlibQuantumMechanics
  {d : ℕ} : BorelSpace (Lorentz.Vector d)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.joinL`

Time and space together as a four-vector.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.joinL (d : ℕ) :
  (ℝ × EuclideanSpace ℝ (Fin d)) ≃L[ℝ] Lorentz.Vector d
```

Definition:

```lean
noncomputable def joinL (d : ℕ) : (ℝ × EuclideanSpace ℝ (Fin d)) ≃L[ℝ] Lorentz.Vector d :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => ⟨fun μ => Sum.elim (fun _ => q.1) (fun i => q.2 i) μ⟩
      invFun := fun x => (x.timeComponent, x.spatialPart)
      map_add' := fun p q => by
        apply Lorentz.Vector.ext_of_apply; rintro (i | i) <;> simp [apply_add]
      map_smul' := fun r q => by
        apply Lorentz.Vector.ext_of_apply; rintro (i | i) <;> simp [apply_smul]
      left_inv := fun q => by ext <;> simp [timeComponent]
      right_inv := fun x => by
        apply Lorentz.Vector.ext_of_apply; rintro (i | i)
        · fin_cases i; rfl
        · rfl }
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.joinL_time`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.joinL_time {d : ℕ}
  (q : ℝ × EuclideanSpace ℝ (Fin d)) :
  ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.joinL d) q).val (Sum.inl 0) = q.1
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.joinL_spatialPart`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.joinL_spatialPart {d : ℕ}
  (q : ℝ × EuclideanSpace ℝ (Fin d)) :
  ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.joinL d) q).spatialPart = q.2
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.product_joinL`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.product_joinL {d : ℕ}
  (q : ℝ × EuclideanSpace ℝ (Fin d)) :
  (Lorentz.Vector.minkowskiProduct
        ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.joinL d) q))
      ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.joinL d) q) =
    q.1 ^ 2 - ‖q.2‖ ^ 2
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacetimeVolume`

The volume of spacetime.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacetimeVolume (d : ℕ) :
  MeasureTheory.Measure (Lorentz.Vector d)
```

Definition:

```lean
noncomputable def spacetimeVolume (d : ℕ) : Measure (Lorentz.Vector d) :=
  ((volume : Measure ℝ).prod volume).map (joinL d)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.instIsAddHaarMeasureVectorSpacetimeVolume`

```lean
instance PhyslibQuantumMechanics.ReferenceFrames.Relativistic.instIsAddHaarMeasureVectorSpacetimeVolume
  {d : ℕ} :
  (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacetimeVolume d).IsAddHaarMeasure
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.det_actionCLM`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.det_actionCLM {d : ℕ} (Λ : ↑(LorentzGroup d)) :
  LinearMap.det ↑(Lorentz.Vector.actionCLM Λ) = (↑Λ).det
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.measurePreserving_action`

**Lorentz transformations keep the volume of spacetime.**

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.measurePreserving_action {d : ℕ}
  (Λ : ↑(LorentzGroup d)) :
  MeasureTheory.MeasurePreserving (fun x => Λ • x)
    (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacetimeVolume d)
    (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacetimeVolume d)
```

## B. Directions in spacetime

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.futureCone`

The events in the future of the origin, up to one unit of proper time.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.futureCone (d : ℕ) : Set (Lorentz.Vector d)
```

Definition:

```lean
def futureCone (d : ℕ) : Set (Lorentz.Vector d) := {x | 0 < x (Sum.inl 0) ∧ 0 < ⟪x, x⟫ₘ ∧ ⟪x, x⟫ₘ ≤ 1}
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.continuous_self_product`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.continuous_self_product {d : ℕ} :
  Continuous fun x => (Lorentz.Vector.minkowskiProduct x) x
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.measurableSet_futureCone`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.measurableSet_futureCone {d : ℕ} :
  MeasurableSet (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.futureCone d)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.direction`

The four-velocity of a body that goes from the origin to `x`.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.direction {d : ℕ} (x : Lorentz.Vector d) :
  ↑(Lorentz.Velocity d)
```

Definition:

```lean
noncomputable def direction (x : Lorentz.Vector d) : Velocity d :=
  Velocity.ofSpatialPart ((√⟪x, x⟫ₘ)⁻¹ • x.spatialPart)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.measurable_direction`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.measurable_direction {d : ℕ} :
  Measurable PhyslibQuantumMechanics.ReferenceFrames.Relativistic.direction
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.direction_val`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.direction_val {d : ℕ} {x : Lorentz.Vector d}
  (hx : x ∈ PhyslibQuantumMechanics.ReferenceFrames.Relativistic.futureCone d) :
  ↑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.direction x) =
    (√((Lorentz.Vector.minkowskiProduct x) x))⁻¹ • x
```

Hypotheses:

- `hx : x ∈ PhyslibQuantumMechanics.ReferenceFrames.Relativistic.futureCone d`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.smul_mem_futureCone`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.smul_mem_futureCone {d : ℕ}
  (Λ : ↥(LorentzGroup.restricted d)) {x : Lorentz.Vector d}
  (hx : x ∈ PhyslibQuantumMechanics.ReferenceFrames.Relativistic.futureCone d) :
  ↑Λ • x ∈ PhyslibQuantumMechanics.ReferenceFrames.Relativistic.futureCone d
```

Hypotheses:

- `hx : x ∈ PhyslibQuantumMechanics.ReferenceFrames.Relativistic.futureCone d`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.direction_smul`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.direction_smul {d : ℕ}
  (Λ : ↥(LorentzGroup.restricted d)) {x : Lorentz.Vector d}
  (hx : x ∈ PhyslibQuantumMechanics.ReferenceFrames.Relativistic.futureCone d) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.direction (↑Λ • x) =
    Λ • PhyslibQuantumMechanics.ReferenceFrames.Relativistic.direction x
```

Hypotheses:

- `hx : x ∈ PhyslibQuantumMechanics.ReferenceFrames.Relativistic.futureCone d`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.preimage_futureCone`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.preimage_futureCone {d : ℕ}
  (Λ : ↥(LorentzGroup.restricted d)) :
  (fun x => ↑Λ • x) ⁻¹' PhyslibQuantumMechanics.ReferenceFrames.Relativistic.futureCone d =
    PhyslibQuantumMechanics.ReferenceFrames.Relativistic.futureCone d
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.coneMeasure`

The share of the directions in the region `0 < x·x ≤ 1`.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.coneMeasure (d : ℕ) :
  MeasureTheory.Measure ↑(Lorentz.Velocity d)
```

Definition:

```lean
noncomputable def coneMeasure (d : ℕ) : Measure (Velocity d) :=
  ((spacetimeVolume d).restrict (futureCone d)).map direction
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.continuous_move`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.continuous_move {d : ℕ}
  (Λ : ↥(LorentzGroup.restricted d)) :
  Continuous (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.move Λ)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.measurePreserving_cone`

The measure of directions is invariant.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.measurePreserving_cone {d : ℕ}
  (Λ : ↥(LorentzGroup.restricted d)) :
  MeasureTheory.MeasurePreserving (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.move Λ)
    (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.coneMeasure d)
    (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.coneMeasure d)
```

## C. In momenta

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure`

**The invariant measure** `dᵈp / √(1 + p²)` on the four-velocities, with `p` the space part. For a
particle of mass `m` the momentum is `m c p`.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure (d : ℕ) :
  MeasureTheory.Measure ↑(Lorentz.Velocity d)
```

Definition:

```lean
noncomputable def velocityMeasure (d : ℕ) : Measure (Velocity d) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
    fun p => ENNReal.ofReal (√(1 + ‖p‖ ^ 2))⁻¹).map Velocity.ofSpatialPart
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.instSFiniteElemVectorVelocityVelocityMeasure`

```lean
instance PhyslibQuantumMechanics.ReferenceFrames.Relativistic.instSFiniteElemVectorVelocityVelocityMeasure
  {d : ℕ} :
  MeasureTheory.SFinite (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure d)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.lintegral_velocityMeasure`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.lintegral_velocityMeasure {d : ℕ}
  {f : ↑(Lorentz.Velocity d) → ENNReal} (hf : Measurable f) :
  ∫⁻ (u : ↑(Lorentz.Velocity d)),
      f u ∂PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure d =
    ∫⁻ (p : EuclideanSpace ℝ (Fin d)),
      ENNReal.ofReal (√(1 + ‖p‖ ^ 2))⁻¹ * f (Lorentz.Velocity.ofSpatialPart p)
```

Hypotheses:

- `hf : Measurable f`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.radial`

The constant `∫₀¹ sᵈ ds`.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.radial (d : ℕ) : ENNReal
```

Definition:

```lean
noncomputable def radial (d : ℕ) : ℝ≥0∞ := ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ d)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.radial_ne_zero`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.radial_ne_zero {d : ℕ} :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.radial d ≠ 0
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.radial_ne_top`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.radial_ne_top {d : ℕ} :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.radial d ≠ ⊤
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.lintegral_cone`

**Directions of spacetime in terms of momenta.**

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.lintegral_cone {d : ℕ}
  {f : ↑(Lorentz.Velocity d) → ENNReal} (hf : Measurable f) :
  ∫⁻ (u : ↑(Lorentz.Velocity d)),
      f u ∂PhyslibQuantumMechanics.ReferenceFrames.Relativistic.coneMeasure d =
    PhyslibQuantumMechanics.ReferenceFrames.Relativistic.radial d *
      ∫⁻ (u : ↑(Lorentz.Velocity d)),
        f u ∂PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure d
```

Hypotheses:

- `hf : Measurable f`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.coneMeasure_eq`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.coneMeasure_eq {d : ℕ} :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.coneMeasure d =
    PhyslibQuantumMechanics.ReferenceFrames.Relativistic.radial d •
      PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure d
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.measurePreserving_move`

**Proper orthochronous Lorentz transformations keep `dᵈp / E`.**

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.measurePreserving_move {d : ℕ}
  (Λ : ↥(LorentzGroup.restricted d)) :
  MeasureTheory.MeasurePreserving (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.move Λ)
    (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure d)
    (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure d)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.reverse`

The opposite velocity.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.reverse {d : ℕ} (u : ↑(Lorentz.Velocity d)) :
  ↑(Lorentz.Velocity d)
```

Definition:

```lean
noncomputable def reverse (u : Velocity d) : Velocity d := Velocity.ofSpatialPart (-u.1.spatialPart)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spatialPart_reverse`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spatialPart_reverse {d : ℕ}
  (u : ↑(Lorentz.Velocity d)) :
  (↑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.reverse u)).spatialPart =
    -(↑u).spatialPart
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.reverse_reverse`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.reverse_reverse {d : ℕ}
  (u : ↑(Lorentz.Velocity d)) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.reverse
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.reverse u) =
    u
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.continuous_reverse`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.continuous_reverse {d : ℕ} :
  Continuous PhyslibQuantumMechanics.ReferenceFrames.Relativistic.reverse
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.measurePreserving_reverse`

Exchanging left and right keeps the measure too.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.measurePreserving_reverse {d : ℕ} :
  MeasureTheory.MeasurePreserving PhyslibQuantumMechanics.ReferenceFrames.Relativistic.reverse
    (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure d)
    (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure d)
```
