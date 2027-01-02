# The rest frame of a relativistic quantum particle in space

Module `PhyslibQuantumMechanics.ReferenceFrames.VelocityFrame`, source [`PhyslibQuantumMechanics/ReferenceFrames/VelocityFrame.lean`](../../../PhyslibQuantumMechanics/ReferenceFrames/VelocityFrame.lean).

## Overview

The laboratory sees the particles A and B with the four-velocities `a` and `b` in `d` space dimensions.
In the rest frame of A, the particle B has the velocity `L(a)⁻¹ b` and the laboratory has the opposite of
`a`. Here `L(a)` is the boost without a turn. In a superposition of velocities of A, each part of the
state gets its own boost. Along one line this is `RapidityFrame`.

## Key results

* `boostTo_reverse` : the boost to the opposite velocity undoes the boost.
* `spacePlace`, `spaceFrame`, `spaceFrame_ae` : **the unitary to the rest frame of A** on states that are
  square-integrable for `dᵈp / E`.
* `spacePlace_symm_apply` : the way back follows the same rule, with the laboratory in the role of A.
* `spacePlace_three` : **three changes in a row do not give the state back. All velocities are turned by
  one Wigner rotation.** A velocity fixes a rest frame only up to a turn of its axes.
* `spacePlace_three_ne` : an example where the turn isn't trivial.

## Hypotheses

Velocities are four-velocities in units of `c`. The momentum of a particle of mass `m` is `m c` times the
space part, so the masses drop out. Spin is not treated here. That A sees the others by this rule is the
definition of the frame.

## A. The laboratory as A sees it

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo_inv_smul_zero`

**A sees the laboratory move the other way.**

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo_inv_smul_zero {d : ℕ}
  (a : ↑(Lorentz.Velocity d)) :
  (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo a)⁻¹ • 0 =
    PhyslibQuantumMechanics.ReferenceFrames.Relativistic.reverse a
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo_reverse`

**The boost to the opposite velocity undoes the boost.**

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo_reverse {d : ℕ}
  (a : ↑(Lorentz.Velocity d)) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.reverse a) =
    (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo a)⁻¹
```

## B. The change of frame

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace`

From the velocities of A and B for the laboratory to those of B and the laboratory for A.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace {d : ℕ} :
  ↑(Lorentz.Velocity d) × ↑(Lorentz.Velocity d) ≃ ↑(Lorentz.Velocity d) × ↑(Lorentz.Velocity d)
```

Definition:

```lean
noncomputable def spacePlace : Velocity d × Velocity d ≃ Velocity d × Velocity d where
  toFun p := ((boostTo p.1)⁻¹ • p.2, reverse p.1)
  invFun q := (reverse q.2, (boostTo q.2)⁻¹ • q.1)
  left_inv p := by
    ext1
    · simp
    · change (boostTo (reverse p.1))⁻¹ • (boostTo p.1)⁻¹ • p.2 = p.2
      rw [boostTo_reverse, inv_inv, smul_inv_smul]
  right_inv q := by
    ext1
    · change (boostTo (reverse q.2))⁻¹ • (boostTo q.2)⁻¹ • q.1 = q.1
      rw [boostTo_reverse, inv_inv, smul_inv_smul]
    · simp
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace_apply`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace_apply {d : ℕ}
  (p : ↑(Lorentz.Velocity d) × ↑(Lorentz.Velocity d)) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace p =
    ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo p.1)⁻¹ • p.2,
      PhyslibQuantumMechanics.ReferenceFrames.Relativistic.reverse p.1)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace_symm_apply`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace_symm_apply {d : ℕ}
  (q : ↑(Lorentz.Velocity d) × ↑(Lorentz.Velocity d)) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace.symm q =
    (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.reverse q.2,
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo q.2)⁻¹ • q.1)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace_symm_eq_swap`

**The laboratory is a frame like any other.**

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace_symm_eq_swap {d : ℕ}
  (q : ↑(Lorentz.Velocity d) × ↑(Lorentz.Velocity d)) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace.symm q =
    (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace q.swap).swap
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace_smul`

A boost of the laboratory along with everything it sees: B keeps its speed for A, and its direction
is turned by a Wigner rotation.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace_smul {d : ℕ}
  (Λ : ↥(LorentzGroup.restricted d)) (p : ↑(Lorentz.Velocity d) × ↑(Lorentz.Velocity d)) :
  (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace (Λ • p.1, Λ • p.2)).1 =
    PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner Λ p.1 •
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace p).1
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.instSecondCountableTopologyElemVectorVelocity_physlibQuantumMechanics`

```lean
instance PhyslibQuantumMechanics.ReferenceFrames.Relativistic.instSecondCountableTopologyElemVectorVelocity_physlibQuantumMechanics
  {d : ℕ} : SecondCountableTopology ↑(Lorentz.Velocity d)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.instBorelSpaceElemVectorVelocity_physlibQuantumMechanics`

```lean
instance PhyslibQuantumMechanics.ReferenceFrames.Relativistic.instBorelSpaceElemVectorVelocity_physlibQuantumMechanics
  {d : ℕ} : BorelSpace ↑(Lorentz.Velocity d)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.instIsOpenPosMeasureElemVectorVelocityVelocityMeasure`

Every open set of velocities has a positive measure.

```lean
instance PhyslibQuantumMechanics.ReferenceFrames.Relativistic.instIsOpenPosMeasureElemVectorVelocityVelocityMeasure
  {d : ℕ} :
  (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure d).IsOpenPosMeasure
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.continuous_boostTo_inv_smul`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.continuous_boostTo_inv_smul {d : ℕ} :
  Continuous fun p => (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo p.1)⁻¹ • p.2
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.continuous_spacePlace_symm`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.continuous_spacePlace_symm {d : ℕ} :
  Continuous fun q =>
    (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.reverse q.2,
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo q.2)⁻¹ • q.1)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlaceEquiv`

`spacePlace` as a measurable equivalence.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlaceEquiv (d : ℕ) :
  ↑(Lorentz.Velocity d) × ↑(Lorentz.Velocity d) ≃ᵐ ↑(Lorentz.Velocity d) × ↑(Lorentz.Velocity d)
```

Definition:

```lean
noncomputable def spacePlaceEquiv (d : ℕ) : Velocity d × Velocity d ≃ᵐ Velocity d × Velocity d where
  toEquiv := spacePlace
  measurable_toFun := (continuous_boostTo_inv_smul.prodMk
    (continuous_reverse.comp continuous_fst)).measurable
  measurable_invFun := continuous_spacePlace_symm.measurable
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.measurePreserving_spacePlace`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.measurePreserving_spacePlace {d : ℕ} :
  MeasureTheory.MeasurePreserving
    (⇑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlaceEquiv d))
    ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure d).prod
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure d))
    ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure d).prod
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure d))
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceFrame`

**The change to the rest frame of A** in space.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceFrame.{u_1} {d : ℕ} {F : Type u_1}
  [NormedAddCommGroup F] [NormedSpace ℂ F] :
  ↥(MeasureTheory.Lp F 2
        ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure d).prod
          (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure d))) ≃ₗᵢ[ℂ]
    ↥(MeasureTheory.Lp F 2
        ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure d).prod
          (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure d)))
```

Definition:

```lean
noncomputable def spaceFrame :
    Lp F 2 ((velocityMeasure d).prod (velocityMeasure d)) ≃ₗᵢ[ℂ]
      Lp F 2 ((velocityMeasure d).prod (velocityMeasure d)) :=
  transport (spacePlaceEquiv d) measurePreserving_spacePlace
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceFrame_ae`

The amplitude for B at `q.1` and the laboratory at `q.2` is the laboratory's amplitude for A at the
opposite of `q.2` and B at `L(q.2)⁻¹ q.1`.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceFrame_ae.{u_1} {d : ℕ} {F : Type u_1}
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  (ψ :
    ↥(MeasureTheory.Lp F 2
        ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure d).prod
          (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure d)))) :
  ↑↑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceFrame
          ψ) =ᵐ[(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure d).prod
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure d)]
    fun q =>
    ↑↑ψ
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.reverse q.2,
        (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo q.2)⁻¹ • q.1)
```

## C. Three changes in a row

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace_three`

**Round the three frames the velocities come back turned.** The turn is the inverse of the Wigner
rotation of the boost to A for the velocity that A sees of B.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace_three {d : ℕ}
  (a b : ↑(Lorentz.Velocity d)) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace
        (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace (a, b))) =
    ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner
            (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo a)
            ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo a)⁻¹ • b))⁻¹ •
        a,
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner
            (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo a)
            ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo a)⁻¹ • b))⁻¹ •
        b)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace_three_ray`

Along one line they do come back.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace_three_ray {d : ℕ}
  {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (a b : ℝ) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace
        (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace
          (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray n hn a,
            PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray n hn b))) =
    (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray n hn a,
      PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray n hn b)
```

Hypotheses:

- `hn : ‖n‖ = 1`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace_three_ne`

**In two or more dimensions they need not.** Here A moves along `m` and sees B move at a right
angle.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace_three_ne {d : ℕ}
  {n m : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (h : inner ℝ n m = 0) {a b : ℝ}
  (ha : a ≠ 0) (hb : b ≠ 0) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace
        (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spacePlace
          (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray m hm b,
            PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo
                (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray m hm b) •
              PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray n hn a))) ≠
    (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray m hm b,
      PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo
          (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray m hm b) •
        PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray n hn a)
```

Hypotheses:

- `hn : ‖n‖ = 1`
- `hm : ‖m‖ = 1`
- `h : inner ℝ n m = 0`
- `ha : a ≠ 0`
- `hb : b ≠ 0`
