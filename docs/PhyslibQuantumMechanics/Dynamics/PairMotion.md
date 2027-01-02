# The free motion of two particles is that of their centre of mass and of their relative position

Module `PhyslibQuantumMechanics.Dynamics.PairMotion`, source [`PhyslibQuantumMechanics/Dynamics/PairMotion.lean`](../../../PhyslibQuantumMechanics/Dynamics/PairMotion.lean).

## Overview

Two free particles each move on their own. In other variables that is one particle for the relative
position and one for the centre of mass. This file proves it for every square-integrable function of
two positions. The variables are the relative position and the total momentum, since the motion of
the centre of mass only turns the phase of each total momentum.

## Key results

* `pairFree` : the free motion of two particles.
* `relative` : from two positions to the relative position and the total momentum. It keeps all
  overlaps and reaches every state.
* `relative_pairFree` : **the free motion splits.**

## Hypotheses

A particle of the mass `m` has the rate `τ = 2π²ħ/m`, because wave vectors are counted per turn. The
sum of the two rates is positive. The relative motion then has the rate `τ₁ + τ₂`, which belongs to
the reduced mass, and the centre of mass has the rate `τ₁τ₂/(τ₁ + τ₂)`, which belongs to the sum of
the masses.

### `PhyslibQuantumMechanics.Dynamics.PairMotion.Pair`

The wave functions of two particles.

```lean
abbrev PhyslibQuantumMechanics.Dynamics.PairMotion.Pair.{u_1} (V : Type u_1) [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
  AddSubgroup (V × V →ₘ[MeasureTheory.volume.prod MeasureTheory.volume] ℂ)
```

Definition:

```lean
abbrev Pair := Lp ℂ 2 ((volume : Measure V).prod (volume : Measure V))
```

### Plane waves shift the momentum

### `PhyslibQuantumMechanics.Dynamics.PairMotion.plane`

The plane wave with the wave vector `k`.

```lean
def PhyslibQuantumMechanics.Dynamics.PairMotion.plane.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (k x : V) : ℂ
```

Definition:

```lean
def plane (k x : V) : ℂ := cexp ((2 * Real.pi * ⟪k, x⟫_ℝ : ℝ) * I)
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.continuous_plane`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.continuous_plane.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (k : V) :
  Continuous (PhyslibQuantumMechanics.Dynamics.PairMotion.plane k)
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.norm_plane`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.norm_plane.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (k x : V) : ‖PhyslibQuantumMechanics.Dynamics.PairMotion.plane k x‖ = 1
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.wavePlane`

The plane wave as a map on waves.

```lean
def PhyslibQuantumMechanics.Dynamics.PairMotion.wavePlane.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (k : V) :
  ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Definition:

```lean
def wavePlane (k : V) : Wave V →L[ℂ] Wave V :=
  times (plane k) 1 (continuous_plane k).aestronglyMeasurable fun x => (norm_plane k x).le
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.measurePreserving_shift`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.measurePreserving_shift.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (k : V) :
  MeasureTheory.MeasurePreserving (⇑(MeasurableEquiv.addRight k)) MeasureTheory.volume
    MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.shift`

The shift of a wave by `k`.

```lean
def PhyslibQuantumMechanics.Dynamics.PairMotion.shift.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (k : V) :
  ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) ≃ₗᵢ[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Definition:

```lean
def shift (k : V) : Wave V ≃ₗᵢ[ℂ] Wave V := transport _ (measurePreserving_shift k)
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.shift_ae`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.shift_ae.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (k : V)
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  ↑↑((PhyslibQuantumMechanics.Dynamics.PairMotion.shift k) ψ) =ᵐ[MeasureTheory.volume] fun p =>
    ↑↑ψ (p - k)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.fourierInv_sub`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.fourierInv_sub.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (k : V) (f : V → ℂ) (x : V) :
  FourierTransformInv.fourierInv (fun p => f (p - k)) x =
    PhyslibQuantumMechanics.Dynamics.PairMotion.plane k x * FourierTransformInv.fourierInv f x
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.fourierInv_shift`

A shift of the momentum is a plane wave in space.

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.fourierInv_shift.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (k : V) (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  FourierTransformInv.fourierInv ((PhyslibQuantumMechanics.Dynamics.PairMotion.shift k) ψ) =
    (PhyslibQuantumMechanics.Dynamics.PairMotion.wavePlane k) (FourierTransformInv.fourierInv ψ)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### The momenta of the pair

### `PhyslibQuantumMechanics.Dynamics.PairMotion.split`

From the momenta of two particles to the momentum of their relative motion and the total one.
The first particle has the share `a` of the total when nothing moves between them.

```lean
def PhyslibQuantumMechanics.Dynamics.PairMotion.split.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (a b : ℝ)
  (hab : a + b = 1) : V × V ≃ᵐ V × V
```

Definition:

```lean
def split (a b : ℝ) (hab : a + b = 1) : V × V ≃ᵐ V × V where
  toFun p := (b • p.1 - a • p.2, p.1 + p.2)
  invFun q := (q.1 + a • q.2, b • q.2 - q.1)
  left_inv p := by
    have h : b = 1 - a := by linarith
    subst h
    ext <;> simp only <;> module
  right_inv q := by
    have h : b = 1 - a := by linarith
    subst h
    ext <;> simp only <;> module
  measurable_toFun := by
    change Measurable fun p : V × V => (b • p.1 - a • p.2, p.1 + p.2)
    fun_prop
  measurable_invFun := by
    change Measurable fun q : V × V => (q.1 + a • q.2, b • q.2 - q.1)
    fun_prop
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.measurePreserving_split`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.measurePreserving_split.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (a b : ℝ) (hab : a + b = 1) :
  MeasureTheory.MeasurePreserving (⇑(PhyslibQuantumMechanics.Dynamics.PairMotion.split a b hab))
    (MeasureTheory.volume.prod MeasureTheory.volume)
    (MeasureTheory.volume.prod MeasureTheory.volume)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hab : a + b = 1`

### From two positions to the relative position and the total momentum

### `PhyslibQuantumMechanics.Dynamics.PairMotion.fourierWave`

The Fourier transform of a wave.

```lean
def PhyslibQuantumMechanics.Dynamics.PairMotion.fourierWave.{u_1} (V : Type u_1) [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
  ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) ≃ₗᵢ[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Definition:

```lean
def fourierWave : Wave V ≃ₗᵢ[ℂ] Wave V := Lp.fourierTransformₗᵢ V ℂ
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.one`

The functions of two positions as copies of the waves of the first particle.

```lean
def PhyslibQuantumMechanics.Dynamics.PairMotion.one.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  PhyslibQuantumMechanics.Dynamics.Copies F ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
    ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)
```

Definition:

```lean
def one : Copies F (Wave V) (Pair V) := first u v
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.two`

The functions of two positions as copies of the waves of the second particle.

```lean
def PhyslibQuantumMechanics.Dynamics.PairMotion.two.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  PhyslibQuantumMechanics.Dynamics.Copies B ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
    ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)
```

Definition:

```lean
def two : Copies B (Wave V) (Pair V) := second u v
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.one_lift`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.one_lift.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (A :
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (f g : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  ((PhyslibQuantumMechanics.Dynamics.PairMotion.one u v).lift A)
      (PhyslibQuantumMechanics.QuantumFields.product f g) =
    PhyslibQuantumMechanics.QuantumFields.product (A f) g
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.two_lift`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.two_lift.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (A :
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (f g : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  ((PhyslibQuantumMechanics.Dynamics.PairMotion.two u v).lift A)
      (PhyslibQuantumMechanics.QuantumFields.product f g) =
    PhyslibQuantumMechanics.QuantumFields.product f (A g)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.one_two`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.one_two.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (A A' :
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  ((PhyslibQuantumMechanics.Dynamics.PairMotion.one u v).lift A)
      (((PhyslibQuantumMechanics.Dynamics.PairMotion.two u v).lift A') x) =
    ((PhyslibQuantumMechanics.Dynamics.PairMotion.two u v).lift A')
      (((PhyslibQuantumMechanics.Dynamics.PairMotion.one u v).lift A) x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.fourierBoth`

Both positions turned into momenta.

```lean
def PhyslibQuantumMechanics.Dynamics.PairMotion.fourierBoth.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V) ≃ₗᵢ[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)
```

Definition:

```lean
def fourierBoth : Pair V ≃ₗᵢ[ℂ] Pair V :=
  ((one u v).liftEquiv (fourierWave V)).trans
    ((two u v).liftEquiv (fourierWave V))
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.fourierBoth_apply`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.fourierBoth_apply.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  (PhyslibQuantumMechanics.Dynamics.PairMotion.fourierBoth u v) x =
    ((PhyslibQuantumMechanics.Dynamics.PairMotion.two u v).lift
        (PhyslibQuantumMechanics.Dynamics.Copies.asMap
          (PhyslibQuantumMechanics.Dynamics.PairMotion.fourierWave V)))
      (((PhyslibQuantumMechanics.Dynamics.PairMotion.one u v).lift
          (PhyslibQuantumMechanics.Dynamics.Copies.asMap
            (PhyslibQuantumMechanics.Dynamics.PairMotion.fourierWave V)))
        x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.fourierBoth_product`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.fourierBoth_product.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (f g : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  (PhyslibQuantumMechanics.Dynamics.PairMotion.fourierBoth u v)
      (PhyslibQuantumMechanics.QuantumFields.product f g) =
    PhyslibQuantumMechanics.QuantumFields.product (FourierTransform.fourier f)
      (FourierTransform.fourier g)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.toTotal`

The momenta of the two particles turned into the relative and the total momentum.

```lean
def PhyslibQuantumMechanics.Dynamics.PairMotion.toTotal.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (a b : ℝ)
  (hab : a + b = 1) :
  ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V) ≃ₗᵢ[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)
```

Definition:

```lean
def toTotal (a b : ℝ) (hab : a + b = 1) : Pair V ≃ₗᵢ[ℂ] Pair V :=
  transport (split a b hab) (measurePreserving_split a b hab)
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.toTotal_ae`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.toTotal_ae.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (a b : ℝ)
  (hab : a + b = 1) (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  ↑↑((PhyslibQuantumMechanics.Dynamics.PairMotion.toTotal a b hab)
          x) =ᵐ[MeasureTheory.volume.prod MeasureTheory.volume]
    fun q => ↑↑x (q.1 + a • q.2, b • q.2 - q.1)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hab : a + b = 1`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.relative`

**The pair as a function of the relative position and the total momentum.**

```lean
def PhyslibQuantumMechanics.Dynamics.PairMotion.relative.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (a b : ℝ)
  (hab : a + b = 1) :
  ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V) ≃ₗᵢ[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)
```

Definition:

```lean
def relative (a b : ℝ) (hab : a + b = 1) : Pair V ≃ₗᵢ[ℂ] Pair V :=
  ((fourierBoth u v).trans (toTotal a b hab)).trans
    ((one u v).liftEquiv (fourierWave V).symm)
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.relative_apply`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.relative_apply.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (a b : ℝ)
  (hab : a + b = 1) (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  (PhyslibQuantumMechanics.Dynamics.PairMotion.relative u v a b hab) x =
    ((PhyslibQuantumMechanics.Dynamics.PairMotion.one u v).lift
        (PhyslibQuantumMechanics.Dynamics.Copies.asMap
          (PhyslibQuantumMechanics.Dynamics.PairMotion.fourierWave V).symm))
      ((PhyslibQuantumMechanics.Dynamics.PairMotion.toTotal a b hab)
        ((PhyslibQuantumMechanics.Dynamics.PairMotion.fourierBoth u v) x))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `hab : a + b = 1`

### The free motion splits

### `PhyslibQuantumMechanics.Dynamics.PairMotion.phases_both_ae`

A factor for each of the two variables.

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.phases_both_ae.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (α β : ℝ)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  ↑↑(((PhyslibQuantumMechanics.Dynamics.PairMotion.one u v).lift
            (PhyslibQuantumMechanics.Dynamics.FreeWaves.phases α))
          (((PhyslibQuantumMechanics.Dynamics.PairMotion.two u v).lift
              (PhyslibQuantumMechanics.Dynamics.FreeWaves.phases β))
            x)) =ᵐ[MeasureTheory.volume.prod MeasureTheory.volume]
    fun q =>
    PhyslibQuantumMechanics.Dynamics.FreeWaves.phase α q.1 *
        PhyslibQuantumMechanics.Dynamics.FreeWaves.phase β q.2 *
      ↑↑x q
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.phase_split`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.phase_split.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {τ₁ τ₂ : ℝ} (h : 0 < τ₁ + τ₂) (t : ℝ) (q P : V) :
  PhyslibQuantumMechanics.Dynamics.FreeWaves.phase (τ₁ * t) (q + (τ₂ / (τ₁ + τ₂)) • P) *
      PhyslibQuantumMechanics.Dynamics.FreeWaves.phase (τ₂ * t) ((τ₁ / (τ₁ + τ₂)) • P - q) =
    PhyslibQuantumMechanics.Dynamics.FreeWaves.phase ((τ₁ + τ₂) * t) q *
      PhyslibQuantumMechanics.Dynamics.FreeWaves.phase (τ₁ * τ₂ / (τ₁ + τ₂) * t) P
```

Hypotheses:

- `h : 0 < τ₁ + τ₂`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.phases_toTotal`

The energy of two particles is that of their relative motion and that of the whole.

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.phases_toTotal.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {τ₁ τ₂ : ℝ}
  (h : 0 < τ₁ + τ₂) (hab : τ₂ / (τ₁ + τ₂) + τ₁ / (τ₁ + τ₂) = 1) (t : ℝ)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  (PhyslibQuantumMechanics.Dynamics.PairMotion.toTotal (τ₂ / (τ₁ + τ₂)) (τ₁ / (τ₁ + τ₂)) hab)
      (((PhyslibQuantumMechanics.Dynamics.PairMotion.one u v).lift
          (PhyslibQuantumMechanics.Dynamics.FreeWaves.phases (τ₁ * t)))
        (((PhyslibQuantumMechanics.Dynamics.PairMotion.two u v).lift
            (PhyslibQuantumMechanics.Dynamics.FreeWaves.phases (τ₂ * t)))
          x)) =
    ((PhyslibQuantumMechanics.Dynamics.PairMotion.one u v).lift
        (PhyslibQuantumMechanics.Dynamics.FreeWaves.phases ((τ₁ + τ₂) * t)))
      (((PhyslibQuantumMechanics.Dynamics.PairMotion.two u v).lift
          (PhyslibQuantumMechanics.Dynamics.FreeWaves.phases (τ₁ * τ₂ / (τ₁ + τ₂) * t)))
        ((PhyslibQuantumMechanics.Dynamics.PairMotion.toTotal (τ₂ / (τ₁ + τ₂)) (τ₁ / (τ₁ + τ₂)) hab)
          x))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `h : 0 < τ₁ + τ₂`
- `hab : τ₂ / (τ₁ + τ₂) + τ₁ / (τ₁ + τ₂) = 1`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.shares_add`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.shares_add {τ₁ τ₂ : ℝ} (h : 0 < τ₁ + τ₂) :
  τ₂ / (τ₁ + τ₂) + τ₁ / (τ₁ + τ₂) = 1
```

Hypotheses:

- `h : 0 < τ₁ + τ₂`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree`

The free motion of two particles: each moves on its own.

```lean
def PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (τ₁ τ₂ t : ℝ) :
  ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V) ≃ₗᵢ[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)
```

Definition:

```lean
def pairFree (τ₁ τ₂ t : ℝ) : Pair V ≃ₗᵢ[ℂ] Pair V :=
  ((one u v).liftEquiv (drift (τ₁ * t))).trans ((two u v).liftEquiv (drift (τ₂ * t)))
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree_apply`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree_apply.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (τ₁ τ₂ t : ℝ)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  (PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree u v τ₁ τ₂ t) x =
    ((PhyslibQuantumMechanics.Dynamics.PairMotion.two u v).lift
        (PhyslibQuantumMechanics.Dynamics.Copies.asMap
          (PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (τ₂ * t))))
      (((PhyslibQuantumMechanics.Dynamics.PairMotion.one u v).lift
          (PhyslibQuantumMechanics.Dynamics.Copies.asMap
            (PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (τ₁ * t))))
        x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree_product`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree_product.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (τ₁ τ₂ t : ℝ)
  (f g : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  (PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree u v τ₁ τ₂ t)
      (PhyslibQuantumMechanics.QuantumFields.product f g) =
    PhyslibQuantumMechanics.QuantumFields.product
      ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (τ₁ * t)) f)
      ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (τ₂ * t)) g)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.fourierBoth_pairFree`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.fourierBoth_pairFree.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (τ₁ τ₂ t : ℝ)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  (PhyslibQuantumMechanics.Dynamics.PairMotion.fourierBoth u v)
      ((PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree u v τ₁ τ₂ t) x) =
    ((PhyslibQuantumMechanics.Dynamics.PairMotion.one u v).lift
        (PhyslibQuantumMechanics.Dynamics.FreeWaves.phases (τ₁ * t)))
      (((PhyslibQuantumMechanics.Dynamics.PairMotion.two u v).lift
          (PhyslibQuantumMechanics.Dynamics.FreeWaves.phases (τ₂ * t)))
        ((PhyslibQuantumMechanics.Dynamics.PairMotion.fourierBoth u v) x))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.relative_pairFree`

**The free motion splits**: the relative position moves as one particle with the rate `τ₁ + τ₂`,
and the total momentum only gets a phase.

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.relative_pairFree.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {τ₁ τ₂ : ℝ}
  (h : 0 < τ₁ + τ₂) (hab : τ₂ / (τ₁ + τ₂) + τ₁ / (τ₁ + τ₂) = 1) (t : ℝ)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  (PhyslibQuantumMechanics.Dynamics.PairMotion.relative u v (τ₂ / (τ₁ + τ₂)) (τ₁ / (τ₁ + τ₂)) hab)
      ((PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree u v τ₁ τ₂ t) x) =
    ((PhyslibQuantumMechanics.Dynamics.PairMotion.two u v).lift
        (PhyslibQuantumMechanics.Dynamics.FreeWaves.phases (τ₁ * τ₂ / (τ₁ + τ₂) * t)))
      (((PhyslibQuantumMechanics.Dynamics.PairMotion.one u v).lift
          (PhyslibQuantumMechanics.Dynamics.Copies.asMap
            (PhyslibQuantumMechanics.Dynamics.FreeWaves.drift ((τ₁ + τ₂) * t))))
        ((PhyslibQuantumMechanics.Dynamics.PairMotion.relative u v (τ₂ / (τ₁ + τ₂)) (τ₁ / (τ₁ + τ₂))
            hab)
          x))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `h : 0 < τ₁ + τ₂`
- `hab : τ₂ / (τ₁ + τ₂) + τ₁ / (τ₁ + τ₂) = 1`
