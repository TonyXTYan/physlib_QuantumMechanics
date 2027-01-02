# A force between two particles acts only on their relative position

Module `PhyslibQuantumMechanics.Dynamics.PairForce`, source [`PhyslibQuantumMechanics/Dynamics/PairForce.lean`](../../../PhyslibQuantumMechanics/Dynamics/PairForce.lean).

## Overview

The potential between two particles depends on `x₁ - x₂`. This file shows that multiplying by such a
function leaves the centre of mass alone, in the variables of `PairMotion`. It is shown for plane
waves first. They tell all bounded functions apart, because they fix the density that a state has.

## Key results

* `apart` : multiplying by a function of `x₁ - x₂`.
* `relative_apart` : **it is the same function of the relative position, for every total momentum.**

## Hypotheses

The function is measurable and bounded.

### `PhyslibQuantumMechanics.Dynamics.PairMotion.both`

The size of a region of two positions.

```lean
abbrev PhyslibQuantumMechanics.Dynamics.PairMotion.both.{u_1} (V : Type u_1) [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
  MeasureTheory.Measure (V × V)
```

Definition:

```lean
abbrev both : Measure (V × V) := (volume : Measure V).prod volume
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.apart`

Multiplying by a function of `x₁ - x₂`.

```lean
def PhyslibQuantumMechanics.Dynamics.PairMotion.apart.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {h : V → ℂ}
  {M : ℝ} (mh : Measurable h) (hh : ∀ (x : V), ‖h x‖ ≤ M) :
  ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V) →L[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)
```

Definition:

```lean
def apart : Pair V →L[ℂ] Pair V :=
  mult (fun q : V × V => h (q.1 - q.2)) M (mh.comp (by fun_prop)).aestronglyMeasurable fun _ => hh _
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.apart_ae`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.apart_ae.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {h : V → ℂ}
  {M : ℝ} (mh : Measurable h) (hh : ∀ (x : V), ‖h x‖ ≤ M)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  ↑↑((PhyslibQuantumMechanics.Dynamics.PairMotion.apart mh hh)
          x) =ᵐ[PhyslibQuantumMechanics.Dynamics.PairMotion.both V]
    fun q => h (q.1 - q.2) * ↑↑x q
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `mh : Measurable h`
- `hh : ∀ (x : V), ‖h x‖ ≤ M`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.onFirst`

Multiplying by a function of the first variable.

```lean
def PhyslibQuantumMechanics.Dynamics.PairMotion.onFirst.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {h : V → ℂ}
  {M : ℝ} (mh : Measurable h) (hh : ∀ (x : V), ‖h x‖ ≤ M) :
  ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V) →L[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)
```

Definition:

```lean
def onFirst : Pair V →L[ℂ] Pair V :=
  mult (fun q : V × V => h q.1) M (mh.comp measurable_fst).aestronglyMeasurable fun _ => hh _
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.onWave`

Multiplying a wave by a function.

```lean
def PhyslibQuantumMechanics.Dynamics.PairMotion.onWave.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {h : V → ℂ}
  {M : ℝ} (mh : Measurable h) (hh : ∀ (x : V), ‖h x‖ ≤ M) :
  ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Definition:

```lean
def onWave : Wave V →L[ℂ] Wave V := times h M mh.aestronglyMeasurable hh
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.one_onWave`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.one_onWave.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {h : V → ℂ} {M : ℝ}
  (mh : Measurable h) (hh : ∀ (x : V), ‖h x‖ ≤ M) :
  (PhyslibQuantumMechanics.Dynamics.PairMotion.one u v).lift
      (PhyslibQuantumMechanics.Dynamics.PairMotion.onWave mh hh) =
    PhyslibQuantumMechanics.Dynamics.PairMotion.onFirst mh hh
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `mh : Measurable h`
- `hh : ∀ (x : V), ‖h x‖ ≤ M`

### Plane waves

### `PhyslibQuantumMechanics.Dynamics.PairMotion.measurable_plane`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.measurable_plane.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] (k : V) :
  Measurable (PhyslibQuantumMechanics.Dynamics.PairMotion.plane k)
```

Hypotheses:

- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.plane_sub`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.plane_sub.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (k x y : V) :
  PhyslibQuantumMechanics.Dynamics.PairMotion.plane k (x - y) =
    PhyslibQuantumMechanics.Dynamics.PairMotion.plane k x *
      PhyslibQuantumMechanics.Dynamics.PairMotion.plane (-k) y
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.apart_plane_product`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.apart_plane_product.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (k : V) (f g : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  (PhyslibQuantumMechanics.Dynamics.PairMotion.apart ⋯ ⋯)
      (PhyslibQuantumMechanics.QuantumFields.product f g) =
    PhyslibQuantumMechanics.QuantumFields.product
      ((PhyslibQuantumMechanics.Dynamics.PairMotion.wavePlane k) f)
      ((PhyslibQuantumMechanics.Dynamics.PairMotion.wavePlane (-k)) g)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.fourier_wavePlane`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.fourier_wavePlane.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (k : V) (f : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  (PhyslibQuantumMechanics.Dynamics.PairMotion.fourierWave V)
      ((PhyslibQuantumMechanics.Dynamics.PairMotion.wavePlane k) f) =
    (PhyslibQuantumMechanics.Dynamics.PairMotion.shift k)
      ((PhyslibQuantumMechanics.Dynamics.PairMotion.fourierWave V) f)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.measurePreserving_shiftFirst`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.measurePreserving_shiftFirst.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (k : V) :
  MeasureTheory.MeasurePreserving
    (⇑((MeasurableEquiv.addRight k).prodCongr (MeasurableEquiv.refl V)))
    (PhyslibQuantumMechanics.Dynamics.PairMotion.both V)
    (PhyslibQuantumMechanics.Dynamics.PairMotion.both V)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.one_shift_ae`

A shift of the first variable.

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.one_shift_ae.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (k : V)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  ↑↑(((PhyslibQuantumMechanics.Dynamics.PairMotion.one u v).lift
            (PhyslibQuantumMechanics.Dynamics.Copies.asMap
              (PhyslibQuantumMechanics.Dynamics.PairMotion.shift k)))
          x) =ᵐ[PhyslibQuantumMechanics.Dynamics.PairMotion.both V]
    fun q => ↑↑x (q.1 - k, q.2)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.toTotal_shift`

Opposite shifts of the two momenta shift the momentum of the relative motion.

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.toTotal_shift.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (a b : ℝ)
  (hab : a + b = 1) (k : V) (f g : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  (PhyslibQuantumMechanics.Dynamics.PairMotion.toTotal a b hab)
      (PhyslibQuantumMechanics.QuantumFields.product
        ((PhyslibQuantumMechanics.Dynamics.PairMotion.shift k) f)
        ((PhyslibQuantumMechanics.Dynamics.PairMotion.shift (-k)) g)) =
    ((PhyslibQuantumMechanics.Dynamics.PairMotion.one u v).lift
        (PhyslibQuantumMechanics.Dynamics.Copies.asMap
          (PhyslibQuantumMechanics.Dynamics.PairMotion.shift k)))
      ((PhyslibQuantumMechanics.Dynamics.PairMotion.toTotal a b hab)
        (PhyslibQuantumMechanics.QuantumFields.product f g))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `hab : a + b = 1`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.relative_apart_plane`

A plane wave in `x₁ - x₂` is a plane wave in the relative position.

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.relative_apart_plane.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (a b : ℝ)
  (hab : a + b = 1) (k : V) (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  (PhyslibQuantumMechanics.Dynamics.PairMotion.relative u v a b hab)
      ((PhyslibQuantumMechanics.Dynamics.PairMotion.apart ⋯ ⋯) x) =
    ((PhyslibQuantumMechanics.Dynamics.PairMotion.one u v).lift
        (PhyslibQuantumMechanics.Dynamics.PairMotion.wavePlane k))
      ((PhyslibQuantumMechanics.Dynamics.PairMotion.relative u v a b hab) x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `hab : a + b = 1`

### Any function of the distance

### `PhyslibQuantumMechanics.Dynamics.PairMotion.density_eq`

The relative position is found with the same chances either way.

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.density_eq.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (a b : ℝ)
  (hab : a + b = 1) (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  MeasureTheory.Measure.map (fun q => q.1 - q.2)
      (PhyslibQuantumMechanics.Dynamics.PairMotion.density x) =
    MeasureTheory.Measure.map Prod.fst
      (PhyslibQuantumMechanics.Dynamics.PairMotion.density
        ((PhyslibQuantumMechanics.Dynamics.PairMotion.relative u v a b hab) x))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `hab : a + b = 1`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.relative_apart`

**A force that depends on the distance acts on the relative position alone.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.relative_apart.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (a b : ℝ)
  (hab : a + b = 1) {h : V → ℂ} {M : ℝ} (mh : Measurable h) (hh : ∀ (x : V), ‖h x‖ ≤ M)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  (PhyslibQuantumMechanics.Dynamics.PairMotion.relative u v a b hab)
      ((PhyslibQuantumMechanics.Dynamics.PairMotion.apart mh hh) x) =
    ((PhyslibQuantumMechanics.Dynamics.PairMotion.one u v).lift
        (PhyslibQuantumMechanics.Dynamics.PairMotion.onWave mh hh))
      ((PhyslibQuantumMechanics.Dynamics.PairMotion.relative u v a b hab) x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `hab : a + b = 1`
- `mh : Measurable h`
- `hh : ∀ (x : V), ‖h x‖ ≤ M`
