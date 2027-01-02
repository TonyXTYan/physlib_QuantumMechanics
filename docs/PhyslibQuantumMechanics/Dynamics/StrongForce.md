# Two atoms with a strong force are bound or fly apart

Module `PhyslibQuantumMechanics.Dynamics.StrongForce`, source [`PhyslibQuantumMechanics/Dynamics/StrongForce.lean`](../../../PhyslibQuantumMechanics/Dynamics/StrongForce.lean).

## Overview

`ShortRangeForce` shows that two atoms fly apart if the force between them is weak. A strong force
can bind them. This file shows that there is no third case, for a force of any strength. Every state
is a bound part and a part that flies apart freely. And atoms that come in freely always go out
freely: a strong force alone doesn't make them stick.

## Key results

* `isLocal_near` : near the centre, a limited range of wave vectors has room for few states only.
* `isSplit` : a force that is at most `K/(1 + r²)` has all that `StrongCollision` asks for.
* `collision`, `force_ae` : the collision of two atoms with a given potential.
* `exists_scattering` : **every free motion before the collision ends as one free motion after it,
  for a potential of any strength that falls off at least like `1/r²`.**
* `exists_add` : **every state is a bound part and a part that flies apart freely.**

## Hypotheses

Any finite dimension except zero, and a measurable potential `U`, over `ħ`, with
`|U x| ≤ c/(1 + |x|²)` for some number `c`, however large. So the potential is bounded: a repulsive
core may be as high as one likes, but not infinite, and a Coulomb core isn't covered. Only the
relative position of the atoms is treated here.

### Near the centre there is room for few states

### `PhyslibQuantumMechanics.Dynamics.StrongForce.toMomentum`

The Fourier transform as a map.

```lean
def PhyslibQuantumMechanics.Dynamics.StrongForce.toMomentum.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
  ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Definition:

```lean
def toMomentum : Wave V →L[ℂ] Wave V :=
  (Lp.fourierTransformₗᵢ V ℂ).toContinuousLinearEquiv.toContinuousLinearMap
```

### `PhyslibQuantumMechanics.Dynamics.StrongForce.toPosition`

And back.

```lean
def PhyslibQuantumMechanics.Dynamics.StrongForce.toPosition.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
  ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Definition:

```lean
def toPosition : Wave V →L[ℂ] Wave V :=
  (Lp.fourierTransformₗᵢ V ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap
```

### `PhyslibQuantumMechanics.Dynamics.StrongForce.toMomentum_apply`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.toMomentum_apply.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  PhyslibQuantumMechanics.Dynamics.StrongForce.toMomentum x = FourierTransform.fourier x
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.toPosition_apply`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.toPosition_apply.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  PhyslibQuantumMechanics.Dynamics.StrongForce.toPosition x = FourierTransformInv.fourierInv x
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.norm_fourierInv`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.norm_fourierInv.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  ‖FourierTransformInv.fourierInv x‖ = ‖x‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.measurable_near`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.measurable_near.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] :
  Measurable PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near
```

Hypotheses:

- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.filter`

The factor `g` on each wave vector, for a smooth `g`.

```lean
def PhyslibQuantumMechanics.Dynamics.StrongForce.filter.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (g : SchwartzMap V ℂ) :
  ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Definition:

```lean
def filter (g : 𝓢(V, ℂ)) : Wave V →L[ℂ] Wave V :=
  toPosition ∘L times g (SchwartzMap.seminorm ℝ 0 0 g) g.continuous.aestronglyMeasurable
    (fun ξ => norm_le_seminorm ℝ g ξ) ∘L toMomentum
```

### `PhyslibQuantumMechanics.Dynamics.StrongForce.fourier_filter`

The wave vectors after the filter.

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.fourier_filter.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (g : SchwartzMap V ℂ) (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  FourierTransform.fourier ((PhyslibQuantumMechanics.Dynamics.StrongForce.filter g) x) =
    (PhyslibQuantumMechanics.Dynamics.FreeWaves.times (⇑g) ((SchwartzMap.seminorm ℝ 0 0) g) ⋯ ⋯)
      (FourierTransform.fourier x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.eq_of_fourier`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.eq_of_fourier.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {x y : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (h : FourierTransform.fourier x = FourierTransform.fourier y) : x = y
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `h : FourierTransform.fourier x = FourierTransform.fourier y`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.evolveSmooth`

The free motion of a smooth wave.

```lean
def PhyslibQuantumMechanics.Dynamics.StrongForce.evolveSmooth.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (θ : ℝ) (u : SchwartzMap V ℂ) : SchwartzMap V ℂ
```

Definition:

```lean
def evolveSmooth (θ : ℝ) (u : 𝓢(V, ℂ)) : 𝓢(V, ℂ) := 𝓕⁻ (phaseSmooth θ (𝓕 u))
```

### `PhyslibQuantumMechanics.Dynamics.StrongForce.drift_smooth`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.drift_smooth.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (θ : ℝ) (u : SchwartzMap V ℂ) :
  (PhyslibQuantumMechanics.Dynamics.FreeWaves.drift θ) (u.toLp 2 MeasureTheory.volume) =
    (PhyslibQuantumMechanics.Dynamics.StrongForce.evolveSmooth θ u).toLp 2 MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.filter_smooth`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.filter_smooth.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (g u : SchwartzMap V ℂ) :
  (PhyslibQuantumMechanics.Dynamics.StrongForce.filter g) (u.toLp 2 MeasureTheory.volume) =
    (FourierTransformInv.fourierInv
          ((SchwartzMap.smulLeftCLM ℂ ⇑g) (FourierTransform.fourier u))).toLp
      2 MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.reader`

The plane wave that reads off the value at `y`.

```lean
def PhyslibQuantumMechanics.Dynamics.StrongForce.reader.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (g : SchwartzMap V ℂ) (y k : V) : ℂ
```

Definition:

```lean
def reader (g : 𝓢(V, ℂ)) (y k : V) : ℂ := conj (PairMotion.plane y k * g k)
```

### `PhyslibQuantumMechanics.Dynamics.StrongForce.memLp_reader`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.memLp_reader.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (g : SchwartzMap V ℂ) (y : V) :
  MeasureTheory.MemLp (PhyslibQuantumMechanics.Dynamics.StrongForce.reader g y) 2
    MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.norm_reader_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.norm_reader_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (g : SchwartzMap V ℂ) (y : V) :
  ‖MeasureTheory.MemLp.toLp (PhyslibQuantumMechanics.Dynamics.StrongForce.reader g y) ⋯‖ ≤
    ‖g.toLp 2 MeasureTheory.volume‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.filter_value`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.filter_value.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (g u : SchwartzMap V ℂ) (y : V) :
  (FourierTransformInv.fourierInv ((SchwartzMap.smulLeftCLM ℂ ⇑g) (FourierTransform.fourier u))) y =
    inner ℂ (MeasureTheory.MemLp.toLp (PhyslibQuantumMechanics.Dynamics.StrongForce.reader g y) ⋯)
      (FourierTransform.fourier (u.toLp 2 MeasureTheory.volume))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.within`

What a wave has within the distance `R` of the centre.

```lean
def PhyslibQuantumMechanics.Dynamics.StrongForce.within.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (R : ℝ)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) : ENNReal
```

Definition:

```lean
def within (R : ℝ) (x : Wave V) : ℝ≥0∞ := ∫⁻ y in closedBall 0 R, ‖x y‖ₑ ^ 2
```

### `PhyslibQuantumMechanics.Dynamics.StrongForce.norm_near_sq_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.norm_near_sq_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {R : ℝ} (hR : 0 ≤ R) :
  ENNReal.ofReal (‖PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearMap x‖ ^ 2) ≤
    PhyslibQuantumMechanics.Dynamics.StrongForce.within R x +
      ENNReal.ofReal ((1 + R ^ 2)⁻¹ ^ 2 * ‖x‖ ^ 2)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hR : 0 ≤ R`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.exists_smooth`

Smooth waves are as good as all others when they fade.

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.exists_smooth.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {x : ℕ → ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (hx : PhyslibQuantumMechanics.Dynamics.IsFading x) :
  ∃ u,
    Filter.Tendsto (fun j => x j - (u j).toLp 2 MeasureTheory.volume) Filter.atTop (nhds 0) ∧
      PhyslibQuantumMechanics.Dynamics.IsFading fun j => (u j).toLp 2 MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hx : PhyslibQuantumMechanics.Dynamics.IsFading x`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.within_smooth`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.within_smooth.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (R : ℝ) (v : SchwartzMap V ℂ) :
  PhyslibQuantumMechanics.Dynamics.StrongForce.within R (v.toLp 2 MeasureTheory.volume) =
    ∫⁻ (y : V) in Metric.closedBall 0 R, ‖v y‖ₑ ^ 2
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.tendsto_within`

Bounded smooth waves that fade at each place fade within each distance.

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.tendsto_within.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {v : ℕ → SchwartzMap V ℂ} {S : ℝ} (hv : ∀ (j : ℕ) (y : V), ‖(v j) y‖ ≤ S)
  (h0 : ∀ (y : V), Filter.Tendsto (fun j => (v j) y) Filter.atTop (nhds 0)) (R : ℝ) :
  Filter.Tendsto
    (fun j =>
      PhyslibQuantumMechanics.Dynamics.StrongForce.within R ((v j).toLp 2 MeasureTheory.volume))
    Filter.atTop (nhds 0)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hv : ∀ (j : ℕ) (y : V), ‖(v j) y‖ ≤ S`
- `h0 : ∀ (y : V), Filter.Tendsto (fun j => (v j) y) Filter.atTop (nhds 0)`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.tendsto_near`

Bounded waves that fade within each distance fade near the centre.

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.tendsto_near.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {w : ℕ → ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)} {S : ℝ}
  (hw : ∀ (j : ℕ), ‖w j‖ ≤ S)
  (h0 :
    ∀ (R : ℝ),
      Filter.Tendsto (fun j => PhyslibQuantumMechanics.Dynamics.StrongForce.within R (w j))
        Filter.atTop (nhds 0)) :
  Filter.Tendsto (fun j => PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearMap (w j))
    Filter.atTop (nhds 0)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hw : ∀ (j : ℕ), ‖w j‖ ≤ S`
- `h0 : ∀ (R : ℝ), Filter.Tendsto (fun j => PhyslibQuantumMechanics.Dynamics.StrongForce.within R (w j)) Filter.atTop (nhds 0)`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.smoothed`

The filter on a smooth wave.

```lean
def PhyslibQuantumMechanics.Dynamics.StrongForce.smoothed.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (g u : SchwartzMap V ℂ) : SchwartzMap V ℂ
```

Definition:

```lean
def smoothed (g u : 𝓢(V, ℂ)) : 𝓢(V, ℂ) := 𝓕⁻ (smulLeftCLM ℂ g (𝓕 u))
```

### `PhyslibQuantumMechanics.Dynamics.StrongForce.filter_toLp`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.filter_toLp.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (g u : SchwartzMap V ℂ) :
  (PhyslibQuantumMechanics.Dynamics.StrongForce.filter g) (u.toLp 2 MeasureTheory.volume) =
    (PhyslibQuantumMechanics.Dynamics.StrongForce.smoothed g u).toLp 2 MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.smoothed_value`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.smoothed_value.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (g u : SchwartzMap V ℂ) (y : V) :
  (PhyslibQuantumMechanics.Dynamics.StrongForce.smoothed g u) y =
    inner ℂ (MeasureTheory.MemLp.toLp (PhyslibQuantumMechanics.Dynamics.StrongForce.reader g y) ⋯)
      (PhyslibQuantumMechanics.Dynamics.StrongForce.toMomentum (u.toLp 2 MeasureTheory.volume))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.norm_smoothed_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.norm_smoothed_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (g u : SchwartzMap V ℂ) (y : V) :
  ‖(PhyslibQuantumMechanics.Dynamics.StrongForce.smoothed g u) y‖ ≤
    ‖g.toLp 2 MeasureTheory.volume‖ * ‖u.toLp 2 MeasureTheory.volume‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.tendsto_smoothed`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.tendsto_smoothed.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (g : SchwartzMap V ℂ) {u : ℕ → SchwartzMap V ℂ}
  (hu : PhyslibQuantumMechanics.Dynamics.IsFading fun j => (u j).toLp 2 MeasureTheory.volume)
  (y : V) :
  Filter.Tendsto (fun j => (PhyslibQuantumMechanics.Dynamics.StrongForce.smoothed g (u j)) y)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hu : PhyslibQuantumMechanics.Dynamics.IsFading fun j => (u j).toLp 2 MeasureTheory.volume`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.tendsto_near_of_eq`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.tendsto_near_of_eq.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (g : SchwartzMap V ℂ)
  {w : ℕ → ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)} {v : ℕ → SchwartzMap V ℂ} {M S : ℝ}
  (h :
    ∀ (j : ℕ),
      (PhyslibQuantumMechanics.Dynamics.StrongForce.filter g) (w j) =
        (v j).toLp 2 MeasureTheory.volume)
  (hM : ∀ (j : ℕ), ‖w j‖ ≤ M) (hS : ∀ (j : ℕ) (y : V), ‖(v j) y‖ ≤ S)
  (h0 : ∀ (y : V), Filter.Tendsto (fun j => (v j) y) Filter.atTop (nhds 0)) :
  Filter.Tendsto
    (fun j =>
      PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearMap
        ((PhyslibQuantumMechanics.Dynamics.StrongForce.filter g) (w j)))
    Filter.atTop (nhds 0)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `h : ∀ (j : ℕ), (PhyslibQuantumMechanics.Dynamics.StrongForce.filter g) (w j) = (v j).toLp 2 MeasureTheory.volume`
- `hM : ∀ (j : ℕ), ‖w j‖ ≤ M`
- `hS : ∀ (j : ℕ) (y : V), ‖(v j) y‖ ≤ S`
- `h0 : ∀ (y : V), Filter.Tendsto (fun j => (v j) y) Filter.atTop (nhds 0)`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.tendsto_near_smooth`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.tendsto_near_smooth.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (g : SchwartzMap V ℂ) {u : ℕ → SchwartzMap V ℂ}
  {w : ℕ → ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (hw : ∀ (j : ℕ), w j = (u j).toLp 2 MeasureTheory.volume)
  (hf : PhyslibQuantumMechanics.Dynamics.IsFading w) :
  Filter.Tendsto
    (fun j =>
      PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearMap
        ((PhyslibQuantumMechanics.Dynamics.StrongForce.filter g) (w j)))
    Filter.atTop (nhds 0)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hw : ∀ (j : ℕ), w j = (u j).toLp 2 MeasureTheory.volume`
- `hf : PhyslibQuantumMechanics.Dynamics.IsFading w`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.isLocal_near`

**Near the centre, a limited range of wave vectors has room for few states only.** So fading
states have less and less there.

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.isLocal_near.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (g : SchwartzMap V ℂ) :
  PhyslibQuantumMechanics.Dynamics.IsLocal fun x =>
    PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearMap
      ((PhyslibQuantumMechanics.Dynamics.StrongForce.filter g) x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.isLocal_of_close`

A map that is as close as one likes to local ones is local.

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.isLocal_of_close.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V]
  {A :
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (h :
    ∀ (ε : ℝ),
      0 < ε →
        ∃ A',
          PhyslibQuantumMechanics.Dynamics.IsLocal A' ∧
            ∀ (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)), ‖A x - A' x‖ ≤ ε * ‖x‖) :
  PhyslibQuantumMechanics.Dynamics.IsLocal A
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `h : ∀ (ε : ℝ), 0 < ε → ∃ A', PhyslibQuantumMechanics.Dynamics.IsLocal A' ∧ ∀ (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)), ‖A x - A' x‖ ≤ ε * ‖x‖`

### The mean over time as a factor on each wave vector

### `PhyslibQuantumMechanics.Dynamics.StrongForce.response`

What the mean over the time leaves of each wave vector.

```lean
def PhyslibQuantumMechanics.Dynamics.StrongForce.response.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  (a : ℝ) (ξ : V) : ℂ
```

Definition:

```lean
def response (a : ℝ) (ξ : V) : ℂ := (1 + ((a * ‖ξ‖ ^ 2 : ℝ) : ℂ) * Complex.I)⁻¹
```

### `PhyslibQuantumMechanics.Dynamics.StrongForce.re_le_norm_one_add`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.re_le_norm_one_add (z : ℝ) : 1 ≤ ‖1 + ↑z * Complex.I‖
```

### `PhyslibQuantumMechanics.Dynamics.StrongForce.im_le_norm_one_add`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.im_le_norm_one_add (z : ℝ) : |z| ≤ ‖1 + ↑z * Complex.I‖
```

### `PhyslibQuantumMechanics.Dynamics.StrongForce.one_add_ne_zero`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.one_add_ne_zero (z : ℝ) : 1 + ↑z * Complex.I ≠ 0
```

### `PhyslibQuantumMechanics.Dynamics.StrongForce.norm_response_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.norm_response_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] (a : ℝ) (ξ : V) :
  ‖PhyslibQuantumMechanics.Dynamics.StrongForce.response a ξ‖ ≤ 1
```

### `PhyslibQuantumMechanics.Dynamics.StrongForce.le_norm_response`

Low energies stay.

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.le_norm_response.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] {a : ℝ} {ξ : V} (h : |a * ‖ξ‖ ^ 2| ≤ 1) :
  1 / 2 ≤ ‖PhyslibQuantumMechanics.Dynamics.StrongForce.response a ξ‖
```

Hypotheses:

- `h : |a * ‖ξ‖ ^ 2| ≤ 1`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.le_norm_one_sub_response`

High energies go.

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.le_norm_one_sub_response.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] {a : ℝ} {ξ : V} (h : 1 ≤ |a * ‖ξ‖ ^ 2|) :
  1 / 2 ≤ ‖1 - PhyslibQuantumMechanics.Dynamics.StrongForce.response a ξ‖
```

Hypotheses:

- `h : 1 ≤ |a * ‖ξ‖ ^ 2|`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.continuous_response`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.continuous_response.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] (a : ℝ) :
  Continuous (PhyslibQuantumMechanics.Dynamics.StrongForce.response a)
```

### `PhyslibQuantumMechanics.Dynamics.StrongForce.contDiff_response`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.contDiff_response.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a : ℝ) :
  ContDiff ℝ (↑⊤) (PhyslibQuantumMechanics.Dynamics.StrongForce.response a)
```

### `PhyslibQuantumMechanics.Dynamics.StrongForce.respond`

The factor as a map.

```lean
def PhyslibQuantumMechanics.Dynamics.StrongForce.respond.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (a : ℝ) :
  ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Definition:

```lean
def respond (a : ℝ) : Wave V →L[ℂ] Wave V :=
  times (response a) 1 (continuous_response a).aestronglyMeasurable (norm_response_le a)
```

### `PhyslibQuantumMechanics.Dynamics.StrongForce.integral_response`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.integral_response.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] (a : ℝ) (ξ : V) :
  ∫ (u : ℝ) in Set.Ioi 0,
      ↑(Real.exp (-u)) * PhyslibQuantumMechanics.Dynamics.FreeWaves.phase (a * u) ξ =
    PhyslibQuantumMechanics.Dynamics.StrongForce.response a ξ
```

### `PhyslibQuantumMechanics.Dynamics.StrongForce.fourier_blur`

**The mean over the time takes a share of each wave vector.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.fourier_blur.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (τ «δ» : ℝ) (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  FourierTransform.fourier
      (PhyslibQuantumMechanics.Dynamics.blur
        (fun t => PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (τ * t)) «δ» x) =
    (PhyslibQuantumMechanics.Dynamics.StrongForce.respond («δ» * τ)) (FourierTransform.fourier x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.isLocal_blur`

The mean over the time is local near the centre.

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.isLocal_blur.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {τ «δ» : ℝ} (hτ : τ ≠ 0) (hδ : «δ» ≠ 0) :
  PhyslibQuantumMechanics.Dynamics.IsLocal fun x =>
    PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearMap
      (PhyslibQuantumMechanics.Dynamics.blur
        (fun t => PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (τ * t)) «δ» x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hτ : τ ≠ 0`
- `hδ : «δ» ≠ 0`

### A band of energies

### `PhyslibQuantumMechanics.Dynamics.StrongForce.contDiffAt_weight`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.contDiffAt_weight.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {E : ℝ} (hE : 0 < E) :
  ContDiffAt ℝ (↑⊤) (fun E => √(PhyslibQuantumMechanics.Dynamics.EnergyRays.weight V E)) E
```

Hypotheses:

- `hE : 0 < E`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.exists_energies`

**There are bands of energies like this**: every energy between `p` and `q` in full.

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.exists_energies.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
  ∃ B, ∀ E ∈ Set.Icc p q, B.χ E = 1
```

Hypotheses:

- `hp : 0 < p`
- `hpq : p ≤ q`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.exists_filter`

The parts of a wave hold no wave vectors outside the band.

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.exists_filter.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Nontrivial V] (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V) :
  ∃ g,
    ∀ {T : Set ℝ} (hT : MeasurableSet T) (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)),
      (PhyslibQuantumMechanics.Dynamics.StrongForce.filter g) ((B.part T hT) x) = (B.part T hT) x
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.drift_filter`

The free motion of a limited range of wave vectors.

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.drift_filter.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (θ : ℝ) (g : SchwartzMap V ℂ)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  (PhyslibQuantumMechanics.Dynamics.FreeWaves.drift θ)
      ((PhyslibQuantumMechanics.Dynamics.StrongForce.filter g) x) =
    (PhyslibQuantumMechanics.Dynamics.StrongForce.filter
        (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.phaseSmooth θ g))
      x
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.isLocal_part`

The effect of the force on a part of a wave is local.

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.isLocal_part.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Nontrivial V] (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V)
  {T : Set ℝ} (hT : MeasurableSet T) (θ : ℝ) :
  PhyslibQuantumMechanics.Dynamics.IsLocal fun x =>
    PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearMap
      ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift θ) ((B.part T hT) x))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`
- `hT : MeasurableSet T`

### The force

### `PhyslibQuantumMechanics.Dynamics.StrongForce.tendsto_inner_smooth`

Smooth waves leave each other behind.

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.tendsto_inner_smooth.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (hV : 0 < Module.finrank ℝ V) (f g : SchwartzMap V ℂ) :
  Filter.Tendsto
    (fun θ =>
      inner ℂ (f.toLp 2 MeasureTheory.volume)
        ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift θ) (g.toLp 2 MeasureTheory.volume)))
    Filter.atTop (nhds 0)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : 0 < Module.finrank ℝ V`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.norm_inner_close`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.norm_inner_close.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (θ : ℝ) (x y f g : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  ‖inner ℂ x ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift θ) y)‖ ≤
    ‖x - f‖ * ‖y‖ + ‖f‖ * ‖y - g‖ +
      ‖inner ℂ f ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift θ) g)‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.exists_smooth_near`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.exists_smooth_near.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {ε : ℝ} (hε : 0 < ε) :
  ∃ f, ‖x - f.toLp 2 MeasureTheory.volume‖ < ε
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hε : 0 < ε`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.tendsto_inner_drift`

All waves leave each other behind.

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.tendsto_inner_drift.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (hV : 0 < Module.finrank ℝ V)
  (x y : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  Filter.Tendsto (fun θ => inner ℂ x ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift θ) y))
    Filter.atTop (nhds 0)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : 0 < Module.finrank ℝ V`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.norm_part_le'`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.norm_part_le'.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Nontrivial V] (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V)
  {T : Set ℝ} (hT : MeasurableSet T) (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  ‖(B.part T hT) x‖ ≤ ‖x‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`
- `hT : MeasurableSet T`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.norm_nearMap_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.norm_nearMap_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  ‖PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearMap x‖ ≤ ‖x‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.le_lorentz`

A number that is at most `1` and at most `D/t²`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.le_lorentz {m D t : ℝ} (ht : 0 < t) (h1 : m ≤ 1)
  (h2 : m ≤ D * (t ^ 2)⁻¹) : m ≤ (1 + D) * (1 + t ^ 2)⁻¹
```

Hypotheses:

- `ht : 0 < t`
- `h1 : m ≤ 1`
- `h2 : m ≤ D * (t ^ 2)⁻¹`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.norm_rest_le`

The energies that a band leaves out are very high or very low.

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.norm_rest_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Nontrivial V] (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V)
  {a b : ℝ} (hB : ∀ (E : ℝ), 0 < E → 1 < |b * E| → |a * E| < 1 → B.χ E = 1)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  ‖x - B.outgoing x - B.incoming x‖ ≤
    2 *
        ‖FourierTransform.fourier x -
            (PhyslibQuantumMechanics.Dynamics.StrongForce.respond a) (FourierTransform.fourier x)‖ +
      2 * ‖(PhyslibQuantumMechanics.Dynamics.StrongForce.respond b) (FourierTransform.fourier x)‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`
- `hB : ∀ (E : ℝ), 0 < E → 1 < |b * E| → |a * E| < 1 → B.χ E = 1`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.isSplit`

**A force that falls off like `1/r²` has all that Enss's argument needs**, whatever its
strength.

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.isSplit.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
  (C :
    PhyslibQuantumMechanics.Dynamics.Collision ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  {τ : ℝ} (hτ : 0 < τ)
  (hfree : C.free = fun t => PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (τ * t)) {K : ℝ}
  (hK : 0 ≤ K)
  (hforce :
    ∀ (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)),
      ‖C.force x‖ ≤ K * ‖PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearMap x‖) :
  C.IsSplit
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`
- `hτ : 0 < τ`
- `hfree : C.free = fun t => PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (τ * t)`
- `hK : 0 ≤ K`
- `hforce : ∀ (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)), ‖C.force x‖ ≤ K * ‖PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearMap x‖`

### Two atoms with a potential of any strength

### `PhyslibQuantumMechanics.Dynamics.StrongForce.separableSpace_wave`

The waves have a dense sequence.

```lean
instance PhyslibQuantumMechanics.Dynamics.StrongForce.separableSpace_wave.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] :
  TopologicalSpace.SeparableSpace ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.norm_potential_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.norm_potential_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] {U : V → ℝ} {c : ℝ} (hc : 0 < c)
  (hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x) (x : V) :
  ‖↑(U x)‖ ≤ c
```

Hypotheses:

- `hc : 0 < c`
- `hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.potential`

The potential as a map.

```lean
def PhyslibQuantumMechanics.Dynamics.StrongForce.potential.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {U : V → ℝ}
  (mU : Measurable U) {c : ℝ} (hc : 0 < c)
  (hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x) :
  ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Definition:

```lean
def potential : Wave V →L[ℂ] Wave V :=
  times (fun x => (U x : ℂ)) c (Complex.measurable_ofReal.comp mU).aestronglyMeasurable
    (norm_potential_le hc hU)
```

### `PhyslibQuantumMechanics.Dynamics.StrongForce.collision`

**The collision of two atoms with the potential `U`**, over `ħ`, in their relative position. The
free motion multiplies the wave vector `ξ` by `exp(-iτt|ξ|²)`, with `τ = 2π²ħ/m` for the reduced
mass `m`.

```lean
def PhyslibQuantumMechanics.Dynamics.StrongForce.collision.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {U : V → ℝ}
  (mU : Measurable U) {c : ℝ} (hc : 0 < c)
  (hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x) (τ : ℝ) :
  PhyslibQuantumMechanics.Dynamics.Collision ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Definition:

```lean
def collision (τ : ℝ) : Collision (Wave V) :=
  Collision.ofForce (fun t => drift (τ * t)) (fun s t x => by rw [mul_add, drift_add])
    (fun x => (continuous_drift x).comp (continuous_const.mul continuous_id))
    (potential mU hc hU) (inner_times _ _ fun _ => Complex.conj_ofReal _) hc
    (norm_times_apply_le _ _)
```

### `PhyslibQuantumMechanics.Dynamics.StrongForce.collision_free`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.collision_free.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {U : V → ℝ} (mU : Measurable U) {c : ℝ} (hc : 0 < c)
  (hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x) (τ t : ℝ) :
  (PhyslibQuantumMechanics.Dynamics.StrongForce.collision mU hc hU τ).free t =
    PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (τ * t)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `mU : Measurable U`
- `hc : 0 < c`
- `hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.collision_force`

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.collision_force.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {U : V → ℝ} (mU : Measurable U) {c : ℝ} (hc : 0 < c)
  (hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x) (τ : ℝ)
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  (PhyslibQuantumMechanics.Dynamics.StrongForce.collision mU hc hU τ).force ψ =
    (PhyslibQuantumMechanics.Dynamics.StrongForce.potential mU hc hU) ψ
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `mU : Measurable U`
- `hc : 0 < c`
- `hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.force_ae`

**The force multiplies the wave by the potential.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.force_ae.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {U : V → ℝ}
  (mU : Measurable U) {c : ℝ} (hc : 0 < c)
  (hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x) (τ : ℝ)
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  ↑↑((PhyslibQuantumMechanics.Dynamics.StrongForce.collision mU hc hU τ).force
          ψ) =ᵐ[MeasureTheory.volume]
    fun x => ↑(U x) * ↑↑ψ x
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `mU : Measurable U`
- `hc : 0 < c`
- `hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.isSplit_collision`

A potential of any strength has all that the argument needs.

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.isSplit_collision.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Nontrivial V] {U : V → ℝ} (mU : Measurable U) {c : ℝ} (hc : 0 < c)
  (hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x) {τ : ℝ}
  (hτ : 0 < τ) : (PhyslibQuantumMechanics.Dynamics.StrongForce.collision mU hc hU τ).IsSplit
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`
- `mU : Measurable U`
- `hc : 0 < c`
- `hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x`
- `hτ : 0 < τ`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.exists_scattering`

**Two atoms with a force of any strength: what comes in freely goes out freely.** The free
motion `φ` long before the collision fixes the free motion `S φ` long after it. The map `S` keeps
all overlaps and reaches every state. So a strong force doesn't capture atoms that come in from far
away, and it doesn't hide any outcome.

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.exists_scattering.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Nontrivial V] {U : V → ℝ} (mU : Measurable U) {c : ℝ} (hc : 0 < c)
  (hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x) {τ : ℝ}
  (hτ : 0 < τ) :
  ∃ S,
    (∀ (φ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)),
        ∃ χ,
          (PhyslibQuantumMechanics.Dynamics.StrongForce.collision mU hc hU τ).IsMotion χ ∧
            Filter.Tendsto χ Filter.atBot (nhds φ) ∧ Filter.Tendsto χ Filter.atTop (nhds (S φ))) ∧
      ∀ (χ : ℝ → ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
        (φ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)),
        (PhyslibQuantumMechanics.Dynamics.StrongForce.collision mU hc hU τ).IsMotion χ →
          (Filter.Tendsto χ Filter.atBot (nhds φ) ↔ Filter.Tendsto χ Filter.atTop (nhds (S φ)))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`
- `mU : Measurable U`
- `hc : 0 < c`
- `hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x`
- `hτ : 0 < τ`

### `PhyslibQuantumMechanics.Dynamics.StrongForce.exists_add`

**Every state is a bound part and a part that flies apart freely**, at right angles to each
other.

```lean
theorem PhyslibQuantumMechanics.Dynamics.StrongForce.exists_add.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
  {U : V → ℝ} (mU : Measurable U) {c : ℝ} (hc : 0 < c)
  (hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x) {τ : ℝ}
  (hτ : 0 < τ) (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  ∃ b y φ φ',
    x = b + y ∧
      b ∈ (PhyslibQuantumMechanics.Dynamics.StrongForce.collision mU hc hU τ).boundPart ∧
        inner ℂ b y = 0 ∧
          Filter.Tendsto
              ((PhyslibQuantumMechanics.Dynamics.StrongForce.collision mU hc hU τ).path y)
              Filter.atBot (nhds φ) ∧
            Filter.Tendsto
              ((PhyslibQuantumMechanics.Dynamics.StrongForce.collision mU hc hU τ).path y)
              Filter.atTop (nhds φ')
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`
- `mU : Measurable U`
- `hc : 0 < c`
- `hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x`
- `hτ : 0 < τ`
