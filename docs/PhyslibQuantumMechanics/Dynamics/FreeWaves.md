# Free waves in space, and how fast they spread

Module `PhyslibQuantumMechanics.Dynamics.FreeWaves`, source [`PhyslibQuantumMechanics/Dynamics/FreeWaves.lean`](../../../PhyslibQuantumMechanics/Dynamics/FreeWaves.lean).

## Overview

A free particle multiplies each wave vector `ξ` by a phase `exp(-iθ|ξ|²)`, where `θ` grows with
time. This file builds that motion on all square-integrable waves and bounds how much of a smooth
wave can be found within another one later.

## Key results

* `times` : multiplying a wave by a bounded function.
* `drift` : the free motion. `drift_add`, `continuous_drift` : it adds up and is continuous.
* `inner_drift` : its overlaps are those of `Spreading`.
* `norm_inner_drift_le` : **the overlap of two smooth waves falls off like `|θ|^(-d/2)`.**

## Hypotheses

Any finite dimension `d`. For a particle of mass `m` at the time `t`, `θ = 2π²ħt/m`.

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave`

The wave functions.

```lean
abbrev PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave.{u_1} (V : Type u_1) [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
  AddSubgroup (V →ₘ[MeasureTheory.volume] ℂ)
```

Definition:

```lean
abbrev Wave := Lp ℂ 2 (volume : Measure V)
```

### Multiplying a wave by a bounded function

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.memLp_mul`

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.memLp_mul.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {f : V → ℂ}
  {M : ℝ} (mf : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume)
  (hf : ∀ (x : V), ‖f x‖ ≤ M) (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  MeasureTheory.MemLp (fun x => f x * ↑↑ψ x) 2 MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `mf : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume`
- `hf : ∀ (x : V), ‖f x‖ ≤ M`

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.times`

The wave times the bounded function `f`.

```lean
def PhyslibQuantumMechanics.Dynamics.FreeWaves.times.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (f : V → ℂ)
  (M : ℝ) (mf : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume)
  (hf : ∀ (x : V), ‖f x‖ ≤ M) :
  ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Definition:

```lean
def times (f : V → ℂ) (M : ℝ) (mf : AEStronglyMeasurable f) (hf : ∀ x, ‖f x‖ ≤ M) :
    Wave V →L[ℂ] Wave V :=
  LinearMap.mkContinuous
    { toFun := fun ψ => (memLp_mul mf hf ψ).toLp
      map_add' := fun ψ φ => by
        refine Lp.ext ?_
        filter_upwards [(memLp_mul mf hf (ψ + φ)).coeFn_toLp, (memLp_mul mf hf ψ).coeFn_toLp,
          (memLp_mul mf hf φ).coeFn_toLp, Lp.coeFn_add ψ φ,
          Lp.coeFn_add (memLp_mul mf hf ψ).toLp (memLp_mul mf hf φ).toLp] with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
      map_smul' := fun c ψ => by
        refine Lp.ext ?_
        filter_upwards [(memLp_mul mf hf (c • ψ)).coeFn_toLp, (memLp_mul mf hf ψ).coeFn_toLp,
          Lp.coeFn_smul c ψ, Lp.coeFn_smul c (memLp_mul mf hf ψ).toLp] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        ring }
    M fun ψ => by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(memLp_mul mf hf ψ).coeFn_toLp] with x h1
      change ‖((memLp_mul mf hf ψ).toLp : Wave V) x‖ ≤ _
      rw [h1, norm_mul]
      gcongr
      exact hf x
```

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.times_ae`

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.times_ae.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {f : V → ℂ}
  {M : ℝ} (mf : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume)
  (hf : ∀ (x : V), ‖f x‖ ≤ M) (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  ↑↑((PhyslibQuantumMechanics.Dynamics.FreeWaves.times f M mf hf) ψ) =ᵐ[MeasureTheory.volume]
    fun x => f x * ↑↑ψ x
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `mf : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume`
- `hf : ∀ (x : V), ‖f x‖ ≤ M`

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.norm_times_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.norm_times_le.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {f : V → ℂ}
  {M : ℝ} (mf : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume)
  (hf : ∀ (x : V), ‖f x‖ ≤ M) (hM : 0 ≤ M) :
  ‖PhyslibQuantumMechanics.Dynamics.FreeWaves.times f M mf hf‖ ≤ M
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `mf : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume`
- `hf : ∀ (x : V), ‖f x‖ ≤ M`
- `hM : 0 ≤ M`

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.norm_times_apply_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.norm_times_apply_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {f : V → ℂ} {M : ℝ}
  (mf : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume) (hf : ∀ (x : V), ‖f x‖ ≤ M)
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  ‖(PhyslibQuantumMechanics.Dynamics.FreeWaves.times f M mf hf) ψ‖ ≤ M * ‖ψ‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `mf : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume`
- `hf : ∀ (x : V), ‖f x‖ ≤ M`

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.inner_times_left`

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.inner_times_left.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {f : V → ℂ} {M : ℝ}
  (mf : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume) (hf : ∀ (x : V), ‖f x‖ ≤ M)
  (ψ φ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  inner ℂ ((PhyslibQuantumMechanics.Dynamics.FreeWaves.times f M mf hf) ψ) φ =
    ∫ (x : V), (starRingEnd ℂ) (f x) * ((starRingEnd ℂ) (↑↑ψ x) * ↑↑φ x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `mf : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume`
- `hf : ∀ (x : V), ‖f x‖ ≤ M`

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.inner_times_right`

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.inner_times_right.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {f : V → ℂ} {M : ℝ}
  (mf : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume) (hf : ∀ (x : V), ‖f x‖ ≤ M)
  (ψ φ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  inner ℂ ψ ((PhyslibQuantumMechanics.Dynamics.FreeWaves.times f M mf hf) φ) =
    ∫ (x : V), f x * ((starRingEnd ℂ) (↑↑ψ x) * ↑↑φ x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `mf : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume`
- `hf : ∀ (x : V), ‖f x‖ ≤ M`

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.inner_times`

A real factor can move to the other side of an overlap.

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.inner_times.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {f : V → ℂ}
  {M : ℝ} (mf : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume)
  (hf : ∀ (x : V), ‖f x‖ ≤ M) (hr : ∀ (x : V), (starRingEnd ℂ) (f x) = f x)
  (ψ φ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  inner ℂ ((PhyslibQuantumMechanics.Dynamics.FreeWaves.times f M mf hf) ψ) φ =
    inner ℂ ψ ((PhyslibQuantumMechanics.Dynamics.FreeWaves.times f M mf hf) φ)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `mf : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume`
- `hf : ∀ (x : V), ‖f x‖ ≤ M`
- `hr : ∀ (x : V), (starRingEnd ℂ) (f x) = f x`

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.times_schwartz`

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.times_schwartz.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {f : V → ℂ} {M : ℝ}
  (mf : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume) (hf : ∀ (x : V), ‖f x‖ ≤ M)
  (hg : Function.HasTemperateGrowth f) (g : SchwartzMap V ℂ) :
  (PhyslibQuantumMechanics.Dynamics.FreeWaves.times f M mf hf) (g.toLp 2 MeasureTheory.volume) =
    ((SchwartzMap.smulLeftCLM ℂ f) g).toLp 2 MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `mf : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume`
- `hf : ∀ (x : V), ‖f x‖ ≤ M`
- `hg : Function.HasTemperateGrowth f`

### The free motion

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.phase`

The phase factor of a wave vector.

```lean
def PhyslibQuantumMechanics.Dynamics.FreeWaves.phase.{u_1} {V : Type u_1} [NormedAddCommGroup V] (θ : ℝ)
  (ξ : V) : ℂ
```

Definition:

```lean
def phase (θ : ℝ) (ξ : V) : ℂ := cexp ((-(θ * ‖ξ‖ ^ 2) : ℝ) * I)
```

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.continuous_phase`

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.continuous_phase.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] (θ : ℝ) : Continuous (PhyslibQuantumMechanics.Dynamics.FreeWaves.phase θ)
```

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.norm_phase`

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.norm_phase.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  (θ : ℝ) (ξ : V) : ‖PhyslibQuantumMechanics.Dynamics.FreeWaves.phase θ ξ‖ = 1
```

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.phase_add`

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.phase_add.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  (θ η : ℝ) (ξ : V) :
  PhyslibQuantumMechanics.Dynamics.FreeWaves.phase (θ + η) ξ =
    PhyslibQuantumMechanics.Dynamics.FreeWaves.phase θ ξ *
      PhyslibQuantumMechanics.Dynamics.FreeWaves.phase η ξ
```

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.phase_zero`

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.phase_zero.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  (ξ : V) : PhyslibQuantumMechanics.Dynamics.FreeWaves.phase 0 ξ = 1
```

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.phases`

The phase factors as a map on waves.

```lean
def PhyslibQuantumMechanics.Dynamics.FreeWaves.phases.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (θ : ℝ) :
  ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Definition:

```lean
def phases (θ : ℝ) : Wave V →L[ℂ] Wave V :=
  times (phase θ) 1 (continuous_phase θ).aestronglyMeasurable fun ξ => (norm_phase θ ξ).le
```

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.phases_ae`

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.phases_ae.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (θ : ℝ)
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  ↑↑((PhyslibQuantumMechanics.Dynamics.FreeWaves.phases θ) ψ) =ᵐ[MeasureTheory.volume] fun ξ =>
    PhyslibQuantumMechanics.Dynamics.FreeWaves.phase θ ξ * ↑↑ψ ξ
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.phases_add`

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.phases_add.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (θ η : ℝ)
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  (PhyslibQuantumMechanics.Dynamics.FreeWaves.phases (θ + η)) ψ =
    (PhyslibQuantumMechanics.Dynamics.FreeWaves.phases θ)
      ((PhyslibQuantumMechanics.Dynamics.FreeWaves.phases η) ψ)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.phases_zero`

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.phases_zero.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  (PhyslibQuantumMechanics.Dynamics.FreeWaves.phases 0) ψ = ψ
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.norm_phases`

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.norm_phases.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (θ : ℝ)
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  ‖(PhyslibQuantumMechanics.Dynamics.FreeWaves.phases θ) ψ‖ = ‖ψ‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.continuous_inner_phases`

The overlap of a wave with itself after the phases.

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.continuous_inner_phases.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  Continuous fun θ => inner ℂ ψ ((PhyslibQuantumMechanics.Dynamics.FreeWaves.phases θ) ψ)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.norm_sub_eq_sqrt`

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.norm_sub_eq_sqrt.{u_2} {H : Type u_2}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {x y : H} (h : ‖y‖ = ‖x‖) :
  ‖y - x‖ = √(2 * ‖x‖ ^ 2 - 2 * (inner ℂ x y).re)
```

Hypotheses:

- `h : ‖y‖ = ‖x‖`

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.continuous_phases`

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.continuous_phases.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  Continuous fun θ => (PhyslibQuantumMechanics.Dynamics.FreeWaves.phases θ) ψ
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.phaseEquiv`

The phases as a symmetry of the space of waves.

```lean
def PhyslibQuantumMechanics.Dynamics.FreeWaves.phaseEquiv.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (θ : ℝ) :
  ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) ≃ₗᵢ[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Definition:

```lean
def phaseEquiv (θ : ℝ) : Wave V ≃ₗᵢ[ℂ] Wave V where
  toLinearEquiv := LinearEquiv.ofLinearMap (phases θ).toLinearMap (phases (-θ)).toLinearMap
    (LinearMap.ext fun ψ => by
      change phases θ (phases (-θ) ψ) = ψ
      rw [← phases_add, add_neg_cancel, phases_zero])
    (LinearMap.ext fun ψ => by
      change phases (-θ) (phases θ ψ) = ψ
      rw [← phases_add, neg_add_cancel, phases_zero])
  norm_map' := norm_phases θ
```

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.drift`

The free motion of a wave: each wave vector `ξ` gets the factor `exp(-iθ|ξ|²)`.

```lean
def PhyslibQuantumMechanics.Dynamics.FreeWaves.drift.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (θ : ℝ) :
  ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) ≃ₗᵢ[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Definition:

```lean
def drift (θ : ℝ) : Wave V ≃ₗᵢ[ℂ] Wave V :=
  (Lp.fourierTransformₗᵢ V ℂ).trans ((phaseEquiv θ).trans (Lp.fourierTransformₗᵢ V ℂ).symm)
```

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.fourier_drift`

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.fourier_drift.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (θ : ℝ)
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  FourierTransform.fourier ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift θ) ψ) =
    (PhyslibQuantumMechanics.Dynamics.FreeWaves.phases θ) (FourierTransform.fourier ψ)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.drift_add`

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.drift_add.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (θ η : ℝ)
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  (PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (θ + η)) ψ =
    (PhyslibQuantumMechanics.Dynamics.FreeWaves.drift θ)
      ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift η) ψ)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.continuous_drift`

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.continuous_drift.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  Continuous fun θ => (PhyslibQuantumMechanics.Dynamics.FreeWaves.drift θ) ψ
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.inner_drift`

The overlap of two smooth waves, one of them after the free motion.

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.inner_drift.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (θ : ℝ)
  (f g : SchwartzMap V ℂ) :
  inner ℂ (f.toLp 2 MeasureTheory.volume)
      ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift θ) (g.toLp 2 MeasureTheory.volume)) =
    ∫ (x : V),
      (starRingEnd ℂ) (f x) *
        PhyslibQuantumMechanics.QuantumFields.Spreading.evolve (Complex.I * ↑θ) g x
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.norm_inner_drift_le`

**Free waves spread.** After the time of `θ` the overlap is at most `(π/|θ|)^(d/2)`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.norm_inner_drift_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {θ : ℝ} (hθ : θ ≠ 0) (f g : SchwartzMap V ℂ) :
  ‖inner ℂ (f.toLp 2 MeasureTheory.volume)
        ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift θ) (g.toLp 2 MeasureTheory.volume))‖ ≤
    (Real.pi / |θ|) ^ (↑(Module.finrank ℝ V) / 2) * ((∫ (x : V), ‖f x‖) * ∫ (x : V), ‖g x‖)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hθ : θ ≠ 0`
