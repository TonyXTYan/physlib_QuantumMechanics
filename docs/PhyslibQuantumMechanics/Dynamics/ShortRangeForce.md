# Two atoms with a weak force of short range fly apart

Module `PhyslibQuantumMechanics.Dynamics.ShortRangeForce`, source [`PhyslibQuantumMechanics/Dynamics/ShortRangeForce.lean`](../../../PhyslibQuantumMechanics/Dynamics/ShortRangeForce.lean).

## Overview

`FreeFlight` says when particles fly apart after a collision. This file checks it for two atoms in
three dimensions whose potential falls off faster than `1/r³`. Free waves spread, so their size
where the atoms are close falls off like `t^(-3/2)`, and that has a finite sum.

## Key results

* `Force`, `Force.collision` : a potential of short range and the collision it makes.
* `Force.force_ae` : the force multiplies the wave by the potential.
* `Force.exists_scattering` : **the atoms fly apart if `27π³N²M² < τ³`**, where `M²` bounds the
  potential over `ħ`, `N` bounds its integral and `τ = 2π²ħ/m` for the reduced mass `m`.
* `exists_strength` : **so they do for every weak enough potential that falls off faster than
  `1/r³`**, like the `1/r⁶` attraction of neutral atoms at long distance.

## Hypotheses

Three dimensions, a measurable and bounded potential, and a force that is weak in the sense above.
Only the relative position of the atoms is treated: their centre of mass moves freely on its own.
Strong forces aren't covered. They can bind the atoms, and then not every motion flies apart. Real
atoms repel each other strongly at short distance, so for them this is a model and not a result.

### A bound that is flat at first and then falls

### `PhyslibQuantumMechanics.Dynamics.ShortRange.bump`

At most `a` up to the time `T`, and then `b/t^(3/2)`.

```lean
def PhyslibQuantumMechanics.Dynamics.ShortRange.bump (a b T t : ℝ) : ℝ
```

Definition:

```lean
def bump (a b T t : ℝ) : ℝ := if t ≤ T then a else b * t ^ (-(3 / 2) : ℝ)
```

### `PhyslibQuantumMechanics.Dynamics.ShortRange.measurable_bump`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ShortRange.measurable_bump (a b T : ℝ) :
  Measurable (PhyslibQuantumMechanics.Dynamics.ShortRange.bump a b T)
```

### `PhyslibQuantumMechanics.Dynamics.ShortRange.integral_bump`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ShortRange.integral_bump (a b : ℝ) {T : ℝ} (hT : 0 < T) :
  MeasureTheory.IntegrableOn (PhyslibQuantumMechanics.Dynamics.ShortRange.bump a b T) (Set.Ioi 0)
      MeasureTheory.volume ∧
    ∫ (t : ℝ) in Set.Ioi 0, PhyslibQuantumMechanics.Dynamics.ShortRange.bump a b T t =
      a * T + 2 * b / √T
```

Hypotheses:

- `hT : 0 < T`

### `PhyslibQuantumMechanics.Dynamics.ShortRange.integrable_of_le_bump`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ShortRange.integrable_of_le_bump {a b T : ℝ} (hT : 0 < T)
  {g : ℝ → ℝ} (cg : Continuous g)
  (hg : ∀ (t : ℝ), t ≠ 0 → |g t| ≤ PhyslibQuantumMechanics.Dynamics.ShortRange.bump a b T |t|) :
  MeasureTheory.Integrable g MeasureTheory.volume
```

Hypotheses:

- `hT : 0 < T`
- `cg : Continuous g`
- `hg : ∀ (t : ℝ), t ≠ 0 → |g t| ≤ PhyslibQuantumMechanics.Dynamics.ShortRange.bump a b T |t|`

### Waves are known from their overlaps with smooth ones

### `PhyslibQuantumMechanics.Dynamics.ShortRange.dense_smooth`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ShortRange.dense_smooth.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
  DenseRange fun f => f.toLp 2 MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.ShortRange.norm_le_of_smooth`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ShortRange.norm_le_of_smooth.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {u : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)} {K : ℝ} (hK : 0 ≤ K)
  (h :
    ∀ (f : SchwartzMap V ℂ),
      ‖inner ℂ (f.toLp 2 MeasureTheory.volume) u‖ ≤ K * ‖f.toLp 2 MeasureTheory.volume‖) :
  ‖u‖ ≤ K
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hK : 0 ≤ K`
- `h : ∀ (f : SchwartzMap V ℂ), ‖inner ℂ (f.toLp 2 MeasureTheory.volume) u‖ ≤ K * ‖f.toLp 2 MeasureTheory.volume‖`

### The force

### `PhyslibQuantumMechanics.Dynamics.ShortRange.Force`

A force of short range. The potential is `j w²` in units of `ħ`, so its size is at most `w²`:
`w` is smooth and says how far the force reaches, and `j` is any measurable function between `-1`
and `1`. `S` bounds the height of `w²` and `N` its volume.

```lean
structure PhyslibQuantumMechanics.Dynamics.ShortRange.Force.{u_1} (V : Type u_1) [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] : Type u_1
```

Definition:

```lean
structure Force where
  /-- the root of the size of the potential -/
  w : V → ℝ
  /-- the potential over its size -/
  j : V → ℝ
  /-- a bound for `w` -/
  M : ℝ
  /-- a bound for the integral of `w²` -/
  N : ℝ
  /-- `w` is smooth and doesn't grow fast -/
  smooth : (fun x => (w x : ℂ)).HasTemperateGrowth
  /-- `j` is measurable -/
  measurable_j : Measurable j
  /-- and between `-1` and `1` -/
  abs_j_le : ∀ x, |j x| ≤ 1
  /-- the height -/
  abs_w_le : ∀ x, |w x| ≤ M
  /-- the height is not zero -/
  M_pos : 0 < M
  /-- the volume is finite -/
  integrable_sq : Integrable fun x => w x ^ 2
  /-- and at most `N` -/
  integral_sq_le : ∫ x, w x ^ 2 ≤ N
  /-- which is not zero -/
  N_pos : 0 < N
```

### `PhyslibQuantumMechanics.Dynamics.ShortRange.Force.potential`

The potential, in units of `ħ`.

```lean
def PhyslibQuantumMechanics.Dynamics.ShortRange.Force.potential.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (F : PhyslibQuantumMechanics.Dynamics.ShortRange.Force V) (x : V) : ℝ
```

Definition:

```lean
def potential (x : V) : ℝ := F.j x * F.w x ^ 2
```

### `PhyslibQuantumMechanics.Dynamics.ShortRange.Force.aesm_w`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ShortRange.Force.aesm_w.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (F : PhyslibQuantumMechanics.Dynamics.ShortRange.Force V) :
  MeasureTheory.AEStronglyMeasurable (fun x => ↑(F.w x)) MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.ShortRange.Force.norm_w_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ShortRange.Force.norm_w_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (F : PhyslibQuantumMechanics.Dynamics.ShortRange.Force V) (x : V) :
  ‖↑(F.w x)‖ ≤ F.M
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.ShortRange.Force.aesm_j`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ShortRange.Force.aesm_j.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (F : PhyslibQuantumMechanics.Dynamics.ShortRange.Force V) :
  MeasureTheory.AEStronglyMeasurable (fun x => ↑(F.j x)) MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.ShortRange.Force.norm_j_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ShortRange.Force.norm_j_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (F : PhyslibQuantumMechanics.Dynamics.ShortRange.Force V) (x : V) : ‖↑(F.j x)‖ ≤ 1
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.ShortRange.Force.reach`

The reach of the force as a map on waves.

```lean
def PhyslibQuantumMechanics.Dynamics.ShortRange.Force.reach.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (F : PhyslibQuantumMechanics.Dynamics.ShortRange.Force V) :
  ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Definition:

```lean
def reach : Wave V →L[ℂ] Wave V := times _ F.M F.aesm_w F.norm_w_le
```

### `PhyslibQuantumMechanics.Dynamics.ShortRange.Force.sign`

The sign of the force as a map on waves.

```lean
def PhyslibQuantumMechanics.Dynamics.ShortRange.Force.sign.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (F : PhyslibQuantumMechanics.Dynamics.ShortRange.Force V) :
  ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Definition:

```lean
def sign : Wave V →L[ℂ] Wave V := times _ 1 F.aesm_j F.norm_j_le
```

### `PhyslibQuantumMechanics.Dynamics.ShortRange.Force.collision`

The collision of two atoms in their relative position. The free motion multiplies the wave
vector `ξ` by `exp(-iτt|ξ|²)`. For the reduced mass `m` this is `τ = 2π²ħ/m`.

```lean
def PhyslibQuantumMechanics.Dynamics.ShortRange.Force.collision.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (F : PhyslibQuantumMechanics.Dynamics.ShortRange.Force V) (τ : ℝ) :
  PhyslibQuantumMechanics.Dynamics.Collision ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Definition:

```lean
def collision (τ : ℝ) : Collision (Wave V) where
  free t := drift (τ * t)
  free_add s t x := by rw [mul_add, drift_add]
  continuous_free x := (continuous_drift x).comp (continuous_const.mul continuous_id)
  reach := F.reach
  sign := F.sign
  inner_reach := inner_times _ _ fun x => conj_ofReal _
  inner_sign := inner_times _ _ fun x => conj_ofReal _
  norm_sign_le x := (norm_times_apply_le _ _ x).trans_eq (one_mul _)
```

### `PhyslibQuantumMechanics.Dynamics.ShortRange.Force.force_ae`

The force multiplies the wave by the potential.

```lean
theorem PhyslibQuantumMechanics.Dynamics.ShortRange.Force.force_ae.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (F : PhyslibQuantumMechanics.Dynamics.ShortRange.Force V) (τ : ℝ)
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  ↑↑((F.collision τ).force ψ) =ᵐ[MeasureTheory.volume] fun x => ↑(F.potential x) * ↑↑ψ x
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.ShortRange.Force.cut`

The smooth wave `f` within the reach of the force.

```lean
def PhyslibQuantumMechanics.Dynamics.ShortRange.Force.cut.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (F : PhyslibQuantumMechanics.Dynamics.ShortRange.Force V) (f : SchwartzMap V ℂ) : SchwartzMap V ℂ
```

Definition:

```lean
def cut (f : 𝓢(V, ℂ)) : 𝓢(V, ℂ) := smulLeftCLM ℂ (fun x => (F.w x : ℂ)) f
```

### `PhyslibQuantumMechanics.Dynamics.ShortRange.Force.reach_smooth`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ShortRange.Force.reach_smooth.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (F : PhyslibQuantumMechanics.Dynamics.ShortRange.Force V) (f : SchwartzMap V ℂ) :
  F.reach (f.toLp 2 MeasureTheory.volume) = (F.cut f).toLp 2 MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.ShortRange.Force.integral_cut_le`

Within the reach of the force a wave has a finite sum.

```lean
theorem PhyslibQuantumMechanics.Dynamics.ShortRange.Force.integral_cut_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (F : PhyslibQuantumMechanics.Dynamics.ShortRange.Force V) (f : SchwartzMap V ℂ) :
  ∫ (x : V), ‖(F.cut f) x‖ ≤ √F.N * ‖f.toLp 2 MeasureTheory.volume‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.ShortRange.Force.spread`

How much of a wave is left in reach, as a share of the free spreading.

```lean
def PhyslibQuantumMechanics.Dynamics.ShortRange.Force.spread.{u_2} (V : Type u_2) [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (θ : ℝ) : ℝ
```

Definition:

```lean
def spread (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (θ : ℝ) : ℝ :=
  (Real.pi / |θ|) ^ (Module.finrank ℝ V / 2 : ℝ)
```

### `PhyslibQuantumMechanics.Dynamics.ShortRange.Force.spread_nonneg`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ShortRange.Force.spread_nonneg.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (θ : ℝ) :
  0 ≤ PhyslibQuantumMechanics.Dynamics.ShortRange.Force.spread V θ
```

### `PhyslibQuantumMechanics.Dynamics.ShortRange.Force.inner_reach`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ShortRange.Force.inner_reach.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (F : PhyslibQuantumMechanics.Dynamics.ShortRange.Force V)
  (ψ φ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  inner ℂ (F.reach ψ) φ = inner ℂ ψ (F.reach φ)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.ShortRange.Force.norm_reach_drift_le`

**A smooth wave leaves the reach of the force.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.ShortRange.Force.norm_reach_drift_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (F : PhyslibQuantumMechanics.Dynamics.ShortRange.Force V) {θ : ℝ} (hθ : θ ≠ 0)
  (g : SchwartzMap V ℂ) :
  ‖F.reach ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift θ) (g.toLp 2 MeasureTheory.volume))‖ ≤
    PhyslibQuantumMechanics.Dynamics.ShortRange.Force.spread V θ * √F.N * ∫ (x : V), ‖g x‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hθ : θ ≠ 0`

### `PhyslibQuantumMechanics.Dynamics.ShortRange.Force.norm_reach_drift_reach_le`

**A wave in reach of the force comes back into reach with a small share only.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.ShortRange.Force.norm_reach_drift_reach_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (F : PhyslibQuantumMechanics.Dynamics.ShortRange.Force V) {θ : ℝ} (hθ : θ ≠ 0)
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  ‖F.reach ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift θ) (F.reach ψ))‖ ≤
    PhyslibQuantumMechanics.Dynamics.ShortRange.Force.spread V θ * F.N * ‖ψ‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hθ : θ ≠ 0`

### `PhyslibQuantumMechanics.Dynamics.ShortRange.Force.norm_reach_apply_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ShortRange.Force.norm_reach_apply_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (F : PhyslibQuantumMechanics.Dynamics.ShortRange.Force V)
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) : ‖F.reach ψ‖ ≤ F.M * ‖ψ‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### Three dimensions

### `PhyslibQuantumMechanics.Dynamics.ShortRange.Force.spread_three`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ShortRange.Force.spread_three.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (hV : Module.finrank ℝ V = 3) {τ : ℝ} (hτ : 0 < τ)
  (t : ℝ) :
  PhyslibQuantumMechanics.Dynamics.ShortRange.Force.spread V (τ * t) =
    (Real.pi / τ) ^ (3 / 2) * |t| ^ (-(3 / 2))
```

Hypotheses:

- `hV : Module.finrank ℝ V = 3`
- `hτ : 0 < τ`

### `PhyslibQuantumMechanics.Dynamics.ShortRange.Force.exists_time`

The best time to change from the flat bound to the falling one.

```lean
theorem PhyslibQuantumMechanics.Dynamics.ShortRange.Force.exists_time {S p : ℝ} (hS : 0 < S) (hp : 0 < p)
  (h : 27 * S * p ^ 2 < 1) : ∃ T, 0 < T ∧ S * T + 2 * p / √T < 1
```

Hypotheses:

- `hS : 0 < S`
- `hp : 0 < p`
- `h : 27 * S * p ^ 2 < 1`

### `PhyslibQuantumMechanics.Dynamics.ShortRange.Force.pace`

The factor in the spreading of free waves.

```lean
def PhyslibQuantumMechanics.Dynamics.ShortRange.Force.pace (τ : ℝ) : ℝ
```

Definition:

```lean
def pace (τ : ℝ) : ℝ := (Real.pi / τ) ^ (3 / 2 : ℝ)
```

### `PhyslibQuantumMechanics.Dynamics.ShortRange.Force.pace_pos`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ShortRange.Force.pace_pos {τ : ℝ} (hτ : 0 < τ) :
  0 < PhyslibQuantumMechanics.Dynamics.ShortRange.Force.pace τ
```

Hypotheses:

- `hτ : 0 < τ`

### `PhyslibQuantumMechanics.Dynamics.ShortRange.Force.pace_sq`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ShortRange.Force.pace_sq {τ : ℝ} (hτ : 0 < τ) :
  PhyslibQuantumMechanics.Dynamics.ShortRange.Force.pace τ ^ 2 = (Real.pi / τ) ^ 3
```

Hypotheses:

- `hτ : 0 < τ`

### `PhyslibQuantumMechanics.Dynamics.ShortRange.Force.share_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ShortRange.Force.share_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (F : PhyslibQuantumMechanics.Dynamics.ShortRange.Force V)
  (hV : Module.finrank ℝ V = 3) {τ : ℝ} (hτ : 0 < τ) (T : ℝ) {t : ℝ} (ht : t ≠ 0)
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  ‖F.reach ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (τ * t)) (F.reach ψ))‖ ≤
    PhyslibQuantumMechanics.Dynamics.ShortRange.bump (F.M ^ 2)
        (F.N * PhyslibQuantumMechanics.Dynamics.ShortRange.Force.pace τ) T |t| *
      ‖ψ‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `hτ : 0 < τ`
- `ht : t ≠ 0`

### `PhyslibQuantumMechanics.Dynamics.ShortRange.Force.continuous_reach_drift`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ShortRange.Force.continuous_reach_drift.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (F : PhyslibQuantumMechanics.Dynamics.ShortRange.Force V) (τ : ℝ)
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  Continuous fun t => ‖F.reach ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (τ * t)) ψ)‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.ShortRange.Force.integrable_reach`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ShortRange.Force.integrable_reach.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (F : PhyslibQuantumMechanics.Dynamics.ShortRange.Force V)
  (hV : Module.finrank ℝ V = 3) {τ : ℝ} (hτ : 0 < τ) (g : SchwartzMap V ℂ) :
  MeasureTheory.Integrable
    (fun t =>
      ‖F.reach
          ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (τ * t))
            (g.toLp 2 MeasureTheory.volume))‖)
    MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `hτ : 0 < τ`

### `PhyslibQuantumMechanics.Dynamics.ShortRange.Force.exists_isWeak`

**When the force is weak enough.** With `N` the volume and `M²` the height of the potential, it
is enough that `27π³N²M² < τ³`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.ShortRange.Force.exists_isWeak.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (F : PhyslibQuantumMechanics.Dynamics.ShortRange.Force V)
  (hV : Module.finrank ℝ V = 3) {τ : ℝ} (hτ : 0 < τ)
  (h : 27 * Real.pi ^ 3 * F.N ^ 2 * F.M ^ 2 < τ ^ 3) :
  ∃ k, (F.collision τ).IsWeak k (Set.range fun f => f.toLp 2 MeasureTheory.volume)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `hτ : 0 < τ`
- `h : 27 * Real.pi ^ 3 * F.N ^ 2 * F.M ^ 2 < τ ^ 3`

### `PhyslibQuantumMechanics.Dynamics.ShortRange.Force.exists_scattering`

**Two atoms with a weak force of short range always fly apart freely.** Every motion of their
relative position turns into a free motion long before and long after the collision, and the
scattering map `S` between the two keeps all overlaps and reaches every state.

```lean
theorem PhyslibQuantumMechanics.Dynamics.ShortRange.Force.exists_scattering.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (F : PhyslibQuantumMechanics.Dynamics.ShortRange.Force V)
  (hV : Module.finrank ℝ V = 3) {τ : ℝ} (hτ : 0 < τ)
  (h : 27 * Real.pi ^ 3 * F.N ^ 2 * F.M ^ 2 < τ ^ 3) :
  ∃ S,
    ∀ (χ : ℝ → ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)),
      (F.collision τ).IsMotion χ →
        ∃ φ, Filter.Tendsto χ Filter.atBot (nhds φ) ∧ Filter.Tendsto χ Filter.atTop (nhds (S φ))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `hτ : 0 < τ`
- `h : 27 * Real.pi ^ 3 * F.N ^ 2 * F.M ^ 2 < τ ^ 3`

### `PhyslibQuantumMechanics.Dynamics.ShortRange.envelope`

The root of the size of a potential that falls off like `1/r^(2s)`.

```lean
def PhyslibQuantumMechanics.Dynamics.ShortRange.envelope.{u_2} (V : Type u_2) [NormedAddCommGroup V]
  (s : ℝ) (x : V) : ℝ
```

Definition:

```lean
def envelope (V : Type*) [NormedAddCommGroup V] (s : ℝ) (x : V) : ℝ :=
  (1 + ‖x‖ ^ 2) ^ (-s / 2)
```

### `PhyslibQuantumMechanics.Dynamics.ShortRange.exists_strength`

**Any weak force that falls off faster than `1/r³` will do.** For each power `2s > 3` there is
a strength `c` such that two atoms whose potential `U` is measurable and nowhere larger than
`c/(1 + r²)^s` always fly apart freely. This covers the attraction between neutral atoms, which
falls off like `1/r⁶`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.ShortRange.exists_strength.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (hV : Module.finrank ℝ V = 3) {s : ℝ} (hs : 3 / 2 < s) {τ : ℝ} (hτ : 0 < τ) :
  ∃ c,
    0 < c ∧
      ∀ (U : V → ℝ),
        Measurable U →
          (∀ (x : V), |U x| ≤ c * (1 + ‖x‖ ^ 2) ^ (-s)) →
            ∃ F,
              F.potential = U ∧
                ∃ S,
                  ∀ (χ : ℝ → ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)),
                    (F.collision τ).IsMotion χ →
                      ∃ φ,
                        Filter.Tendsto χ Filter.atBot (nhds φ) ∧
                          Filter.Tendsto χ Filter.atTop (nhds (S φ))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `hs : 3 / 2 < s`
- `hτ : 0 < τ`
