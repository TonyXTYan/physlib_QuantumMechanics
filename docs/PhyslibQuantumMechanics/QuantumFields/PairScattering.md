# One boson and one fermion fly apart after a collision

Module `PhyslibQuantumMechanics.QuantumFields.PairScattering`, source [`PhyslibQuantumMechanics/QuantumFields/PairScattering.lean`](../../../PhyslibQuantumMechanics/QuantumFields/PairScattering.lean).

## Overview

`ShortRangeForce` shows for the relative position of two particles that a weak force lets them fly
apart freely. This file adds the centre of mass. The state is now a function of two positions, as in
the field theory of `PairSector`.

## Key results

* `pairCollision` : two free particles with a potential between them, and `pairForce_ae` : the force
  multiplies by the potential at `x₁ - x₂`.
* `pairFree_eq` : the free motion is that of the centre of mass and that of the relative position.
* `exists_scattering` : **with a weak force the two fly apart freely, and only their relative motion
  is scattered.**

## Hypotheses

Three dimensions, a positive sum of the two rates `τ = 2π²ħ/m`, and a weak force of short range:
`27π³N²M² < (τ₁ + τ₂)³`, where `M²` and `N` bound the height and the integral of the potential over
`ħ`.

### The collision of two particles

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.continuous_rate_drift`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.PairScattering.continuous_rate_drift.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (τ : ℝ) (f : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  Continuous fun t => (PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (τ * t)) f
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.pairFree_add`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.PairScattering.pairFree_add.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (τ₁ τ₂ s t : ℝ)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  (PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree u v τ₁ τ₂ (s + t)) x =
    (PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree u v τ₁ τ₂ s)
      ((PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree u v τ₁ τ₂ t) x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.continuous_pairFree`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.PairScattering.continuous_pairFree.{u_1, u_2, u_3}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (τ₁ τ₂ : ℝ)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  Continuous fun t => (PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree u v τ₁ τ₂ t) x
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.measurable_w`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.PairScattering.measurable_w.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (W : PhyslibQuantumMechanics.Dynamics.ShortRange.Force V) :
  Measurable fun x => ↑(W.w x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.measurable_j`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.PairScattering.measurable_j.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (W : PhyslibQuantumMechanics.Dynamics.ShortRange.Force V) :
  Measurable fun x => ↑(W.j x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.pairCollision`

**Two particles that collide.** Each moves freely on its own, and the force between them is the
potential at `x₁ - x₂`.

```lean
def PhyslibQuantumMechanics.QuantumFields.PairScattering.pairCollision.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (W : PhyslibQuantumMechanics.Dynamics.ShortRange.Force V) (τ₁ τ₂ : ℝ) :
  PhyslibQuantumMechanics.Dynamics.Collision ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)
```

Definition:

```lean
def pairCollision (τ₁ τ₂ : ℝ) : Collision (Pair V) where
  free := pairFree u v τ₁ τ₂
  free_add := pairFree_add u v τ₁ τ₂
  continuous_free := continuous_pairFree u v τ₁ τ₂
  reach := apart (measurable_w W) W.norm_w_le
  sign := apart (measurable_j W) W.norm_j_le
  inner_reach := inner_mult _ _ fun _ => Complex.conj_ofReal _
  inner_sign := inner_mult _ _ fun _ => Complex.conj_ofReal _
  norm_sign_le x := (norm_mult_apply_le _ _ x).trans_eq (one_mul _)
```

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.pairForce_ae`

The force multiplies the wave function by the potential at the distance of the particles.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.PairScattering.pairForce_ae.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (W : PhyslibQuantumMechanics.Dynamics.ShortRange.Force V) (τ₁ τ₂ : ℝ)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  ↑↑((PhyslibQuantumMechanics.QuantumFields.PairScattering.pairCollision u v W τ₁ τ₂).force
          x) =ᵐ[PhyslibQuantumMechanics.Dynamics.PairMotion.both V]
    fun q => ↑(W.potential (q.1 - q.2)) * ↑↑x q
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.collision_free`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.PairScattering.collision_free.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (W : PhyslibQuantumMechanics.Dynamics.ShortRange.Force V) (τ t : ℝ) :
  (W.collision τ).free t = PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (τ * t)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.byRelative`

The pair as copies of the relative motion, one for each state of the centre of mass.

```lean
def PhyslibQuantumMechanics.QuantumFields.PairScattering.byRelative.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {τ₁ τ₂ : ℝ}
  (h : 0 < τ₁ + τ₂) :
  PhyslibQuantumMechanics.Dynamics.Copies F ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
    ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)
```

Definition:

```lean
def byRelative {τ₁ τ₂ : ℝ} (h : 0 < τ₁ + τ₂) : Copies F (Wave V) (Pair V) :=
  (one u v).move (relative u v _ _ (shares_add h)).symm
```

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.byRelative_lift`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.PairScattering.byRelative_lift.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {τ₁ τ₂ : ℝ}
  (h : 0 < τ₁ + τ₂)
  (A :
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  ((PhyslibQuantumMechanics.QuantumFields.PairScattering.byRelative u v h).lift A) x =
    (PhyslibQuantumMechanics.Dynamics.PairMotion.relative u v (τ₂ / (τ₁ + τ₂)) (τ₁ / (τ₁ + τ₂))
          ⋯).symm
      (((PhyslibQuantumMechanics.Dynamics.PairMotion.one u v).lift A)
        ((PhyslibQuantumMechanics.Dynamics.PairMotion.relative u v (τ₂ / (τ₁ + τ₂)) (τ₁ / (τ₁ + τ₂))
            ⋯)
          x))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `h : 0 < τ₁ + τ₂`

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.centreFree`

The free motion of the centre of mass.

```lean
def PhyslibQuantumMechanics.QuantumFields.PairScattering.centreFree.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {τ₁ τ₂ : ℝ}
  (h : 0 < τ₁ + τ₂) (t : ℝ) :
  ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V) ≃ₗᵢ[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)
```

Definition:

```lean
def centreFree {τ₁ τ₂ : ℝ} (h : 0 < τ₁ + τ₂) (t : ℝ) : Pair V ≃ₗᵢ[ℂ] Pair V :=
  ((relative u v _ _ (shares_add h)).trans
    ((two u v).liftEquiv (phaseEquiv (τ₁ * τ₂ / (τ₁ + τ₂) * t)))).trans
      (relative u v _ _ (shares_add h)).symm
```

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.centreFree_apply`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.PairScattering.centreFree_apply.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {τ₁ τ₂ : ℝ}
  (h : 0 < τ₁ + τ₂) (t : ℝ) (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  (PhyslibQuantumMechanics.QuantumFields.PairScattering.centreFree u v h t) x =
    (PhyslibQuantumMechanics.Dynamics.PairMotion.relative u v (τ₂ / (τ₁ + τ₂)) (τ₁ / (τ₁ + τ₂))
          ⋯).symm
      (((PhyslibQuantumMechanics.Dynamics.PairMotion.two u v).lift
          (PhyslibQuantumMechanics.Dynamics.FreeWaves.phases (τ₁ * τ₂ / (τ₁ + τ₂) * t)))
        ((PhyslibQuantumMechanics.Dynamics.PairMotion.relative u v (τ₂ / (τ₁ + τ₂)) (τ₁ / (τ₁ + τ₂))
            ⋯)
          x))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `h : 0 < τ₁ + τ₂`

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.centreFree_lift`

The centre of mass and the relative motion don't disturb each other.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.PairScattering.centreFree_lift.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {τ₁ τ₂ : ℝ}
  (h : 0 < τ₁ + τ₂) (t : ℝ)
  (A :
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  (PhyslibQuantumMechanics.QuantumFields.PairScattering.centreFree u v h t)
      (((PhyslibQuantumMechanics.QuantumFields.PairScattering.byRelative u v h).lift A) x) =
    ((PhyslibQuantumMechanics.QuantumFields.PairScattering.byRelative u v h).lift A)
      ((PhyslibQuantumMechanics.QuantumFields.PairScattering.centreFree u v h t) x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `h : 0 < τ₁ + τ₂`

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.pairFree_eq`

**Each particle moves freely: so do the centre of mass and the relative position.**

```lean
theorem PhyslibQuantumMechanics.QuantumFields.PairScattering.pairFree_eq.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {τ₁ τ₂ : ℝ}
  (h : 0 < τ₁ + τ₂) (t : ℝ) (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  (PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree u v τ₁ τ₂ t) x =
    (PhyslibQuantumMechanics.QuantumFields.PairScattering.centreFree u v h t)
      (((PhyslibQuantumMechanics.QuantumFields.PairScattering.byRelative u v h).lift
          (PhyslibQuantumMechanics.Dynamics.Copies.asMap
            (PhyslibQuantumMechanics.Dynamics.FreeWaves.drift ((τ₁ + τ₂) * t))))
        x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `h : 0 < τ₁ + τ₂`

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.apart_eq`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.PairScattering.apart_eq.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {τ₁ τ₂ : ℝ}
  (h : 0 < τ₁ + τ₂) {f : V → ℂ} {M : ℝ} (mf : Measurable f) (hf : ∀ (x : V), ‖f x‖ ≤ M)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  (PhyslibQuantumMechanics.Dynamics.PairMotion.apart mf hf) x =
    ((PhyslibQuantumMechanics.QuantumFields.PairScattering.byRelative u v h).lift
        (PhyslibQuantumMechanics.Dynamics.PairMotion.onWave mf hf))
      x
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `h : 0 < τ₁ + τ₂`
- `mf : Measurable f`
- `hf : ∀ (x : V), ‖f x‖ ≤ M`

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.exists_scattering`

**Two particles with a weak force fly apart freely.** Each collision has one outcome, and the
map `T` from the state before to the state after is that of the relative motion alone, whatever the
centre of mass does.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.PairScattering.exists_scattering.{u_1, u_2, u_3}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (W : PhyslibQuantumMechanics.Dynamics.ShortRange.Force V) (hV : Module.finrank ℝ V = 3)
  {τ₁ τ₂ : ℝ} (h : 0 < τ₁ + τ₂) (hW : 27 * Real.pi ^ 3 * W.N ^ 2 * W.M ^ 2 < (τ₁ + τ₂) ^ 3) :
  ∃ T,
    (∀ (χ : ℝ → ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)),
        (W.collision (τ₁ + τ₂)).IsMotion χ →
          ∃ φ,
            Filter.Tendsto χ Filter.atBot (nhds φ) ∧ Filter.Tendsto χ Filter.atTop (nhds (T φ))) ∧
      ∀ (χ : ℝ → ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)),
        (PhyslibQuantumMechanics.QuantumFields.PairScattering.pairCollision u v W τ₁ τ₂).IsMotion
            χ →
          ∃ φ,
            Filter.Tendsto χ Filter.atBot (nhds φ) ∧
              Filter.Tendsto χ Filter.atTop
                (nhds
                  (((PhyslibQuantumMechanics.QuantumFields.PairScattering.byRelative u v h).lift
                      (PhyslibQuantumMechanics.Dynamics.Copies.asMap T))
                    φ))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `hV : Module.finrank ℝ V = 3`
- `h : 0 < τ₁ + τ₂`
- `hW : 27 * Real.pi ^ 3 * W.N ^ 2 * W.M ^ 2 < (τ₁ + τ₂) ^ 3`
