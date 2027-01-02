# Any number of particles with forces of any strength

Module `PhyslibQuantumMechanics.Dynamics.ManyParticles`, source [`PhyslibQuantumMechanics/Dynamics/ManyParticles.lean`](../../../PhyslibQuantumMechanics/Dynamics/ManyParticles.lean).

## Overview

Many particles with forces between each two of them have many ways to end up: all free, or some of
them bound in groups. This file treats the case where all end up free. It shows that every free
motion of all the particles is the end of exactly one collision, and the beginning of exactly one,
whatever the strength of the forces. The proof follows a free wave. Two particles with different
velocities separate, so the force between them soon stops.

## Key results

* `position_evolve` : the position of a free wave grows with its velocity.
* `exists_slab_le` : the share of a wave between two particles near each other falls off like
  `1/t²`.
* `hasOutgoing_slabs` : a potential that falls off in some direction each lets free waves escape.
* `Particles`, `Particles.collision` : any number of particles with a potential for each two.
* `Particles.attracting` : an example with any strength.
* `Particles.existsUnique_tendsto` : **every free motion of all particles is the end of exactly one
  collision**, `Particles.existsUnique_tendsto_atBot` : and the beginning of exactly one.

## Hypotheses

Finitely many particles in any dimension except zero. The positions are weighted by the masses, as
usual: particle `i` is at `√τᵢ yᵢ` with `τᵢ = 2π²ħ/mᵢ`, and then all move with the same rate in `y`.
The potential between two particles is measurable and at most `c/(1 + r²)` for some `c`, however
large. What is not proved: that every motion ends like this, or in free particles and bound groups.
For three or more particles with strong forces that is a much harder theorem.

### The position of a free wave

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.along`

Multiplying by the coordinate along `m`.

```lean
def PhyslibQuantumMechanics.Dynamics.ManyParticles.along.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] (m : X) (u : SchwartzMap X ℂ) : SchwartzMap X ℂ
```

Definition:

```lean
def along (m : X) (u : 𝓢(X, ℂ)) : 𝓢(X, ℂ) := smulLeftCLM ℂ (inner ℝ · m) u
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.along_apply`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.along_apply.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] (m : X) (u : SchwartzMap X ℂ) (x : X) :
  (PhyslibQuantumMechanics.Dynamics.ManyParticles.along m u) x = inner ℝ x m • u x
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.smulLeft_smul`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.smulLeft_smul.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] {g : X → ℝ} (hg : Function.HasTemperateGrowth g)
  (c : ℂ) (u : SchwartzMap X ℂ) :
  (SchwartzMap.smulLeftCLM ℂ g) (c • u) = c • (SchwartzMap.smulLeftCLM ℂ g) u
```

Hypotheses:

- `hg : Function.HasTemperateGrowth g`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.along_smul`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.along_smul.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] (m : X) (c : ℂ) (u : SchwartzMap X ℂ) :
  PhyslibQuantumMechanics.Dynamics.ManyParticles.along m (c • u) =
    c • PhyslibQuantumMechanics.Dynamics.ManyParticles.along m u
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.along_sub`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.along_sub.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] (m : X) (u v : SchwartzMap X ℂ) :
  PhyslibQuantumMechanics.Dynamics.ManyParticles.along m (u - v) =
    PhyslibQuantumMechanics.Dynamics.ManyParticles.along m u -
      PhyslibQuantumMechanics.Dynamics.ManyParticles.along m v
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.speed`

The wave vector along `m`, as a map.

```lean
def PhyslibQuantumMechanics.Dynamics.ManyParticles.speed.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (m : X)
  (u : SchwartzMap X ℂ) : SchwartzMap X ℂ
```

Definition:

```lean
def speed (m : X) (u : 𝓢(X, ℂ)) : 𝓢(X, ℂ) := 𝓕⁻ (along m (𝓕 u))
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.lineDeriv_phase`

The product rule for a factor on a smooth wave.

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.lineDeriv_phase.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] (θ : ℝ) (m : X) (w : SchwartzMap X ℂ) :
  LineDeriv.lineDerivOp m (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.phaseSmooth θ w) =
    PhyslibQuantumMechanics.Dynamics.OutgoingWaves.phaseSmooth θ (LineDeriv.lineDerivOp m w) +
      -(2 * ↑θ * Complex.I) •
        PhyslibQuantumMechanics.Dynamics.OutgoingWaves.phaseSmooth θ
          (PhyslibQuantumMechanics.Dynamics.ManyParticles.along m w)
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.along_fourierInv`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.along_fourierInv.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X] (m : X) (w : SchwartzMap X ℂ) :
  (2 * ↑Real.pi * Complex.I) •
      PhyslibQuantumMechanics.Dynamics.ManyParticles.along m (FourierTransformInv.fourierInv w) =
    -FourierTransformInv.fourierInv (LineDeriv.lineDerivOp m w)
```

Hypotheses:

- `[FiniteDimensional ℝ X]`
- `[BorelSpace X]`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.position_evolve`

**The position of a free wave grows with its velocity.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.position_evolve.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X] (θ : ℝ) (m : X) (u : SchwartzMap X ℂ) :
  ↑θ •
      PhyslibQuantumMechanics.Dynamics.StrongForce.evolveSmooth θ
        (PhyslibQuantumMechanics.Dynamics.ManyParticles.speed m u) =
    ↑Real.pi •
      (PhyslibQuantumMechanics.Dynamics.ManyParticles.along m
          (PhyslibQuantumMechanics.Dynamics.StrongForce.evolveSmooth θ u) -
        PhyslibQuantumMechanics.Dynamics.StrongForce.evolveSmooth θ
          (PhyslibQuantumMechanics.Dynamics.ManyParticles.along m u))
```

Hypotheses:

- `[FiniteDimensional ℝ X]`
- `[BorelSpace X]`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.along_speed`

A wave vector and a position along the same direction don't commute.

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.along_speed.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X] (m : X) (u : SchwartzMap X ℂ) :
  PhyslibQuantumMechanics.Dynamics.ManyParticles.along m
      (PhyslibQuantumMechanics.Dynamics.ManyParticles.speed m u) =
    PhyslibQuantumMechanics.Dynamics.ManyParticles.speed m
        (PhyslibQuantumMechanics.Dynamics.ManyParticles.along m u) -
      (↑(‖m‖ ^ 2) / (2 * ↑Real.pi * Complex.I)) • u
```

Hypotheses:

- `[FiniteDimensional ℝ X]`
- `[BorelSpace X]`

### A wave leaves every slab

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.slab`

The share of a wave in the slab near the plane at right angles to `m`.

```lean
def PhyslibQuantumMechanics.Dynamics.ManyParticles.slab.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] (m x : X) : ℝ
```

Definition:

```lean
def slab (m x : X) : ℝ := (1 + ⟪x, m⟫_ℝ ^ 2)⁻¹
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.slab_pos`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.slab_pos.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] (m x : X) : 0 < PhyslibQuantumMechanics.Dynamics.ManyParticles.slab m x
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.slab_mul_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.slab_mul_le.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] (m x : X) :
  PhyslibQuantumMechanics.Dynamics.ManyParticles.slab m x ≤ 1 ∧
    PhyslibQuantumMechanics.Dynamics.ManyParticles.slab m x * |inner ℝ x m| ≤ 1 ∧
      PhyslibQuantumMechanics.Dynamics.ManyParticles.slab m x * (|inner ℝ x m| * |inner ℝ x m|) ≤ 1
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.continuous_slab`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.continuous_slab.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] (m : X) :
  Continuous (PhyslibQuantumMechanics.Dynamics.ManyParticles.slab m)
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.norm_slab_ofReal_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.norm_slab_ofReal_le.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] (m x : X) :
  ‖↑(PhyslibQuantumMechanics.Dynamics.ManyParticles.slab m x)‖ ≤ 1
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.slabMap`

The share in the slab as a map.

```lean
def PhyslibQuantumMechanics.Dynamics.ManyParticles.slabMap.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (m : X) :
  ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave X) →L[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave X)
```

Definition:

```lean
def slabMap (m : X) : Wave X →L[ℂ] Wave X :=
  times (fun x => (slab m x : ℂ)) 1
    (Complex.continuous_ofReal.comp (continuous_slab m)).aestronglyMeasurable
    (norm_slab_ofReal_le m)
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.slabMap_ae`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.slabMap_ae.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X] (m : X) (f : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave X)) :
  ∀ᵐ (x : X),
    ↑↑((PhyslibQuantumMechanics.Dynamics.ManyParticles.slabMap m) f) x =
      ↑(PhyslibQuantumMechanics.Dynamics.ManyParticles.slab m x) * ↑↑f x
```

Hypotheses:

- `[FiniteDimensional ℝ X]`
- `[BorelSpace X]`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.norm_slabMap_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.norm_slabMap_le.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X] (m : X) (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave X)) :
  ‖(PhyslibQuantumMechanics.Dynamics.ManyParticles.slabMap m) x‖ ≤ ‖x‖
```

Hypotheses:

- `[FiniteDimensional ℝ X]`
- `[BorelSpace X]`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.amount`

The size of a smooth wave.

```lean
def PhyslibQuantumMechanics.Dynamics.ManyParticles.amount.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  (u : SchwartzMap X ℂ) : ℝ
```

Definition:

```lean
def amount (u : 𝓢(X, ℂ)) : ℝ := ‖(u.toLp 2 : Wave X)‖
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.amount_evolve`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.amount_evolve.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X] (θ : ℝ) (u : SchwartzMap X ℂ) :
  PhyslibQuantumMechanics.Dynamics.ManyParticles.amount
      (PhyslibQuantumMechanics.Dynamics.StrongForce.evolveSmooth θ u) =
    PhyslibQuantumMechanics.Dynamics.ManyParticles.amount u
```

Hypotheses:

- `[FiniteDimensional ℝ X]`
- `[BorelSpace X]`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.amount_nonneg`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.amount_nonneg.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X] (u : SchwartzMap X ℂ) : 0 ≤ PhyslibQuantumMechanics.Dynamics.ManyParticles.amount u
```

Hypotheses:

- `[FiniteDimensional ℝ X]`
- `[BorelSpace X]`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.toLp_add`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.toLp_add.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  (u v : SchwartzMap X ℂ) :
  (u + v).toLp 2 MeasureTheory.volume =
    u.toLp 2 MeasureTheory.volume + v.toLp 2 MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ X]`
- `[BorelSpace X]`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.toLp_sub`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.toLp_sub.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  (u v : SchwartzMap X ℂ) :
  (u - v).toLp 2 MeasureTheory.volume =
    u.toLp 2 MeasureTheory.volume - v.toLp 2 MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ X]`
- `[BorelSpace X]`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.toLp_smul`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.toLp_smul.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (c : ℂ)
  (u : SchwartzMap X ℂ) : (c • u).toLp 2 MeasureTheory.volume = c • u.toLp 2 MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ X]`
- `[BorelSpace X]`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.inside`

How much of a smooth wave is in the slab.

```lean
def PhyslibQuantumMechanics.Dynamics.ManyParticles.inside.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (m : X)
  (u : SchwartzMap X ℂ) : ℝ
```

Definition:

```lean
def inside (m : X) (u : 𝓢(X, ℂ)) : ℝ := ‖slabMap m (u.toLp 2 : Wave X)‖
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.inside_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.inside_le.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {f u : SchwartzMap X ℂ} (m : X)
  (h : ∀ (x : X), PhyslibQuantumMechanics.Dynamics.ManyParticles.slab m x * ‖f x‖ ≤ ‖u x‖) :
  PhyslibQuantumMechanics.Dynamics.ManyParticles.inside m f ≤
    PhyslibQuantumMechanics.Dynamics.ManyParticles.amount u
```

Hypotheses:

- `[FiniteDimensional ℝ X]`
- `[BorelSpace X]`
- `h : ∀ (x : X), PhyslibQuantumMechanics.Dynamics.ManyParticles.slab m x * ‖f x‖ ≤ ‖u x‖`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.inside_smul`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.inside_smul.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X] (m : X) (c : ℂ) (u : SchwartzMap X ℂ) :
  PhyslibQuantumMechanics.Dynamics.ManyParticles.inside m (c • u) =
    ‖c‖ * PhyslibQuantumMechanics.Dynamics.ManyParticles.inside m u
```

Hypotheses:

- `[FiniteDimensional ℝ X]`
- `[BorelSpace X]`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.inside_sub_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.inside_sub_le.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X] (m : X) (u v : SchwartzMap X ℂ) :
  PhyslibQuantumMechanics.Dynamics.ManyParticles.inside m (u - v) ≤
    PhyslibQuantumMechanics.Dynamics.ManyParticles.inside m u +
      PhyslibQuantumMechanics.Dynamics.ManyParticles.inside m v
```

Hypotheses:

- `[FiniteDimensional ℝ X]`
- `[BorelSpace X]`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.inside_evolve_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.inside_evolve_le.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X] (m : X) (θ : ℝ) (u : SchwartzMap X ℂ) :
  PhyslibQuantumMechanics.Dynamics.ManyParticles.inside m
      (PhyslibQuantumMechanics.Dynamics.StrongForce.evolveSmooth θ u) ≤
    PhyslibQuantumMechanics.Dynamics.ManyParticles.amount u
```

Hypotheses:

- `[FiniteDimensional ℝ X]`
- `[BorelSpace X]`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.inside_along_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.inside_along_le.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X] (m : X) (θ : ℝ) (u : SchwartzMap X ℂ) :
  PhyslibQuantumMechanics.Dynamics.ManyParticles.inside m
      (PhyslibQuantumMechanics.Dynamics.ManyParticles.along m
        (PhyslibQuantumMechanics.Dynamics.StrongForce.evolveSmooth θ u)) ≤
    PhyslibQuantumMechanics.Dynamics.ManyParticles.amount u
```

Hypotheses:

- `[FiniteDimensional ℝ X]`
- `[BorelSpace X]`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.inside_along_along_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.inside_along_along_le.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X] (m : X) (θ : ℝ) (u : SchwartzMap X ℂ) :
  PhyslibQuantumMechanics.Dynamics.ManyParticles.inside m
      (PhyslibQuantumMechanics.Dynamics.ManyParticles.along m
        (PhyslibQuantumMechanics.Dynamics.ManyParticles.along m
          (PhyslibQuantumMechanics.Dynamics.StrongForce.evolveSmooth θ u))) ≤
    PhyslibQuantumMechanics.Dynamics.ManyParticles.amount u
```

Hypotheses:

- `[FiniteDimensional ℝ X]`
- `[BorelSpace X]`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.inside_step`

One step of the decay: a wave that is a difference of two, divided by the time.

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.inside_step.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X] (m : X) {θ : ℝ} (hθ : θ ≠ 0) {f g h : SchwartzMap X ℂ}
  (e : ↑θ • f = ↑Real.pi • (g - h)) {a b : ℝ}
  (ha : PhyslibQuantumMechanics.Dynamics.ManyParticles.inside m g ≤ a)
  (hb : PhyslibQuantumMechanics.Dynamics.ManyParticles.inside m h ≤ b) :
  PhyslibQuantumMechanics.Dynamics.ManyParticles.inside m f ≤ Real.pi * |θ|⁻¹ * (a + b)
```

Hypotheses:

- `[FiniteDimensional ℝ X]`
- `[BorelSpace X]`
- `hθ : θ ≠ 0`
- `e : ↑θ • f = ↑Real.pi • (g - h)`
- `ha : PhyslibQuantumMechanics.Dynamics.ManyParticles.inside m g ≤ a`
- `hb : PhyslibQuantumMechanics.Dynamics.ManyParticles.inside m h ≤ b`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.inside_speed_le`

How much of a free wave with a velocity along `m` is left in the slab.

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.inside_speed_le.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X] (m : X) {θ : ℝ} (hθ : θ ≠ 0) (u : SchwartzMap X ℂ) :
  PhyslibQuantumMechanics.Dynamics.ManyParticles.inside m
      (PhyslibQuantumMechanics.Dynamics.StrongForce.evolveSmooth θ
        (PhyslibQuantumMechanics.Dynamics.ManyParticles.speed m u)) ≤
    Real.pi * |θ|⁻¹ *
      (PhyslibQuantumMechanics.Dynamics.ManyParticles.amount u +
        PhyslibQuantumMechanics.Dynamics.ManyParticles.amount
          (PhyslibQuantumMechanics.Dynamics.ManyParticles.along m u))
```

Hypotheses:

- `[FiniteDimensional ℝ X]`
- `[BorelSpace X]`
- `hθ : θ ≠ 0`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.inside_along_speed_le`

The same with one more factor of the position.

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.inside_along_speed_le.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X] (m : X) {θ : ℝ} (hθ : θ ≠ 0) (u : SchwartzMap X ℂ) :
  PhyslibQuantumMechanics.Dynamics.ManyParticles.inside m
      (PhyslibQuantumMechanics.Dynamics.ManyParticles.along m
        (PhyslibQuantumMechanics.Dynamics.StrongForce.evolveSmooth θ
          (PhyslibQuantumMechanics.Dynamics.ManyParticles.speed m u))) ≤
    Real.pi * |θ|⁻¹ *
      (PhyslibQuantumMechanics.Dynamics.ManyParticles.amount u +
        PhyslibQuantumMechanics.Dynamics.ManyParticles.amount
          (PhyslibQuantumMechanics.Dynamics.ManyParticles.along m u))
```

Hypotheses:

- `[FiniteDimensional ℝ X]`
- `[BorelSpace X]`
- `hθ : θ ≠ 0`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.evolveSmooth_sub_smul`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.evolveSmooth_sub_smul.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X] (θ : ℝ) (c : ℂ) (u v : SchwartzMap X ℂ) :
  PhyslibQuantumMechanics.Dynamics.StrongForce.evolveSmooth θ (u - c • v) =
    PhyslibQuantumMechanics.Dynamics.StrongForce.evolveSmooth θ u -
      c • PhyslibQuantumMechanics.Dynamics.StrongForce.evolveSmooth θ v
```

Hypotheses:

- `[FiniteDimensional ℝ X]`
- `[BorelSpace X]`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.exists_slab_le`

**The share of a wave in the slab falls off like `1/θ²`**, if the wave has no part without a
velocity along `m`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.exists_slab_le.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X] (m : X) (g : SchwartzMap X ℂ) :
  ∃ C,
    0 ≤ C ∧
      ∀ (θ : ℝ),
        θ ≠ 0 →
          ‖(PhyslibQuantumMechanics.Dynamics.ManyParticles.slabMap m)
                ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift θ)
                  ((PhyslibQuantumMechanics.Dynamics.ManyParticles.speed m
                        (PhyslibQuantumMechanics.Dynamics.ManyParticles.speed m
                          (PhyslibQuantumMechanics.Dynamics.ManyParticles.speed m g))).toLp
                    2 MeasureTheory.volume))‖ ≤
            C * (θ ^ 2)⁻¹
```

Hypotheses:

- `[FiniteDimensional ℝ X]`
- `[BorelSpace X]`

### Waves that leave every slab

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.paces`

The product of the velocities along the directions `m a` for `a` in `s`, each cubed.

```lean
def PhyslibQuantumMechanics.Dynamics.ManyParticles.paces.{u_1, u_2} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] {ι : Type u_2} (m : ι → X) (s : Finset ι) (ξ : X) :
  ℝ
```

Definition:

```lean
def paces (s : Finset ι) (ξ : X) : ℝ := ∏ a ∈ s, ⟪ξ, m a⟫_ℝ ^ 3
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.paces_growth`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.paces_growth.{u_1, u_2} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] {ι : Type u_2} (m : ι → X) (s : Finset ι) :
  Function.HasTemperateGrowth (PhyslibQuantumMechanics.Dynamics.ManyParticles.paces m s)
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.moving`

A wave without parts that are slow in one of the directions.

```lean
def PhyslibQuantumMechanics.Dynamics.ManyParticles.moving.{u_1, u_2} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X] {ι : Type u_2} [Fintype ι] (m : ι → X) (w : SchwartzMap X ℂ) : SchwartzMap X ℂ
```

Definition:

```lean
def moving (w : 𝓢(X, ℂ)) : 𝓢(X, ℂ) := 𝓕⁻ (smulLeftCLM ℂ (paces m Finset.univ) w)
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.moving_eq`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.moving_eq.{u_1, u_2} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X] {ι : Type u_2} [Fintype ι] (m : ι → X) (a : ι) (w : SchwartzMap X ℂ) :
  ∃ g,
    PhyslibQuantumMechanics.Dynamics.ManyParticles.moving m w =
      PhyslibQuantumMechanics.Dynamics.ManyParticles.speed (m a)
        (PhyslibQuantumMechanics.Dynamics.ManyParticles.speed (m a)
          (PhyslibQuantumMechanics.Dynamics.ManyParticles.speed (m a) g))
```

Hypotheses:

- `[FiniteDimensional ℝ X]`
- `[BorelSpace X]`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.ae_paces_ne_zero`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.ae_paces_ne_zero.{u_1, u_2} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X] {ι : Type u_2} (m : ι → X) (hm : ∀ (a : ι), m a ≠ 0) (s : Finset ι) :
  ∀ᵐ (ξ : X), PhyslibQuantumMechanics.Dynamics.ManyParticles.paces m s ξ ≠ 0
```

Hypotheses:

- `[FiniteDimensional ℝ X]`
- `[BorelSpace X]`
- `hm : ∀ (a : ι), m a ≠ 0`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.dense_moving`

**Almost every wave moves in all the directions.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.dense_moving.{u_1, u_2} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X] {ι : Type u_2} [Fintype ι] (m : ι → X) (hm : ∀ (a : ι), m a ≠ 0) :
  Dense
    {x |
      ∃ w,
        x = (PhyslibQuantumMechanics.Dynamics.ManyParticles.moving m w).toLp 2 MeasureTheory.volume}
```

Hypotheses:

- `[FiniteDimensional ℝ X]`
- `[BorelSpace X]`
- `hm : ∀ (a : ι), m a ≠ 0`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.total`

The potential as a map.

```lean
def PhyslibQuantumMechanics.Dynamics.ManyParticles.total.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {W : X → ℝ}
  (mW : Measurable W) {M : ℝ} (hW : ∀ (x : X), |W x| ≤ M) :
  ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave X) →L[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave X)
```

Definition:

```lean
def total : Wave X →L[ℂ] Wave X :=
  times (fun x => (W x : ℂ)) M (Complex.measurable_ofReal.comp mW).aestronglyMeasurable fun x => by
    rw [Complex.norm_real]; exact hW x
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.collision`

**The collision of many particles** with the total potential `W` over `ħ`, as the motion of one
point in the space of all their positions, weighted by the masses.

```lean
def PhyslibQuantumMechanics.Dynamics.ManyParticles.collision.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {W : X → ℝ}
  (mW : Measurable W) {M : ℝ} (hM : 0 < M) (hW : ∀ (x : X), |W x| ≤ M) :
  PhyslibQuantumMechanics.Dynamics.Collision ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave X)
```

Definition:

```lean
def collision : Collision (Wave X) :=
  Collision.ofForce (fun t => drift t) (fun s t x => by rw [drift_add])
    (fun x => continuous_drift x) (total mW hW) (inner_times _ _ fun _ => Complex.conj_ofReal _) hM
    (norm_times_apply_le _ _)
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.force_ae`

**The force multiplies the wave by the potential.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.force_ae.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {W : X → ℝ}
  (mW : Measurable W) {M : ℝ} (hM : 0 < M) (hW : ∀ (x : X), |W x| ≤ M)
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave X)) :
  ↑↑((PhyslibQuantumMechanics.Dynamics.ManyParticles.collision mW hM hW).force
          ψ) =ᵐ[MeasureTheory.volume]
    fun x => ↑(W x) * ↑↑ψ x
```

Hypotheses:

- `[FiniteDimensional ℝ X]`
- `[BorelSpace X]`
- `mW : Measurable W`
- `hM : 0 < M`
- `hW : ∀ (x : X), |W x| ≤ M`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.norm_force_le`

The force is at most the sum of the shares in the slabs.

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.norm_force_le.{u_1, u_2} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X] {ι : Type u_2} [Fintype ι] {m : ι → X} {W : X → ℝ} (mW : Measurable W) {M : ℝ}
  (hM : 0 < M) (hW : ∀ (x : X), |W x| ≤ M) {K : ℝ} (hK : 0 ≤ K)
  (h : ∀ (x : X), |W x| ≤ K * ∑ a, PhyslibQuantumMechanics.Dynamics.ManyParticles.slab (m a) x)
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave X)) :
  ‖(PhyslibQuantumMechanics.Dynamics.ManyParticles.collision mW hM hW).force ψ‖ ≤
    K * ∑ a, ‖(PhyslibQuantumMechanics.Dynamics.ManyParticles.slabMap (m a)) ψ‖
```

Hypotheses:

- `[FiniteDimensional ℝ X]`
- `[BorelSpace X]`
- `mW : Measurable W`
- `hM : 0 < M`
- `hW : ∀ (x : X), |W x| ≤ M`
- `hK : 0 ≤ K`
- `h : ∀ (x : X), |W x| ≤ K * ∑ a, PhyslibQuantumMechanics.Dynamics.ManyParticles.slab (m a) x`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.integrable_strength`

**The force on a moving wave adds up to a finite amount**, over all times.

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.integrable_strength.{u_1, u_2} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X] {ι : Type u_2} [Fintype ι] {m : ι → X} {W : X → ℝ} (mW : Measurable W) {M : ℝ}
  (hM : 0 < M) (hW : ∀ (x : X), |W x| ≤ M) {K : ℝ} (hK : 0 ≤ K)
  (h : ∀ (x : X), |W x| ≤ K * ∑ a, PhyslibQuantumMechanics.Dynamics.ManyParticles.slab (m a) x)
  (w : SchwartzMap X ℂ) :
  MeasureTheory.Integrable
    ((PhyslibQuantumMechanics.Dynamics.ManyParticles.collision mW hM hW).strength
      ((PhyslibQuantumMechanics.Dynamics.ManyParticles.moving m w).toLp 2 MeasureTheory.volume))
    MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ X]`
- `[BorelSpace X]`
- `mW : Measurable W`
- `hM : 0 < M`
- `hW : ∀ (x : X), |W x| ≤ M`
- `hK : 0 ≤ K`
- `h : ∀ (x : X), |W x| ≤ K * ∑ a, PhyslibQuantumMechanics.Dynamics.ManyParticles.slab (m a) x`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.hasOutgoing_slabs`

**Free waves escape from a potential that falls off in some direction each**, whatever its
strength.

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.hasOutgoing_slabs.{u_1, u_2} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X] {ι : Type u_2} [Fintype ι] {m : ι → X} {W : X → ℝ} (mW : Measurable W) {M : ℝ}
  (hM : 0 < M) (hW : ∀ (x : X), |W x| ≤ M) (hm : ∀ (a : ι), m a ≠ 0) {K : ℝ} (hK : 0 ≤ K)
  (h : ∀ (x : X), |W x| ≤ K * ∑ a, PhyslibQuantumMechanics.Dynamics.ManyParticles.slab (m a) x) :
  (PhyslibQuantumMechanics.Dynamics.ManyParticles.collision mW hM hW).HasOutgoing
```

Hypotheses:

- `[FiniteDimensional ℝ X]`
- `[BorelSpace X]`
- `mW : Measurable W`
- `hM : 0 < M`
- `hW : ∀ (x : X), |W x| ≤ M`
- `hm : ∀ (a : ι), m a ≠ 0`
- `hK : 0 ≤ K`
- `h : ∀ (x : X), |W x| ≤ K * ∑ a, PhyslibQuantumMechanics.Dynamics.ManyParticles.slab (m a) x`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.hasOutgoing_slabs_reverse`

The same backwards in time.

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.hasOutgoing_slabs_reverse.{u_1, u_2} {X : Type u_1}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X] {ι : Type u_2} [Fintype ι] {m : ι → X} {W : X → ℝ} (mW : Measurable W) {M : ℝ}
  (hM : 0 < M) (hW : ∀ (x : X), |W x| ≤ M) (hm : ∀ (a : ι), m a ≠ 0) {K : ℝ} (hK : 0 ≤ K)
  (h : ∀ (x : X), |W x| ≤ K * ∑ a, PhyslibQuantumMechanics.Dynamics.ManyParticles.slab (m a) x) :
  (PhyslibQuantumMechanics.Dynamics.ManyParticles.collision mW hM hW).reverse.HasOutgoing
```

Hypotheses:

- `[FiniteDimensional ℝ X]`
- `[BorelSpace X]`
- `mW : Measurable W`
- `hM : 0 < M`
- `hW : ∀ (x : X), |W x| ≤ M`
- `hm : ∀ (a : ι), m a ≠ 0`
- `hK : 0 ≤ K`
- `h : ∀ (x : X), |W x| ≤ K * ∑ a, PhyslibQuantumMechanics.Dynamics.ManyParticles.slab (m a) x`

### Particles with a potential for each two

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles`

`n` particles in the space `V`, with a potential for each two of them.

```lean
structure PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.{u_2} (n : ℕ) (V : Type u_2)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] : Type u_2
```

Definition:

```lean
structure Particles (n : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] where
  /-- `2π²ħ/m` for the mass `m` of each particle -/
  rate : Fin n → ℝ
  /-- the masses are finite and positive -/
  rate_pos : ∀ i, 0 < rate i
  /-- the potential between two particles over `ħ`, as a function of the distance vector -/
  between : Fin n → Fin n → V → ℝ
  /-- it is measurable -/
  measurable_between : ∀ i j, Measurable (between i j)
  /-- its strength, of any size -/
  strength : ℝ
  /-- it isn't negative -/
  strength_nonneg : 0 ≤ strength
  /-- the potential falls off at least like `1/r²` -/
  between_le : ∀ i j x, |between i j x| ≤ strength * near x
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.attracting`

**The conditions can be met**, for any masses and any strength: an attraction `-c/(1 + r²)`
between each two particles.

```lean
def PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.attracting.{u_2} {n : ℕ} {V : Type u_2}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  (rate : Fin n → ℝ) (h : ∀ (i : Fin n), 0 < rate i) {c : ℝ} (hc : 0 ≤ c) :
  PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles n V
```

Definition:

```lean
def attracting (rate : Fin n → ℝ) (h : ∀ i, 0 < rate i) {c : ℝ} (hc : 0 ≤ c) :
    Particles n V where
  rate := rate
  rate_pos := h
  between _ _ x := -(c * near x)
  measurable_between _ _ := (measurable_near.const_mul c).neg
  strength := c
  strength_nonneg := hc
  between_le _ _ x := by rw [abs_neg, abs_of_nonneg (mul_nonneg hc (near_pos x).le)]
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.Places`

All the positions, each divided by the square root of the particle's rate.

```lean
abbrev PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.Places.{u_3} (n : ℕ) (V : Type u_3) :
  Type u_3
```

Definition:

```lean
abbrev Places (n : ℕ) (V : Type*) : Type _ := PiLp 2 fun _ : Fin n => V
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.apart`

The vector from particle `j` to particle `i`.

```lean
def PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.apart.{u_2} {n : ℕ} {V : Type u_2}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  (P : PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles n V) (i j : Fin n)
  (y : PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.Places n V) : V
```

Definition:

```lean
def apart (i j : Fin n) (y : Places n V) : V := √(P.rate i) • y i - √(P.rate j) • y j
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.continuous_apart`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.continuous_apart.{u_2} {n : ℕ}
  {V : Type u_2} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  (P : PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles n V) (i j : Fin n) :
  Continuous (P.apart i j)
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.Pairs`

The pairs of particles, each once.

```lean
abbrev PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.Pairs (n : ℕ) : Type
```

Definition:

```lean
abbrev Pairs (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.potential`

The total potential: one term for each two particles.

```lean
def PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.potential.{u_2} {n : ℕ} {V : Type u_2}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  (P : PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles n V)
  (y : PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.Places n V) : ℝ
```

Definition:

```lean
def potential (y : Places n V) : ℝ :=
  ∑ p : Pairs n, P.between p.1.1 p.1.2 (P.apart p.1.1 p.1.2 y)
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.measurable_potential`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.measurable_potential.{u_2} {n : ℕ}
  {V : Type u_2} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  (P : PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles n V) : Measurable P.potential
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.bound`

A bound on the total potential.

```lean
def PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.bound.{u_2} {n : ℕ} {V : Type u_2}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  (P : PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles n V) : ℝ
```

Definition:

```lean
def bound : ℝ := ∑ _ : Pairs n, P.strength + 1
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.bound_pos`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.bound_pos.{u_2} {n : ℕ} {V : Type u_2}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  (P : PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles n V) : 0 < P.bound
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.potential_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.potential_le.{u_2} {n : ℕ} {V : Type u_2}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  (P : PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles n V)
  (y : PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.Places n V) :
  |P.potential y| ≤ P.bound
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.collision`

**The collision of the particles.**

```lean
def PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.collision.{u_2} {n : ℕ} {V : Type u_2}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (P : PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles n V) :
  PhyslibQuantumMechanics.Dynamics.Collision
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave
        (PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.Places n V))
```

Definition:

```lean
def collision : Collision (Wave (Places n V)) :=
  ManyParticles.collision P.measurable_potential P.bound_pos P.potential_le
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.force_ae`

**The force multiplies the wave by the sum of the potentials between each two particles.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.force_ae.{u_2} {n : ℕ} {V : Type u_2}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (P : PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles n V)
  (ψ :
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave
        (PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.Places n V))) :
  ↑↑(P.collision.force ψ) =ᵐ[MeasureTheory.volume] fun y =>
    ↑(∑ p,
          P.between (↑p).1 (↑p).2
            (√(P.rate (↑p).1) • y.ofLp (↑p).1 - √(P.rate (↑p).2) • y.ofLp (↑p).2)) *
      ↑↑ψ y
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.separating`

The direction in which two particles separate, for the unit vector `e`.

```lean
def PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.separating.{u_2} {n : ℕ} {V : Type u_2}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  (P : PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles n V) (e : V)
  (p : PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.Pairs n) :
  PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.Places n V
```

Definition:

```lean
def separating (e : V) (p : Pairs n) : Places n V :=
  WithLp.toLp 2 (Pi.single p.1.1 (√(P.rate p.1.1) • e)) -
    WithLp.toLp 2 (Pi.single p.1.2 (√(P.rate p.1.2) • e))
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.inner_separating`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.inner_separating.{u_2} {n : ℕ}
  {V : Type u_2} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  (P : PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles n V) (e : V)
  (p : PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.Pairs n)
  (y : PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.Places n V) :
  inner ℝ y (P.separating e p) = inner ℝ (P.apart (↑p).1 (↑p).2 y) e
```

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.separating_ne_zero`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.separating_ne_zero.{u_2} {n : ℕ}
  {V : Type u_2} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  (P : PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles n V) {e : V} (he : e ≠ 0)
  (p : PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.Pairs n) : P.separating e p ≠ 0
```

Hypotheses:

- `he : e ≠ 0`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.near_le_inv`

A point is nearer to a plane than to a point in it.

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.near_le_inv.{u_2} {V : Type u_2}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {e x : V} (he : ‖e‖ = 1) :
  PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x ≤ (1 + inner ℝ x e ^ 2)⁻¹
```

Hypotheses:

- `he : ‖e‖ = 1`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.potential_le_slabs`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.potential_le_slabs.{u_2} {n : ℕ}
  {V : Type u_2} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  (P : PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles n V) {e : V} (he : ‖e‖ = 1)
  (y : PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.Places n V) :
  |P.potential y| ≤
    P.strength * ∑ p, PhyslibQuantumMechanics.Dynamics.ManyParticles.slab (P.separating e p) y
```

Hypotheses:

- `he : ‖e‖ = 1`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.hasOutgoing`

Free waves of all the particles escape from all the forces.

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.hasOutgoing.{u_2} {n : ℕ} {V : Type u_2}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (P : PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles n V) [Nontrivial V] :
  P.collision.HasOutgoing
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.hasOutgoing_reverse`

The same backwards in time.

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.hasOutgoing_reverse.{u_2} {n : ℕ}
  {V : Type u_2} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  (P : PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles n V) [Nontrivial V] :
  P.collision.reverse.HasOutgoing
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.existsUnique_tendsto`

**Every free motion of all the particles is the end of exactly one collision**, for any number
of particles and forces of any strength.

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.existsUnique_tendsto.{u_2} {n : ℕ}
  {V : Type u_2} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  (P : PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles n V) [Nontrivial V]
  (φ :
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave
        (PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.Places n V))) :
  ∃! χ, P.collision.IsMotion χ ∧ Filter.Tendsto χ Filter.atTop (nhds φ)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.existsUnique_tendsto_atBot`

**And it is the beginning of exactly one.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.existsUnique_tendsto_atBot.{u_2} {n : ℕ}
  {V : Type u_2} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  (P : PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles n V) [Nontrivial V]
  (φ :
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave
        (PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.Places n V))) :
  ∃! χ, P.collision.IsMotion χ ∧ Filter.Tendsto χ Filter.atBot (nhds φ)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`

### `PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.exists_starts`

**The collisions keep all overlaps, and a collision that starts later ends later.** The map `W`
gives for each free motion at the end the state now.

```lean
theorem PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.exists_starts.{u_2} {n : ℕ} {V : Type u_2}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (P : PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles n V) [Nontrivial V] :
  ∃ W,
    (∀
        (φ :
          ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave
              (PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.Places n V))),
        Filter.Tendsto (P.collision.path (W φ)) Filter.atTop (nhds φ)) ∧
      ∀ (s : ℝ)
        (φ :
          ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave
              (PhyslibQuantumMechanics.Dynamics.ManyParticles.Particles.Places n V))),
        (P.collision.evolve s) (W φ) = W ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift s) φ)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`
