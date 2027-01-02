# The kinetic energy of a free wave

Module `PhyslibQuantumMechanics.Dynamics.KineticEnergy`, source [`PhyslibQuantumMechanics/Dynamics/KineticEnergy.lean`](../../../PhyslibQuantumMechanics/Dynamics/KineticEnergy.lean).

## Overview

The kinetic energy is unbounded, so it belongs only to some waves. This file says to which, and it
shows that they move as Schrödinger's equation says. There is a basis of such waves, which is what a
field theory needs for its modes.

## Key results

* `IsKinetic τ f g` : the wave `g` is the kinetic energy of `f`, over `ħ`.
* `IsKinetic.hasDerivAt` : **Schrödinger's equation for a free wave.**
* `exists_kinetic_basis` : **a basis of waves that all have a kinetic energy**, for every mass.

## Hypotheses

The rate `τ = 2π²ħ/m` of a particle of the mass `m` is not zero in `IsKinetic.hasDerivAt`, and any
number in `exists_kinetic_basis`.

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.phases_eq_turn`

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.phases_eq_turn.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (θ : ℝ) :
  PhyslibQuantumMechanics.Dynamics.FreeWaves.phases θ =
    PhyslibQuantumMechanics.Dynamics.PairMotion.turn ⋯ θ
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.hasDerivAt_phases`

The wave vectors of a wave with a finite kinetic energy change at a rate.

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.hasDerivAt_phases.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {f g : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (h : ↑↑g =ᵐ[MeasureTheory.volume] fun ξ => ↑‖ξ‖ ^ 2 * ↑↑f ξ) (θ : ℝ) :
  HasDerivAt (fun θ => (PhyslibQuantumMechanics.Dynamics.FreeWaves.phases θ) f)
    (-Complex.I • (PhyslibQuantumMechanics.Dynamics.FreeWaves.phases θ) g) θ
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `h : ↑↑g =ᵐ[MeasureTheory.volume] fun ξ => ↑‖ξ‖ ^ 2 * ↑↑f ξ`

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic`

The wave `g` is the kinetic energy of the wave `f`, over `ħ`, for a particle whose wave vectors
turn with the rate `τ`. For the mass `m` this is `τ = 2π²ħ/m`.

```lean
def PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (τ : ℝ)
  (f g : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) : Prop
```

Definition:

```lean
def IsKinetic (τ : ℝ) (f g : Wave V) : Prop :=
  (𝓕 g : Wave V) =ᵐ[volume] fun ξ => ((τ * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (𝓕 f : Wave V) ξ
```

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic.hasDerivAt`

**Schrödinger's equation for a free wave.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic.hasDerivAt.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {τ : ℝ} (hτ : τ ≠ 0) {f g : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (h : PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ f g) (t : ℝ) :
  HasDerivAt (fun t => (PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (τ * t)) f)
    (-Complex.I • (PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (τ * t)) g) t
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hτ : τ ≠ 0`
- `h : PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ f g`

### Modes with a kinetic energy

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic.smul`

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic.smul.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {τ : ℝ} {f g : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (h : PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ f g) (c : ℂ) :
  PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ (c • f) (c • g)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `h : PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ f g`

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic.add`

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic.add.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {τ : ℝ}
  {f f' g g' : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (h : PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ f g)
  (h' : PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ f' g') :
  PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ (f + f') (g + g')
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `h : PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ f g`
- `h' : PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ f' g'`

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic.rate`

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic.rate.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {τ : ℝ} {f g : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (h : PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic 1 f g) :
  PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ f (↑τ • g)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `h : PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic 1 f g`

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.isKinetic_smooth`

Smooth waves have a kinetic energy.

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.isKinetic_smooth.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (f : SchwartzMap V ℂ) :
  ∃ g, PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic 1 (f.toLp 2 MeasureTheory.volume) g
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.kinetic`

The waves with a finite kinetic energy.

```lean
def PhyslibQuantumMechanics.Dynamics.FreeWaves.kinetic.{u_1} (V : Type u_1) [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
  Submodule ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Definition:

```lean
def kinetic : Submodule ℂ (Wave V) where
  carrier := {f | ∃ g, IsKinetic 1 f g}
  add_mem' := fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g + g', h.add h'⟩
  zero_mem' := ⟨0, by simpa using (isKinetic_smooth (0 : 𝓢(V, ℂ))).choose_spec.smul 0⟩
  smul_mem' := fun c _ ⟨g, h⟩ => ⟨c • g, h.smul c⟩
```

### `PhyslibQuantumMechanics.Dynamics.FreeWaves.exists_kinetic_basis`

**There is a basis of waves that all have a kinetic energy.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.FreeWaves.exists_kinetic_basis.{u_1} (V : Type u_1)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] :
  ∃ N u, ∀ (τ : ℝ) (n : ↑N), ∃ g, PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ (u n) g
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
