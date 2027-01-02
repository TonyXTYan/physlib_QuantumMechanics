# Non-relativistic fields aren't local

Module `PhyslibQuantumMechanics.QuantumFields.Spreading`, source [`PhyslibQuantumMechanics/QuantumFields/Spreading.lean`](../../../PhyslibQuantumMechanics/QuantumFields/Spreading.lean).

## Overview

A Newtonian particle has no largest speed. A free one that starts at a point has the same chance to
be found anywhere a moment later. This file proves that the amplitude has the same size at every
distance, and that fields of such particles at different times don't anticommute, however far apart
they are. Relativistic fields do, outside each other's light cones: see `RelativisticCausality` and
`RelativisticSpinorCausality`.

## Key results

* `evolve_eq` : the wave after some time is the starting wave times the kernel, summed over places.
* `norm_kernel` : **the size of the kernel is `(π/|θ|)^{d/2}` at every distance.** With
  `θ = 2π²ħt/m` this is `(m / 2πħ|t|)^{d/2}`.
* `not_local` : two weights as far apart and as small as one likes have an overlap.
* `fermion_not_local` : **then the field and its adjoint don't anticommute.**

## Hypotheses

The particle is free and space has any finite dimension. The times differ, so `θ ≠ 0`. The weights
are Schwartz functions, and the modes are any Hilbert basis of the square-integrable functions.

### `PhyslibQuantumMechanics.QuantumFields.Spreading.evolve`

The wave at the place `x`, if each wave vector `ξ` gets the factor `exp(-b|ξ|²)`. For a free
particle of mass `m` and the time `t` this is `b = iθ` with `θ = 2π²ħt/m`.

```lean
def PhyslibQuantumMechanics.QuantumFields.Spreading.evolve.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (b : ℂ)
  (g : SchwartzMap V ℂ) (x : V) : ℂ
```

Definition:

```lean
def evolve (b : ℂ) (g : 𝓢(V, ℂ)) (x : V) : ℂ :=
  ∫ ξ, cexp (-b * ‖ξ‖ ^ 2 + 2 * Real.pi * I * ⟪x, ξ⟫_ℝ) * 𝓕 g ξ
```

### `PhyslibQuantumMechanics.QuantumFields.Spreading.kernel`

The amplitude to get from one place to another, as a function of the way between them.

```lean
def PhyslibQuantumMechanics.QuantumFields.Spreading.kernel.{u_2} (V : Type u_2) [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (b : ℂ) (r : V) : ℂ
```

Definition:

```lean
def kernel (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (b : ℂ) (r : V) : ℂ :=
  (Real.pi / b) ^ (Module.finrank ℝ V / 2 : ℂ) * cexp (-Real.pi ^ 2 * ‖r‖ ^ 2 / b)
```

### `PhyslibQuantumMechanics.QuantumFields.Spreading.continuous_kernel`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Spreading.continuous_kernel.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (b : ℂ) :
  Continuous (PhyslibQuantumMechanics.QuantumFields.Spreading.kernel V b)
```

### `PhyslibQuantumMechanics.QuantumFields.Spreading.continuous_wave`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Spreading.continuous_wave.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (b : ℂ) (x : V) :
  Continuous fun ξ => Complex.exp (-b * ↑‖ξ‖ ^ 2 + 2 * ↑Real.pi * Complex.I * ↑(inner ℝ x ξ))
```

### `PhyslibQuantumMechanics.QuantumFields.Spreading.integral_mul_fourier`

The Fourier transform moves from one factor to the other.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Spreading.integral_mul_fourier.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {w : V → ℂ} (hw : MeasureTheory.Integrable w MeasureTheory.volume)
  (g : SchwartzMap V ℂ) :
  ∫ (ξ : V), w ξ * (FourierTransform.fourier g) ξ = ∫ (y : V), FourierTransform.fourier w y * g y
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hw : MeasureTheory.Integrable w MeasureTheory.volume`

### `PhyslibQuantumMechanics.QuantumFields.Spreading.evolve_eq_of_re_pos`

With some damping the kernel is a Gaussian.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Spreading.evolve_eq_of_re_pos.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {b : ℂ} (hb : 0 < b.re) (g : SchwartzMap V ℂ) (x : V) :
  PhyslibQuantumMechanics.QuantumFields.Spreading.evolve b g x =
    ∫ (y : V), PhyslibQuantumMechanics.QuantumFields.Spreading.kernel V b (x - y) * g y
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hb : 0 < b.re`

### `PhyslibQuantumMechanics.QuantumFields.Spreading.ne_zero_of_real`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Spreading.ne_zero_of_real {θ : ℝ} (hθ : θ ≠ 0) :
  Complex.I * ↑θ ≠ 0
```

Hypotheses:

- `hθ : θ ≠ 0`

### `PhyslibQuantumMechanics.QuantumFields.Spreading.tendsto_damping`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Spreading.tendsto_damping (θ : ℝ) :
  Filter.Tendsto (fun ε => ↑ε + Complex.I * ↑θ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Complex.I * ↑θ))
```

### `PhyslibQuantumMechanics.QuantumFields.Spreading.re_damping`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Spreading.re_damping (θ ε : ℝ) : (↑ε + Complex.I * ↑θ).re = ε
```

### `PhyslibQuantumMechanics.QuantumFields.Spreading.tendsto_factor`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Spreading.tendsto_factor {θ : ℝ} (hθ : θ ≠ 0) (d : ℂ) :
  Filter.Tendsto (fun ε => (↑Real.pi / (↑ε + Complex.I * ↑θ)) ^ d) (nhdsWithin 0 (Set.Ioi 0))
    (nhds ((↑Real.pi / (Complex.I * ↑θ)) ^ d))
```

Hypotheses:

- `hθ : θ ≠ 0`

### `PhyslibQuantumMechanics.QuantumFields.Spreading.tendsto_kernel`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Spreading.tendsto_kernel.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {θ : ℝ} (hθ : θ ≠ 0) (r : V) :
  Filter.Tendsto
    (fun ε => PhyslibQuantumMechanics.QuantumFields.Spreading.kernel V (↑ε + Complex.I * ↑θ) r)
    (nhdsWithin 0 (Set.Ioi 0))
    (nhds (PhyslibQuantumMechanics.QuantumFields.Spreading.kernel V (Complex.I * ↑θ) r))
```

Hypotheses:

- `hθ : θ ≠ 0`

### `PhyslibQuantumMechanics.QuantumFields.Spreading.norm_kernel_le`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Spreading.norm_kernel_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {b : ℂ} (hb : 0 < b.re) (r : V) :
  ‖PhyslibQuantumMechanics.QuantumFields.Spreading.kernel V b r‖ ≤
    ‖(↑Real.pi / b) ^ (↑(Module.finrank ℝ V) / 2)‖
```

Hypotheses:

- `hb : 0 < b.re`

### `PhyslibQuantumMechanics.QuantumFields.Spreading.norm_wave_le`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Spreading.norm_wave_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {b : ℂ} (hb : 0 < b.re) (x ξ : V) :
  ‖Complex.exp (-b * ↑‖ξ‖ ^ 2 + 2 * ↑Real.pi * Complex.I * ↑(inner ℝ x ξ))‖ ≤ 1
```

Hypotheses:

- `hb : 0 < b.re`

### `PhyslibQuantumMechanics.QuantumFields.Spreading.evolve_eq`

**The kernel of a free particle.**

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Spreading.evolve_eq.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {θ : ℝ} (hθ : θ ≠ 0) (g : SchwartzMap V ℂ) (x : V) :
  PhyslibQuantumMechanics.QuantumFields.Spreading.evolve (Complex.I * ↑θ) g x =
    ∫ (y : V),
      PhyslibQuantumMechanics.QuantumFields.Spreading.kernel V (Complex.I * ↑θ) (x - y) * g y
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hθ : θ ≠ 0`

### `PhyslibQuantumMechanics.QuantumFields.Spreading.norm_kernel`

**The amplitude has the same size at every distance**, `(π/|θ|)^{d/2}`.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Spreading.norm_kernel.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {θ : ℝ} (hθ : θ ≠ 0) (r : V) :
  ‖PhyslibQuantumMechanics.QuantumFields.Spreading.kernel V (Complex.I * ↑θ) r‖ =
    (Real.pi / |θ|) ^ (↑(Module.finrank ℝ V) / 2)
```

Hypotheses:

- `hθ : θ ≠ 0`

### `PhyslibQuantumMechanics.QuantumFields.Spreading.exists_weight`

A smooth weight that is positive near `x₀` and zero further away than `r`.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Spreading.exists_weight.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (x₀ : V) {r : ℝ} (hr : 0 < r) :
  ∃ f h,
    (∀ (x : V), f x = ↑(h x)) ∧
      (∀ (x : V), 0 ≤ h x) ∧
        (∀ (x : V), h x ≠ 0 → ‖x - x₀‖ < r) ∧
          MeasureTheory.Integrable h MeasureTheory.volume ∧ 0 < ∫ (x : V), h x
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hr : 0 < r`

### `PhyslibQuantumMechanics.QuantumFields.Spreading.not_local`

**Non-relativistic fields aren't local.** However far apart two places are, and however small
the surroundings in which two measurements are made, some pair of weights has an overlap.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Spreading.not_local.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {θ : ℝ} (hθ : θ ≠ 0) (x₀ y₀ : V) {η : ℝ} (hη : 0 < η) :
  ∃ f g,
    (∀ (x : V), f x ≠ 0 → ‖x - x₀‖ < η) ∧
      (∀ (y : V), g y ≠ 0 → ‖y - y₀‖ < η) ∧
        ∫ (x : V),
            (starRingEnd ℂ) (f x) *
              PhyslibQuantumMechanics.QuantumFields.Spreading.evolve (Complex.I * ↑θ) g x ≠
          0
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hθ : θ ≠ 0`
- `hη : 0 < η`

### The field

### `PhyslibQuantumMechanics.QuantumFields.Spreading.memLp_phase`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Spreading.memLp_phase.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (θ : ℝ) (f : SchwartzMap V ℂ) :
  MeasureTheory.MemLp
    (fun ξ => Complex.exp (↑(θ * ‖ξ‖ ^ 2) * Complex.I) * (FourierTransform.fourier f) ξ) 2
    MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.QuantumFields.Spreading.state`

The one-particle state, as a function of the wave vector, that a measurement with the weight `f`
makes at the time to which `θ` belongs.

```lean
def PhyslibQuantumMechanics.QuantumFields.Spreading.state.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (θ : ℝ)
  (f : SchwartzMap V ℂ) : ↥(MeasureTheory.Lp ℂ 2 MeasureTheory.volume)
```

Definition:

```lean
def state (θ : ℝ) (f : 𝓢(V, ℂ)) : Lp ℂ 2 (volume : Measure V) := (memLp_phase θ f).toLp
```

### `PhyslibQuantumMechanics.QuantumFields.Spreading.inner_state`

The overlap of two such states is the overlap of `f` with the wave that starts from `g`.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Spreading.inner_state.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (θ : ℝ) (f g : SchwartzMap V ℂ) :
  inner ℂ (PhyslibQuantumMechanics.QuantumFields.Spreading.state θ f)
      (PhyslibQuantumMechanics.QuantumFields.Spreading.state 0 g) =
    ∫ (x : V),
      (starRingEnd ℂ) (f x) *
        PhyslibQuantumMechanics.QuantumFields.Spreading.evolve (Complex.I * ↑θ) g x
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.QuantumFields.Spreading.fermion_not_local`

**The fermion field isn't local.** For some two measurements, made as far apart as one likes and
in surroundings as small as one likes, the field and its adjoint don't anticommute at different
times.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Spreading.fermion_not_local.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {E : Type u_3} [DecidableEq B] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [Nontrivial E]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes B E)
  (h : ∀ (x : E), {n | (M.ann n) x ≠ 0}.Finite)
  (b : HilbertBasis B ℂ ↥(MeasureTheory.Lp ℂ 2 MeasureTheory.volume)) {θ : ℝ} (hθ : θ ≠ 0)
  (x₀ y₀ : V) {η : ℝ} (hη : 0 < η) :
  ∃ f g,
    (∀ (x : V), f x ≠ 0 → ‖x - x₀‖ < η) ∧
      (∀ (y : V), g y ≠ 0 → ‖y - y₀‖ < η) ∧
        PhyslibQuantumMechanics.QuantumFields.FermionField.ann M h b
                (PhyslibQuantumMechanics.QuantumFields.Spreading.state θ f) *
              PhyslibQuantumMechanics.QuantumFields.FermionField.cre M h b
                (PhyslibQuantumMechanics.QuantumFields.Spreading.state 0 g) +
            PhyslibQuantumMechanics.QuantumFields.FermionField.cre M h b
                (PhyslibQuantumMechanics.QuantumFields.Spreading.state 0 g) *
              PhyslibQuantumMechanics.QuantumFields.FermionField.ann M h b
                (PhyslibQuantumMechanics.QuantumFields.Spreading.state θ f) ≠
          0
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial E]`
- `h : ∀ (x : E), {n | (M.ann n) x ≠ 0}.Finite`
- `hθ : θ ≠ 0`
- `hη : 0 < η`
