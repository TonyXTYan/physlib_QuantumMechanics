# Light cones for particles of spin ½

Module `PhyslibQuantumMechanics.QuantumFields.RelativisticSpinorCausality`, source [`PhyslibQuantumMechanics/QuantumFields/RelativisticSpinorCausality.lean`](../../../PhyslibQuantumMechanics/QuantumFields/RelativisticSpinorCausality.lean).

## Overview

A particle of spin ½ has several components, and Dirac's matrices give its energy. This file takes
the free field of such particles without a cut-off on the momenta. Each measurement has a weight `f`
with one value for each component, at a time `t`.

The field and its adjoint anticommute if light can't get from one weight to the other. A measurement
is made of pairs of fields, so two such measurements commute. As for spin 0 the reason is classical:
each component solves the Klein-Gordon equation, and the energy operator doesn't reach beyond the
place where a wave is. Both signs of the energy are needed, which stand for particles and
antiparticles.

## Key results

* `DiracMatrices` : a matrix for the energy whose square is `|p|² + m²`, in any dimension.
  `diracMatrices` is the usual choice in three dimensions, with four components.
* `inner_state` : the overlap of two one-particle states is that of `f` with the wave from `g`.
* `inner_state_eq_zero` : it vanishes if the weights are further apart than light travels.
* `anticommutator_spacelike` : then the field and the adjoint field anticommute.
* `spinor_spacelike_commute` : **then two measurements commute**, each made of an adjoint
  field and a field.
* `exists_modes_of_sign` : modes as these theorems need them exist, each with a definite sign of the
  energy.

## Hypotheses

Units have `ħ = c = 1`. The mass is positive, and space has any finite dimension for which the
matrices are given. The weights are Schwartz functions, and there is a gap `δ > 0` between them on
top of the distance that light travels. Measurements reach finitely many modes, as in
`RelativisticCausality`: any orthonormal modes whose span holds the states of all of them. The
field is free.

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices`

Dirac's matrices: the energy of a particle with momentum `v` is `velocity v + mass`, and its
square is `|v|² + m²`.

```lean
structure PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.{u_1, u_2} (V : Type u_1)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (S : Type u_2) [NormedAddCommGroup S]
  [InnerProductSpace ℂ S] (m : ℝ) : Type (max u_1 u_2)
```

Definition:

```lean
structure DiracMatrices where
  /-- the part that grows with the momentum -/
  velocity : V →L[ℝ] S →L[ℂ] S
  /-- the energy at rest -/
  mass : S →L[ℂ] S
  /-- the energy is a symmetric operator -/
  symm : ∀ v a b, ⟪(velocity v + mass) a, b⟫_ℂ = ⟪a, (velocity v + mass) b⟫_ℂ
  /-- its square is the square of the relativistic energy -/
  sq : ∀ v a, (velocity v + mass) ((velocity v + mass) a) = ((‖v‖ ^ 2 + m ^ 2 : ℝ) : ℂ) • a
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.energyAt`

The energy at the wave vector `ξ`.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.energyAt.{u_1, u_2} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {S : Type u_2} [NormedAddCommGroup S]
  [InnerProductSpace ℂ S] {m : ℝ}
  (D : PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices V S m) (ξ : V) : S →L[ℂ] S
```

Definition:

```lean
def energyAt (ξ : V) : S →L[ℂ] S := D.velocity ((2 * Real.pi) • ξ) + D.mass
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.dispersion_sq`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.dispersion_sq.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (m : ℝ) (ξ : V) :
  KleinGordon.dispersion (m ^ 2) ξ ^ 2 = ‖(2 * Real.pi) • ξ‖ ^ 2 + m ^ 2
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.energyAt_sq`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.energyAt_sq.{u_1, u_2}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {S : Type u_2}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] {m : ℝ}
  (D : PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices V S m) (ξ : V) (a : S) :
  (D.energyAt ξ) ((D.energyAt ξ) a) = ↑(KleinGordon.dispersion (m ^ 2) ξ ^ 2) • a
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.hamiltonian`

The energy as an operator on wave functions, `-i α·∇ + β m`.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.hamiltonian.{u_1, u_2}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : Type u_2} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {m : ℝ}
  (D : PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices V S m)
  (f : SchwartzMap V S) : SchwartzMap V S
```

Definition:

```lean
def hamiltonian (f : 𝓢(V, S)) : 𝓢(V, S) :=
  ∑ i, SchwartzMap.postcompCLM (𝕜 := ℂ) ((-Complex.I) • D.velocity (stdOrthonormalBasis ℝ V i))
    (∂_{stdOrthonormalBasis ℝ V i} f) + SchwartzMap.postcompCLM (𝕜 := ℂ) D.mass f
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.postcomp_apply`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.postcomp_apply.{u_1, u_2}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {S : Type u_2}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] (L : S →L[ℂ] S) (f : SchwartzMap V S) (x : V) :
  ((SchwartzMap.postcompCLM L) f) x = L (f x)
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.fourier_postcomp`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.fourier_postcomp.{u_1, u_2}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {S : Type u_2} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [CompleteSpace S] (L : S →L[ℂ] S) (f : SchwartzMap V S) (ξ : V) :
  (FourierTransform.fourier ((SchwartzMap.postcompCLM L) f)) ξ = L ((FourierTransform.fourier f) ξ)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[CompleteSpace S]`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.fourier_hamiltonian`

On waves the operator is multiplication by the energy.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.fourier_hamiltonian.{u_1, u_2}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {S : Type u_2} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [CompleteSpace S] {m : ℝ}
  (D : PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices V S m) (f : SchwartzMap V S)
  (ξ : V) :
  (FourierTransform.fourier (D.hamiltonian f)) ξ = (D.energyAt ξ) ((FourierTransform.fourier f) ξ)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[CompleteSpace S]`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.tsupport_hamiltonian`

The operator doesn't reach beyond the place where the wave function is.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.tsupport_hamiltonian.{u_1, u_2}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : Type u_2} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {m : ℝ}
  (D : PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices V S m) (f : SchwartzMap V S)
  {x : V} (hx : (D.hamiltonian f) x ≠ 0) : x ∈ tsupport ⇑f
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `hx : (D.hamiltonian f) x ≠ 0`

### One particle

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.fourier_cos`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.fourier_cos.{u_1, u_2}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {S : Type u_2} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [CompleteSpace S] {m : ℝ} (r : ℝ) (g : SchwartzMap V S) (ξ : V) :
  (FourierTransform.fourier ((KleinGordon.cosEvolution S r (m ^ 2)) g)) ξ =
    KleinGordon.cosMultiplier r (m ^ 2) ξ • (FourierTransform.fourier g) ξ
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[CompleteSpace S]`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.fourier_sine`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.fourier_sine.{u_1, u_2}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {S : Type u_2} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [CompleteSpace S] {m : ℝ} (r : ℝ) (g : SchwartzMap V S) (ξ : V) :
  (FourierTransform.fourier ((KleinGordon.sineEvolution S r (m ^ 2)) g)) ξ =
    KleinGordon.multiplier r (m ^ 2) ξ • (FourierTransform.fourier g) ξ
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[CompleteSpace S]`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.amplitude`

The amplitude at the wave vector `ξ` of the state `exp(i t H) f`.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.amplitude.{u_1, u_2} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {S : Type u_2} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {m : ℝ}
  (D : PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices V S m) (t : ℝ)
  (f : SchwartzMap V S) (ξ : V) : S
```

Definition:

```lean
def amplitude (t : ℝ) (f : 𝓢(V, S)) (ξ : V) : S :=
  cosMultiplier t (m ^ 2) ξ • 𝓕 f ξ + (Complex.I * multiplier t (m ^ 2) ξ) • 𝓕 (D.hamiltonian f) ξ
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.memLp_amplitude`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.memLp_amplitude.{u_1, u_2}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {S : Type u_2} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {m : ℝ} (D : PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices V S m) (t : ℝ)
  (f : SchwartzMap V S) : MeasureTheory.MemLp (D.amplitude t f) 2 MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.state`

The one-particle state `exp(i t H) f`, for a weight `f` at the time `t`.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.state.{u_1, u_2} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {S : Type u_2} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {m : ℝ}
  (D : PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices V S m) (t : ℝ)
  (f : SchwartzMap V S) : ↥(MeasureTheory.Lp S 2 MeasureTheory.volume)
```

Definition:

```lean
def state (t : ℝ) (f : 𝓢(V, S)) : Lp S 2 (volume : Measure V) := (D.memLp_amplitude t f).toLp
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.inner_energyAt`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.inner_energyAt.{u_1, u_2}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {S : Type u_2}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] {m : ℝ}
  (D : PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices V S m) (ξ : V) (a b : S) :
  inner ℂ ((D.energyAt ξ) a) b = inner ℂ a ((D.energyAt ξ) b)
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.inner_amplitude`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.inner_amplitude.{u_1, u_2}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {S : Type u_2} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [CompleteSpace S] {m : ℝ}
  (D : PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices V S m) (hm : 0 < m)
  (t s : ℝ) (f g : SchwartzMap V S) (ξ : V) :
  inner ℂ (D.amplitude t f ξ) (D.amplitude s g ξ) =
    inner ℂ ((FourierTransform.fourier f) ξ)
        ((FourierTransform.fourier ((KleinGordon.cosEvolution S (s - t) (m ^ 2)) g)) ξ) +
      Complex.I *
        inner ℂ ((FourierTransform.fourier f) ξ)
          ((FourierTransform.fourier
              ((KleinGordon.sineEvolution S (s - t) (m ^ 2)) (D.hamiltonian g)))
            ξ)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[CompleteSpace S]`
- `hm : 0 < m`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.integrable_inner_fourier`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.integrable_inner_fourier.{u_1, u_2}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {S : Type u_2} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  (f g : SchwartzMap V S) :
  MeasureTheory.Integrable
    (fun ξ => inner ℂ ((FourierTransform.fourier f) ξ) ((FourierTransform.fourier g) ξ))
    MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.inner_state`

The overlap of two states is the overlap of `f` with the wave that starts from `g`.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.inner_state.{u_1, u_2}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {S : Type u_2} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [CompleteSpace S] {m : ℝ}
  (D : PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices V S m) (hm : 0 < m)
  (t s : ℝ) (f g : SchwartzMap V S) :
  inner ℂ (D.state t f) (D.state s g) =
    (∫ (x : V), inner ℂ (f x) (((KleinGordon.cosEvolution S (s - t) (m ^ 2)) g) x)) +
      Complex.I *
        ∫ (x : V),
          inner ℂ (f x) (((KleinGordon.sineEvolution S (s - t) (m ^ 2)) (D.hamiltonian g)) x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[CompleteSpace S]`
- `hm : 0 < m`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.cosEvolution_eq_zero`

The time derivative of a wave that hasn't arrived is zero too.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.cosEvolution_eq_zero.{u_1, u_2}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {S : Type u_2} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [CompleteSpace S] {m : ℝ} (g : SchwartzMap V S) (x : V) {r «δ» : ℝ} (hr : 0 ≤ r) (hδ : 0 < «δ»)
  (hg : ∀ (y : V), g y ≠ 0 → r + «δ» ≤ ‖y - x‖) : ((KleinGordon.cosEvolution S r (m ^ 2)) g) x = 0
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[CompleteSpace S]`
- `hr : 0 ≤ r`
- `hδ : 0 < «δ»`
- `hg : ∀ (y : V), g y ≠ 0 → r + «δ» ≤ ‖y - x‖`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.inner_state_eq_zero`

**No overlap outside the light cones.**

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.inner_state_eq_zero.{u_1, u_2}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {S : Type u_2} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [CompleteSpace S] {m : ℝ}
  (D : PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices V S m) (hm : 0 < m)
  {t s «δ» : ℝ} (hδ : 0 < «δ») {f g : SchwartzMap V S}
  (h : ∀ (x y : V), f x ≠ 0 → g y ≠ 0 → |s - t| + «δ» ≤ ‖x - y‖) :
  inner ℂ (D.state t f) (D.state s g) = 0
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[CompleteSpace S]`
- `hm : 0 < m`
- `hδ : 0 < «δ»`
- `h : ∀ (x y : V), f x ≠ 0 → g y ≠ 0 → |s - t| + «δ» ≤ ‖x - y‖`

### The field

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.coefficient`

The coefficients of the field with the weight `a.1` at the time `a.2`, on the modes `b`.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.coefficient.{u_1, u_2, u_3}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {S : Type u_2} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {m : ℝ} (D : PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices V S m)
  {F : Type u_3} (b : F → ↥(MeasureTheory.Lp S 2 MeasureTheory.volume)) (n : F)
  (a : SchwartzMap V S × ℝ) : ℂ
```

Definition:

```lean
def coefficient (b : F → Lp S 2 (volume : Measure V)) (n : F) (a : 𝓢(V, S) × ℝ) : ℂ :=
  ⟪D.state a.2 a.1, b n⟫_ℂ
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.twoPoint_coefficient`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.twoPoint_coefficient.{u_1, u_2,
    u_3}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {S : Type u_2} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {m : ℝ} (D : PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices V S m)
  {F : Type u_3} [Fintype F] {b : F → ↥(MeasureTheory.Lp S 2 MeasureTheory.volume)}
  (hb : Orthonormal ℂ b) {a : SchwartzMap V S × ℝ}
  (ha : D.state a.2 a.1 ∈ Submodule.span ℂ (Set.range b)) (c : SchwartzMap V S × ℝ) :
  PhyslibQuantumMechanics.QuantumFields.Relativistic.twoPoint (D.coefficient b) a c =
    inner ℂ (D.state a.2 a.1) (D.state c.2 c.1)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hb : Orthonormal ℂ b`
- `ha : D.state a.2 a.1 ∈ Submodule.span ℂ (Set.range b)`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.anticommutator_spacelike`

**The field and its adjoint anticommute outside each other's light cones.**

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.anticommutator_spacelike.{u_1, u_2,
    u_3, u_4}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {S : Type u_2} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [CompleteSpace S] {m : ℝ}
  (D : PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices V S m) {F : Type u_3}
  {E : Type u_4} [DecidableEq F] [Fintype F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E) (P : F → Prop) [DecidablePred P]
  (hm : 0 < m) {b : F → ↥(MeasureTheory.Lp S 2 MeasureTheory.volume)} (hb : Orthonormal ℂ b)
  {t s «δ» : ℝ} (hδ : 0 < «δ») {f g : SchwartzMap V S}
  (h : ∀ (x y : V), f x ≠ 0 → g y ≠ 0 → |s - t| + «δ» ≤ ‖x - y‖)
  (hf : D.state t f ∈ Submodule.span ℂ (Set.range b)) :
  PhyslibQuantumMechanics.QuantumFields.Relativistic.spinor M P (D.coefficient b) (f, t) *
        PhyslibQuantumMechanics.QuantumFields.Relativistic.spinorAdj M P (D.coefficient b) (g, s) +
      PhyslibQuantumMechanics.QuantumFields.Relativistic.spinorAdj M P (D.coefficient b) (g, s) *
        PhyslibQuantumMechanics.QuantumFields.Relativistic.spinor M P (D.coefficient b) (f, t) =
    0
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[CompleteSpace S]`
- `hm : 0 < m`
- `hb : Orthonormal ℂ b`
- `hδ : 0 < «δ»`
- `h : ∀ (x y : V), f x ≠ 0 → g y ≠ 0 → |s - t| + «δ» ≤ ‖x - y‖`
- `hf : D.state t f ∈ Submodule.span ℂ (Set.range b)`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.spinor_spacelike_commute`

**Measurements of spin ½ that light can't connect commute.**

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.spinor_spacelike_commute.{u_1, u_2,
    u_3, u_4}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {S : Type u_2} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [CompleteSpace S] {m : ℝ}
  (D : PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices V S m) {F : Type u_3}
  {E : Type u_4} [DecidableEq F] [Fintype F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E) (P : F → Prop) [DecidablePred P]
  (hm : 0 < m) {b : F → ↥(MeasureTheory.Lp S 2 MeasureTheory.volume)} (hb : Orthonormal ℂ b)
  {t s «δ» : ℝ} (hδ : 0 < «δ») {f f' g g' : SchwartzMap V S}
  (h : ∀ (x y : V), f x ≠ 0 ∨ f' x ≠ 0 → g y ≠ 0 ∨ g' y ≠ 0 → |s - t| + «δ» ≤ ‖x - y‖)
  (hf :
    ∀ u ∈ [D.state t f, D.state t f', D.state s g, D.state s g'],
      u ∈ Submodule.span ℂ (Set.range b)) :
  Commute
    (PhyslibQuantumMechanics.QuantumFields.Relativistic.spinorAdj M P (D.coefficient b) (f, t) *
      PhyslibQuantumMechanics.QuantumFields.Relativistic.spinor M P (D.coefficient b) (f', t))
    (PhyslibQuantumMechanics.QuantumFields.Relativistic.spinorAdj M P (D.coefficient b) (g, s) *
      PhyslibQuantumMechanics.QuantumFields.Relativistic.spinor M P (D.coefficient b) (g', s))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[CompleteSpace S]`
- `hm : 0 < m`
- `hb : Orthonormal ℂ b`
- `hδ : 0 < «δ»`
- `h : ∀ (x y : V), f x ≠ 0 ∨ f' x ≠ 0 → g y ≠ 0 ∨ g' y ≠ 0 → |s - t| + «δ» ≤ ‖x - y‖`
- `hf : ∀ u ∈ [D.state t f, D.state t f', D.state s g, D.state s g'], u ∈ Submodule.span ℂ (Set.range b)`

### Modes of definite energy

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.HasSign`

A state of positive (`σ = 1`) or negative (`σ = -1`) energy.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.HasSign.{u_1, u_2} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {S : Type u_2} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {m : ℝ}
  (D : PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices V S m) (σ : ℝ)
  (u : ↥(MeasureTheory.Lp S 2 MeasureTheory.volume)) : Prop
```

Definition:

```lean
def HasSign (σ : ℝ) (u : Lp S 2 (volume : Measure V)) : Prop :=
  ∀ᵐ ξ, D.energyAt ξ (u ξ) = ((σ * dispersion (m ^ 2) ξ : ℝ) : ℂ) • u ξ
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.signSpace`

The states with a given sign of the energy.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.signSpace.{u_1, u_2} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {S : Type u_2} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {m : ℝ}
  (D : PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices V S m) (σ : ℝ) :
  Submodule ℂ ↥(MeasureTheory.Lp S 2 MeasureTheory.volume)
```

Definition:

```lean
def signSpace (σ : ℝ) : Submodule ℂ (Lp S 2 (volume : Measure V)) where
  carrier := {u | D.HasSign σ u}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero S 2 (volume : Measure V)] with ξ h
    simp only [h, Pi.zero_apply, map_zero, smul_zero]
  add_mem' {u v} hu hv := by
    filter_upwards [hu, hv, Lp.coeFn_add u v] with ξ h1 h2 h3
    rw [h3, Pi.add_apply, map_add, h1, h2, smul_add]
  smul_mem' c u hu := by
    filter_upwards [hu, Lp.coeFn_smul c u] with ξ h1 h2
    rw [h2, Pi.smul_apply, map_smul, h1, smul_comm]
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.inner_signs`

States of opposite sign are orthogonal.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.inner_signs.{u_1, u_2}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {S : Type u_2} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {m : ℝ} (D : PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices V S m) (hm : 0 < m)
  {u v : ↥(MeasureTheory.Lp S 2 MeasureTheory.volume)} (hu : D.HasSign 1 u)
  (hv : D.HasSign (-1) v) : inner ℂ u v = 0
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hm : 0 < m`
- `hu : D.HasSign 1 u`
- `hv : D.HasSign (-1) v`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.half`

The part of a state with the sign `σ`.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.half.{u_1, u_2} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {S : Type u_2} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {m : ℝ}
  (D : PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices V S m) (σ t : ℝ)
  (f : SchwartzMap V S) (ξ : V) : S
```

Definition:

```lean
def half (σ t : ℝ) (f : 𝓢(V, S)) (ξ : V) : S :=
  (2⁻¹ : ℂ) • (D.amplitude t f ξ +
    ((σ * (dispersion (m ^ 2) ξ)⁻¹ : ℝ) : ℂ) • D.amplitude t (D.hamiltonian f) ξ)
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.amplitude_hamiltonian`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.amplitude_hamiltonian.{u_1, u_2}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {S : Type u_2} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [CompleteSpace S] {m : ℝ}
  (D : PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices V S m) (t : ℝ)
  (f : SchwartzMap V S) (ξ : V) :
  D.amplitude t (D.hamiltonian f) ξ = (D.energyAt ξ) (D.amplitude t f ξ)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[CompleteSpace S]`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.memLp_half`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.memLp_half.{u_1, u_2}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {S : Type u_2} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {m : ℝ} (D : PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices V S m) (hm : 0 < m)
  (σ t : ℝ) (f : SchwartzMap V S) : MeasureTheory.MemLp (D.half σ t f) 2 MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hm : 0 < m`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.half_mem`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.half_mem.{u_1, u_2} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {S : Type u_2} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]
  {m : ℝ} (D : PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices V S m) (hm : 0 < m)
  {σ : ℝ} (hσ : σ ^ 2 = 1) (t : ℝ) (f : SchwartzMap V S) :
  MeasureTheory.MemLp.toLp (D.half σ t f) ⋯ ∈ D.signSpace σ
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[CompleteSpace S]`
- `hm : 0 < m`
- `hσ : σ ^ 2 = 1`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.halves_add`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.halves_add.{u_1, u_2}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {S : Type u_2} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [CompleteSpace S] {m : ℝ}
  (D : PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices V S m) (hm : 0 < m) (t : ℝ)
  (f : SchwartzMap V S) :
  MeasureTheory.MemLp.toLp (D.half 1 t f) ⋯ + MeasureTheory.MemLp.toLp (D.half (-1) t f) ⋯ =
    D.state t f
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[CompleteSpace S]`
- `hm : 0 < m`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.exists_modes_of_sign`

**Modes as the theorems above need them exist**, each with a definite sign of the energy, for
every finite set of measurements. A field that removes the particles of positive energy and adds
antiparticles for the others is then `spinor M (fun n => n.isLeft)`.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices.exists_modes_of_sign.{u_1, u_2}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {S : Type u_2} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [CompleteSpace S] {m : ℝ}
  (D : PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices V S m) (hm : 0 < m)
  (A : Finset (SchwartzMap V S × ℝ)) :
  ∃ n k b,
    Orthonormal ℂ b ∧
      (∀ a ∈ A, D.state a.2 a.1 ∈ Submodule.span ℂ (Set.range b)) ∧
        (∀ (i : Fin n), D.HasSign 1 (b (Sum.inl i))) ∧ ∀ (i : Fin k), D.HasSign (-1) (b (Sum.inr i))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[CompleteSpace S]`
- `hm : 0 < m`

### Dirac's matrices in space

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.velocityMatrix`

The part of Dirac's matrix that is linear in the momentum, for four components.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.velocityMatrix (v : EuclideanSpace ℝ (Fin 3)) :
  Matrix (Fin 4) (Fin 4) ℂ
```

Definition:

```lean
def velocityMatrix (v : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(v 2 : ℂ), v 0 - Complex.I * v 1, 0, 0;
    v 0 + Complex.I * v 1, -v 2, 0, 0;
    0, 0, -v 2, -(v 0 - Complex.I * v 1);
    0, 0, -(v 0 + Complex.I * v 1), v 2]
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.massMatrix`

The part at rest.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.massMatrix (m : ℝ) : Matrix (Fin 4) (Fin 4) ℂ
```

Definition:

```lean
def massMatrix (m : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, (m : ℂ), 0; 0, 0, 0, (m : ℂ); (m : ℂ), 0, 0, 0; 0, (m : ℂ), 0, 0]
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.diracMatrix_isHermitian`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.diracMatrix_isHermitian (m : ℝ)
  (v : EuclideanSpace ℝ (Fin 3)) :
  (PhyslibQuantumMechanics.QuantumFields.Relativistic.velocityMatrix v +
      PhyslibQuantumMechanics.QuantumFields.Relativistic.massMatrix m).IsHermitian
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.diracMatrix_sq`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.diracMatrix_sq (m : ℝ)
  (v : EuclideanSpace ℝ (Fin 3)) :
  (PhyslibQuantumMechanics.QuantumFields.Relativistic.velocityMatrix v +
        PhyslibQuantumMechanics.QuantumFields.Relativistic.massMatrix m) *
      (PhyslibQuantumMechanics.QuantumFields.Relativistic.velocityMatrix v +
        PhyslibQuantumMechanics.QuantumFields.Relativistic.massMatrix m) =
    ↑(‖v‖ ^ 2 + m ^ 2) • 1
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.diracMatrices`

**Dirac's matrices for three dimensions of space**, so `DiracMatrices` isn't empty.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.diracMatrices (m : ℝ) :
  PhyslibQuantumMechanics.QuantumFields.Relativistic.DiracMatrices (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℂ (Fin 4)) m
```

Definition:

```lean
def diracMatrices (m : ℝ) :
    DiracMatrices (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℂ (Fin 4)) m where
  velocity := LinearMap.toContinuousLinearMap
    { toFun v := Matrix.toEuclideanCLM (𝕜 := ℂ) (velocityMatrix v)
      map_add' v w := by
        rw [← map_add]
        congr 1
        ext i j
        fin_cases i <;> fin_cases j <;> simp [velocityMatrix] <;> ring
      map_smul' r v := by
        rw [RingHom.id_apply, ← Complex.coe_smul, ← map_smul]
        congr 1
        ext i j
        fin_cases i <;> fin_cases j <;> simp [velocityMatrix] <;> ring }
  mass := Matrix.toEuclideanCLM (𝕜 := ℂ) (massMatrix m)
  symm v a b := by
    change ⟪(Matrix.toEuclideanCLM (𝕜 := ℂ) (velocityMatrix v) +
      Matrix.toEuclideanCLM (𝕜 := ℂ) (massMatrix m)) a, b⟫_ℂ = ⟪a,
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (velocityMatrix v) +
      Matrix.toEuclideanCLM (𝕜 := ℂ) (massMatrix m)) b⟫_ℂ
    rw [← map_add, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, Matrix.star_eq_conjTranspose, (diracMatrix_isHermitian m v).eq]
  sq v a := by
    change (Matrix.toEuclideanCLM (𝕜 := ℂ) (velocityMatrix v) +
      Matrix.toEuclideanCLM (𝕜 := ℂ) (massMatrix m))
      ((Matrix.toEuclideanCLM (𝕜 := ℂ) (velocityMatrix v) +
      Matrix.toEuclideanCLM (𝕜 := ℂ) (massMatrix m)) a) = _
    rw [← map_add, ← mul_apply_eq_comp, ← map_mul, diracMatrix_sq, map_smul, map_one]
    rfl
```
