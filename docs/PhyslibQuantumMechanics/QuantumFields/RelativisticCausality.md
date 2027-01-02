# Measurements outside each other's light cones don't disturb each other

Module `PhyslibQuantumMechanics.QuantumFields.RelativisticCausality`, source [`PhyslibQuantumMechanics/QuantumFields/RelativisticCausality.lean`](../../../PhyslibQuantumMechanics/QuantumFields/RelativisticCausality.lean).

## Overview

A measurement has a size, so a field is measured with a weight `f`, a real function of the place, at
a time `t`. This file takes the free relativistic field of spin 0 without a cut-off on the momenta.
It shows that two such measurements commute if light can't get from one to the other.

The reason is classical. The commutator of the two measurements is the overlap of `f` with the wave
that starts from `g`. That wave solves the Klein-Gordon equation, and Physlib proves that it is no
faster than light.

## Key results

* `oneParticle` : the one-particle state that the measurement with weight `f` at the time `t` makes.
* `inner_sub_inner` : `⟪f,t | g,s⟫ - ⟪g,s | f,t⟫ = i ∫ f̄ S_{s-t} g`, where `S` is the evolution of
  the classical Klein-Gordon equation from an initial velocity.
* `inner_comm_of_spacelike` : the left side vanishes if the weights are further apart than light
  travels in the time `|s - t|`.
* `spacelike_commute` : **then the two measurements commute.**

## Hypotheses

Units have `ħ = c = 1`. The mass squared `μ` is positive, and space has any finite dimension. The
weights are real Schwartz functions, and there is a gap `δ > 0` between them on top of the distance
that light travels. A pair of measurements reaches only finitely many modes: an orthonormal basis of
any finite-dimensional space of one-particle states that contains the states of both. The field uses
these modes, so no sum over infinitely many of them is needed. The field is free.

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.amplitudeAt`

The amplitude at the momentum `ξ` of the state made by the weight `f` at the time `t`.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.amplitudeAt.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (μ t : ℝ) (f : SchwartzMap V ℂ) (ξ : V) : ℂ
```

Definition:

```lean
def amplitudeAt (μ t : ℝ) (f : 𝓢(V, ℂ)) (ξ : V) : ℂ :=
  Complex.exp ((dispersion μ ξ * t : ℝ) * Complex.I) * 𝓕 f ξ * ((√(2 * dispersion μ ξ))⁻¹ : ℝ)
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.sqrt_le_dispersion`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.sqrt_le_dispersion.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] (μ : ℝ) (ξ : V) : √μ ≤ KleinGordon.dispersion μ ξ
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.dispersion_pos`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.dispersion_pos.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] {μ : ℝ} (hμ : 0 < μ) (ξ : V) : 0 < KleinGordon.dispersion μ ξ
```

Hypotheses:

- `hμ : 0 < μ`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.dispersion_neg`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.dispersion_neg.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] (μ : ℝ) (ξ : V) :
  KleinGordon.dispersion μ (-ξ) = KleinGordon.dispersion μ ξ
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.memLp_amplitudeAt`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.memLp_amplitudeAt.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {μ : ℝ} (hμ : 0 < μ) (t : ℝ) (f : SchwartzMap V ℂ) :
  MeasureTheory.MemLp (PhyslibQuantumMechanics.QuantumFields.Relativistic.amplitudeAt μ t f) 2
    MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hμ : 0 < μ`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.oneParticle`

The one-particle state made by a measurement with the weight `f` at the time `t`.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.oneParticle.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {μ : ℝ} (hμ : 0 < μ) (t : ℝ) (f : SchwartzMap V ℂ) :
  ↥(MeasureTheory.Lp ℂ 2 MeasureTheory.volume)
```

Definition:

```lean
def oneParticle (hμ : 0 < μ) (t : ℝ) (f : 𝓢(V, ℂ)) : Lp ℂ 2 (volume : Measure V) :=
  (memLp_amplitudeAt hμ t f).toLp
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.inner_oneParticle`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.inner_oneParticle.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {μ : ℝ} (hμ : 0 < μ) (t s : ℝ) (f g : SchwartzMap V ℂ) :
  inner ℂ (PhyslibQuantumMechanics.QuantumFields.Relativistic.oneParticle hμ t f)
      (PhyslibQuantumMechanics.QuantumFields.Relativistic.oneParticle hμ s g) =
    ∫ (ξ : V),
      PhyslibQuantumMechanics.QuantumFields.Relativistic.amplitudeAt μ s g ξ *
        (starRingEnd ℂ) (PhyslibQuantumMechanics.QuantumFields.Relativistic.amplitudeAt μ t f ξ)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hμ : 0 < μ`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.integrable_amplitudeAt`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.integrable_amplitudeAt.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {μ : ℝ} (hμ : 0 < μ) (t s : ℝ) (f g : SchwartzMap V ℂ) :
  MeasureTheory.Integrable
    (fun ξ =>
      PhyslibQuantumMechanics.QuantumFields.Relativistic.amplitudeAt μ s g ξ *
        (starRingEnd ℂ) (PhyslibQuantumMechanics.QuantumFields.Relativistic.amplitudeAt μ t f ξ))
    MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hμ : 0 < μ`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.fourier_neg_of_real`

The Fourier transform of a real function at `-ξ` is the conjugate of that at `ξ`.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.fourier_neg_of_real.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {f : SchwartzMap V ℂ} (hf : ∀ (x : V), (starRingEnd ℂ) (f x) = f x) (ξ : V) :
  (FourierTransform.fourier f) (-ξ) = (starRingEnd ℂ) ((FourierTransform.fourier f) ξ)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hf : ∀ (x : V), (starRingEnd ℂ) (f x) = f x`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.fourier_sineEvolution`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.fourier_sineEvolution.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {μ : ℝ} (hμ : 0 < μ) (r : ℝ) (g : SchwartzMap V ℂ) (ξ : V) :
  (FourierTransform.fourier ((KleinGordon.sineEvolution ℂ r μ) g)) ξ =
    KleinGordon.multiplier r μ ξ * (FourierTransform.fourier g) ξ
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hμ : 0 < μ`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.inner_sub_inner`

**The commutator is a classical wave.** The two orders of the measurements differ by the overlap
of `f` with the solution of the Klein-Gordon equation that starts from `g`.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.inner_sub_inner.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {μ : ℝ} (hμ : 0 < μ) (t s : ℝ) {f g : SchwartzMap V ℂ}
  (hf : ∀ (x : V), (starRingEnd ℂ) (f x) = f x) (hg : ∀ (x : V), (starRingEnd ℂ) (g x) = g x) :
  inner ℂ (PhyslibQuantumMechanics.QuantumFields.Relativistic.oneParticle hμ t f)
        (PhyslibQuantumMechanics.QuantumFields.Relativistic.oneParticle hμ s g) -
      inner ℂ (PhyslibQuantumMechanics.QuantumFields.Relativistic.oneParticle hμ s g)
        (PhyslibQuantumMechanics.QuantumFields.Relativistic.oneParticle hμ t f) =
    Complex.I * ∫ (x : V), inner ℂ (f x) (((KleinGordon.sineEvolution ℂ (s - t) μ) g) x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hμ : 0 < μ`
- `hf : ∀ (x : V), (starRingEnd ℂ) (f x) = f x`
- `hg : ∀ (x : V), (starRingEnd ℂ) (g x) = g x`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.inner_comm_of_spacelike`

If light can't get from one weight to the other, the order of the two states in the inner
product doesn't matter.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.inner_comm_of_spacelike.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {μ : ℝ} (hμ : 0 < μ) {t s «δ» : ℝ} (hδ : 0 < «δ») {f g : SchwartzMap V ℂ}
  (hf : ∀ (x : V), (starRingEnd ℂ) (f x) = f x) (hg : ∀ (x : V), (starRingEnd ℂ) (g x) = g x)
  (h : ∀ (x y : V), f x ≠ 0 → g y ≠ 0 → |s - t| + «δ» ≤ ‖x - y‖) :
  inner ℂ (PhyslibQuantumMechanics.QuantumFields.Relativistic.oneParticle hμ t f)
      (PhyslibQuantumMechanics.QuantumFields.Relativistic.oneParticle hμ s g) =
    inner ℂ (PhyslibQuantumMechanics.QuantumFields.Relativistic.oneParticle hμ s g)
      (PhyslibQuantumMechanics.QuantumFields.Relativistic.oneParticle hμ t f)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hμ : 0 < μ`
- `hδ : 0 < «δ»`
- `hf : ∀ (x : V), (starRingEnd ℂ) (f x) = f x`
- `hg : ∀ (x : V), (starRingEnd ℂ) (g x) = g x`
- `h : ∀ (x y : V), f x ≠ 0 → g y ≠ 0 → |s - t| + «δ» ≤ ‖x - y‖`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.measurement`

The measurement with the weight `f` at the time `t`, on the modes `b`.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.measurement.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {μ : ℝ} {B : Type u_2} {E : Type u_3} [DecidableEq B] [Fintype B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (hμ : 0 < μ)
  {W : Submodule ℂ ↥(MeasureTheory.Lp ℂ 2 MeasureTheory.volume)} (b : OrthonormalBasis B ℂ ↥W)
  (a : SchwartzMap V ℂ × ℝ) : Module.End ℂ E
```

Definition:

```lean
def measurement (M : BosonModes B E) (hμ : 0 < μ) {W : Submodule ℂ (Lp ℂ 2 (volume : Measure V))}
    (b : OrthonormalBasis B ℂ W) (a : 𝓢(V, ℂ) × ℝ) : Module.End ℂ E :=
  realField M (fun i a => ⟪oneParticle hμ a.2 a.1, (b i : Lp ℂ 2 (volume : Measure V))⟫_ℂ) a
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.spacelike_commute`

**Measurements that light can't connect commute.** `W` is any space of one-particle states with
finitely many dimensions that contains the states of both measurements.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.spacelike_commute.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {μ : ℝ} {B : Type u_2} {E : Type u_3} [DecidableEq B] [Fintype B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (hμ : 0 < μ)
  {W : Submodule ℂ ↥(MeasureTheory.Lp ℂ 2 MeasureTheory.volume)} (b : OrthonormalBasis B ℂ ↥W)
  {t s «δ» : ℝ} (hδ : 0 < «δ») {f g : SchwartzMap V ℂ} (hf : ∀ (x : V), (starRingEnd ℂ) (f x) = f x)
  (hg : ∀ (x : V), (starRingEnd ℂ) (g x) = g x)
  (h : ∀ (x y : V), f x ≠ 0 → g y ≠ 0 → |s - t| + «δ» ≤ ‖x - y‖)
  (hfW : PhyslibQuantumMechanics.QuantumFields.Relativistic.oneParticle hμ t f ∈ W)
  (hgW : PhyslibQuantumMechanics.QuantumFields.Relativistic.oneParticle hμ s g ∈ W) :
  Commute (PhyslibQuantumMechanics.QuantumFields.Relativistic.measurement M hμ b (f, t))
    (PhyslibQuantumMechanics.QuantumFields.Relativistic.measurement M hμ b (g, s))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hμ : 0 < μ`
- `hδ : 0 < «δ»`
- `hf : ∀ (x : V), (starRingEnd ℂ) (f x) = f x`
- `hg : ∀ (x : V), (starRingEnd ℂ) (g x) = g x`
- `h : ∀ (x y : V), f x ≠ 0 → g y ≠ 0 → |s - t| + «δ» ≤ ‖x - y‖`
- `hfW : PhyslibQuantumMechanics.QuantumFields.Relativistic.oneParticle hμ t f ∈ W`
- `hgW : PhyslibQuantumMechanics.QuantumFields.Relativistic.oneParticle hμ s g ∈ W`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.exists_modes`

Modes as `spacelike_commute` needs them exist for every two measurements.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.exists_modes.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {μ : ℝ} (hμ : 0 < μ) (t s : ℝ) (f g : SchwartzMap V ℂ) :
  ∃ n W x,
    PhyslibQuantumMechanics.QuantumFields.Relativistic.oneParticle hμ t f ∈ W ∧
      PhyslibQuantumMechanics.QuantumFields.Relativistic.oneParticle hμ s g ∈ W
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hμ : 0 < μ`
