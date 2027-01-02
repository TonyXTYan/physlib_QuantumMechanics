# Two particles with a point contact, with their centre of mass

Module `PhyslibQuantumMechanics.Dynamics.PairContact`, source [`PhyslibQuantumMechanics/Dynamics/PairContact.lean`](../../../PhyslibQuantumMechanics/Dynamics/PairContact.lean).

## Overview

`ContactForce` and `ContactCutoff` treat the relative motion of two particles that act on each other
only where they touch. This file adds the centre of mass. With a cut-off the pair solves
Schrödinger's equation for two particles. Without one the motion is the limit, and it still adds up
in time and keeps the norm. If the scattering length is positive there is a bound pair, and it moves
as one free particle with the sum of the two masses.

## Key results

* `touch`, `contact` : the contact with a cut-off in the relative momentum.
* `hasDerivAt_whole` : **Schrödinger's equation for two particles with a contact.**
* `exists_contact_motion` : **the motion without a cut-off, as the limit of those with one.**
* `whole_boundPair` : **a bound pair moves as one free particle.**

## Hypotheses

Three dimensions and two particles with the positive rates `τ₁` and `τ₂`, where `τ = 2π²ħ/m` for the
mass `m`. `α` is any real number. Wave vectors are counted per turn, so the scattering length is
`1/(2πα)`. The equation is tested against products of two waves that each have a finite kinetic
energy, and it is proved for every cut-off that is large enough. How the two particles move long
after they touch isn't treated.

### The energy with a cut-off

### `PhyslibQuantumMechanics.Dynamics.PairContact.touch`

The contact with the cut-off `L`, as a map on waves of the relative momentum.

```lean
def PhyslibQuantumMechanics.Dynamics.PairContact.touch.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (α L : ℝ) :
  ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Definition:

```lean
def touch (α L : ℝ) : Wave V →L[ℂ] Wave V :=
  (coupling α L : ℂ) • InnerProductSpace.rankOne ℂ (low V L) (low V L)
```

### `PhyslibQuantumMechanics.Dynamics.PairContact.touch_apply`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairContact.touch_apply.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (α L : ℝ)
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  (PhyslibQuantumMechanics.Dynamics.PairContact.touch α L) ψ =
    (↑(PhyslibQuantumMechanics.Dynamics.Contact.coupling α L) *
        inner ℂ (PhyslibQuantumMechanics.Dynamics.Contact.low V L) ψ) •
      PhyslibQuantumMechanics.Dynamics.Contact.low V L
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.PairContact.inner_touch`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairContact.inner_touch.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (α L : ℝ)
  (ψ φ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  inner ℂ ((PhyslibQuantumMechanics.Dynamics.PairContact.touch α L) ψ) φ =
    inner ℂ ψ ((PhyslibQuantumMechanics.Dynamics.PairContact.touch α L) φ)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.PairContact.cutResolvent_free`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairContact.cutResolvent_free.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (hV : Module.finrank ℝ V = 3) {α κ : ℝ} (hκ : 0 < κ) {L : ℝ} (hL : 0 < L)
  (h1 : 2 * Real.pi ^ 2 * α - 4 * Real.pi * L ≠ 0)
  (h2 : PhyslibQuantumMechanics.Dynamics.Contact.cutAnswer V α κ L ≠ 0)
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  (PhyslibQuantumMechanics.Dynamics.Contact.cutResolvent α hκ L) ψ +
      (PhyslibQuantumMechanics.Dynamics.Contact.free hκ)
        ((PhyslibQuantumMechanics.Dynamics.PairContact.touch α L)
          ((PhyslibQuantumMechanics.Dynamics.Contact.cutResolvent α hκ L) ψ)) =
    (PhyslibQuantumMechanics.Dynamics.Contact.free hκ) ψ
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `hκ : 0 < κ`
- `hL : 0 < L`
- `h1 : 2 * Real.pi ^ 2 * α - 4 * Real.pi * L ≠ 0`
- `h2 : PhyslibQuantumMechanics.Dynamics.Contact.cutAnswer V α κ L ≠ 0`

### `PhyslibQuantumMechanics.Dynamics.PairContact.cutResolvent_energy`

**The energy with a cut-off, for states with a finite kinetic energy.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairContact.cutResolvent_energy.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (hV : Module.finrank ℝ V = 3) {α κ : ℝ} (hκ : 0 < κ) {L : ℝ} (hL : 0 < L)
  (h1 : 2 * Real.pi ^ 2 * α - 4 * Real.pi * L ≠ 0)
  (h2 : PhyslibQuantumMechanics.Dynamics.Contact.cutAnswer V α κ L ≠ 0)
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  (PhyslibQuantumMechanics.Dynamics.Contact.cutResolvent α hκ L)
      (ψ +
        (PhyslibQuantumMechanics.Dynamics.PairContact.touch α L)
          ((PhyslibQuantumMechanics.Dynamics.Contact.free hκ) ψ)) =
    (PhyslibQuantumMechanics.Dynamics.Contact.free hκ) ψ
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `hκ : 0 < κ`
- `hL : 0 < L`
- `h1 : 2 * Real.pi ^ 2 * α - 4 * Real.pi * L ≠ 0`
- `h2 : PhyslibQuantumMechanics.Dynamics.Contact.cutAnswer V α κ L ≠ 0`

### A state of the generator keeps its shape

### `PhyslibQuantumMechanics.Dynamics.PairContact.flow_eigen`

**A state of one energy only turns its phase.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairContact.flow_eigen.{u_2} {H : Type u_2} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {R : H →L[ℂ] H} {U : ℝ → H →L[ℂ] H}
  (hU : PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow R U) {b : H} {r : ℝ} (hr : r ≠ 0)
  (hb : R b = ↑r⁻¹ • b) (t : ℝ) : (U t) b = Complex.exp (-Complex.I * (↑r * ↑t)) • b
```

Hypotheses:

- `hU : PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow R U`
- `hr : r ≠ 0`
- `hb : R b = ↑r⁻¹ • b`

### Relative and total momentum

### `PhyslibQuantumMechanics.Dynamics.PairContact.momenta`

From two positions to the relative and the total momentum.

```lean
def PhyslibQuantumMechanics.Dynamics.PairContact.momenta.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {τ₁ τ₂ : ℝ}
  (h : 0 < τ₁ + τ₂) :
  ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V) ≃ₗᵢ[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)
```

Definition:

```lean
def momenta {τ₁ τ₂ : ℝ} (h : 0 < τ₁ + τ₂) : Pair V ≃ₗᵢ[ℂ] Pair V :=
  (fourierBoth u v).trans (toTotal _ _ (shares_add h))
```

### `PhyslibQuantumMechanics.Dynamics.PairContact.momenta_product_ae`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairContact.momenta_product_ae.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {τ₁ τ₂ : ℝ}
  (h : 0 < τ₁ + τ₂) (f g : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  ↑↑((PhyslibQuantumMechanics.Dynamics.PairContact.momenta u v h)
          (PhyslibQuantumMechanics.QuantumFields.product f
            g)) =ᵐ[PhyslibQuantumMechanics.Dynamics.PairMotion.both V]
    fun q =>
    ↑↑(FourierTransform.fourier f) (q.1 + (τ₂ / (τ₁ + τ₂)) • q.2) *
      ↑↑(FourierTransform.fourier g) ((τ₁ / (τ₁ + τ₂)) • q.2 - q.1)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `h : 0 < τ₁ + τ₂`

### `PhyslibQuantumMechanics.Dynamics.PairContact.energy_split`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairContact.energy_split.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {τ₁ τ₂ : ℝ} (h : 0 < τ₁ + τ₂) (q P : V) :
  τ₁ * ‖q + (τ₂ / (τ₁ + τ₂)) • P‖ ^ 2 + τ₂ * ‖(τ₁ / (τ₁ + τ₂)) • P - q‖ ^ 2 =
    (τ₁ + τ₂) * ‖q‖ ^ 2 + τ₁ * τ₂ / (τ₁ + τ₂) * ‖P‖ ^ 2
```

Hypotheses:

- `h : 0 < τ₁ + τ₂`

### `PhyslibQuantumMechanics.Dynamics.PairContact.exists_energies`

**If each of two particles has a finite kinetic energy, so have their relative motion and their
centre of mass.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairContact.exists_energies.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {τ₁ τ₂ : ℝ}
  (h₁ : 0 < τ₁) (h₂ : 0 < τ₂) {f f' g g' : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (hf : PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₁ f f')
  (hg : PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₂ g g') :
  ∃ x y,
    (↑↑x =ᵐ[PhyslibQuantumMechanics.Dynamics.PairMotion.both V] fun q =>
        ↑(‖q.1‖ ^ 2) *
          ↑↑((PhyslibQuantumMechanics.Dynamics.PairContact.momenta u v ⋯)
                  (PhyslibQuantumMechanics.QuantumFields.product f g))
            q) ∧
      (↑↑y =ᵐ[PhyslibQuantumMechanics.Dynamics.PairMotion.both V] fun q =>
          ↑(‖q.2‖ ^ 2) *
            ↑↑((PhyslibQuantumMechanics.Dynamics.PairContact.momenta u v ⋯)
                    (PhyslibQuantumMechanics.QuantumFields.product f g))
              q) ∧
        (PhyslibQuantumMechanics.Dynamics.PairContact.momenta u v ⋯)
            (PhyslibQuantumMechanics.QuantumFields.product f' g +
              PhyslibQuantumMechanics.QuantumFields.product f g') =
          ↑(τ₁ + τ₂) • x + ↑(τ₁ * τ₂ / (τ₁ + τ₂)) • y
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `h₁ : 0 < τ₁`
- `h₂ : 0 < τ₂`
- `hf : PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₁ f f'`
- `hg : PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₂ g g'`

### The motion of the pair

### `PhyslibQuantumMechanics.Dynamics.PairContact.two_phases_eq_turn`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairContact.two_phases_eq_turn.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (θ : ℝ) :
  (PhyslibQuantumMechanics.Dynamics.PairMotion.two u v).lift
      (PhyslibQuantumMechanics.Dynamics.FreeWaves.phases θ) =
    PhyslibQuantumMechanics.Dynamics.PairMotion.turn ⋯ θ
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`

### `PhyslibQuantumMechanics.Dynamics.PairContact.hasDerivAt_inner_mixed`

A product rule where only one of the two factors has a rate by itself.

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairContact.hasDerivAt_inner_mixed.{u_4} {H : Type u_4}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {a Z : ℝ → H} {a' : H} {d : ℂ} {t : ℝ}
  (ha : HasDerivAt a a' t) (hZ : ContinuousAt Z t)
  (h : HasDerivAt (fun s => inner ℂ (a t) (Z s)) d t) :
  HasDerivAt (fun s => inner ℂ (a s) (Z s)) (inner ℂ a' (Z t) + d) t
```

Hypotheses:

- `ha : HasDerivAt a a' t`
- `hZ : ContinuousAt Z t`
- `h : HasDerivAt (fun s => inner ℂ (a t) (Z s)) d t`

### `PhyslibQuantumMechanics.Dynamics.PairContact.continuous_rate`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairContact.continuous_rate.{u_4} {H : Type u_4}
  [TopologicalSpace H] {x : ℝ → H} (hx : Continuous x) (τ : ℝ) : Continuous fun t => x (τ * t)
```

Hypotheses:

- `hx : Continuous x`

### `PhyslibQuantumMechanics.Dynamics.PairContact.continuous_turned`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairContact.continuous_turned.{u_4} {H : Type u_4}
  [NormedAddCommGroup H] [NormedSpace ℂ H] {c : ℝ → ℂ} {x : ℝ → H} (hc : Continuous c)
  (hx : Continuous x) (τ : ℝ) : Continuous fun t => c t • x (τ * t)
```

Hypotheses:

- `hc : Continuous c`
- `hx : Continuous x`

### `PhyslibQuantumMechanics.Dynamics.PairContact.add_turned`

Two motions that don't disturb each other, and a phase, are one motion.

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairContact.add_turned.{u_4} {H : Type u_4} [NormedAddCommGroup H]
  [NormedSpace ℂ H] {A B : ℝ → H →L[ℂ] H}
  (hA : ∀ (a b : ℝ) (x : H), (A a) ((A b) x) = (A (a + b)) x)
  (hB : ∀ (a b : ℝ) (x : H), (B a) ((B b) x) = (B (a + b)) x)
  (hAB : ∀ (a b : ℝ) (x : H), (B a) ((A b) x) = (A b) ((B a) x)) (T τ k s t : ℝ) (x : H) :
  (A (T * s))
      (Complex.exp (Complex.I * ↑(k * (τ * s))) •
        (B (τ * s)) ((A (T * t)) (Complex.exp (Complex.I * ↑(k * (τ * t))) • (B (τ * t)) x))) =
    (A (T * (s + t))) (Complex.exp (Complex.I * ↑(k * (τ * (s + t)))) • (B (τ * (s + t))) x)
```

Hypotheses:

- `hA : ∀ (a b : ℝ) (x : H), (A a) ((A b) x) = (A (a + b)) x`
- `hB : ∀ (a b : ℝ) (x : H), (B a) ((B b) x) = (B (a + b)) x`
- `hAB : ∀ (a b : ℝ) (x : H), (B a) ((A b) x) = (A b) ((B a) x)`

### `PhyslibQuantumMechanics.Dynamics.PairContact.add_rates`

The rates of the three parts add up to one energy.

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairContact.add_rates.{u_4} {H : Type u_4} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (y c w z : H) (T τ k : ℝ) :
  inner ℂ (-T • -Complex.I • y) z + (Complex.I * ↑k * inner ℂ w z + ↑τ * -Complex.I * inner ℂ c z) =
    -Complex.I * inner ℂ (↑T • y + ↑τ • c - ↑k • w) z
```

### `PhyslibQuantumMechanics.Dynamics.PairContact.inner`

The motion of the pair as a function of the relative and the total momentum. The flow `U` counts
energies from `-κ²`, and the phase in front undoes that.

```lean
def PhyslibQuantumMechanics.Dynamics.PairContact.inner.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {τ₁ τ₂ : ℝ} (κ : ℝ)
  (U :
    ℝ →
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
        ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  0 < τ₁ + τ₂ →
    (t : ℝ) →
      (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) →
        ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)
```

Definition:

```lean
def inner (_ : 0 < τ₁ + τ₂) (t : ℝ) (x : Pair V) : Pair V := (two u v).lift
  (phases (τ₁ * τ₂ / (τ₁ + τ₂) * t)) (cexp (I * (κ ^ 2 * ((τ₁ + τ₂) * t) : ℝ)) •
    (one u v).lift (U ((τ₁ + τ₂) * t)) x)
```

### `PhyslibQuantumMechanics.Dynamics.PairContact.whole`

**The motion of two particles whose relative motion is `U`**, while the centre of mass moves
freely.

```lean
def PhyslibQuantumMechanics.Dynamics.PairContact.whole.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {τ₁ τ₂ : ℝ}
  (h : 0 < τ₁ + τ₂) (κ : ℝ)
  (U :
    ℝ →
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
        ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (t : ℝ) (ψ : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)
```

Definition:

```lean
def whole (t : ℝ) (ψ : Pair V) : Pair V :=
  (momenta u v h).symm (inner u v κ U h t (momenta u v h ψ))
```

### `PhyslibQuantumMechanics.Dynamics.PairContact.whole_zero`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairContact.whole_zero.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {τ₁ τ₂ : ℝ}
  (h : 0 < τ₁ + τ₂) {κ : ℝ}
  {U :
    ℝ →
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
        ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  {R :
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (hU : PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow R U)
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  PhyslibQuantumMechanics.Dynamics.PairContact.whole u v h κ U 0 ψ = ψ
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `h : 0 < τ₁ + τ₂`
- `hU : PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow R U`

### `PhyslibQuantumMechanics.Dynamics.PairContact.whole_add`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairContact.whole_add.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {τ₁ τ₂ : ℝ}
  (h : 0 < τ₁ + τ₂) {κ : ℝ}
  {U :
    ℝ →
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
        ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  {R :
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (hU : PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow R U) (s t : ℝ)
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  PhyslibQuantumMechanics.Dynamics.PairContact.whole u v h κ U s
      (PhyslibQuantumMechanics.Dynamics.PairContact.whole u v h κ U t ψ) =
    PhyslibQuantumMechanics.Dynamics.PairContact.whole u v h κ U (s + t) ψ
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `h : 0 < τ₁ + τ₂`
- `hU : PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow R U`

### `PhyslibQuantumMechanics.Dynamics.PairContact.norm_whole`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairContact.norm_whole.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {τ₁ τ₂ : ℝ}
  (h : 0 < τ₁ + τ₂) {κ : ℝ}
  {U :
    ℝ →
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
        ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  {R :
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (hU : PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow R U) (t : ℝ)
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  ‖PhyslibQuantumMechanics.Dynamics.PairContact.whole u v h κ U t ψ‖ = ‖ψ‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `h : 0 < τ₁ + τ₂`
- `hU : PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow R U`

### `PhyslibQuantumMechanics.Dynamics.PairContact.continuous_shape`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairContact.continuous_shape.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {τ₁ τ₂ κ : ℝ}
  {U :
    ℝ →
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
        ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  {R :
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (hU : PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow R U)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  Continuous fun t =>
    Complex.exp (Complex.I * ↑(κ ^ 2 * ((τ₁ + τ₂) * t))) •
      ((PhyslibQuantumMechanics.Dynamics.PairMotion.one u v).lift (U ((τ₁ + τ₂) * t))) x
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `hU : PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow R U`

### `PhyslibQuantumMechanics.Dynamics.PairContact.contact`

The contact as a map on two positions. It acts only on the relative momentum.

```lean
def PhyslibQuantumMechanics.Dynamics.PairContact.contact.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {τ₁ τ₂ : ℝ}
  (h : 0 < τ₁ + τ₂)
  (G :
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)
```

Definition:

```lean
def contact (G : Wave V →L[ℂ] Wave V) (ψ : Pair V) : Pair V :=
  (momenta u v h).symm (((τ₁ + τ₂ : ℝ) : ℂ) • (one u v).lift G (momenta u v h ψ))
```

### `PhyslibQuantumMechanics.Dynamics.PairContact.one_free_ae`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairContact.one_free_ae.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {κ : ℝ} (hκ : 0 < κ)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  ↑↑(((PhyslibQuantumMechanics.Dynamics.PairMotion.one u v).lift
            (PhyslibQuantumMechanics.Dynamics.Contact.free hκ))
          x) =ᵐ[PhyslibQuantumMechanics.Dynamics.PairMotion.both V]
    fun q => ↑(PhyslibQuantumMechanics.Dynamics.Contact.green κ q.1) * ↑↑x q
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.Dynamics.PairContact.hasDerivAt_whole`

**Schrödinger's equation for two particles with a contact**, tested against products of waves
with finite kinetic energies. `G` is the contact, and `hR` says that `R` is the inverse of the
relative energy with it, plus `κ²`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairContact.hasDerivAt_whole.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {τ₁ τ₂ : ℝ}
  (h : 0 < τ₁ + τ₂) {κ : ℝ}
  {U :
    ℝ →
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
        ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  {R :
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (hU : PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow R U) (hκ : 0 < κ)
  {G :
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (hs :
    ∀ (x y : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)),
      inner ℂ (R x) y = inner ℂ x (R y))
  (hR :
    ∀ (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)),
      R (x + G ((PhyslibQuantumMechanics.Dynamics.Contact.free hκ) x)) =
        (PhyslibQuantumMechanics.Dynamics.Contact.free hκ) x)
  (h₁ : 0 < τ₁) (h₂ : 0 < τ₂) {f f' g g' : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (hf : PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₁ f f')
  (hg : PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₂ g g')
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) (t : ℝ) :
  HasDerivAt
    (fun s =>
      inner ℂ (PhyslibQuantumMechanics.QuantumFields.product f g)
        (PhyslibQuantumMechanics.Dynamics.PairContact.whole u v h κ U s ψ))
    (-Complex.I *
      inner ℂ
        (PhyslibQuantumMechanics.QuantumFields.product f' g +
            PhyslibQuantumMechanics.QuantumFields.product f g' +
          PhyslibQuantumMechanics.Dynamics.PairContact.contact u v h G
            (PhyslibQuantumMechanics.QuantumFields.product f g))
        (PhyslibQuantumMechanics.Dynamics.PairContact.whole u v h κ U t ψ))
    t
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `h : 0 < τ₁ + τ₂`
- `hU : PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow R U`
- `hκ : 0 < κ`
- `hs : ∀ (x y : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)), inner ℂ (R x) y = inner ℂ x (R y)`
- `hR : ∀ (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)), R (x + G ((PhyslibQuantumMechanics.Dynamics.Contact.free hκ) x)) = (PhyslibQuantumMechanics.Dynamics.Contact.free hκ) x`
- `h₁ : 0 < τ₁`
- `h₂ : 0 < τ₂`
- `hf : PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₁ f f'`
- `hg : PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₂ g g'`

### `PhyslibQuantumMechanics.Dynamics.PairContact.continuous_whole`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairContact.continuous_whole.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {τ₁ τ₂ : ℝ}
  (h : 0 < τ₁ + τ₂) {κ : ℝ}
  {U :
    ℝ →
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
        ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  {R :
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (hU : PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow R U)
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  Continuous fun t => PhyslibQuantumMechanics.Dynamics.PairContact.whole u v h κ U t ψ
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `h : 0 < τ₁ + τ₂`
- `hU : PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow R U`

### `PhyslibQuantumMechanics.Dynamics.PairContact.tendsto_whole`

The motions of the pair converge if the relative motions do.

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairContact.tendsto_whole.{u_1, u_2, u_3, u_4} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {τ₁ τ₂ : ℝ}
  (h : 0 < τ₁ + τ₂) {κ : ℝ}
  {U :
    ℝ →
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
        ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  {ι : Type u_4} {l : Filter ι}
  {W :
    ι →
      ℝ →
        ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
          ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  {R' :
    ι →
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
        ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (hW : ∀ᶠ (i : ι) in l, PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow (R' i) (W i))
  (hl :
    ∀ (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (t : ℝ),
      Filter.Tendsto (fun i => (W i t) ψ) l (nhds ((U t) ψ)))
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) (t : ℝ) :
  Filter.Tendsto (fun i => PhyslibQuantumMechanics.Dynamics.PairContact.whole u v h κ (W i) t ψ) l
    (nhds (PhyslibQuantumMechanics.Dynamics.PairContact.whole u v h κ U t ψ))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `h : 0 < τ₁ + τ₂`
- `hW : ∀ᶠ (i : ι) in l, PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow (R' i) (W i)`
- `hl : ∀ (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (t : ℝ), Filter.Tendsto (fun i => (W i t) ψ) l (nhds ((U t) ψ))`

### `PhyslibQuantumMechanics.Dynamics.PairContact.boundPair`

The bound pair: the relative motion is the one bound state of the contact, and the centre of
mass is in the wave `g`, as a function of its momentum.

```lean
def PhyslibQuantumMechanics.Dynamics.PairContact.boundPair.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {τ₁ τ₂ : ℝ}
  (h : 0 < τ₁ + τ₂) (hV : Module.finrank ℝ V = 3) {α : ℝ} (hα : 0 < α)
  (g : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)
```

Definition:

```lean
def boundPair (hV : Module.finrank ℝ V = 3) {α : ℝ} (hα : 0 < α) (g : Wave V) : Pair V :=
  (momenta u v h).symm (product (greenWave hV hα) g)
```

### `PhyslibQuantumMechanics.Dynamics.PairContact.whole_boundPair`

**A bound pair moves as one free particle.** Its energy is that of the bound state and that of
its centre of mass, and the rate `τ₁τ₂/(τ₁ + τ₂)` belongs to the sum of the two masses.

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairContact.whole_boundPair.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {τ₁ τ₂ : ℝ}
  (h : 0 < τ₁ + τ₂) {κ : ℝ}
  {U :
    ℝ →
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
        ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (hV : Module.finrank ℝ V = 3) {α : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hne : κ ≠ α)
  (hU' :
    PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow
      (PhyslibQuantumMechanics.Dynamics.Contact.resolvent hV α hκ) U)
  (g : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (t : ℝ) :
  PhyslibQuantumMechanics.Dynamics.PairContact.whole u v h κ U t
      (PhyslibQuantumMechanics.Dynamics.PairContact.boundPair u v h hV hα g) =
    PhyslibQuantumMechanics.Dynamics.PairContact.boundPair u v h hV hα
      (Complex.exp (Complex.I * ↑(α ^ 2 * ((τ₁ + τ₂) * t))) •
        (PhyslibQuantumMechanics.Dynamics.FreeWaves.phases (τ₁ * τ₂ / (τ₁ + τ₂) * t)) g)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `h : 0 < τ₁ + τ₂`
- `hV : Module.finrank ℝ V = 3`
- `hα : 0 < α`
- `hκ : 0 < κ`
- `hne : κ ≠ α`
- `hU' : PhyslibQuantumMechanics.Dynamics.UnitaryFlow.IsFlow (PhyslibQuantumMechanics.Dynamics.Contact.resolvent hV α hκ) U`

### `PhyslibQuantumMechanics.Dynamics.PairContact.exists_contact_motion`

**Two particles with a point contact, as the limit of contacts with a cut-off.** The motion `Y`
of the point contact starts from every state, adds up in time, keeps the norm and is continuous.
With the cut-off `L` the motion `Z L` solves Schrödinger's equation, and it comes ever closer to
`Y`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairContact.exists_contact_motion.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {τ₁ τ₂ : ℝ}
  (hV : Module.finrank ℝ V = 3) (α : ℝ) (h₁ : 0 < τ₁) (h₂ : 0 < τ₂) :
  ∃ Y Z,
    (∀ (ψ : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)), Y 0 ψ = ψ) ∧
      (∀ (s t : ℝ) (ψ : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)),
          Y s (Y t ψ) = Y (s + t) ψ) ∧
        (∀ (t : ℝ) (ψ : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)), ‖Y t ψ‖ = ‖ψ‖) ∧
          (∀ (ψ : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)),
              Continuous fun t => Y t ψ) ∧
            (∀ᶠ (L : ℝ) in Filter.atTop,
                ∀ (ψ : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)),
                  Z L 0 ψ = ψ ∧
                    ∀ (f f' g g' : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)),
                      PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₁ f f' →
                        PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₂ g g' →
                          ∀ (t : ℝ),
                            HasDerivAt
                              (fun s =>
                                inner ℂ (PhyslibQuantumMechanics.QuantumFields.product f g)
                                  (Z L s ψ))
                              (-Complex.I *
                                inner ℂ
                                  (PhyslibQuantumMechanics.QuantumFields.product f' g +
                                      PhyslibQuantumMechanics.QuantumFields.product f g' +
                                    PhyslibQuantumMechanics.Dynamics.PairContact.contact u v ⋯
                                      (PhyslibQuantumMechanics.Dynamics.PairContact.touch α L)
                                      (PhyslibQuantumMechanics.QuantumFields.product f g))
                                  (Z L t ψ))
                              t) ∧
              (∀ (ψ : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) (t : ℝ),
                  Filter.Tendsto (fun L => Z L t ψ) Filter.atTop (nhds (Y t ψ))) ∧
                ∀ (hα : 0 < α) (g : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (t : ℝ),
                  Y t (PhyslibQuantumMechanics.Dynamics.PairContact.boundPair u v ⋯ hV hα g) =
                    PhyslibQuantumMechanics.Dynamics.PairContact.boundPair u v ⋯ hV hα
                      (Complex.exp (Complex.I * ↑(α ^ 2 * ((τ₁ + τ₂) * t))) •
                        (PhyslibQuantumMechanics.Dynamics.FreeWaves.phases
                            (τ₁ * τ₂ / (τ₁ + τ₂) * t))
                          g)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `hV : Module.finrank ℝ V = 3`
- `h₁ : 0 < τ₁`
- `h₂ : 0 < τ₂`
