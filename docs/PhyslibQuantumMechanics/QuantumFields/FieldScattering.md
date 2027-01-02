# Scattering in the field theory of a boson and a fermion

Module `PhyslibQuantumMechanics.QuantumFields.FieldScattering`, source [`PhyslibQuantumMechanics/QuantumFields/FieldScattering.lean`](../../../PhyslibQuantumMechanics/QuantumFields/FieldScattering.lean).

## Overview

`PairSector` shows that a state of the field with one boson and one fermion moves exactly as its
wave function does. It leaves open whether such motions exist and what they look like long before
and after a collision. This file answers both for a weak force of short range between the two.

## Key results

* `hasDerivAt_state` : Schrödinger's equation for the wave function, and `hasDerivAt_state_of_free`
  for any force between the two.
* `field_scattering` : **every boson and fermion have a motion that solves the Schrödinger equation
  of the field, and they fly apart freely.**
* `exists_kinetic_model` : the hypotheses on the modes and on the field can be met.

## Hypotheses

Those of `PairSector`: a vacuum, and every state of `E` fills finitely many modes. The equation is
tested against the states of `E`. Each mode has a finite kinetic energy. Space has three dimensions,
both rates `τ = 2π²ħ/m` are positive, and the force is weak, `27π³N²M² < (τ₁ + τ₂)³`, as in
`ShortRangeForce`. `ħ` is `1` in the field equation, so energies are counted over `ħ`. States with
more than two particles aren't treated.

### Schrödinger's equation of the pair

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.real_smul_eq`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.PairScattering.real_smul_eq.{u_2} {X : Type u_2}
  [MeasurableSpace X] {μ : MeasureTheory.Measure X} (c : ℝ) (f : ↥(MeasureTheory.Lp ℂ 2 μ)) :
  c • f = ↑c • f
```

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.hasDerivAt_bilinear`

The product rule.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.PairScattering.hasDerivAt_bilinear.{u_2, u_3, u_4}
  {H₁ : Type u_2} {H₂ : Type u_3} {K : Type u_4} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [NormedAddCommGroup K] [NormedSpace ℝ K]
  {m : H₁ → H₂ → K} (hm : IsBoundedBilinearMap ℝ fun p => m p.1 p.2) {a : ℝ → H₁} {b : ℝ → H₂}
  {a' : H₁} {b' : H₂} {t : ℝ} (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
  HasDerivAt (fun s => m (a s) (b s)) (m (a t) b' + m a' (b t)) t
```

Hypotheses:

- `hm : IsBoundedBilinearMap ℝ fun p => m p.1 p.2`
- `ha : HasDerivAt a a' t`
- `hb : HasDerivAt b b' t`

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.isBoundedBilinear_product`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.PairScattering.isBoundedBilinear_product.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] :
  IsBoundedBilinearMap ℝ fun p => PhyslibQuantumMechanics.QuantumFields.product p.1 p.2
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.hasDerivAt_product`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.PairScattering.hasDerivAt_product.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {a b : ℝ → ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  {a' b' : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)} {t : ℝ} (ha : HasDerivAt a a' t)
  (hb : HasDerivAt b b' t) :
  HasDerivAt (fun s => PhyslibQuantumMechanics.QuantumFields.product (a s) (b s))
    (PhyslibQuantumMechanics.QuantumFields.product (a t) b' +
      PhyslibQuantumMechanics.QuantumFields.product a' (b t))
    t
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `ha : HasDerivAt a a' t`
- `hb : HasDerivAt b b' t`

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.hasDerivAt_pairFree`

Two free particles with finite kinetic energies.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.PairScattering.hasDerivAt_pairFree.{u_1, u_2, u_3}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {τ₁ τ₂ : ℝ}
  (h₁ : τ₁ ≠ 0) (h₂ : τ₂ ≠ 0) {f f' g g' : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (hf : PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₁ f f')
  (hg : PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₂ g g') (t : ℝ) :
  HasDerivAt
    (fun t =>
      (PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree u v τ₁ τ₂ t)
        (PhyslibQuantumMechanics.QuantumFields.product f g))
    (-Complex.I •
      (PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree u v τ₁ τ₂ t)
        (PhyslibQuantumMechanics.QuantumFields.product f' g +
          PhyslibQuantumMechanics.QuantumFields.product f g'))
    t
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `h₁ : τ₁ ≠ 0`
- `h₂ : τ₂ ≠ 0`
- `hf : PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₁ f f'`
- `hg : PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₂ g g'`

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.pairFree_zero`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.PairScattering.pairFree_zero.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (τ₁ τ₂ : ℝ)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  (PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree u v τ₁ τ₂ 0) x = x
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.inner_pairFree`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.PairScattering.inner_pairFree.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (τ₁ τ₂ t : ℝ)
  (x y : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  inner ℂ x ((PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree u v τ₁ τ₂ t) y) =
    inner ℂ ((PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree u v τ₁ τ₂ (-t)) x) y
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.state`

The state of two colliding particles at the time `t`, in a motion `χ`.

```lean
def PhyslibQuantumMechanics.QuantumFields.PairScattering.state.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (τ₁ τ₂ : ℝ)
  (χ : ℝ → ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) (t : ℝ) :
  ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)
```

Definition:

```lean
def state (τ₁ τ₂ : ℝ) (χ : ℝ → Pair V) (t : ℝ) : Pair V := pairFree u v τ₁ τ₂ t (χ t)
```

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.hasDerivAt_state_of_free`

**Schrödinger's equation for two particles with any force between them**, tested against
products
of waves with finite kinetic energies.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.PairScattering.hasDerivAt_state_of_free.{u_1, u_2, u_3}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {τ₁ τ₂ : ℝ}
  (h₁ : τ₁ ≠ 0) (h₂ : τ₂ ≠ 0) {f f' g g' : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (hf : PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₁ f f')
  (hg : PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₂ g g')
  {C :
    PhyslibQuantumMechanics.Dynamics.Collision
      ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)}
  (hC : C.free = PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree u v τ₁ τ₂)
  {χ : ℝ → ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)} (hχ : C.IsMotion χ) (t : ℝ) :
  HasDerivAt
    (fun s =>
      inner ℂ (PhyslibQuantumMechanics.QuantumFields.product f g)
        (PhyslibQuantumMechanics.QuantumFields.PairScattering.state u v τ₁ τ₂ χ s))
    (-Complex.I *
      inner ℂ
        (PhyslibQuantumMechanics.QuantumFields.product f' g +
            PhyslibQuantumMechanics.QuantumFields.product f g' +
          C.force (PhyslibQuantumMechanics.QuantumFields.product f g))
        (PhyslibQuantumMechanics.QuantumFields.PairScattering.state u v τ₁ τ₂ χ t))
    t
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `h₁ : τ₁ ≠ 0`
- `h₂ : τ₂ ≠ 0`
- `hf : PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₁ f f'`
- `hg : PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₂ g g'`
- `hC : C.free = PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree u v τ₁ τ₂`
- `hχ : C.IsMotion χ`

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.hasDerivAt_state`

**Schrödinger's equation for two particles that collide**, tested against products of waves
with finite kinetic energies.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.PairScattering.hasDerivAt_state.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (W : PhyslibQuantumMechanics.Dynamics.ShortRange.Force V) {τ₁ τ₂ : ℝ} (h₁ : τ₁ ≠ 0) (h₂ : τ₂ ≠ 0)
  {f f' g g' : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (hf : PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₁ f f')
  (hg : PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₂ g g')
  {χ : ℝ → ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)}
  (hχ : (PhyslibQuantumMechanics.QuantumFields.PairScattering.pairCollision u v W τ₁ τ₂).IsMotion χ)
  (t : ℝ) :
  HasDerivAt
    (fun s =>
      inner ℂ (PhyslibQuantumMechanics.QuantumFields.product f g)
        (PhyslibQuantumMechanics.QuantumFields.PairScattering.state u v τ₁ τ₂ χ s))
    (-Complex.I *
      inner ℂ
        (PhyslibQuantumMechanics.QuantumFields.product f' g +
            PhyslibQuantumMechanics.QuantumFields.product f g' +
          (PhyslibQuantumMechanics.QuantumFields.PairScattering.pairCollision u v W τ₁ τ₂).force
            (PhyslibQuantumMechanics.QuantumFields.product f g))
        (PhyslibQuantumMechanics.QuantumFields.PairScattering.state u v τ₁ τ₂ χ t))
    t
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `h₁ : τ₁ ≠ 0`
- `h₂ : τ₂ ≠ 0`
- `hf : PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₁ f f'`
- `hg : PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₂ g g'`
- `hχ : (PhyslibQuantumMechanics.QuantumFields.PairScattering.pairCollision u v W τ₁ τ₂).IsMotion χ`

### The field

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.exists_field`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.PairScattering.exists_field.{u_5, u_6} (B : Type u_5)
  (F : Type u_6) [DecidableEq B] [LinearOrder F] :
  ∃ M Ω,
    PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω ∧
      (∀ (x : PhyslibQuantumMechanics.ManyParticles.Fock B F), {n | (M.bose.ann n) x ≠ 0}.Finite) ∧
        ∀ (x : PhyslibQuantumMechanics.ManyParticles.Fock B F), {n | (M.fermi.ann n) x ≠ 0}.Finite
```

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.exists_kinetic_model`

**There are fields like this**: modes that all have a kinetic energy, and a vacuum where every
state fills finitely many modes.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.PairScattering.exists_kinetic_model.{u_1} (V : Type u_1)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] :
  ∃ B F,
    ∃ (_ : Countable F),
      ∃ x x_1 u v M Ω,
        PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω ∧
          (∀ (x_2 : PhyslibQuantumMechanics.ManyParticles.Fock B F),
              {n | (M.bose.ann n) x_2 ≠ 0}.Finite) ∧
            (∀ (x_2 : PhyslibQuantumMechanics.ManyParticles.Fock B F),
                {n | (M.fermi.ann n) x_2 ≠ 0}.Finite) ∧
              (∀ (τ : ℝ) (n : B),
                  ∃ g, PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ (u n) g) ∧
                ∀ (τ : ℝ) (n : F),
                  ∃ g, PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ (v n) g
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.fieldState`

The state of the field with one boson and one fermion in the wave function `φ`.

```lean
def PhyslibQuantumMechanics.QuantumFields.PairScattering.fieldState.{u_1, u_2, u_3, u_4} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {E : Type u_4}
  [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {Ω : E}
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω)
  (φ : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) : UniformSpace.Completion E
```

Definition:

```lean
def fieldState (φ : Pair V) : Completion E := pairMap M (positionPairs u v) h φ
```

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.field_scattering`

**In the field theory a boson and a fermion with a weak force fly apart freely after every
collision.** `S` and `T` are the kinetic energies of the modes. Every pair of particles has a motion
in time that solves the Schrödinger equation of the field. Long before and long after they meet,
each of the two moves freely on its own. The map `A` from the state before to the state after acts
on the relative motion alone.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.PairScattering.field_scattering.{u_1, u_2, u_3, u_4}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (W : PhyslibQuantumMechanics.Dynamics.ShortRange.Force V) {E : Type u_4} [DecidableEq B]
  [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {Ω : E}
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω)
  (hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite)
  (hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite) (hV : Module.finrank ℝ V = 3) {τ₁ τ₂ : ℝ}
  (h₁ : 0 < τ₁) (h₂ : 0 < τ₂) (hW : 27 * Real.pi ^ 3 * W.N ^ 2 * W.M ^ 2 < (τ₁ + τ₂) ^ 3)
  {S : B → ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  {T : F → ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (hS : ∀ (n : B), PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₁ (u n) (S n))
  (hT : ∀ (n : F), PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₂ (v n) (T n)) :
  ∃ A,
    ∀ (ψ : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)),
      ∃ Φ φ,
        Φ 0 = ψ ∧
          (∀ (t : ℝ) (w : E),
              HasDerivAt
                (fun s =>
                  inner ℂ (↑w)
                    (PhyslibQuantumMechanics.QuantumFields.PairScattering.fieldState u v M h (Φ s)))
                (-Complex.I *
                  inner ℂ
                    (PhyslibQuantumMechanics.QuantumFields.fieldHamiltonian M
                      (PhyslibQuantumMechanics.QuantumFields.positionPairs u v) hB hF S T
                      (fun a =>
                        (PhyslibQuantumMechanics.QuantumFields.PairScattering.pairCollision u v W τ₁
                              τ₂).force
                          (PhyslibQuantumMechanics.QuantumFields.product (u a.1) (v a.2)))
                      w)
                    (PhyslibQuantumMechanics.QuantumFields.PairScattering.fieldState u v M h (Φ t)))
                t) ∧
            Filter.Tendsto
                (fun t =>
                  ‖PhyslibQuantumMechanics.QuantumFields.PairScattering.fieldState u v M h (Φ t) -
                      PhyslibQuantumMechanics.QuantumFields.PairScattering.fieldState u v M h
                        ((PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree u v τ₁ τ₂ t) φ)‖)
                Filter.atBot (nhds 0) ∧
              Filter.Tendsto
                (fun t =>
                  ‖PhyslibQuantumMechanics.QuantumFields.PairScattering.fieldState u v M h (Φ t) -
                      PhyslibQuantumMechanics.QuantumFields.PairScattering.fieldState u v M h
                        ((PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree u v τ₁ τ₂ t)
                          (((PhyslibQuantumMechanics.QuantumFields.PairScattering.byRelative u v
                                  ⋯).lift
                              (PhyslibQuantumMechanics.Dynamics.Copies.asMap A))
                            φ))‖)
                Filter.atTop (nhds 0)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`
- `hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite`
- `hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite`
- `hV : Module.finrank ℝ V = 3`
- `h₁ : 0 < τ₁`
- `h₂ : 0 < τ₂`
- `hW : 27 * Real.pi ^ 3 * W.N ^ 2 * W.M ^ 2 < (τ₁ + τ₂) ^ 3`
- `hS : ∀ (n : B), PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₁ (u n) (S n)`
- `hT : ∀ (n : F), PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₂ (v n) (T n)`
