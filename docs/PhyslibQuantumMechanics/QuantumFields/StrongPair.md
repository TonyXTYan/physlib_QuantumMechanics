# A boson and a fermion with a force of any strength

Module `PhyslibQuantumMechanics.QuantumFields.StrongPair`, source [`PhyslibQuantumMechanics/QuantumFields/StrongPair.lean`](../../../PhyslibQuantumMechanics/QuantumFields/StrongPair.lean).

## Overview

`FieldScattering` shows that a boson and a fermion fly apart freely when the force between them is
weak. A strong force can also bind them. This file covers both: every state of the two is a part
where they stay bound and a part where they fly apart freely, and two that come in freely go out
freely. The centre of mass moves on its own in all of it. The result holds in the field theory of
the two species.

## Key results

* `pairCollision` : two particles with a potential of any strength between them, `pairForce_ae`.
* `pair_scattering` : **what comes in as two free particles goes out as two free particles.**
* `pair_exists_add` : **every state is a bound pair and two particles that fly apart.**
* `evolve_boundPair` : a bound pair moves as one free particle.
* `field_scattering`, `field_exists_add` : **the same in the field theory**, where each motion
  solves
  the Schrödinger equation of the field.

## Hypotheses

The potential between the two is measurable and at most `c/(1 + r²)` for some `c > 0`, however
large. Any dimension except zero, and two positive rates `τ = 2π²ħ/m`. For the field, also those of
`FieldScattering`: a vacuum, finitely many modes filled in each state of `E`, and a finite kinetic
energy for each mode, which `exists_kinetic_model` meets. A potential that is infinite at short
distance isn't covered, and states with more than two particles aren't treated here.

### The two particles

### `PhyslibQuantumMechanics.QuantumFields.StrongPair.pairCollision`

**Two particles with the potential `U` between them**, over `ħ`.

```lean
def PhyslibQuantumMechanics.QuantumFields.StrongPair.pairCollision.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {U : V → ℝ}
  (mU : Measurable U) {c : ℝ} (hc : 0 < c)
  (hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x) (τ₁ τ₂ : ℝ) :
  PhyslibQuantumMechanics.Dynamics.Collision ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)
```

Definition:

```lean
def pairCollision (τ₁ τ₂ : ℝ) : Collision (Pair V) :=
  Collision.ofForce (pairFree u v τ₁ τ₂) (pairFree_add u v τ₁ τ₂) (continuous_pairFree u v τ₁ τ₂)
    (apart (Complex.measurable_ofReal.comp mU) (StrongForce.norm_potential_le hc hU))
    (inner_mult _ _ fun _ => Complex.conj_ofReal _) hc (norm_mult_apply_le _ _)
```

### `PhyslibQuantumMechanics.QuantumFields.StrongPair.pairCollision_free`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.StrongPair.pairCollision_free.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {U : V → ℝ}
  (mU : Measurable U) {c : ℝ} (hc : 0 < c)
  (hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x)
  (τ₁ τ₂ t : ℝ) :
  (PhyslibQuantumMechanics.QuantumFields.StrongPair.pairCollision u v mU hc hU τ₁ τ₂).free t =
    PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree u v τ₁ τ₂ t
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `mU : Measurable U`
- `hc : 0 < c`
- `hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x`

### `PhyslibQuantumMechanics.QuantumFields.StrongPair.pairCollision_force`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.StrongPair.pairCollision_force.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {U : V → ℝ}
  (mU : Measurable U) {c : ℝ} (hc : 0 < c)
  (hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x) (τ₁ τ₂ : ℝ)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  (PhyslibQuantumMechanics.QuantumFields.StrongPair.pairCollision u v mU hc hU τ₁ τ₂).force x =
    (PhyslibQuantumMechanics.Dynamics.PairMotion.apart ⋯ ⋯) x
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `mU : Measurable U`
- `hc : 0 < c`
- `hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x`

### `PhyslibQuantumMechanics.QuantumFields.StrongPair.pairForce_ae`

The force multiplies the wave function by the potential at the distance of the particles.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.StrongPair.pairForce_ae.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {U : V → ℝ}
  (mU : Measurable U) {c : ℝ} (hc : 0 < c)
  (hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x) (τ₁ τ₂ : ℝ)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  ↑↑((PhyslibQuantumMechanics.QuantumFields.StrongPair.pairCollision u v mU hc hU τ₁ τ₂).force
          x) =ᵐ[PhyslibQuantumMechanics.Dynamics.PairMotion.both V]
    fun q => ↑(U (q.1 - q.2)) * ↑↑x q
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `mU : Measurable U`
- `hc : 0 < c`
- `hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x`

### `PhyslibQuantumMechanics.QuantumFields.StrongPair.free_copy`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.StrongPair.free_copy.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {U : V → ℝ}
  (mU : Measurable U) {c : ℝ} (hc : 0 < c)
  (hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x) {τ₁ τ₂ : ℝ}
  (h : 0 < τ₁ + τ₂) (t : ℝ) (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  ((PhyslibQuantumMechanics.QuantumFields.StrongPair.pairCollision u v mU hc hU τ₁ τ₂).free t) x =
    (PhyslibQuantumMechanics.QuantumFields.PairScattering.centreFree u v h t)
      (((PhyslibQuantumMechanics.QuantumFields.PairScattering.byRelative u v h).lift
          (PhyslibQuantumMechanics.Dynamics.Copies.asMap
            ((PhyslibQuantumMechanics.Dynamics.StrongForce.collision mU hc hU (τ₁ + τ₂)).free t)))
        x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `mU : Measurable U`
- `hc : 0 < c`
- `hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x`
- `h : 0 < τ₁ + τ₂`

### `PhyslibQuantumMechanics.QuantumFields.StrongPair.force_copy`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.StrongPair.force_copy.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {U : V → ℝ}
  (mU : Measurable U) {c : ℝ} (hc : 0 < c)
  (hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x) {τ₁ τ₂ : ℝ}
  (h : 0 < τ₁ + τ₂) (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  (PhyslibQuantumMechanics.QuantumFields.StrongPair.pairCollision u v mU hc hU τ₁ τ₂).force x =
    ((PhyslibQuantumMechanics.QuantumFields.PairScattering.byRelative u v h).lift
        (PhyslibQuantumMechanics.Dynamics.StrongForce.collision mU hc hU (τ₁ + τ₂)).force)
      x
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `mU : Measurable U`
- `hc : 0 < c`
- `hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x`
- `h : 0 < τ₁ + τ₂`

### `PhyslibQuantumMechanics.QuantumFields.StrongPair.pair_scattering`

**Two particles with a force of any strength: what comes in freely goes out freely.** The map
from the state before to the state after is that of the relative motion alone.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.StrongPair.pair_scattering.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Nontrivial V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {U : V → ℝ}
  (mU : Measurable U) {c : ℝ} (hc : 0 < c)
  (hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x) {τ₁ τ₂ : ℝ}
  (h : 0 < τ₁ + τ₂) :
  ∃ S,
    (∀ (χ : ℝ → ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
        (φ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)),
        (PhyslibQuantumMechanics.Dynamics.StrongForce.collision mU hc hU (τ₁ + τ₂)).IsMotion χ →
          (Filter.Tendsto χ Filter.atBot (nhds φ) ↔ Filter.Tendsto χ Filter.atTop (nhds (S φ)))) ∧
      ∀ (φ : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)),
        ∃ χ,
          (PhyslibQuantumMechanics.QuantumFields.StrongPair.pairCollision u v mU hc hU τ₁
                  τ₂).IsMotion
              χ ∧
            Filter.Tendsto χ Filter.atBot (nhds φ) ∧
              Filter.Tendsto χ Filter.atTop
                (nhds
                  (((PhyslibQuantumMechanics.QuantumFields.PairScattering.byRelative u v h).lift
                      (PhyslibQuantumMechanics.Dynamics.Copies.asMap S))
                    φ))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`
- `[Countable F]`
- `mU : Measurable U`
- `hc : 0 < c`
- `hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x`
- `h : 0 < τ₁ + τ₂`

### `PhyslibQuantumMechanics.QuantumFields.StrongPair.boundPairs`

**The bound pairs**: the relative motion is bound, and the centre of mass is in any state.

```lean
def PhyslibQuantumMechanics.QuantumFields.StrongPair.boundPairs.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {U : V → ℝ}
  (mU : Measurable U) {c : ℝ} (hc : 0 < c)
  (hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x) {τ₁ τ₂ : ℝ}
  (h : 0 < τ₁ + τ₂) : Submodule ℂ ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)
```

Definition:

```lean
def boundPairs : Submodule ℂ (Pair V) :=
  Strong.boundPart (StrongForce.collision mU hc hU (τ₁ + τ₂)) (byRelative u v h)
```

### `PhyslibQuantumMechanics.QuantumFields.StrongPair.pair_exists_add`

**Every state of two particles is a bound pair and two particles that fly apart freely**, at
right angles to each other.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.StrongPair.pair_exists_add.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Nontrivial V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {U : V → ℝ}
  (mU : Measurable U) {c : ℝ} (hc : 0 < c)
  (hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x) {τ₁ τ₂ : ℝ}
  (h : 0 < τ₁ + τ₂) (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  ∃ b y φ φ',
    x = b + y ∧
      b ∈ PhyslibQuantumMechanics.QuantumFields.StrongPair.boundPairs u v mU hc hU h ∧
        inner ℂ b y = 0 ∧
          Filter.Tendsto
              ((PhyslibQuantumMechanics.QuantumFields.StrongPair.pairCollision u v mU hc hU τ₁
                    τ₂).path
                y)
              Filter.atBot (nhds φ) ∧
            Filter.Tendsto
              ((PhyslibQuantumMechanics.QuantumFields.StrongPair.pairCollision u v mU hc hU τ₁
                    τ₂).path
                y)
              Filter.atTop (nhds φ')
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`
- `[Countable F]`
- `mU : Measurable U`
- `hc : 0 < c`
- `hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x`
- `h : 0 < τ₁ + τ₂`

### `PhyslibQuantumMechanics.QuantumFields.StrongPair.evolve_boundPair`

**A bound pair moves as one free particle.** The bound state `w` only turns its phase, and the
centre of mass moves freely.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.StrongPair.evolve_boundPair.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {U : V → ℝ}
  (mU : Measurable U) {c : ℝ} (hc : 0 < c)
  (hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x) {τ₁ τ₂ : ℝ}
  (h : 0 < τ₁ + τ₂) {w : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)} {E : ℝ}
  (hw :
    ∀ (t : ℝ),
      ((PhyslibQuantumMechanics.Dynamics.StrongForce.collision mU hc hU (τ₁ + τ₂)).evolve t) w =
        Complex.exp (-↑(E * t) * Complex.I) • w)
  (n : F) (t : ℝ) :
  ((PhyslibQuantumMechanics.QuantumFields.StrongPair.pairCollision u v mU hc hU τ₁ τ₂).evolve t)
      (((PhyslibQuantumMechanics.QuantumFields.PairScattering.byRelative u v h).J n) w) =
    Complex.exp (-↑(E * t) * Complex.I) •
      (PhyslibQuantumMechanics.QuantumFields.PairScattering.centreFree u v h t)
        (((PhyslibQuantumMechanics.QuantumFields.PairScattering.byRelative u v h).J n) w)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `mU : Measurable U`
- `hc : 0 < c`
- `hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x`
- `h : 0 < τ₁ + τ₂`
- `hw : ∀ (t : ℝ), ((PhyslibQuantumMechanics.Dynamics.StrongForce.collision mU hc hU (τ₁ + τ₂)).evolve t) w = Complex.exp (-↑(E * t) * Complex.I) • w`

### The field

### `PhyslibQuantumMechanics.QuantumFields.StrongPair.SolvesField`

The wave function `Φ` of a boson and a fermion solves the Schrödinger equation of the field,
tested against every state of `E`. `S` and `T` are the kinetic energies of the modes.

```lean
def PhyslibQuantumMechanics.QuantumFields.StrongPair.SolvesField.{u_1, u_2, u_3, u_4} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {U : V → ℝ}
  (mU : Measurable U) {c : ℝ} (hc : 0 < c)
  (hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x) {E : Type u_4}
  [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {Ω : E}
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω)
  (hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite)
  (hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite)
  (S : B → ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (T : F → ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (τ₁ τ₂ : ℝ)
  (Φ : ℝ → ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) : Prop
```

Definition:

```lean
def SolvesField (S : B → Wave V) (T : F → Wave V) (τ₁ τ₂ : ℝ) (Φ : ℝ → Pair V) : Prop :=
  ∀ t (w : E), HasDerivAt (fun s => ⟪(w : Completion E), fieldState u v M h (Φ s)⟫_ℂ)
    (-I * ⟪fieldHamiltonian M (positionPairs u v) hB hF S T
      (fun a => (pairCollision u v mU hc hU τ₁ τ₂).force (product (u a.1) (v a.2))) w,
        fieldState u v M h (Φ t)⟫_ℂ) t
```

### `PhyslibQuantumMechanics.QuantumFields.StrongPair.solvesField`

Every motion of the two particles solves the field equation.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.StrongPair.solvesField.{u_1, u_2, u_3, u_4} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {U : V → ℝ}
  (mU : Measurable U) {c : ℝ} (hc : 0 < c)
  (hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x) {E : Type u_4}
  [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {Ω : E}
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω)
  (hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite)
  (hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite) {τ₁ τ₂ : ℝ} (h₁ : 0 < τ₁) (h₂ : 0 < τ₂)
  {S : B → ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  {T : F → ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (hS : ∀ (n : B), PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₁ (u n) (S n))
  (hT : ∀ (n : F), PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₂ (v n) (T n))
  {χ : ℝ → ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)}
  (hχ :
    (PhyslibQuantumMechanics.QuantumFields.StrongPair.pairCollision u v mU hc hU τ₁ τ₂).IsMotion
      χ) :
  PhyslibQuantumMechanics.QuantumFields.StrongPair.SolvesField u v mU hc hU M h hB hF S T τ₁ τ₂
    (PhyslibQuantumMechanics.QuantumFields.PairScattering.state u v τ₁ τ₂ χ)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `mU : Measurable U`
- `hc : 0 < c`
- `hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x`
- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`
- `hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite`
- `hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite`
- `h₁ : 0 < τ₁`
- `h₂ : 0 < τ₂`
- `hS : ∀ (n : B), PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₁ (u n) (S n)`
- `hT : ∀ (n : F), PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₂ (v n) (T n)`
- `hχ : (PhyslibQuantumMechanics.QuantumFields.StrongPair.pairCollision u v mU hc hU τ₁ τ₂).IsMotion χ`

### `PhyslibQuantumMechanics.QuantumFields.StrongPair.tendsto_field`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.StrongPair.tendsto_field.{u_1, u_2, u_3, u_4} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {E : Type u_4}
  [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {Ω : E}
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω) {τ₁ τ₂ : ℝ}
  {χ : ℝ → ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)} {l : Filter ℝ}
  {η : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)} (hη : Filter.Tendsto χ l (nhds η)) :
  Filter.Tendsto
    (fun t =>
      ‖PhyslibQuantumMechanics.QuantumFields.PairScattering.fieldState u v M h
            (PhyslibQuantumMechanics.QuantumFields.PairScattering.state u v τ₁ τ₂ χ t) -
          PhyslibQuantumMechanics.QuantumFields.PairScattering.fieldState u v M h
            ((PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree u v τ₁ τ₂ t) η)‖)
    l (nhds 0)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`
- `hη : Filter.Tendsto χ l (nhds η)`

### `PhyslibQuantumMechanics.QuantumFields.StrongPair.field_scattering`

**In the field theory a boson and a fermion that come in freely go out freely, whatever the
strength of the force between them.** For every free pair `φ` there is a solution `Φ` of the
Schrödinger equation of the field that is the free pair `φ` long before the collision, and long
after it the free pair with the relative motion changed by `A`.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.StrongPair.field_scattering.{u_1, u_2, u_3, u_4}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {U : V → ℝ}
  (mU : Measurable U) {c : ℝ} (hc : 0 < c)
  (hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x) {E : Type u_4}
  [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {Ω : E}
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω)
  (hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite)
  (hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite) {τ₁ τ₂ : ℝ} (h₁ : 0 < τ₁) (h₂ : 0 < τ₂)
  {S : B → ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  {T : F → ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (hS : ∀ (n : B), PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₁ (u n) (S n))
  (hT : ∀ (n : F), PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₂ (v n) (T n)) :
  ∃ A,
    ∀ (φ : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)),
      ∃ Φ,
        PhyslibQuantumMechanics.QuantumFields.StrongPair.SolvesField u v mU hc hU M h hB hF S T τ₁
            τ₂ Φ ∧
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
- `[Nontrivial V]`
- `[Countable F]`
- `mU : Measurable U`
- `hc : 0 < c`
- `hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x`
- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`
- `hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite`
- `hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite`
- `h₁ : 0 < τ₁`
- `h₂ : 0 < τ₂`
- `hS : ∀ (n : B), PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₁ (u n) (S n)`
- `hT : ∀ (n : F), PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₂ (v n) (T n)`

### `PhyslibQuantumMechanics.QuantumFields.StrongPair.field_exists_add`

**Every state of the field with one boson and one fermion is a bound pair and two particles that
fly apart freely**, at right angles to each other. Each of the two parts has a motion `Φb`, `Φy`
that solves the Schrödinger equation of the field.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.StrongPair.field_exists_add.{u_1, u_2, u_3, u_4}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {U : V → ℝ}
  (mU : Measurable U) {c : ℝ} (hc : 0 < c)
  (hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x) {E : Type u_4}
  [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {Ω : E}
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω)
  (hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite)
  (hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite) {τ₁ τ₂ : ℝ} (h₁ : 0 < τ₁) (h₂ : 0 < τ₂)
  {S : B → ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  {T : F → ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (hS : ∀ (n : B), PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₁ (u n) (S n))
  (hT : ∀ (n : F), PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₂ (v n) (T n))
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  ∃ Φb Φy φ φ',
    ψ = Φb 0 + Φy 0 ∧
      Φb 0 ∈ PhyslibQuantumMechanics.QuantumFields.StrongPair.boundPairs u v mU hc hU ⋯ ∧
        inner ℂ (Φb 0) (Φy 0) = 0 ∧
          PhyslibQuantumMechanics.QuantumFields.StrongPair.SolvesField u v mU hc hU M h hB hF S T τ₁
              τ₂ Φb ∧
            PhyslibQuantumMechanics.QuantumFields.StrongPair.SolvesField u v mU hc hU M h hB hF S T
                τ₁ τ₂ Φy ∧
              Filter.Tendsto
                  (fun t =>
                    ‖PhyslibQuantumMechanics.QuantumFields.PairScattering.fieldState u v M h
                          (Φy t) -
                        PhyslibQuantumMechanics.QuantumFields.PairScattering.fieldState u v M h
                          ((PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree u v τ₁ τ₂ t) φ)‖)
                  Filter.atBot (nhds 0) ∧
                Filter.Tendsto
                  (fun t =>
                    ‖PhyslibQuantumMechanics.QuantumFields.PairScattering.fieldState u v M h
                          (Φy t) -
                        PhyslibQuantumMechanics.QuantumFields.PairScattering.fieldState u v M h
                          ((PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree u v τ₁ τ₂ t) φ')‖)
                  Filter.atTop (nhds 0)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`
- `[Countable F]`
- `mU : Measurable U`
- `hc : 0 < c`
- `hU : ∀ (x : V), |U x| ≤ c * PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x`
- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`
- `hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite`
- `hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite`
- `h₁ : 0 < τ₁`
- `h₂ : 0 < τ₂`
- `hS : ∀ (n : B), PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₁ (u n) (S n)`
- `hT : ∀ (n : F), PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₂ (v n) (T n)`
