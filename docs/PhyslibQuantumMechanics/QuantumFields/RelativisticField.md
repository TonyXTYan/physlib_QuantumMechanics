# A free relativistic field in a box, and why it needs both of its halves

Module `PhyslibQuantumMechanics.QuantumFields.RelativisticField`, source [`PhyslibQuantumMechanics/QuantumFields/RelativisticField.lean`](../../../PhyslibQuantumMechanics/QuantumFields/RelativisticField.lean).

## Overview

A relativistic field of spin 0 is `Φ(x) = Φ⁺(x) + Φ⁻(x)`. The first half removes a particle and the
second, its adjoint, adds one. This file keeps finitely many modes, as in a box with a cut-off.

Two measurements at the same time and at different places should not disturb each other. For a field
that means a vanishing commutator. The half that removes particles does not have this property. The
sum of the two halves does, already with a cut-off.

## Key results

* `commutator_realField` : `[Φ(x), Φ(y)] = D(x, y) - D(y, x)`, a number, with
  `D(x, y) = ∑ u_p(x) ū_p(y)`.
* `commutator_halves` : `[Φ⁺(x), Φ⁻(y)] = D(x, y)`.
* `equalTime_commute` : for plane waves `Φ(x, t)` and `Φ(y, t)` commute, for every `x` and `y`.
* `halves_not_local` : with two opposite momenta there are two places at the same time where the
  halves don't commute.
* `vacuum_correlation` : `⟨0|Φ(x) Φ(y)|0⟩ = D(x, y)`. Empty space has correlations.

## Hypotheses

There are finitely many modes. For the equal-time result every momentum `k` comes with `-k`, and
both have the same amplitude. A relativistic field has the amplitudes `1/√(2ω_p Ω)`, which fits.
A cut-off spoils commuting at other spacelike separations, because it is not the same for a moving
observer. `RelativisticCausality` has that result without a cut-off.

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.twoPoint`

The sum over modes `D(x, y) = ∑ u_p(x) ū_p(y)`.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.twoPoint.{u_1, u_3} {B : Type u_1} {X : Type u_3}
  [Fintype B] (u : B → X → ℂ) (x y : X) : ℂ
```

Definition:

```lean
def twoPoint (u : B → X → ℂ) (x y : X) : ℂ := ∑ p, u p x * conj (u p y)
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.removing`

The half of the field that removes a particle.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.removing.{u_1, u_2, u_3} {B : Type u_1}
  {E : Type u_2} {X : Type u_3} [DecidableEq B] [Fintype B] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (u : B → X → ℂ)
  (x : X) : Module.End ℂ E
```

Definition:

```lean
def removing (u : B → X → ℂ) (x : X) : Module.End ℂ E := ∑ p, u p x • M.ann p
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.adding`

The half of the field that adds a particle.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.adding.{u_1, u_2, u_3} {B : Type u_1}
  {E : Type u_2} {X : Type u_3} [DecidableEq B] [Fintype B] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (u : B → X → ℂ)
  (x : X) : Module.End ℂ E
```

Definition:

```lean
def adding (u : B → X → ℂ) (x : X) : Module.End ℂ E := ∑ p, conj (u p x) • M.cre p
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.realField`

The relativistic field of spin 0.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.realField.{u_1, u_2, u_3} {B : Type u_1}
  {E : Type u_2} {X : Type u_3} [DecidableEq B] [Fintype B] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (u : B → X → ℂ)
  (x : X) : Module.End ℂ E
```

Definition:

```lean
def realField (u : B → X → ℂ) (x : X) : Module.End ℂ E := removing M u x + adding M u x
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.inner_realField`

The field is symmetric, so it can be measured.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.inner_realField.{u_1, u_2, u_3} {B : Type u_1}
  {E : Type u_2} {X : Type u_3} [DecidableEq B] [Fintype B] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (u : B → X → ℂ)
  (x : X) (a b : E) :
  inner ℂ ((PhyslibQuantumMechanics.QuantumFields.Relativistic.realField M u x) a) b =
    inner ℂ a ((PhyslibQuantumMechanics.QuantumFields.Relativistic.realField M u x) b)
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.commutator_halves`

**The two halves don't commute**: the commutator is the sum over modes.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.commutator_halves.{u_1, u_2, u_3} {B : Type u_1}
  {E : Type u_2} {X : Type u_3} [DecidableEq B] [Fintype B] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (u : B → X → ℂ)
  (x y : X) :
  PhyslibQuantumMechanics.QuantumFields.Relativistic.removing M u x *
        PhyslibQuantumMechanics.QuantumFields.Relativistic.adding M u y -
      PhyslibQuantumMechanics.QuantumFields.Relativistic.adding M u y *
        PhyslibQuantumMechanics.QuantumFields.Relativistic.removing M u x =
    PhyslibQuantumMechanics.QuantumFields.Relativistic.twoPoint u x y • 1
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.removing_comm`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.removing_comm.{u_1, u_2, u_3} {B : Type u_1}
  {E : Type u_2} {X : Type u_3} [DecidableEq B] [Fintype B] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (u : B → X → ℂ)
  (x y : X) :
  PhyslibQuantumMechanics.QuantumFields.Relativistic.removing M u x *
      PhyslibQuantumMechanics.QuantumFields.Relativistic.removing M u y =
    PhyslibQuantumMechanics.QuantumFields.Relativistic.removing M u y *
      PhyslibQuantumMechanics.QuantumFields.Relativistic.removing M u x
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.adding_comm`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.adding_comm.{u_1, u_2, u_3} {B : Type u_1}
  {E : Type u_2} {X : Type u_3} [DecidableEq B] [Fintype B] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (u : B → X → ℂ)
  (x y : X) :
  PhyslibQuantumMechanics.QuantumFields.Relativistic.adding M u x *
      PhyslibQuantumMechanics.QuantumFields.Relativistic.adding M u y =
    PhyslibQuantumMechanics.QuantumFields.Relativistic.adding M u y *
      PhyslibQuantumMechanics.QuantumFields.Relativistic.adding M u x
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.commutator_realField`

**The commutator of the whole field is a number**, the difference of two sums over modes.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.commutator_realField.{u_1, u_2, u_3}
  {B : Type u_1} {E : Type u_2} {X : Type u_3} [DecidableEq B] [Fintype B] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (u : B → X → ℂ)
  (x y : X) :
  PhyslibQuantumMechanics.QuantumFields.Relativistic.realField M u x *
        PhyslibQuantumMechanics.QuantumFields.Relativistic.realField M u y -
      PhyslibQuantumMechanics.QuantumFields.Relativistic.realField M u y *
        PhyslibQuantumMechanics.QuantumFields.Relativistic.realField M u x =
    (PhyslibQuantumMechanics.QuantumFields.Relativistic.twoPoint u x y -
        PhyslibQuantumMechanics.QuantumFields.Relativistic.twoPoint u y x) •
      1
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.vacuum_correlation`

**Empty space has correlations.**

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.vacuum_correlation.{u_1, u_2, u_3} {B : Type u_1}
  {E : Type u_2} {X : Type u_3} [DecidableEq B] [Fintype B] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) {Ω : E}
  (hΩ : ∀ (p : B), (M.ann p) Ω = 0) (h1 : ‖Ω‖ = 1) (u : B → X → ℂ) (x y : X) :
  inner ℂ Ω
      ((PhyslibQuantumMechanics.QuantumFields.Relativistic.realField M u x)
        ((PhyslibQuantumMechanics.QuantumFields.Relativistic.realField M u y) Ω)) =
    PhyslibQuantumMechanics.QuantumFields.Relativistic.twoPoint u x y
```

Hypotheses:

- `hΩ : ∀ (p : B), (M.ann p) Ω = 0`
- `h1 : ‖Ω‖ = 1`

### Plane waves

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.planeWave`

The plane wave of momentum `k p` and frequency `ω p`, with amplitude `c p`. A point of `X` is a
place and a time.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.planeWave.{u_1, u_4} {B : Type u_1}
  {ι : Type u_4} [Fintype ι] (c ω : B → ℝ) (k : B → ι → ℝ) (p : B) (x : (ι → ℝ) × ℝ) : ℂ
```

Definition:

```lean
def planeWave (c ω : B → ℝ) (k : B → ι → ℝ) (p : B) (x : (ι → ℝ) × ℝ) : ℂ :=
  c p * Complex.exp (((∑ i, k p i * x.1 i - ω p * x.2 : ℝ) : ℂ) * Complex.I)
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.planeWave_mul_conj`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.planeWave_mul_conj.{u_1, u_4} {B : Type u_1}
  {ι : Type u_4} [Fintype ι] (c ω : B → ℝ) (k : B → ι → ℝ) (p : B) (x y : ι → ℝ) (t : ℝ) :
  PhyslibQuantumMechanics.QuantumFields.Relativistic.planeWave c ω k p (x, t) *
      (starRingEnd ℂ)
        (PhyslibQuantumMechanics.QuantumFields.Relativistic.planeWave c ω k p (y, t)) =
    ↑(c p) ^ 2 * Complex.exp (↑(∑ i, k p i * (x i - y i)) * Complex.I)
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.twoPoint_symm`

At equal times the sum over modes doesn't change when the two places are exchanged, because
every momentum comes with its opposite.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.twoPoint_symm.{u_1, u_4} {B : Type u_1}
  [Fintype B] {ι : Type u_4} [Fintype ι] {c ω : B → ℝ} {k : B → ι → ℝ} (σ : Equiv.Perm B)
  (hc : ∀ (p : B), c (σ p) = c p) (hk : ∀ (p : B), k (σ p) = -k p) (x y : ι → ℝ) (t : ℝ) :
  PhyslibQuantumMechanics.QuantumFields.Relativistic.twoPoint
      (PhyslibQuantumMechanics.QuantumFields.Relativistic.planeWave c ω k) (x, t) (y, t) =
    PhyslibQuantumMechanics.QuantumFields.Relativistic.twoPoint
      (PhyslibQuantumMechanics.QuantumFields.Relativistic.planeWave c ω k) (y, t) (x, t)
```

Hypotheses:

- `hc : ∀ (p : B), c (σ p) = c p`
- `hk : ∀ (p : B), k (σ p) = -k p`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.equalTime_commute`

**Measurements at the same time don't disturb each other**, wherever they are, with a cut-off on
the modes too.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.equalTime_commute.{u_1, u_2, u_4} {B : Type u_1}
  {E : Type u_2} [DecidableEq B] [Fintype B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) {ι : Type u_4} [Fintype ι]
  {c ω : B → ℝ} {k : B → ι → ℝ} (σ : Equiv.Perm B) (hc : ∀ (p : B), c (σ p) = c p)
  (hk : ∀ (p : B), k (σ p) = -k p) (x y : ι → ℝ) (t : ℝ) :
  Commute
    (PhyslibQuantumMechanics.QuantumFields.Relativistic.realField M
      (PhyslibQuantumMechanics.QuantumFields.Relativistic.planeWave c ω k) (x, t))
    (PhyslibQuantumMechanics.QuantumFields.Relativistic.realField M
      (PhyslibQuantumMechanics.QuantumFields.Relativistic.planeWave c ω k) (y, t))
```

Hypotheses:

- `hc : ∀ (p : B), c (σ p) = c p`
- `hk : ∀ (p : B), k (σ p) = -k p`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.halves_not_local`

**The half that removes particles is not local.** With the two momenta `1` and `-1` on a line
the halves at the places `x` and `0` have the commutator `2 c² cos x`, which is not zero for
`x = 1`.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.halves_not_local {c : ℝ} (hc : c ≠ 0)
  (ω : Bool → ℝ) (t : ℝ) :
  have u :=
    PhyslibQuantumMechanics.QuantumFields.Relativistic.planeWave (fun x => c) ω fun b x =>
      if b = true then 1 else -1;
  (∀ (x : ℝ),
      PhyslibQuantumMechanics.QuantumFields.Relativistic.twoPoint u (fun x_1 => x, t)
          (fun x => 0, t) =
        2 * ↑c ^ 2 * ↑(Real.cos x)) ∧
    PhyslibQuantumMechanics.QuantumFields.Relativistic.twoPoint u (fun x => 1, t) (fun x => 0, t) ≠
      0
```

Hypotheses:

- `hc : c ≠ 0`
