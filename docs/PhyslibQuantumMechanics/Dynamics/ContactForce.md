# Two atoms that act on each other only where they touch

Module `PhyslibQuantumMechanics.Dynamics.ContactForce`, source [`PhyslibQuantumMechanics/Dynamics/ContactForce.lean`](../../../PhyslibQuantumMechanics/Dynamics/ContactForce.lean).

## Overview

A contact force between two atoms acts only when they are at the same place. In three dimensions it
can't be added to the energy as it stands, and in `ContactCoupling` it needs a cut-off. This file
builds it without one. The states are square-integrable functions of the relative momentum `p`, with
the units `ħ = 1` and twice the reduced mass `1`, so that free atoms have the energy `p²`.

What is built is the inverse of `H + κ²`. It is the one for free atoms plus one term, which only
holds the wave that comes out of the point of contact. The whole force is in one number, the
scattering length `1/α`. The energy `H` itself is the same for every `κ`, it gives each state a
motion in time, and it binds a pair exactly if the scattering length is positive.

## Key results

* `resolvent` : the inverse of `H + κ²`.
* `resolvent_sub` : all these inverses belong to one energy.
* `inner_resolvent`, `resolvent_injective` : it is self-adjoint and loses no state.
* `bound_pair`, `bound_pair_unique` : **the atoms bind exactly if the scattering length is
  positive, and then with the energy `-α²` only.**
* `exists_motion` : **every state has a motion in time, without a cut-off.**

## Hypotheses

Three dimensions, two atoms, and only their relative motion. `α` is any real number, and `α = 0`
stands for an infinite scattering length. That `1/α` is the scattering length is shown by the
strength in `ContactCutoff`, whose sum is renormalised as in `ContactCoupling`, and not by solving
for the scattered wave. How the atoms move long after the collision isn't treated here.

### Free atoms

### `PhyslibQuantumMechanics.Dynamics.Contact.aesm_green`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.aesm_green.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {κ : ℝ}
  (hκ : 0 < κ) :
  MeasureTheory.AEStronglyMeasurable
    (fun p => ↑(PhyslibQuantumMechanics.Dynamics.Contact.green κ p)) MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.Dynamics.Contact.memLp_green`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.memLp_green.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (hV : Module.finrank ℝ V = 3) {κ : ℝ} (hκ : 0 < κ) :
  MeasureTheory.MemLp (fun p => ↑(PhyslibQuantumMechanics.Dynamics.Contact.green κ p)) 2
    MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.Dynamics.Contact.greenWave`

The wave with the energy `-κ²` that comes from the point of contact, as a function of the
momentum.

```lean
def PhyslibQuantumMechanics.Dynamics.Contact.greenWave.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (hV : Module.finrank ℝ V = 3) {κ : ℝ} (hκ : 0 < κ) :
  ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Definition:

```lean
def greenWave (hV : Module.finrank ℝ V = 3) {κ : ℝ} (hκ : 0 < κ) : Wave V :=
  (memLp_green hV hκ).toLp
```

### `PhyslibQuantumMechanics.Dynamics.Contact.greenWave_ae`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.greenWave_ae.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (hV : Module.finrank ℝ V = 3) {κ : ℝ} (hκ : 0 < κ) :
  ↑↑(PhyslibQuantumMechanics.Dynamics.Contact.greenWave hV hκ) =ᵐ[MeasureTheory.volume] fun p =>
    ↑(PhyslibQuantumMechanics.Dynamics.Contact.green κ p)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.Dynamics.Contact.free`

The inverse of `p² + κ²`.

```lean
def PhyslibQuantumMechanics.Dynamics.Contact.free.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {κ : ℝ}
  (hκ : 0 < κ) :
  ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Definition:

```lean
def free {κ : ℝ} (hκ : 0 < κ) : Wave V →L[ℂ] Wave V :=
  times (fun p => (green κ p : ℂ)) (κ ^ 2)⁻¹ (aesm_green hκ) fun p => by
    rw [Complex.norm_real, Real.norm_of_nonneg (green_pos hκ p).le]; exact green_le hκ p
```

### `PhyslibQuantumMechanics.Dynamics.Contact.free_ae`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.free_ae.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {κ : ℝ}
  (hκ : 0 < κ) (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  ↑↑((PhyslibQuantumMechanics.Dynamics.Contact.free hκ) ψ) =ᵐ[MeasureTheory.volume] fun p =>
    ↑(PhyslibQuantumMechanics.Dynamics.Contact.green κ p) * ↑↑ψ p
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.Dynamics.Contact.inner_free`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.inner_free.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {κ : ℝ}
  (hκ : 0 < κ) (ψ φ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  inner ℂ ((PhyslibQuantumMechanics.Dynamics.Contact.free hκ) ψ) φ =
    inner ℂ ψ ((PhyslibQuantumMechanics.Dynamics.Contact.free hκ) φ)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.Dynamics.Contact.green_sub'`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.green_sub'.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  {κ l : ℝ} (hκ : 0 < κ) (hl : 0 < l) (p : V) :
  ↑(l ^ 2 - κ ^ 2) *
      (↑(PhyslibQuantumMechanics.Dynamics.Contact.green κ p) *
        ↑(PhyslibQuantumMechanics.Dynamics.Contact.green l p)) =
    ↑(PhyslibQuantumMechanics.Dynamics.Contact.green κ p) -
      ↑(PhyslibQuantumMechanics.Dynamics.Contact.green l p)
```

Hypotheses:

- `hκ : 0 < κ`
- `hl : 0 < l`

### `PhyslibQuantumMechanics.Dynamics.Contact.free_free`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.free_free.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {κ l : ℝ}
  (hκ : 0 < κ) (hl : 0 < l) (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  ↑(l ^ 2 - κ ^ 2) •
      (PhyslibQuantumMechanics.Dynamics.Contact.free hκ)
        ((PhyslibQuantumMechanics.Dynamics.Contact.free hl) ψ) =
    (PhyslibQuantumMechanics.Dynamics.Contact.free hκ) ψ -
      (PhyslibQuantumMechanics.Dynamics.Contact.free hl) ψ
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hκ : 0 < κ`
- `hl : 0 < l`

### `PhyslibQuantumMechanics.Dynamics.Contact.free_greenWave`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.free_greenWave.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (hV : Module.finrank ℝ V = 3) {κ l : ℝ} (hκ : 0 < κ) (hl : 0 < l) :
  ↑(l ^ 2 - κ ^ 2) •
      (PhyslibQuantumMechanics.Dynamics.Contact.free hκ)
        (PhyslibQuantumMechanics.Dynamics.Contact.greenWave hV hl) =
    PhyslibQuantumMechanics.Dynamics.Contact.greenWave hV hκ -
      PhyslibQuantumMechanics.Dynamics.Contact.greenWave hV hl
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `hκ : 0 < κ`
- `hl : 0 < l`

### `PhyslibQuantumMechanics.Dynamics.Contact.inner_greenWave`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.inner_greenWave.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (hV : Module.finrank ℝ V = 3) {κ l : ℝ} (hκ : 0 < κ) (hl : 0 < l) :
  ↑(l ^ 2 - κ ^ 2) *
      inner ℂ (PhyslibQuantumMechanics.Dynamics.Contact.greenWave hV hκ)
        (PhyslibQuantumMechanics.Dynamics.Contact.greenWave hV hl) =
    ↑(2 * Real.pi ^ 2 * (l - κ))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `hκ : 0 < κ`
- `hl : 0 < l`

### The contact

### `PhyslibQuantumMechanics.Dynamics.Contact.answer`

How strongly the contact answers a wave with the energy `-κ²`. Here `α` is the inverse of the
scattering length.

```lean
def PhyslibQuantumMechanics.Dynamics.Contact.answer (α κ : ℝ) : ℂ
```

Definition:

```lean
def answer (α κ : ℝ) : ℂ := ((2 * Real.pi ^ 2 * (α - κ) : ℝ) : ℂ)
```

### `PhyslibQuantumMechanics.Dynamics.Contact.answer_ne_zero`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.answer_ne_zero {α κ : ℝ} (h : κ ≠ α) :
  PhyslibQuantumMechanics.Dynamics.Contact.answer α κ ≠ 0
```

Hypotheses:

- `h : κ ≠ α`

### `PhyslibQuantumMechanics.Dynamics.Contact.resolvent`

**The inverse of `H + κ²` for two atoms with a point contact of scattering length `1/α`.**

```lean
def PhyslibQuantumMechanics.Dynamics.Contact.resolvent.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (hV : Module.finrank ℝ V = 3) (α : ℝ) {κ : ℝ} (hκ : 0 < κ) :
  ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Definition:

```lean
def resolvent (hV : Module.finrank ℝ V = 3) (α : ℝ) {κ : ℝ} (hκ : 0 < κ) : Wave V →L[ℂ] Wave V :=
  free hκ - (answer α κ)⁻¹ • InnerProductSpace.rankOne ℂ (greenWave hV hκ) (greenWave hV hκ)
```

### `PhyslibQuantumMechanics.Dynamics.Contact.resolvent_apply`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.resolvent_apply.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (hV : Module.finrank ℝ V = 3) (α : ℝ) {κ : ℝ} (hκ : 0 < κ)
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  (PhyslibQuantumMechanics.Dynamics.Contact.resolvent hV α hκ) ψ =
    (PhyslibQuantumMechanics.Dynamics.Contact.free hκ) ψ -
      ((PhyslibQuantumMechanics.Dynamics.Contact.answer α κ)⁻¹ *
          inner ℂ (PhyslibQuantumMechanics.Dynamics.Contact.greenWave hV hκ) ψ) •
        PhyslibQuantumMechanics.Dynamics.Contact.greenWave hV hκ
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.Dynamics.Contact.conj_answer`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.conj_answer (α κ : ℝ) :
  (starRingEnd ℂ) (PhyslibQuantumMechanics.Dynamics.Contact.answer α κ) =
    PhyslibQuantumMechanics.Dynamics.Contact.answer α κ
```

### `PhyslibQuantumMechanics.Dynamics.Contact.inner_resolvent`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.inner_resolvent.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (hV : Module.finrank ℝ V = 3) (α : ℝ) {κ : ℝ} (hκ : 0 < κ)
  (ψ φ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  inner ℂ ((PhyslibQuantumMechanics.Dynamics.Contact.resolvent hV α hκ) ψ) φ =
    inner ℂ ψ ((PhyslibQuantumMechanics.Dynamics.Contact.resolvent hV α hκ) φ)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.Dynamics.Contact.resolvent_sub`

**All these inverses belong to one energy.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.resolvent_sub.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (hV : Module.finrank ℝ V = 3) {α κ l : ℝ} (hκ : 0 < κ) (hl : 0 < l) (h1 : κ ≠ α) (h2 : l ≠ α)
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  (PhyslibQuantumMechanics.Dynamics.Contact.resolvent hV α hκ) ψ -
      (PhyslibQuantumMechanics.Dynamics.Contact.resolvent hV α hl) ψ =
    ↑(l ^ 2 - κ ^ 2) •
      (PhyslibQuantumMechanics.Dynamics.Contact.resolvent hV α hκ)
        ((PhyslibQuantumMechanics.Dynamics.Contact.resolvent hV α hl) ψ)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `hκ : 0 < κ`
- `hl : 0 < l`
- `h1 : κ ≠ α`
- `h2 : l ≠ α`

### `PhyslibQuantumMechanics.Dynamics.Contact.isSelfAdjoint_of_inner`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.isSelfAdjoint_of_inner.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V]
  {R :
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (h :
    ∀ (ψ φ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)),
      inner ℂ (R ψ) φ = inner ℂ ψ (R φ)) :
  IsSelfAdjoint R
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `h : ∀ (ψ φ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)), inner ℂ (R ψ) φ = inner ℂ ψ (R φ)`

### `PhyslibQuantumMechanics.Dynamics.Contact.denseRange_of_injective`

A symmetric map that loses no state has values close to every state.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.denseRange_of_injective.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V]
  {R :
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (h :
    ∀ (ψ φ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)),
      inner ℂ (R ψ) φ = inner ℂ ψ (R φ))
  (h0 : ∀ (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)), R ψ = 0 → ψ = 0) :
  DenseRange ⇑R
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `h : ∀ (ψ φ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)), inner ℂ (R ψ) φ = inner ℂ ψ (R φ)`
- `h0 : ∀ (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)), R ψ = 0 → ψ = 0`

### `PhyslibQuantumMechanics.Dynamics.Contact.eq_zero_of_const`

No wave is the same for all momenta.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.eq_zero_of_const.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (hV : Module.finrank ℝ V = 3)
  {ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)} {c : ℂ}
  (h : ↑↑ψ =ᵐ[MeasureTheory.volume] fun x => c) : ψ = 0
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `h : ↑↑ψ =ᵐ[MeasureTheory.volume] fun x => c`

### `PhyslibQuantumMechanics.Dynamics.Contact.resolvent_injective`

The contact loses no state.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.resolvent_injective.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (hV : Module.finrank ℝ V = 3) (α : ℝ) {κ : ℝ} (hκ : 0 < κ)
  {ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (h : (PhyslibQuantumMechanics.Dynamics.Contact.resolvent hV α hκ) ψ = 0) : ψ = 0
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `hκ : 0 < κ`
- `h : (PhyslibQuantumMechanics.Dynamics.Contact.resolvent hV α hκ) ψ = 0`

### The bound pair

### `PhyslibQuantumMechanics.Dynamics.Contact.greenWave_ne_zero`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.greenWave_ne_zero.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (hV : Module.finrank ℝ V = 3) {κ : ℝ} (hκ : 0 < κ) :
  PhyslibQuantumMechanics.Dynamics.Contact.greenWave hV hκ ≠ 0
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `hκ : 0 < κ`

### `PhyslibQuantumMechanics.Dynamics.Contact.bound_pair`

**With a positive scattering length `1/α` the two atoms form a pair of the energy `-α²`.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.bound_pair.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (hV : Module.finrank ℝ V = 3) {α κ : ℝ} (hκ : 0 < κ) (hα : 0 < α) (h : κ ≠ α) :
  (PhyslibQuantumMechanics.Dynamics.Contact.resolvent hV α hκ)
      (PhyslibQuantumMechanics.Dynamics.Contact.greenWave hV hα) =
    ↑(κ ^ 2 - α ^ 2)⁻¹ • PhyslibQuantumMechanics.Dynamics.Contact.greenWave hV hα
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `hκ : 0 < κ`
- `hα : 0 < α`
- `h : κ ≠ α`

### `PhyslibQuantumMechanics.Dynamics.Contact.bound_pair_unique`

**And there is no other bound pair.** If `ψ` has the energy `-β²`, then `β = α`. So for a
negative scattering length the atoms don't bind, although they attract each other.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.bound_pair_unique.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (hV : Module.finrank ℝ V = 3) {α κ β : ℝ} (hκ : 0 < κ) (hβ : 0 < β) (h1 : κ ≠ α)
  (h2 : κ ≠ β) {ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)} (hψ : ψ ≠ 0)
  (h : (PhyslibQuantumMechanics.Dynamics.Contact.resolvent hV α hκ) ψ = ↑(κ ^ 2 - β ^ 2)⁻¹ • ψ) :
  β = α
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
- `hκ : 0 < κ`
- `hβ : 0 < β`
- `h1 : κ ≠ α`
- `h2 : κ ≠ β`
- `hψ : ψ ≠ 0`
- `h : (PhyslibQuantumMechanics.Dynamics.Contact.resolvent hV α hκ) ψ = ↑(κ ^ 2 - β ^ 2)⁻¹ • ψ`

### The motion

### `PhyslibQuantumMechanics.Dynamics.Contact.map_change`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.map_change.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (A :
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
      ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (c : ℂ) (u b : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  A (-Complex.I • (u - c • b)) = -Complex.I • (A u - c • A b)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.Contact.exists_motion`

**Two atoms with a point contact have a motion in time, without any cut-off.** It is linear,
keeps the norm and adds up in time, and for every `κ` it follows Schrödinger's equation
`i ∂ψ/∂t = Hψ`, written with the inverse `R` of `H + κ²`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Contact.exists_motion.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (hV : Module.finrank ℝ V = 3) (α : ℝ) :
  ∃ U,
    (∀ (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)), (U 0) ψ = ψ) ∧
      (∀ (s t : ℝ) (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)),
          (U s) ((U t) ψ) = (U (s + t)) ψ) ∧
        (∀ (t : ℝ) (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)), ‖(U t) ψ‖ = ‖ψ‖) ∧
          (∀ (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)),
              Continuous fun t => (U t) ψ) ∧
            ∀ (κ : ℝ) (hκ : 0 < κ),
              κ ≠ α →
                ∀ (ψ : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (t : ℝ),
                  HasDerivAt
                    (fun t =>
                      (PhyslibQuantumMechanics.Dynamics.Contact.resolvent hV α hκ) ((U t) ψ))
                    (-Complex.I •
                      ((U t) ψ -
                        ↑(κ ^ 2) •
                          (PhyslibQuantumMechanics.Dynamics.Contact.resolvent hV α hκ) ((U t) ψ)))
                    t
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`
