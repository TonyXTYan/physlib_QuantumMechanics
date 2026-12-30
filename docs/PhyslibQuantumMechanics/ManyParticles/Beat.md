# Noise of a beat between two bosonic modes

Module `PhyslibQuantumMechanics.ManyParticles.Beat`, source [`PhyslibQuantumMechanics/ManyParticles/Beat.lean`](../../../PhyslibQuantumMechanics/ManyParticles/Beat.lean).

## Overview

The beat transfers one boson between distinct modes. Symmetrising the two
orders of the transfer and its reverse gives a joint number moment plus
half the sum of the mean populations. Symmetrising each intensity separately
before multiplying adds a further quarter, even on the vacuum.

The identities use the commutation rules on the common operator domain of
`BosonModes`. They apply to correlated states. There is no factorisation of
the joint number moment and no assumption about the dynamics of a detector.

## Key results

* `BosonModes.beat_product` orders the transfer operators before taking a mean.
* `BosonModes.beat_weight` gives the symmetrised weight for a linear expectation.
* `BosonModes.intensity_offset` isolates the additional quarter for a normalised mean.

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.beat`

Transfer one boson from q to p. The reverse transfer is its adjoint.

```lean
def PhyslibQuantumMechanics.ManyParticles.BosonModes.beat.{u_1, u_2} {B : Type u_1} {E : Type u_2}
  [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (p q : B) : Module.End ℂ E
```

Definition:

```lean
def beat (p q : B) : Module.End ℂ E := M.cre p * M.ann q
```

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.population`

Occupation of one mode.

```lean
def PhyslibQuantumMechanics.ManyParticles.BosonModes.population.{u_1, u_2} {B : Type u_1} {E : Type u_2}
  [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (p : B) : Module.End ℂ E
```

Definition:

```lean
def population (p : B) : Module.End ℂ E := M.cre p * M.ann p
```

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.beat_product`

Commuting the annihilator past its creator contributes one population.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.beat_product.{u_1, u_2} {B : Type u_1}
  {E : Type u_2} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) {p q : B} (h : p ≠ q) :
  M.beat p q * M.beat q p = M.population p * M.population q + M.population p
```

Hypotheses:

- `h : p ≠ q`

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.population_commute`

The two populations commute on the common domain.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.population_commute.{u_1, u_2} {B : Type u_1}
  {E : Type u_2} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) {p q : B} (h : p ≠ q) :
  M.population p * M.population q = M.population q * M.population p
```

Hypotheses:

- `h : p ≠ q`

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.beat_weight`

Symmetrising the beat and its adjoint retains the joint number moment.
For one empty mode, the other contributes half its occupation.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.beat_weight.{u_1, u_2} {B : Type u_1}
  {E : Type u_2} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) {p q : B} (ω : Module.End ℂ E →ₗ[ℂ] ℂ)
  (h : p ≠ q) :
  (ω (M.beat p q * M.beat q p) + ω (M.beat q p * M.beat p q)) / 2 =
    ω (M.population p * M.population q) + (ω (M.population p) + ω (M.population q)) / 2
```

Hypotheses:

- `h : p ≠ q`

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.intensity_offset`

The mean of the product of the two separately symmetrised intensities
exceeds the symmetrised beat weight by exactly one quarter.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.intensity_offset.{u_1, u_2} {B : Type u_1}
  {E : Type u_2} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) {p q : B} (ω : Module.End ℂ E →ₗ[ℂ] ℂ)
  (h : p ≠ q) (hω : ω 1 = 1) :
  ω ((M.cre p * M.ann p + M.ann p * M.cre p) * (M.cre q * M.ann q + M.ann q * M.cre q)) / 4 =
    (ω (M.beat p q * M.beat q p) + ω (M.beat q p * M.beat p q)) / 2 + 1 / 4
```

Hypotheses:

- `h : p ≠ q`
- `hω : ω 1 = 1`
