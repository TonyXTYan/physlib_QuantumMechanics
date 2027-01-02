# A condensate and a cloud of fermions collide, with relativistic atoms

Module `PhyslibQuantumMechanics.QuantumFields.RelativisticClouds`, source [`PhyslibQuantumMechanics/QuantumFields/RelativisticClouds.lean`](../../../PhyslibQuantumMechanics/QuantumFields/RelativisticClouds.lean).

## Overview

An atom of a fermion cloud hits an atom of a condensate, and both leave with new momenta. At first
order the number of atoms that leave is the sum of `|amplitude|²` over the occupied fermion modes.
This file compares relativistic atoms with Newtonian ones in that sum.

## Key results

* `lowestOrder_sub_le` : the relativistic normalisation of the fields changes the strength `g` by at
  most `|g| ∑ p²/(2m²c²)`.
* `detuning_sub_le` : the energy that a collision is off by, over `ħ`, changes by at most
  `∑ p⁴/(8m³c²ħ)`. The rest energies cancel.
* `scatteredNumber_sub_le` : two models with close strengths and detunings scatter nearly the same
  number of atoms.
* `scatteredNumber_relativistic_sub_le` : **relativistic motion changes the number of scattered
  atoms by next to nothing** when the atoms are slow. The bound is explicit.

## Hypotheses

`lowestOrder` and `pairAmplitude` are definitions: the lowest order of perturbation theory for a
contact collision. They are not derived from a field theory here. The condensate is a fixed number
inside `g` and is not used up, the modes that the atoms go into are empty, and there are finitely
many channels. The same two kinds of atoms go out as come in. A force that depends on direction or
on spin isn't included.

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.legFactor`

The factor that a particle of momentum `p` brings to a collision amplitude when its field has
the relativistic normalisation. It is `1` at rest.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.legFactor (m c p : ℝ) : ℝ
```

Definition:

```lean
noncomputable def legFactor (m c p : ℝ) : ℝ := √(m * c ^ 2 / energy m c p)
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.legFactor_nonneg`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.legFactor_nonneg (m c p : ℝ) :
  0 ≤ PhyslibQuantumMechanics.QuantumFields.Relativistic.legFactor m c p
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.legFactor_le_one`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.legFactor_le_one {m c : ℝ} (hm : 0 < m)
  (hc : 0 < c) (p : ℝ) : PhyslibQuantumMechanics.QuantumFields.Relativistic.legFactor m c p ≤ 1
```

Hypotheses:

- `hm : 0 < m`
- `hc : 0 < c`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.one_sub_legFactor_le`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.one_sub_legFactor_le {m c : ℝ} (hm : 0 < m)
  (hc : 0 < c) (p : ℝ) :
  1 - PhyslibQuantumMechanics.QuantumFields.Relativistic.legFactor m c p ≤
    p ^ 2 / (2 * m ^ 2 * c ^ 2)
```

Hypotheses:

- `hm : 0 < m`
- `hc : 0 < c`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.lowestOrder`

The lowest-order amplitude of a contact collision, with the particles `s` coming in and
going out.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.lowestOrder.{u_1} {ι : Type u_1} (g c : ℝ)
  (s : Finset ι) (m p : ι → ℝ) : ℝ
```

Definition:

```lean
noncomputable def lowestOrder {ι : Type*} (g c : ℝ) (s : Finset ι) (m p : ι → ℝ) : ℝ :=
  g * ∏ i ∈ s, legFactor (m i) c (p i)
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.lowestOrder_sub_le`

**Slow collisions are non-relativistic.**

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.lowestOrder_sub_le.{u_1} {c : ℝ} {ι : Type u_1}
  (g : ℝ) (hc : 0 < c) (s : Finset ι) {m : ι → ℝ} (hm : ∀ (i : ι), 0 < m i) (p : ι → ℝ) :
  |PhyslibQuantumMechanics.QuantumFields.Relativistic.lowestOrder g c s m p - g| ≤
    |g| * ∑ i ∈ s, p i ^ 2 / (2 * m i ^ 2 * c ^ 2)
```

Hypotheses:

- `hc : 0 < c`
- `hm : ∀ (i : ι), 0 < m i`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.pairAmplitude`

The first-order amplitude for a collision of strength `G` (a rate) and detuning `d` (an angular
frequency) after the time `t`.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.pairAmplitude (G d t : ℝ) : ℂ
```

Definition:

```lean
noncomputable def pairAmplitude (G d t : ℝ) : ℂ :=
  -Complex.I * G * ∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * ((d * s : ℝ) : ℂ))
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.integrable_phase`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.integrable_phase (d t : ℝ) :
  IntervalIntegrable (fun s => Complex.exp (Complex.I * ↑(d * s))) MeasureTheory.volume 0 t
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.norm_phase_integral_le`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.norm_phase_integral_le (d : ℝ) {t : ℝ}
  (ht : 0 ≤ t) : ‖∫ (s : ℝ) in 0..t, Complex.exp (Complex.I * ↑(d * s))‖ ≤ t
```

Hypotheses:

- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.pairAmplitude_sub_le`

**How far two models of the same collision can drift apart**: by the change of the strength and
by the change of the detuning.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.pairAmplitude_sub_le (G G' d d' : ℝ) {t : ℝ}
  (ht : 0 ≤ t) :
  ‖PhyslibQuantumMechanics.QuantumFields.Relativistic.pairAmplitude G' d' t -
        PhyslibQuantumMechanics.QuantumFields.Relativistic.pairAmplitude G d t‖ ≤
    |G' - G| * t + |G| * (|d' - d| * (t ^ 2 / 2))
```

Hypotheses:

- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.detuning`

The energy that the collision is off by, with `σ i = 1` for a particle that goes out and `-1`
for one that comes in.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.detuning.{u_1} {ι : Type u_1} (s : Finset ι)
  (σ e : ι → ℝ) (ħ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def detuning {ι : Type*} (s : Finset ι) (σ e : ι → ℝ) (ħ : ℝ) : ℝ :=
  (∑ i ∈ s, σ i * e i) / ħ
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.detuning_sub_le`

The relativistic detuning is close to the Newtonian one. The rest energies cancel because the
same particles go out as come in.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.detuning_sub_le.{u_1} {ι : Type u_1}
  (s : Finset ι) {σ m : ι → ℝ} {c ħ : ℝ} (hc : 0 < c) (hħ : 0 < ħ) (hm : ∀ (i : ι), 0 < m i)
  (hσ : ∀ (i : ι), |σ i| = 1) (hrest : ∑ i ∈ s, σ i * m i = 0) (p : ι → ℝ) :
  |PhyslibQuantumMechanics.QuantumFields.Relativistic.detuning s σ
          (fun i => PhyslibQuantumMechanics.ReferenceFrames.Relativistic.energy (m i) c (p i)) ħ -
        PhyslibQuantumMechanics.QuantumFields.Relativistic.detuning s σ
          (fun i => p i ^ 2 / (2 * m i)) ħ| ≤
    (∑ i ∈ s, p i ^ 4 / (8 * m i ^ 3 * c ^ 2)) / ħ
```

Hypotheses:

- `hc : 0 < c`
- `hħ : 0 < ħ`
- `hm : ∀ (i : ι), 0 < m i`
- `hσ : ∀ (i : ι), |σ i| = 1`
- `hrest : ∑ i ∈ s, σ i * m i = 0`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.norm_pairAmplitude_le`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.norm_pairAmplitude_le (G d : ℝ) {t : ℝ}
  (ht : 0 ≤ t) : ‖PhyslibQuantumMechanics.QuantumFields.Relativistic.pairAmplitude G d t‖ ≤ |G| * t
```

Hypotheses:

- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.scatteredNumber`

The number of atoms that a cloud of fermions scatters out of a condensate at first order.
Channel `k` starts from a fermion mode with the occupation `f k`. Its strength `G k` holds the
amplitude of the condensate, and `d k` is its detuning.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.scatteredNumber.{u_1} {κ : Type u_1}
  (S : Finset κ) (f G d : κ → ℝ) (t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def scatteredNumber {κ : Type*} (S : Finset κ) (f G d : κ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ S, f k * ‖pairAmplitude (G k) (d k) t‖ ^ 2
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.scatteredNumber_sub_le`

**Two models of the clouds scatter nearly the same number of atoms** if their strengths and
their detunings are close in every channel.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.scatteredNumber_sub_le.{u_1} {κ : Type u_1}
  (S : Finset κ) {f : κ → ℝ} (hf : ∀ (k : κ), 0 ≤ f k) (G G' d d' : κ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
  |PhyslibQuantumMechanics.QuantumFields.Relativistic.scatteredNumber S f G' d' t -
        PhyslibQuantumMechanics.QuantumFields.Relativistic.scatteredNumber S f G d t| ≤
    ∑ k ∈ S,
      f k * ((|G' k - G k| * t + |G k| * (|d' k - d k| * (t ^ 2 / 2))) * (|G' k| * t + |G k| * t))
```

Hypotheses:

- `hf : ∀ (k : κ), 0 ≤ f k`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.scatteredNumber_relativistic_sub_le`

**Relativistic motion changes the number of scattered atoms by next to nothing.** A condensate
and a cloud of fermions collide. In channel `k` the four atoms `i` have the momenta `p k i`, two
come in and the same two kinds go out. `g` is the strength with the condensate included. The change
is at most `2 g² t²` times the mean over the cloud of `∑ p²/(2m²c²) + (t/2ħ) ∑ p⁴/(8m³c²)`.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.scatteredNumber_relativistic_sub_le.{u_1}
  {κ : Type u_1} (S : Finset κ) {f : κ → ℝ} (hf : ∀ (k : κ), 0 ≤ f k) (g : ℝ) {c ħ : ℝ} (hc : 0 < c)
  (hħ : 0 < ħ) {m σ : Fin 4 → ℝ} (hm : ∀ (i : Fin 4), 0 < m i) (hσ : ∀ (i : Fin 4), |σ i| = 1)
  (hrest : ∑ i, σ i * m i = 0) (p : κ → Fin 4 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
  |PhyslibQuantumMechanics.QuantumFields.Relativistic.scatteredNumber S f
          (fun k =>
            PhyslibQuantumMechanics.QuantumFields.Relativistic.lowestOrder g c Finset.univ m (p k))
          (fun k =>
            PhyslibQuantumMechanics.QuantumFields.Relativistic.detuning Finset.univ σ
              (fun i => PhyslibQuantumMechanics.ReferenceFrames.Relativistic.energy (m i) c (p k i))
              ħ)
          t -
        PhyslibQuantumMechanics.QuantumFields.Relativistic.scatteredNumber S f (fun x => g)
          (fun k =>
            PhyslibQuantumMechanics.QuantumFields.Relativistic.detuning Finset.univ σ
              (fun i => p k i ^ 2 / (2 * m i)) ħ)
          t| ≤
    2 * g ^ 2 * t ^ 2 *
      ∑ k ∈ S,
        f k *
          (∑ i, p k i ^ 2 / (2 * m i ^ 2 * c ^ 2) +
            (∑ i, p k i ^ 4 / (8 * m i ^ 3 * c ^ 2)) / ħ * (t / 2))
```

Hypotheses:

- `hf : ∀ (k : κ), 0 ≤ f k`
- `hc : 0 < c`
- `hħ : 0 < ħ`
- `hm : ∀ (i : Fin 4), 0 < m i`
- `hσ : ∀ (i : Fin 4), |σ i| = 1`
- `hrest : ∑ i, σ i * m i = 0`
- `ht : 0 ≤ t`
