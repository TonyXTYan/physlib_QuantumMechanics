# The two-photon coupling of a Bragg pulse from two laser beams and an excited state

Module `PhyslibQuantumMechanics.Dynamics.TwoBeams`, source [`PhyslibQuantumMechanics/Dynamics/TwoBeams.lean`](../../../PhyslibQuantumMechanics/Dynamics/TwoBeams.lean).

## Overview

`BraggPulse` starts from a coupling `Ω` between two momentum states of an atom. Here this coupling comes from the light itself. The atom has a ground state and an excited state with the energy
`ħω_e`, and two laser beams with the frequencies `ω₁`, `ω₂`, the wave numbers `k₁`, `k₂`, the phases `φ₁`, `φ₂` and the one-photon Rabi frequencies `Ω₁`, `Ω₂`. An atom takes a photon with its
momentum from one beam and gives it to the other, so the ground states with the momenta `p` and `p' = p + ħ(k₁ - k₂)` are coupled through three excited states:

* `p + ħk₁ = p' + ħk₂`, which both reach,
* `p + ħk₂` and `p' + ħk₁`, which only one of them reaches.

For light far from the resonance, `D = ω - ω_e`, the ground state obeys the equation of `BraggPulse` with

  `Ω = Ω₁Ω₂/(2D)`, the phase `φ₁ - φ₂` and the detuning `ω₁ - ω₂ - (E' - E)/ħ`,

and with the light shift `(Ω₁² + Ω₂²)/(4D)`, which is the same for both momentum states and changes only their common phase.

## Key results

* `LambdaAtom` : the equations of motion of the five amplitudes in the light.
* `LambdaAtom.excitedAtom` : they are those of `ExcitedState`.
* `LambdaAtom.norm_sub_pulse_le` : **the ground state after the time `t` is `pulse (Ω₁Ω₂/2D)` applied to the start**, up to the phases of free flight and the light shift, with an error of
  order `1/|D|` for bounded `t, ν, Γ` and `w = O(√|D|)`. Fixing the product `Ω₁Ω₂/(2D)` alone is insufficient. With spontaneous emission at the rate `Γ` the error is larger by `(w/D)² Γt/2`, where `w = (|Ω₁| + |Ω₂|)/2`.

## Hypotheses

Those of `ExcitedState`, plane waves of constant strength during the pulse, and only the two resonant momenta of the ground state. `LightLadder` has all of them.

### `PhyslibQuantumMechanics.Bragg.GroundPair`

The amplitudes of the two ground states.

```lean
abbrev PhyslibQuantumMechanics.Bragg.GroundPair : Type
```

Definition:

```lean
abbrev GroundPair := EuclideanSpace ℂ (Fin 2)
```

### `PhyslibQuantumMechanics.Bragg.ExcitedTriple`

The amplitudes of the three excited states.

```lean
abbrev PhyslibQuantumMechanics.Bragg.ExcitedTriple : Type
```

Definition:

```lean
abbrev ExcitedTriple := EuclideanSpace ℂ (Fin 3)
```

### `PhyslibQuantumMechanics.Bragg.hasDerivAt_ph`

The slope in time of a laser phase.

```lean
theorem PhyslibQuantumMechanics.Bragg.hasDerivAt_ph (φ α t : ℝ) :
  HasDerivAt (fun s => PhyslibQuantumMechanics.Bragg.ph (φ + α * s))
    (Complex.I * ↑α * PhyslibQuantumMechanics.Bragg.ph (φ + α * t)) t
```

### `PhyslibQuantumMechanics.Bragg.lift`

From the ground state `i` to the excited state `k`.

```lean
def PhyslibQuantumMechanics.Bragg.lift (k : Fin 3) (i : Fin 2) :
  PhyslibQuantumMechanics.Bragg.GroundPair →L[ℂ] PhyslibQuantumMechanics.Bragg.ExcitedTriple
```

Definition:

```lean
noncomputable def lift (k : Fin 3) (i : Fin 2) : GroundPair →L[ℂ] ExcitedTriple := (EuclideanSpace.proj i : GroundPair →L[ℂ] ℂ).smulRight (EuclideanSpace.single k (1 : ℂ))
```

### `PhyslibQuantumMechanics.Bragg.beams`

**The coupling by two beams.** The first beam takes the state `0` to `0` and the state `1` to `2`, the second takes `1` to `0` and `0` to `1`. The rates `α₀`, `α₁`, `β`, `γ` say how fast the phases of these
four steps turn.

```lean
def PhyslibQuantumMechanics.Bragg.beams (Ω₁ Ω₂ φ₁ φ₂ α₀ α₁ β γ t : ℝ) :
  PhyslibQuantumMechanics.Bragg.GroundPair →L[ℂ] PhyslibQuantumMechanics.Bragg.ExcitedTriple
```

Definition:

```lean
noncomputable def beams (Ω₁ Ω₂ φ₁ φ₂ α₀ α₁ β γ t : ℝ) : GroundPair →L[ℂ] ExcitedTriple :=
  (((Ω₁ / 2 : ℝ) : ℂ) * ph (φ₁ + α₀ * t)) • lift 0 0 + (((Ω₁ / 2 : ℝ) : ℂ) * ph (φ₁ + γ * t)) • lift 2 1 +
    ((((Ω₂ / 2 : ℝ) : ℂ) * ph (φ₂ + α₁ * t)) • lift 0 1 + (((Ω₂ / 2 : ℝ) : ℂ) * ph (φ₂ + β * t)) • lift 1 0)
```

### `PhyslibQuantumMechanics.Bragg.lift_apply`

```lean
theorem PhyslibQuantumMechanics.Bragg.lift_apply (k : Fin 3) (i : Fin 2)
  (g : PhyslibQuantumMechanics.Bragg.GroundPair) :
  (PhyslibQuantumMechanics.Bragg.lift k i) g = g.ofLp i • EuclideanSpace.single k 1
```

### `PhyslibQuantumMechanics.Bragg.norm_beam_le`

A beam couples no more than its strength.

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_beam_le {a b : ℂ} {c : ℝ} (hc : 0 ≤ c) (ha : ‖a‖ ≤ c)
  (hb : ‖b‖ ≤ c) {k l : Fin 3} {i j : Fin 2} (hk : k ≠ l) (hi : i ≠ j) :
  ‖a • PhyslibQuantumMechanics.Bragg.lift k i + b • PhyslibQuantumMechanics.Bragg.lift l j‖ ≤ c
```

Hypotheses:

- `hc : 0 ≤ c`
- `ha : ‖a‖ ≤ c`
- `hb : ‖b‖ ≤ c`
- `hk : k ≠ l`
- `hi : i ≠ j`

### `PhyslibQuantumMechanics.Bragg.beamsSlope`

The slope in time of the coupling.

```lean
def PhyslibQuantumMechanics.Bragg.beamsSlope (Ω₁ Ω₂ φ₁ φ₂ α₀ α₁ β γ t : ℝ) :
  PhyslibQuantumMechanics.Bragg.GroundPair →L[ℂ] PhyslibQuantumMechanics.Bragg.ExcitedTriple
```

Definition:

```lean
noncomputable def beamsSlope (t : ℝ) : GroundPair →L[ℂ] ExcitedTriple :=
  (((Ω₁ / 2 : ℝ) : ℂ) * (I * α₀ * ph (φ₁ + α₀ * t))) • lift 0 0 + (((Ω₁ / 2 : ℝ) : ℂ) * (I * γ * ph (φ₁ + γ * t))) • lift 2 1 +
    ((((Ω₂ / 2 : ℝ) : ℂ) * (I * α₁ * ph (φ₂ + α₁ * t))) • lift 0 1 + (((Ω₂ / 2 : ℝ) : ℂ) * (I * β * ph (φ₂ + β * t))) • lift 1 0)
```

### `PhyslibQuantumMechanics.Bragg.hasDerivAt_beams`

```lean
theorem PhyslibQuantumMechanics.Bragg.hasDerivAt_beams (Ω₁ Ω₂ φ₁ φ₂ α₀ α₁ β γ t : ℝ) :
  HasDerivAt (PhyslibQuantumMechanics.Bragg.beams Ω₁ Ω₂ φ₁ φ₂ α₀ α₁ β γ)
    (PhyslibQuantumMechanics.Bragg.beamsSlope Ω₁ Ω₂ φ₁ φ₂ α₀ α₁ β γ t) t
```

### `PhyslibQuantumMechanics.Bragg.norm_beams_le`

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_beams_le (Ω₁ Ω₂ φ₁ φ₂ α₀ α₁ β γ t : ℝ) :
  ‖PhyslibQuantumMechanics.Bragg.beams Ω₁ Ω₂ φ₁ φ₂ α₀ α₁ β γ t‖ ≤ (|Ω₁| + |Ω₂|) / 2
```

### `PhyslibQuantumMechanics.Bragg.norm_beamsSlope_le`

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_beamsSlope_le (Ω₁ Ω₂ φ₁ φ₂ : ℝ) {α₀ α₁ β γ ν : ℝ} (h0 : |α₀| ≤ ν)
  (h1 : |α₁| ≤ ν) (h2 : |β| ≤ ν) (h3 : |γ| ≤ ν) (t : ℝ) :
  ‖PhyslibQuantumMechanics.Bragg.beamsSlope Ω₁ Ω₂ φ₁ φ₂ α₀ α₁ β γ t‖ ≤ ν * ((|Ω₁| + |Ω₂|) / 2)
```

Hypotheses:

- `h0 : |α₀| ≤ ν`
- `h1 : |α₁| ≤ ν`
- `h2 : |β| ≤ ν`
- `h3 : |γ| ≤ ν`

### `PhyslibQuantumMechanics.Bragg.adjoint_beams_apply`

The adjoint of the coupling: the excited atoms give their photon back.

```lean
theorem PhyslibQuantumMechanics.Bragg.adjoint_beams_apply (Ω₁ Ω₂ φ₁ φ₂ α₀ α₁ β γ t : ℝ)
  (e : PhyslibQuantumMechanics.Bragg.ExcitedTriple) :
  (ContinuousLinearMap.adjoint (PhyslibQuantumMechanics.Bragg.beams Ω₁ Ω₂ φ₁ φ₂ α₀ α₁ β γ t)) e =
    !₂[↑(Ω₁ / 2) * PhyslibQuantumMechanics.Bragg.ph (-(φ₁ + α₀ * t)) * e.ofLp 0 +
        ↑(Ω₂ / 2) * PhyslibQuantumMechanics.Bragg.ph (-(φ₂ + β * t)) * e.ofLp 1,
      ↑(Ω₂ / 2) * PhyslibQuantumMechanics.Bragg.ph (-(φ₂ + α₁ * t)) * e.ofLp 0 +
        ↑(Ω₁ / 2) * PhyslibQuantumMechanics.Bragg.ph (-(φ₁ + γ * t)) * e.ofLp 2]
```

### `PhyslibQuantumMechanics.Bragg.beams_apply`

```lean
theorem PhyslibQuantumMechanics.Bragg.beams_apply (Ω₁ Ω₂ φ₁ φ₂ α₀ α₁ β γ t : ℝ)
  (g : PhyslibQuantumMechanics.Bragg.GroundPair) :
  (PhyslibQuantumMechanics.Bragg.beams Ω₁ Ω₂ φ₁ φ₂ α₀ α₁ β γ t) g =
    !₂[↑(Ω₁ / 2) * PhyslibQuantumMechanics.Bragg.ph (φ₁ + α₀ * t) * g.ofLp 0 +
        ↑(Ω₂ / 2) * PhyslibQuantumMechanics.Bragg.ph (φ₂ + α₁ * t) * g.ofLp 1,
      ↑(Ω₂ / 2) * PhyslibQuantumMechanics.Bragg.ph (φ₂ + β * t) * g.ofLp 0,
      ↑(Ω₁ / 2) * PhyslibQuantumMechanics.Bragg.ph (φ₁ + γ * t) * g.ofLp 1]
```

### `PhyslibQuantumMechanics.Bragg.adjoint_beams_beams`

**What the two beams leave for the ground state**: a shift that is the same for both momentum states, and a coupling between them.

```lean
theorem PhyslibQuantumMechanics.Bragg.adjoint_beams_beams (Ω₁ Ω₂ φ₁ φ₂ α₀ α₁ β γ t : ℝ)
  (g : PhyslibQuantumMechanics.Bragg.GroundPair) :
  (ContinuousLinearMap.adjoint (PhyslibQuantumMechanics.Bragg.beams Ω₁ Ω₂ φ₁ φ₂ α₀ α₁ β γ t))
      ((PhyslibQuantumMechanics.Bragg.beams Ω₁ Ω₂ φ₁ φ₂ α₀ α₁ β γ t) g) =
    !₂[↑((Ω₁ ^ 2 + Ω₂ ^ 2) / 4) * g.ofLp 0 +
        ↑(Ω₁ * Ω₂ / 4) * PhyslibQuantumMechanics.Bragg.ph (-(φ₁ - φ₂ + (α₀ - α₁) * t)) * g.ofLp 1,
      ↑(Ω₁ * Ω₂ / 4) * PhyslibQuantumMechanics.Bragg.ph (φ₁ - φ₂ + (α₀ - α₁) * t) * g.ofLp 0 +
        ↑((Ω₁ ^ 2 + Ω₂ ^ 2) / 4) * g.ofLp 1]
```

## The atom in the light

### `PhyslibQuantumMechanics.Bragg.LambdaAtom`

**The equations of motion of the atom in the light of two beams**, in the rotating-wave approximation and during the time `T`. `c 0` and `c 1` are the amplitudes of the ground state with the momenta `p` and
`p + ħ(k₁ - k₂)`, and `E` their energies over `ħ`. `x 0`, `x 1` and `x 2` are those of the excited state with the momenta `p + ħk₁`, `p + ħk₂` and `p + ħ(2k₁ - k₂)`, and `F` their energies over `ħ`,
the kinetic energy and the energy of the excited state together. `Γ` is the rate at which an excited atom emits; such an atom is counted as lost.

```lean
structure PhyslibQuantumMechanics.Bragg.LambdaAtom (Γ Ω₁ Ω₂ φ₁ φ₂ ω₁ ω₂ : ℝ) (E : Fin 2 → ℝ) (F : Fin 3 → ℝ)
  (T : ℝ) (c : Fin 2 → ℝ → ℂ) (x : Fin 3 → ℝ → ℂ) : Prop
```

Definition:

```lean
structure LambdaAtom (Γ Ω₁ Ω₂ φ₁ φ₂ ω₁ ω₂ : ℝ) (E : Fin 2 → ℝ) (F : Fin 3 → ℝ) (T : ℝ) (c : Fin 2 → ℝ → ℂ) (x : Fin 3 → ℝ → ℂ) : Prop where
  c₀ : ∀ t ∈ Icc 0 T, HasDerivAt (c 0) (-(I * (E 0 * c 0 t + ((Ω₁ / 2 : ℝ) : ℂ) * ph (-(φ₁ - ω₁ * t)) * x 0 t + ((Ω₂ / 2 : ℝ) : ℂ) * ph (-(φ₂ - ω₂ * t)) * x 1 t))) t
  c₁ : ∀ t ∈ Icc 0 T, HasDerivAt (c 1) (-(I * (E 1 * c 1 t + ((Ω₂ / 2 : ℝ) : ℂ) * ph (-(φ₂ - ω₂ * t)) * x 0 t + ((Ω₁ / 2 : ℝ) : ℂ) * ph (-(φ₁ - ω₁ * t)) * x 2 t))) t
  x₀ : ∀ t ∈ Icc 0 T, HasDerivAt (x 0) (-(I * ((F 0 - Γ / 2 * I) * x 0 t + ((Ω₁ / 2 : ℝ) : ℂ) * ph (φ₁ - ω₁ * t) * c 0 t + ((Ω₂ / 2 : ℝ) : ℂ) * ph (φ₂ - ω₂ * t) * c 1 t))) t
  x₁ : ∀ t ∈ Icc 0 T, HasDerivAt (x 1) (-(I * ((F 1 - Γ / 2 * I) * x 1 t + ((Ω₂ / 2 : ℝ) : ℂ) * ph (φ₂ - ω₂ * t) * c 0 t))) t
  x₂ : ∀ t ∈ Icc 0 T, HasDerivAt (x 2) (-(I * ((F 2 - Γ / 2 * I) * x 2 t + ((Ω₁ / 2 : ℝ) : ℂ) * ph (φ₁ - ω₁ * t) * c 1 t))) t
  start : ∀ k, x k 0 = 0
  decay : 0 ≤ Γ
```

### `PhyslibQuantumMechanics.Bragg.hasDerivAt_turning`

The slope of an amplitude with a phase that turns.

```lean
theorem PhyslibQuantumMechanics.Bragg.hasDerivAt_turning {c : ℝ → ℂ} {c' : ℂ} {t : ℝ} (α : ℝ)
  (h : HasDerivAt c c' t) :
  HasDerivAt (fun s => PhyslibQuantumMechanics.Bragg.ph (α * s) * c s)
    (Complex.I * ↑α * (PhyslibQuantumMechanics.Bragg.ph (α * t) * c t) +
      PhyslibQuantumMechanics.Bragg.ph (α * t) * c')
    t
```

Hypotheses:

- `h : HasDerivAt c c' t`

### `PhyslibQuantumMechanics.Bragg.hasDerivAt_vector`

A vector of amplitudes.

```lean
theorem PhyslibQuantumMechanics.Bragg.hasDerivAt_vector {n : ℕ} {f : Fin n → ℝ → ℂ} {f' : Fin n → ℂ} {t : ℝ}
  (h : ∀ (i : Fin n), HasDerivAt (f i) (f' i) t) :
  HasDerivAt (fun s => WithLp.toLp 2 fun i => f i s) (WithLp.toLp 2 f') t
```

Hypotheses:

- `h : ∀ (i : Fin n), HasDerivAt (f i) (f' i) t`

### `PhyslibQuantumMechanics.Bragg.LambdaAtom.excitedAtom`

**In the frame that turns with the energies they are the equations of `ExcitedState`,** with `z = D + iΓ/2`. `D` is the detuning of the light, and `ν` bounds how much the detunings of the four steps differ from it.

```lean
theorem PhyslibQuantumMechanics.Bragg.LambdaAtom.excitedAtom {Γ Ω₁ Ω₂ φ₁ φ₂ ω₁ ω₂ : ℝ} {E : Fin 2 → ℝ}
  {F : Fin 3 → ℝ} {T : ℝ} {c : Fin 2 → ℝ → ℂ} {x : Fin 3 → ℝ → ℂ}
  (h : PhyslibQuantumMechanics.Bragg.LambdaAtom Γ Ω₁ Ω₂ φ₁ φ₂ ω₁ ω₂ E F T c x) {D ν : ℝ}
  (hD : D ≠ 0) (h0 : |D + F 0 - E 0 - ω₁| ≤ ν) (h1 : |D + F 0 - E 1 - ω₂| ≤ ν)
  (h2 : |D + F 1 - E 0 - ω₂| ≤ ν) (h3 : |D + F 2 - E 1 - ω₁| ≤ ν) :
  PhyslibQuantumMechanics.Bragg.ExcitedAtom
    (PhyslibQuantumMechanics.Bragg.beams Ω₁ Ω₂ φ₁ φ₂ (D + F 0 - E 0 - ω₁) (D + F 0 - E 1 - ω₂)
      (D + F 1 - E 0 - ω₂) (D + F 2 - E 1 - ω₁))
    (PhyslibQuantumMechanics.Bragg.beamsSlope Ω₁ Ω₂ φ₁ φ₂ (D + F 0 - E 0 - ω₁) (D + F 0 - E 1 - ω₂)
      (D + F 1 - E 0 - ω₂) (D + F 2 - E 1 - ω₁))
    (↑D + ↑Γ / 2 * Complex.I) ((|Ω₁| + |Ω₂|) / 2) ν T
    (fun t => WithLp.toLp 2 fun i => PhyslibQuantumMechanics.Bragg.ph (E i * t) * c i t) fun t =>
    WithLp.toLp 2 fun k => PhyslibQuantumMechanics.Bragg.ph ((D + F k) * t) * x k t
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Bragg.LambdaAtom Γ Ω₁ Ω₂ φ₁ φ₂ ω₁ ω₂ E F T c x`
- `hD : D ≠ 0`
- `h0 : |D + F 0 - E 0 - ω₁| ≤ ν`
- `h1 : |D + F 0 - E 1 - ω₂| ≤ ν`
- `h2 : |D + F 1 - E 0 - ω₂| ≤ ν`
- `h3 : |D + F 2 - E 1 - ω₁| ≤ ν`

### `PhyslibQuantumMechanics.Bragg.LambdaAtom.norm_sub_pulse_le`

**The pulse of `BraggPulse` from the light.** After the time `t` the ground state is the pulse with the two-photon coupling `Ω₁Ω₂/(2D)`, the phase `φ₁ - φ₂` and the detuning `ω₁ - ω₂ - (E 1 - E 0)`, applied to the start.
Each amplitude also has the phase of its energy and of the light shift `(Ω₁² + Ω₂²)/(4D)`. For bounded `ν, Γ, t` and both beam strengths at most a constant times `√|D|`, the relative bound is
`O(1/|D|)`. The part with `Γ` is from spontaneous emission.

```lean
theorem PhyslibQuantumMechanics.Bragg.LambdaAtom.norm_sub_pulse_le {Γ Ω₁ Ω₂ φ₁ φ₂ ω₁ ω₂ : ℝ} {E : Fin 2 → ℝ}
  {F : Fin 3 → ℝ} {T : ℝ} {c : Fin 2 → ℝ → ℂ} {x : Fin 3 → ℝ → ℂ}
  (h : PhyslibQuantumMechanics.Bragg.LambdaAtom Γ Ω₁ Ω₂ φ₁ φ₂ ω₁ ω₂ E F T c x) (hΩ₁ : Ω₁ ≠ 0)
  (hΩ₂ : Ω₂ ≠ 0) {D ν w s «δ» : ℝ} (hD : D ≠ 0) (h0 : |D + F 0 - E 0 - ω₁| ≤ ν)
  (h1 : |D + F 0 - E 1 - ω₂| ≤ ν) (h2 : |D + F 1 - E 0 - ω₂| ≤ ν) (h3 : |D + F 2 - E 1 - ω₁| ≤ ν)
  {t : ℝ} (ht : t ∈ Set.Icc 0 T) (hw : w = (|Ω₁| + |Ω₂|) / 2) (hs : s = (ν + w ^ 2 / |D|) * t)
  (hδ : «δ» = ω₁ - ω₂ - (E 1 - E 0)) {q : PhyslibQuantumMechanics.Rabi.State}
  (hq :
    q =
      (PhyslibQuantumMechanics.Bragg.pulse (Ω₁ * Ω₂ / (2 * D)) «δ» (φ₁ - φ₂) t).mulVec
        ![c 0 0, c 1 0]) :
  ‖!₂[c 0 t -
          PhyslibQuantumMechanics.Bragg.ph (-((E 0 + (Ω₁ ^ 2 + Ω₂ ^ 2) / (4 * D) - «δ» / 2) * t)) *
            q 0,
        c 1 t -
          PhyslibQuantumMechanics.Bragg.ph (-((E 1 + (Ω₁ ^ 2 + Ω₂ ^ 2) / (4 * D) + «δ» / 2) * t)) *
            q 1]‖ ≤
    (w / |D|) ^ 2 * ((1 + s) * (2 + s) + Γ * t / 2) * ‖!₂[c 0 0, c 1 0]‖
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Bragg.LambdaAtom Γ Ω₁ Ω₂ φ₁ φ₂ ω₁ ω₂ E F T c x`
- `hΩ₁ : Ω₁ ≠ 0`
- `hΩ₂ : Ω₂ ≠ 0`
- `hD : D ≠ 0`
- `h0 : |D + F 0 - E 0 - ω₁| ≤ ν`
- `h1 : |D + F 0 - E 1 - ω₂| ≤ ν`
- `h2 : |D + F 1 - E 0 - ω₂| ≤ ν`
- `h3 : |D + F 2 - E 1 - ω₁| ≤ ν`
- `ht : t ∈ Set.Icc 0 T`
- `hw : w = (|Ω₁| + |Ω₂|) / 2`
- `hs : s = (ν + w ^ 2 / |D|) * t`
- `hδ : «δ» = ω₁ - ω₂ - (E 1 - E 0)`
- `hq : q = (PhyslibQuantumMechanics.Bragg.pulse (Ω₁ * Ω₂ / (2 * D)) «δ» (φ₁ - φ₂) t).mulVec ![c 0 0, c 1 0]`
