# Polarisation and branching between two Zeeman doublets

Module `PhyslibQuantumMechanics.AtomicPhysics.Zeeman`, source [`PhyslibQuantumMechanics/AtomicPhysics/Zeeman.lean`](../../../PhyslibQuantumMechanics/AtomicPhysics/Zeeman.lean).

## Overview

Take a dipole transition between opposite-parity doublets with angular
momenta J = J′ = 1/2. In each doublet the order is +1/2, −1/2. The
transition matrices have upper-state rows and lower-state columns. Label
the three spherical components by 0, 1, 2 for σ⁺, π, σ⁻. Four commutator
identities determine the three matrices up to a common complex amplitude.

## Key results

* `vector_unique` derives the angular factors from the spin ladder relations.
* `selection` gives the exact allowed lines. `strength_sum` normalises
  the radiative weights for each upper state.
* `sigmaPlus` isolates one driven transition. `resolvedJumps_eq` recovers
  the three shelving jumps, including a prescribed incoherent return.
* `benchmark_rates` realises one per cent leakage with a polarisation-selective
  reservoir. In an isotropic reservoir the same doublets give one third.

## Hypotheses

Assume a rank-one spherical tensor between the doublets and a nonzero
reduced dipole amplitude. The radial factor and common frequency dependence
are absorbed into the overall rate. The reservoir supplies independent
Markovian σ⁺ and π channels with specified nonnegative relative weights.
These weights describe the emission environment, not the incident laser or
the probability of detection. Assume a pure σ⁺ drive, the unused upper
sublevel initially empty, no other pumps into it and a separate incoherent
transfer between lower sublevels. Use the rotating frame and jump phases
of `Shelving`, with the uncoupled dark level at zero energy.

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.Line`

A transition from the lower to the upper spin doublet.

```lean
abbrev PhyslibQuantumMechanics.AtomicPhysics.Zeeman.Line : Type
```

Definition:

```lean
abbrev Line := Matrix (Fin 2) (Fin 2) ℂ
```

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.raiseSpin`

The spin raising matrix J₊ in units of ℏ.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.Zeeman.raiseSpin :
  PhyslibQuantumMechanics.AtomicPhysics.Zeeman.Line
```

Definition:

```lean
def raiseSpin : Line := !![0, 1; 0, 0]
```

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.lowerSpin`

The spin lowering matrix J₋ in units of ℏ.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.Zeeman.lowerSpin :
  PhyslibQuantumMechanics.AtomicPhysics.Zeeman.Line
```

Definition:

```lean
def lowerSpin : Line := !![0, 0; 1, 0]
```

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.VectorDipole`

Rank-one tensor identities in the two spin bases. The z operator
is twice the angular momentum component, in units of ℏ.

```lean
structure PhyslibQuantumMechanics.AtomicPhysics.Zeeman.VectorDipole
  (D : Fin 3 → PhyslibQuantumMechanics.AtomicPhysics.Zeeman.Line) : Prop
```

Definition:

```lean
structure VectorDipole (D : Fin 3 → Line) : Prop where
  axial : axisMatrix 0 0 1 * D 1 = D 1 * axisMatrix 0 0 1
  middle : raiseSpin * D 2 - D 2 * raiseSpin = (Real.sqrt 2 : ℂ) • D 1
  raising : raiseSpin * D 1 - D 1 * raiseSpin = (Real.sqrt 2 : ℂ) • D 0
  lowering : lowerSpin * D 1 - D 1 * lowerSpin = (Real.sqrt 2 : ℂ) • D 2
```

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.dipole`

Spherical components with π amplitude one on the positive sublevels.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.Zeeman.dipole :
  Fin 3 → PhyslibQuantumMechanics.AtomicPhysics.Zeeman.Line
```

Definition:

```lean
def dipole : Fin 3 → Line :=
  ![-(Real.sqrt 2 : ℂ) • raiseSpin, axisMatrix 0 0 1, (Real.sqrt 2 : ℂ) • lowerSpin]
```

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.vector_dipole`

The three angular matrices realise the tensor identities.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Zeeman.vector_dipole :
  PhyslibQuantumMechanics.AtomicPhysics.Zeeman.VectorDipole
    PhyslibQuantumMechanics.AtomicPhysics.Zeeman.dipole
```

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.vector_unique`

The commutators leave only one free complex matrix element.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Zeeman.vector_unique
  {D : Fin 3 → PhyslibQuantumMechanics.AtomicPhysics.Zeeman.Line}
  (h : PhyslibQuantumMechanics.AtomicPhysics.Zeeman.VectorDipole D) (q : Fin 3) :
  D q = D 1 0 0 • PhyslibQuantumMechanics.AtomicPhysics.Zeeman.dipole q
```

Hypotheses:

- `h : PhyslibQuantumMechanics.AtomicPhysics.Zeeman.VectorDipole D`

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.strength`

Angular line strength in units of the total isotropic strength.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.Zeeman.strength (q : Fin 3) (e g : Fin 2) : ℝ
```

Definition:

```lean
def strength (q : Fin 3) (e g : Fin 2) : ℝ := normSq (dipole q e g) / 3
```

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.strength_eq`

For a covariant dipole the total strength per upper sublevel
is three times the squared π amplitude. Each line carries its angular fraction.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Zeeman.strength_eq
  {D : Fin 3 → PhyslibQuantumMechanics.AtomicPhysics.Zeeman.Line}
  (h : PhyslibQuantumMechanics.AtomicPhysics.Zeeman.VectorDipole D) (q : Fin 3) (e g : Fin 2) :
  Complex.normSq (D q e g) =
    3 * Complex.normSq (D 1 0 0) * PhyslibQuantumMechanics.AtomicPhysics.Zeeman.strength q e g
```

Hypotheses:

- `h : PhyslibQuantumMechanics.AtomicPhysics.Zeeman.VectorDipole D`

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.selection`

A line has positive strength exactly when the upper minus lower
magnetic quantum number is the photon's axial projection 1 − q. Here e and g
index m = 1/2 − e and m = 1/2 − g.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Zeeman.selection (q : Fin 3) (e g : Fin 2) :
  0 < PhyslibQuantumMechanics.AtomicPhysics.Zeeman.strength q e g ↔ ↑↑g - ↑↑e = 1 - ↑↑q
```

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.strength_sum`

Summing over both final sublevels and all polarisations gives unity.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Zeeman.strength_sum (e : Fin 2) :
  ∑ q, ∑ g, PhyslibQuantumMechanics.AtomicPhysics.Zeeman.strength q e g = 1
```

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.coupling`

Coherent drive in spherical components.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.Zeeman.coupling (E : Fin 3 → ℂ) :
  PhyslibQuantumMechanics.AtomicPhysics.Zeeman.Line
```

Definition:

```lean
def coupling (E : Fin 3 → ℂ) : Line := ∑ q, E q • dipole q
```

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.coupling_eq`

Each matrix entry samples just one spherical component, even
when the incident field is a coherent superposition.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Zeeman.coupling_eq (E : Fin 3 → ℂ) :
  PhyslibQuantumMechanics.AtomicPhysics.Zeeman.coupling E = !![E 1, -(E 0 * ↑√2); E 2 * ↑√2, -E 1]
```

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.unpolarised`

For equal incoherent populations in the two lower sublevels the
averaged sum of squared excitation amplitudes equals the field intensity
in the chosen units. The identity is independent of polarisation.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Zeeman.unpolarised (E : Fin 3 → ℂ) :
  (∑ g, ∑ e, Complex.normSq (PhyslibQuantumMechanics.AtomicPhysics.Zeeman.coupling E e g)) / 2 =
    ∑ q, Complex.normSq (E q)
```

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.sigmaPlus`

Pure σ⁺ light drives only m = −1/2 to m′ = +1/2.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Zeeman.sigmaPlus (a : ℂ) :
  PhyslibQuantumMechanics.AtomicPhysics.Zeeman.coupling ![a, 0, 0] =
    -(a * ↑√2) • PhyslibQuantumMechanics.AtomicPhysics.Zeeman.raiseSpin
```

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.circular`

Rate of the m′ = +1/2 to m = −1/2 transition for isotropic linewidth
γ and relative σ⁺ mode weight s.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.Zeeman.circular (γ s : ℝ) : ℝ
```

Definition:

```lean
def circular (γ s : ℝ) : ℝ := γ * s * strength 0 0 1
```

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.linear`

Rate of the m′ = +1/2 to m = +1/2 transition for relative π weight p.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.Zeeman.linear (γ p : ℝ) : ℝ
```

Definition:

```lean
def linear (γ p : ℝ) : ℝ := γ * p * strength 1 0 0
```

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.linewidth`

Linewidth of the upper sublevel selected by σ⁺.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.Zeeman.linewidth (γ s p : ℝ) : ℝ
```

Definition:

```lean
def linewidth (γ s p : ℝ) : ℝ := circular γ s + linear γ p
```

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.leakage`

Dark branching fraction, used only when the total linewidth is positive.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.Zeeman.leakage (γ s p : ℝ) : ℝ
```

Definition:

```lean
def leakage (γ s p : ℝ) : ℝ := linear γ p / linewidth γ s p
```

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.partial_rates`

The angular matrix elements give a two-to-one ratio at equal weights.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Zeeman.partial_rates (γ s p : ℝ) :
  PhyslibQuantumMechanics.AtomicPhysics.Zeeman.circular γ s = γ * s * (2 / 3) ∧
    PhyslibQuantumMechanics.AtomicPhysics.Zeeman.linear γ p = γ * p * (1 / 3)
```

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.linewidth_pos`

A positive mode density in at least one allowed channel suffices.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Zeeman.linewidth_pos {γ s p : ℝ} (hγ : 0 < γ) (hs : 0 ≤ s)
  (_hp : 0 ≤ p) (h : 0 < s + p) : 0 < PhyslibQuantumMechanics.AtomicPhysics.Zeeman.linewidth γ s p
```

Hypotheses:

- `hγ : 0 < γ`
- `hs : 0 ≤ s`
- `_hp : 0 ≤ p`
- `h : 0 < s + p`

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.leakage_eq`

Branching is independent of the common positive decay scale.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Zeeman.leakage_eq {γ s p : ℝ} (hγ : 0 < γ) (hs : 0 ≤ s)
  (hp : 0 ≤ p) (h : 0 < s + p) :
  PhyslibQuantumMechanics.AtomicPhysics.Zeeman.leakage γ s p = p / (2 * s + p)
```

Hypotheses:

- `hγ : 0 < γ`
- `hs : 0 ≤ s`
- `hp : 0 ≤ p`
- `h : 0 < s + p`

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.branching`

The two branch fractions form a probability distribution.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Zeeman.branching {γ s p : ℝ} (hγ : 0 < γ) (hs : 0 ≤ s)
  (hp : 0 ≤ p) (h : 0 < s + p) :
  PhyslibQuantumMechanics.AtomicPhysics.Zeeman.leakage γ s p ∈ Set.Icc 0 1 ∧
    PhyslibQuantumMechanics.AtomicPhysics.Zeeman.circular γ s /
          PhyslibQuantumMechanics.AtomicPhysics.Zeeman.linewidth γ s p +
        PhyslibQuantumMechanics.AtomicPhysics.Zeeman.leakage γ s p =
      1
```

Hypotheses:

- `hγ : 0 < γ`
- `hs : 0 ≤ s`
- `hp : 0 ≤ p`
- `h : 0 < s + p`

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.isotropic`

An isotropic reservoir fixes the dark fraction at 1/3 regardless
of the incident drive amplitude.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Zeeman.isotropic {γ : ℝ} (hγ : 0 < γ) :
  PhyslibQuantumMechanics.AtomicPhysics.Zeeman.linewidth γ 1 1 = γ ∧
    PhyslibQuantumMechanics.AtomicPhysics.Zeeman.leakage γ 1 1 = 1 / 3
```

Hypotheses:

- `hγ : 0 < γ`

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.resolvedJumps`

The two polarisation-resolved decays and the independent return,
ordered as bright, shelving and repumping. Basis order is lower −,
upper +, lower +.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.Zeeman.resolvedJumps (γ s p κ : ℝ) :
  Fin 3 → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat
```

Definition:

```lean
def resolvedJumps (γ s p κ : ℝ) : Fin 3 → Shelving.Mat :=
  ![single 0 1 ↑(Real.sqrt (circular γ s)), single 2 1 ↑(Real.sqrt (linear γ p)),
    single 0 2 ↑(Real.sqrt κ)]
```

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.resolvedJumps_eq`

The polarisation-resolved jumps match the shelving model exactly.
The identities on rates hold at either endpoint, including a closed
bright or dark branch. For a physical return take κ ≥ 0.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Zeeman.resolvedJumps_eq {γ s p : ℝ} (hγ : 0 < γ) (hs : 0 ≤ s)
  (hp : 0 ≤ p) (h : 0 < s + p) (κ : ℝ) :
  PhyslibQuantumMechanics.AtomicPhysics.Zeeman.resolvedJumps γ s p κ =
    PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps
      (PhyslibQuantumMechanics.AtomicPhysics.Zeeman.linewidth γ s p)
      (PhyslibQuantumMechanics.AtomicPhysics.Zeeman.leakage γ s p) κ
```

Hypotheses:

- `hγ : 0 < γ`
- `hs : 0 ≤ s`
- `hp : 0 ≤ p`
- `h : 0 < s + p`

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.design`

At a fixed positive total linewidth every fraction β in the unit
interval is realised by a unique pair of nonnegative mode weights.
The common scale is chosen to equal the target linewidth.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Zeeman.design {γ s p : ℝ} (hγ : 0 < γ) (hs : 0 ≤ s)
  (hp : 0 ≤ p) (h : 0 < s + p) (β : ℝ) :
  PhyslibQuantumMechanics.AtomicPhysics.Zeeman.linewidth γ s p = γ ∧
      PhyslibQuantumMechanics.AtomicPhysics.Zeeman.leakage γ s p = β ↔
    s = 3 * (1 - β) / 2 ∧ p = 3 * β
```

Hypotheses:

- `hγ : 0 < γ`
- `hs : 0 ≤ s`
- `hp : 0 ≤ p`
- `h : 0 < s + p`

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.benchmark_rates`

Polarisation-selective reservoir giving a one per cent leak at unit linewidth.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Zeeman.benchmark_rates :
  PhyslibQuantumMechanics.AtomicPhysics.Zeeman.linewidth 1 (297 / 200) (3 / 100) = 1 ∧
    PhyslibQuantumMechanics.AtomicPhysics.Zeeman.leakage 1 (297 / 200) (3 / 100) = 1 / 100
```

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.benchmark_jumps`

The previous shelving benchmark including the incoherent return.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Zeeman.benchmark_jumps :
  PhyslibQuantumMechanics.AtomicPhysics.Zeeman.resolvedJumps 1 (297 / 200) (3 / 100) (1 / 100) =
    PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps 1 (1 / 100) (1 / 100)
```

### `PhyslibQuantumMechanics.AtomicPhysics.Zeeman.design_exists`

Nonnegative weights that realise any target β, including both endpoints.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.Zeeman.design_exists {γ : ℝ} (hγ : 0 < γ) {β : ℝ}
  (hb : β ∈ Set.Icc 0 1) :
  ∃ s p,
    0 ≤ s ∧
      0 ≤ p ∧
        0 < s + p ∧
          PhyslibQuantumMechanics.AtomicPhysics.Zeeman.linewidth γ s p = γ ∧
            PhyslibQuantumMechanics.AtomicPhysics.Zeeman.leakage γ s p = β
```

Hypotheses:

- `hγ : 0 < γ`
- `hb : β ∈ Set.Icc 0 1`
