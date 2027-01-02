# The size shift of atomic levels

Module `PhyslibQuantumMechanics.NuclearSize.LevelShift`, source [`PhyslibQuantumMechanics/NuclearSize/LevelShift.lean`](../../../PhyslibQuantumMechanics/NuclearSize/LevelShift.lean).

## Overview

In atomic units an electron bound to a nucleus of charge `Z` and finite size gains the energy
`Z (1/r - φ(r))`, with `φ` the potential of the charge. Its mean in a state is `Z` times the lost
attraction of `NuclearSize/ChargeCloud`. Here are bounds on exact energies, the value for
hydrogen-like levels, and the step to several electrons.

## Key results

* `shift_between` : for the lowest state of a given symmetry the exact shift lies between the mean of the
  size correction in the perturbed state and its mean in the unperturbed state.
* `hydrogen_field` : for a level `νs` the first-order shift is `(2/3) (Z⁴/ν³) ⟨r²⟩`.
* `ground_shift` : for `1s` the first-order shift is `(2/3) Z⁴ ⟨r²⟩ - (2/3) Z⁵ ⟨r³⟩` up to `(2/5) Z⁶ ⟨r⁴⟩`.
* `manyElectron_shift` : for several electrons the density is that of all electrons together.
* `transition_shift` : a line is shifted by the difference of the coefficients of its two levels.

Lengths are in Bohr radii and energies in hartree. The electrons are non-relativistic.

## A. Exact energies

### `PhyslibQuantumMechanics.NuclearSize.shift_between`

**Bounds on the exact shift.** Let `h ψ` be the mean energy of a trial state for a point nucleus and
`v ψ` the mean of the size correction. If `E₀` is the lowest value of `h`, taken at `ψ₀`, and `E₁` the
lowest value of `h + v`, taken at `ψ₁`, then `v ψ₁ ≤ E₁ - E₀ ≤ v ψ₀`. The trial states may be all normalised
states of one symmetry, such as the triplet S states of helium.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.shift_between.{u_1} {𝓢 : Type u_1} {h v : 𝓢 → ℝ} {E₀ E₁ : ℝ}
  {ψ₀ ψ₁ : 𝓢} (h0 : ∀ (ψ : 𝓢), E₀ ≤ h ψ) (e0 : h ψ₀ = E₀) (h1 : ∀ (ψ : 𝓢), E₁ ≤ h ψ + v ψ)
  (e1 : h ψ₁ + v ψ₁ = E₁) : v ψ₁ ≤ E₁ - E₀ ∧ E₁ - E₀ ≤ v ψ₀
```

Hypotheses:

- `h0 : ∀ (ψ : 𝓢), E₀ ≤ h ψ`
- `e0 : h ψ₀ = E₀`
- `h1 : ∀ (ψ : 𝓢), E₁ ≤ h ψ + v ψ`
- `e1 : h ψ₁ + v ψ₁ = E₁`

## B. Hydrogen-like levels

### `PhyslibQuantumMechanics.NuclearSize.sizeCoefficient`

The size coefficient of a level with the electron density `n₀` at the nucleus: the first-order shift
divided by `⟨r²⟩`.

```lean
def PhyslibQuantumMechanics.NuclearSize.sizeCoefficient (Z n₀ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def sizeCoefficient (Z n₀ : ℝ) : ℝ := Z * (2 * π / 3 * n₀)
```

### `PhyslibQuantumMechanics.NuclearSize.hydrogenDensity`

The density at the nucleus in the level `νs` of a hydrogen-like ion, `Z³ |R(0)|²/(4π ∫u²)`, with
Physlib's radial functions in units of `a₀/Z`.

```lean
def PhyslibQuantumMechanics.NuclearSize.hydrogenDensity (Z : ℝ) (ν : ℕ) : ℝ
```

Definition:

```lean
noncomputable def hydrogenDensity (Z : ℝ) (ν : ℕ) : ℝ :=
  Z ^ 3 / (4 * π) * (PhyslibAlpha.Hydrogen.radialR ν 0 0 ^ 2 / PhyslibAlpha.Hydrogen.radialMoment ν 0 0)
```

### `PhyslibQuantumMechanics.NuclearSize.hydrogen_field`

**Hydrogen-like levels.** The level `νs` has the size coefficient `(2/3) Z⁴/ν³`.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.hydrogen_field (Z : ℝ) {ν : ℕ} (hν : 0 < ν) :
  PhyslibQuantumMechanics.NuclearSize.sizeCoefficient Z
      (PhyslibQuantumMechanics.NuclearSize.hydrogenDensity Z ν) =
    2 / 3 * Z ^ 4 / ↑ν ^ 3
```

Hypotheses:

- `hν : 0 < ν`

### `PhyslibQuantumMechanics.NuclearSize.abs_exp_sub_le`

```lean
theorem PhyslibQuantumMechanics.NuclearSize.abs_exp_sub_le {x : ℝ} (hx : 0 ≤ x) :
  |Real.exp (-x) - (1 - x)| ≤ x ^ 2 / 2
```

Hypotheses:

- `hx : 0 ≤ x`

### `PhyslibQuantumMechanics.NuclearSize.ground_shift`

**The ground state of a hydrogen-like ion.** Its density is `(Z³/π) e^{-2Zr}`. The first-order shift is
`(2/3) Z⁴ ⟨r²⟩ - (2/3) Z⁵ ⟨r³⟩` up to `(2/5) Z⁶ ⟨r⁴⟩`, with the moments of the nuclear charge.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.ground_shift {μ : MeasureTheory.Measure ℝ}
  [MeasureTheory.IsProbabilityMeasure μ] (hμ : ∀ᵐ (s : ℝ) ∂μ, 0 ≤ s)
  (h2 : MeasureTheory.Integrable (fun s => s ^ 2) μ)
  (h3 : MeasureTheory.Integrable (fun s => s ^ 3) μ)
  (h4 : MeasureTheory.Integrable (fun s => s ^ 4) μ) {Z : ℝ} (hZ : 0 < Z) :
  |(Z *
          PhyslibQuantumMechanics.NuclearSize.lostAttraction μ fun r =>
            Z ^ 3 / Real.pi * Real.exp (-(2 * Z * r))) -
        (2 / 3 * Z ^ 4 * ∫ (s : ℝ), s ^ 2 ∂μ - 2 / 3 * Z ^ 5 * ∫ (s : ℝ), s ^ 3 ∂μ)| ≤
    2 / 5 * Z ^ 6 * ∫ (s : ℝ), s ^ 4 ∂μ
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hμ : ∀ᵐ (s : ℝ) ∂μ, 0 ≤ s`
- `h2 : MeasureTheory.Integrable (fun s => s ^ 2) μ`
- `h3 : MeasureTheory.Integrable (fun s => s ^ 3) μ`
- `h4 : MeasureTheory.Integrable (fun s => s ^ 4) μ`
- `hZ : 0 < Z`

## C. Several electrons

### `PhyslibQuantumMechanics.NuclearSize.HasDensity`

The distances `r i` of the electrons from the nucleus have together the radial density `4πr² n(r)`.

```lean
def PhyslibQuantumMechanics.NuclearSize.HasDensity.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] [Fintype ι] (P : MeasureTheory.Measure Ω) (r : ι → Ω → ℝ) (n : ℝ → ℝ) : Prop
```

Definition:

```lean
def HasDensity {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω) (r : ι → Ω → ℝ)
    (n : ℝ → ℝ) : Prop :=
  ∑ i, P.map (r i) = (volume.restrict (Ioi 0)).withDensity fun x => ENNReal.ofReal (4 * π * x ^ 2 * n x)
```

### `PhyslibQuantumMechanics.NuclearSize.hasDensity_single`

One electron with any non-negative radial density satisfies `HasDensity`, so it is not an empty
condition.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.hasDensity_single (n : ℝ → ℝ) :
  PhyslibQuantumMechanics.NuclearSize.HasDensity
    ((MeasureTheory.volume.restrict (Set.Ioi 0)).withDensity fun x =>
      ENNReal.ofReal (4 * Real.pi * x ^ 2 * n x))
    (fun x => id) n
```

### `PhyslibQuantumMechanics.NuclearSize.manyElectron_shift`

**Several electrons.** The mean of the size correction, summed over the electrons, is the lost attraction
for the density of all electrons together.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.manyElectron_shift.{u_1, u_2} {μ : MeasureTheory.Measure ℝ}
  [MeasureTheory.IsProbabilityMeasure μ] {Ω : Type u_1} {ι : Type u_2} [MeasurableSpace Ω]
  [Fintype ι] {P : MeasureTheory.Measure Ω} {r : ι → Ω → ℝ} (hr : ∀ (i : ι), Measurable (r i))
  {n : ℝ → ℝ} (hm : Measurable n) (hn : ∀ (x : ℝ), 0 < x → 0 ≤ n x)
  (hd : PhyslibQuantumMechanics.NuclearSize.HasDensity P r n)
  (hi :
    ∀ (i : ι), MeasureTheory.Integrable (fun ω => 1 / r i ω - ∫ (s : ℝ), 1 / max (r i ω) s ∂μ) P) :
  ∫ (ω : Ω), ∑ i, (1 / r i ω - ∫ (s : ℝ), 1 / max (r i ω) s ∂μ) ∂P =
    PhyslibQuantumMechanics.NuclearSize.lostAttraction μ n
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hr : ∀ (i : ι), Measurable (r i)`
- `hm : Measurable n`
- `hn : ∀ (x : ℝ), 0 < x → 0 ≤ n x`
- `hd : PhyslibQuantumMechanics.NuclearSize.HasDensity P r n`
- `hi : ∀ (i : ι), MeasureTheory.Integrable (fun ω => 1 / r i ω - ∫ (s : ℝ), 1 / max (r i ω) s ∂μ) P`

## D. Lines

### `PhyslibQuantumMechanics.NuclearSize.transition_shift`

**A line** between two levels with densities `a` and `b` at the nucleus is shifted by
`Z (2π/3) (b - a) ⟨r²⟩`. For an ionisation energy `a` is the density in the ion that is left.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.transition_shift (Z a b R : ℝ) :
  PhyslibQuantumMechanics.NuclearSize.sizeCoefficient Z b * R -
      PhyslibQuantumMechanics.NuclearSize.sizeCoefficient Z a * R =
    Z * (2 * Real.pi / 3) * (b - a) * R
```
