# Isotope shifts and the difference of two charge radii

Module `PhyslibQuantumMechanics.NuclearSize.IsotopeShift`, source [`PhyslibQuantumMechanics/NuclearSize/IsotopeShift.lean`](../../../PhyslibQuantumMechanics/NuclearSize/IsotopeShift.lean).

## Overview

Two isotopes of an element have nearly the same electrons but different nuclei. In the difference of
their transition frequencies most of the electron structure cancels. What is left beyond the theory for
point nuclei gives the difference of the squared charge radii, once the hyperfine structure has been
taken out.

## Key results

* `isotope_split`, `radiusDiff_eq` : the size part of an isotope shift in terms of the difference and the
  sum of the squared radii, and its exact inversion.
* `radiusDiff_error` : how errors of the shift and of the two coefficients carry over.
* `centroid_eq` : the mean over the hyperfine levels, weighted by `2F + 1`, removes the first-order
  hyperfine energy for any two spins.
* `centroid_one_half` : for spins 1 and ½ the level `F = 3/2` lies a third of the splitting from the mean.
* `repulsion_upper`, `repulsion_lower`, `repulsion_bounds` : two coupled levels move apart by equal
  amounts, `V²/Δ` up to `V⁴/Δ³`.
* `radius_error` : from a squared radius to a radius.

## A. From the shift to the radii

### `PhyslibQuantumMechanics.NuclearSize.isotope_split`

**Size part of an isotope shift.** With `C` the mean of the size coefficients of the two isotopes and
`D` half their difference, `F₁R₁ - F₂R₂ = C (R₁ - R₂) + D (R₁ + R₂)`. Here `R` is a mean square
radius.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.isotope_split (F₁ F₂ R₁ R₂ : ℝ) :
  F₁ * R₁ - F₂ * R₂ = (F₁ + F₂) / 2 * (R₁ - R₂) + (F₁ - F₂) / 2 * (R₁ + R₂)
```

### `PhyslibQuantumMechanics.NuclearSize.radiusDiff`

The difference of the squared radii for a measured shift `ν`, the shift `ν₀` of point nuclei, the
coefficients `C` and `D` and an approximate sum `T` of the squared radii.

```lean
def PhyslibQuantumMechanics.NuclearSize.radiusDiff (ν ν₀ C D T : ℝ) : ℝ
```

Definition:

```lean
noncomputable def radiusDiff (ν ν₀ C D T : ℝ) : ℝ := (ν - ν₀ - D * T) / C
```

### `PhyslibQuantumMechanics.NuclearSize.radiusDiff_eq`

**Exact inversion.**

```lean
theorem PhyslibQuantumMechanics.NuclearSize.radiusDiff_eq {C : ℝ} (hC : C ≠ 0) {ν ν₀ D R₁ R₂ : ℝ}
  (h : ν = ν₀ + C * (R₁ - R₂) + D * (R₁ + R₂)) :
  PhyslibQuantumMechanics.NuclearSize.radiusDiff ν ν₀ C D (R₁ + R₂) = R₁ - R₂
```

Hypotheses:

- `hC : C ≠ 0`
- `h : ν = ν₀ + C * (R₁ - R₂) + D * (R₁ + R₂)`

### `PhyslibQuantumMechanics.NuclearSize.radiusDiff_error`

**Errors.** Let the true shift obey `ν = ν₀ + C (R₁ - R₂) + D (R₁ + R₂)`. With a measured shift
within `a`, a theory for point nuclei within `b`, a coefficient `C'` within `c` of `C`, and a product
`D'T` within `d` of `D (R₁ + R₂)`, the difference of the squared radii is found to
`(a + b + d + c |R₁ - R₂|)/|C'|`.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.radiusDiff_error {C C' : ℝ} (hC' : C' ≠ 0)
  {ν ν' ν₀ ν₀' D D' T R₁ R₂ a b c d : ℝ} (h : ν = ν₀ + C * (R₁ - R₂) + D * (R₁ + R₂))
  (ha : |ν' - ν| ≤ a) (hb : |ν₀' - ν₀| ≤ b) (hc : |C' - C| ≤ c)
  (hd : |D' * T - D * (R₁ + R₂)| ≤ d) :
  |PhyslibQuantumMechanics.NuclearSize.radiusDiff ν' ν₀' C' D' T - (R₁ - R₂)| ≤
    (a + b + d + c * |R₁ - R₂|) / |C'|
```

Hypotheses:

- `hC' : C' ≠ 0`
- `h : ν = ν₀ + C * (R₁ - R₂) + D * (R₁ + R₂)`
- `ha : |ν' - ν| ≤ a`
- `hb : |ν₀' - ν₀| ≤ b`
- `hc : |C' - C| ≤ c`
- `hd : |D' * T - D * (R₁ + R₂)| ≤ d`

### `PhyslibQuantumMechanics.NuclearSize.radius_error`

**From squared radius to radius.** `|√a - √b| ≤ |a - b|/(√a + √b)`, in fact an equality.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.radius_error {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
  |√a - √b| = |a - b| / (√a + √b)
```

Hypotheses:

- `ha : 0 < a`
- `hb : 0 ≤ b`

## B. The hyperfine mean

### `PhyslibQuantumMechanics.NuclearSize.spinProduct`

Twice the mean of the product of two spins `a/2` and `b/2` with total spin `f/2`.

```lean
def PhyslibQuantumMechanics.NuclearSize.spinProduct (a b f : ℝ) : ℝ
```

Definition:

```lean
noncomputable def spinProduct (a b f : ℝ) : ℝ := (f * (f + 2) - a * (a + 2) - b * (b + 2)) / 4
```

### `PhyslibQuantumMechanics.NuclearSize.sum_weight`

```lean
theorem PhyslibQuantumMechanics.NuclearSize.sum_weight (d : ℝ) (m : ℕ) :
  ∑ k ∈ Finset.range m, (d + 2 * ↑k + 1) = ↑m * (d + ↑m)
```

### `PhyslibQuantumMechanics.NuclearSize.sum_cube`

```lean
theorem PhyslibQuantumMechanics.NuclearSize.sum_cube (d : ℝ) (m : ℕ) :
  ∑ k ∈ Finset.range m, (d + 2 * ↑k + 1) ^ 3 = ↑m * (d + ↑m) * ((d + ↑m) ^ 2 + ↑m ^ 2 - 1)
```

### `PhyslibQuantumMechanics.NuclearSize.sum_spinProduct`

**The hyperfine energies add up to zero.** For spins `a/2` and `b/2` with `b ≤ a` the total spin is
`f/2` with `f = a - b + 2k`, `k = 0, …, b`. Weighted by the number `f + 1` of states, the products of the
two spins sum to zero.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.sum_spinProduct {a b : ℕ} (h : b ≤ a) :
  ∑ k ∈ Finset.range (b + 1),
      (↑(a - b) + 2 * ↑k + 1) *
        PhyslibQuantumMechanics.NuclearSize.spinProduct (↑a) (↑b) (↑(a - b) + 2 * ↑k) =
    0
```

Hypotheses:

- `h : b ≤ a`

### `PhyslibQuantumMechanics.NuclearSize.centroid_eq`

**The centroid.** If every hyperfine level is `E + A ⟨I·S⟩`, the mean weighted by the number of states
is `E`.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.centroid_eq {a b : ℕ} (h : b ≤ a) (E A : ℝ) :
  (∑ k ∈ Finset.range (b + 1),
        (↑(a - b) + 2 * ↑k + 1) *
          (E + A * PhyslibQuantumMechanics.NuclearSize.spinProduct (↑a) (↑b) (↑(a - b) + 2 * ↑k))) /
      ∑ k ∈ Finset.range (b + 1), (↑(a - b) + 2 * ↑k + 1) =
    E
```

Hypotheses:

- `h : b ≤ a`

### `PhyslibQuantumMechanics.NuclearSize.centroid_one_half`

**Spins 1 and ½.** The levels `F = 3/2` and `F = 1/2` are `E + A/2` and `E - A`. So the upper one lies a
third of the splitting `3A/2` from the mean.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.centroid_one_half (E A : ℝ) :
  E + A * PhyslibQuantumMechanics.NuclearSize.spinProduct 2 1 3 - E =
    (E + A * PhyslibQuantumMechanics.NuclearSize.spinProduct 2 1 3 -
        (E + A * PhyslibQuantumMechanics.NuclearSize.spinProduct 2 1 1)) /
      3
```

## C. Levels of equal total spin repel

### `PhyslibQuantumMechanics.NuclearSize.repulsion`

How far two levels a distance `Δ` apart move when they are coupled by `V`.

```lean
def PhyslibQuantumMechanics.NuclearSize.repulsion (Δ V : ℝ) : ℝ
```

Definition:

```lean
noncomputable def repulsion (Δ V : ℝ) : ℝ := (√(Δ ^ 2 + 4 * V ^ 2) - Δ) / 2
```

### `PhyslibQuantumMechanics.NuclearSize.repulsion_root`

```lean
theorem PhyslibQuantumMechanics.NuclearSize.repulsion_root (Δ V : ℝ) :
  PhyslibQuantumMechanics.NuclearSize.repulsion Δ V *
      (PhyslibQuantumMechanics.NuclearSize.repulsion Δ V + Δ) =
    V ^ 2
```

### `PhyslibQuantumMechanics.NuclearSize.repulsion_upper`

The upper level `E₂` goes up: `E₂ + δ` is a root of the characteristic equation
`(E - E₁)(E - E₂) = V²`.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.repulsion_upper (E₁ E₂ V : ℝ) :
  (E₂ + PhyslibQuantumMechanics.NuclearSize.repulsion (E₂ - E₁) V - E₁) *
      (E₂ + PhyslibQuantumMechanics.NuclearSize.repulsion (E₂ - E₁) V - E₂) =
    V ^ 2
```

### `PhyslibQuantumMechanics.NuclearSize.repulsion_lower`

The lower level `E₁` goes down by the same amount.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.repulsion_lower (E₁ E₂ V : ℝ) :
  (E₁ - PhyslibQuantumMechanics.NuclearSize.repulsion (E₂ - E₁) V - E₁) *
      (E₁ - PhyslibQuantumMechanics.NuclearSize.repulsion (E₂ - E₁) V - E₂) =
    V ^ 2
```

### `PhyslibQuantumMechanics.NuclearSize.repulsion_bounds`

**Size of the repulsion.** It is at most the second-order value `V²/Δ`, and at least
`V²/Δ - V⁴/Δ³`.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.repulsion_bounds {Δ : ℝ} (hΔ : 0 < Δ) (V : ℝ) :
  V ^ 2 / Δ - V ^ 4 / Δ ^ 3 ≤ PhyslibQuantumMechanics.NuclearSize.repulsion Δ V ∧
    PhyslibQuantumMechanics.NuclearSize.repulsion Δ V ≤ V ^ 2 / Δ
```

Hypotheses:

- `hΔ : 0 < Δ`
