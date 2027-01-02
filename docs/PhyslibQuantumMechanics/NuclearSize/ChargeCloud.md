# The attraction lost to a nucleus of finite size

Module `PhyslibQuantumMechanics.NuclearSize.ChargeCloud`, source [`PhyslibQuantumMechanics/NuclearSize/ChargeCloud.lean`](../../../PhyslibQuantumMechanics/NuclearSize/ChargeCloud.lean).

## Overview

An electron inside the charge of a nucleus is attracted less than by a point charge. A spherical
nuclear charge of total one is described by the distribution `μ` of its radius, a probability
measure on `[0, ∞)`, so a shell, a ball and a smooth density are all covered. An electron at
distance `r` then feels `∫ 1/max(r, s) dμ(s)` in place of `1/r`.

With `n(r)` the electron density, averaged over directions, the lost attraction is
`W = ∫₀^∞ 4πr² n(r) (1/r - ∫ 1/max(r, s) dμ(s)) dr`. The first-order shift of the level is `Z e² W`.

## Key results

* `shell_average` : the average of `1/|x - y|` over the directions of `y` is `1/max(|x|, |y|)`.
* `lostAttraction_eq` : `W` is the mean over `μ` of the value for a shell.
* `lostAttraction_const` : for a constant density `W = (2π/3) n₀ ⟨r²⟩`.
* `lostAttraction_sub_le` : if `|n(r) - n₀| ≤ K r`, the error of that is at most `(π/3) K ⟨r³⟩`.
* `lostAttraction_cusp` : if `|n(r) - n₀ - n₁ r| ≤ K r²`, then `W` is `(2π/3) n₀ ⟨r²⟩ + (π/3) n₁ ⟨r³⟩`
  up to `(π/5) K ⟨r⁴⟩`.
* `lostAttraction_le_of_vanish` : if `|n(r)| ≤ K rᵐ`, then `|W| ≤ 4π K ⟨r^(m+2)⟩ / ((m+2)(m+3))`.

Relativity, QED, nuclear polarisation and deformed nuclei are not treated.

## A. The shell theorem

### `PhyslibQuantumMechanics.NuclearSize.shell_average`

**Newton's shell theorem.** Averaged over the directions of `y`, with `t` the cosine of the angle
between `x` and `y`, `1/|x - y|` is `1/max(|x|, |y|)`. The case of equal lengths is included.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.shell_average {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
  1 / 2 * ∫ (t : ℝ) in -1..1, 1 / √(r ^ 2 + s ^ 2 - 2 * r * s * t) = 1 / max r s
```

Hypotheses:

- `hr : 0 < r`
- `hs : 0 < s`

## B. One shell

### `PhyslibQuantumMechanics.NuclearSize.deficit`

The attraction that an electron at distance `r` loses when unit charge sits on a shell of radius
`s` and not at the centre.

```lean
def PhyslibQuantumMechanics.NuclearSize.deficit (s r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def deficit (s r : ℝ) : ℝ := 1 / r - 1 / max r s
```

### `PhyslibQuantumMechanics.NuclearSize.deficit_of_le`

```lean
theorem PhyslibQuantumMechanics.NuclearSize.deficit_of_le {s r : ℝ} (h : s ≤ r) :
  PhyslibQuantumMechanics.NuclearSize.deficit s r = 0
```

Hypotheses:

- `h : s ≤ r`

### `PhyslibQuantumMechanics.NuclearSize.deficit_of_ge`

```lean
theorem PhyslibQuantumMechanics.NuclearSize.deficit_of_ge {s r : ℝ} (h : r ≤ s) :
  PhyslibQuantumMechanics.NuclearSize.deficit s r = 1 / r - 1 / s
```

Hypotheses:

- `h : r ≤ s`

### `PhyslibQuantumMechanics.NuclearSize.deficit_nonneg`

```lean
theorem PhyslibQuantumMechanics.NuclearSize.deficit_nonneg {s r : ℝ} (hr : 0 < r) :
  0 ≤ PhyslibQuantumMechanics.NuclearSize.deficit s r
```

Hypotheses:

- `hr : 0 < r`

### `PhyslibQuantumMechanics.NuclearSize.measurable_deficit`

```lean
theorem PhyslibQuantumMechanics.NuclearSize.measurable_deficit :
  Measurable fun p => PhyslibQuantumMechanics.NuclearSize.deficit p.2 p.1
```

### `PhyslibQuantumMechanics.NuclearSize.shellLoss`

The attraction lost to a shell of radius `s`, for the electron density `n`.

```lean
def PhyslibQuantumMechanics.NuclearSize.shellLoss (n : ℝ → ℝ) (s : ℝ) : ℝ
```

Definition:

```lean
noncomputable def shellLoss (n : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), 4 * π * r ^ 2 * n r * deficit s r
```

### `PhyslibQuantumMechanics.NuclearSize.shellLoss_eq`

Only the inside of the shell counts.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.shellLoss_eq (n : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
  PhyslibQuantumMechanics.NuclearSize.shellLoss n s =
    ∫ (r : ℝ) in 0..s, 4 * Real.pi * r ^ 2 * n r * (1 / r - 1 / s)
```

Hypotheses:

- `hs : 0 ≤ s`

### `PhyslibQuantumMechanics.NuclearSize.integral_pow_deficit`

```lean
theorem PhyslibQuantumMechanics.NuclearSize.integral_pow_deficit {s : ℝ} (hs : 0 ≤ s) (m : ℕ) :
  ∫ (r : ℝ) in 0..s, 4 * Real.pi * r ^ 2 * r ^ m * (1 / r - 1 / s) =
    4 * Real.pi * s ^ (m + 2) / ((↑m + 2) * (↑m + 3))
```

Hypotheses:

- `hs : 0 ≤ s`

### `PhyslibQuantumMechanics.NuclearSize.intervalIntegrable_pow_deficit`

```lean
theorem PhyslibQuantumMechanics.NuclearSize.intervalIntegrable_pow_deficit (c s : ℝ) (m : ℕ) :
  IntervalIntegrable (fun r => 4 * Real.pi * r ^ 2 * (c * r ^ m) * (1 / r - 1 / s))
    MeasureTheory.volume 0 s
```

### `PhyslibQuantumMechanics.NuclearSize.shellLoss_pow`

A density `c rᵐ` loses `4π c s^(m+2)/((m+2)(m+3))` to a shell of radius `s`.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.shellLoss_pow {s : ℝ} (hs : 0 ≤ s) (c : ℝ) (m : ℕ) :
  PhyslibQuantumMechanics.NuclearSize.shellLoss (fun r => c * r ^ m) s =
    4 * Real.pi * c * s ^ (m + 2) / ((↑m + 2) * (↑m + 3))
```

Hypotheses:

- `hs : 0 ≤ s`

### `PhyslibQuantumMechanics.NuclearSize.abs_shellLoss_le`

**Bound for a shell.** If `|n(r)| ≤ K rᵐ`, the loss to a shell of radius `s` is at most
`4π K s^(m+2)/((m+2)(m+3))`.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.abs_shellLoss_le {n : ℝ → ℝ} {K : ℝ} {m : ℕ}
  (hn : ∀ (r : ℝ), 0 < r → |n r| ≤ K * r ^ m) {s : ℝ} (hs : 0 ≤ s) :
  |PhyslibQuantumMechanics.NuclearSize.shellLoss n s| ≤
    4 * Real.pi * K * s ^ (m + 2) / ((↑m + 2) * (↑m + 3))
```

Hypotheses:

- `hn : ∀ (r : ℝ), 0 < r → |n r| ≤ K * r ^ m`
- `hs : 0 ≤ s`

## C. A spherical charge

### `PhyslibQuantumMechanics.NuclearSize.lostAttraction`

The attraction lost to a spherical charge whose radius is distributed as `μ`.

```lean
def PhyslibQuantumMechanics.NuclearSize.lostAttraction (μ : MeasureTheory.Measure ℝ) (n : ℝ → ℝ) : ℝ
```

Definition:

```lean
noncomputable def lostAttraction (μ : Measure ℝ) (n : ℝ → ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), 4 * π * r ^ 2 * n r * (1 / r - ∫ s, 1 / max r s ∂μ)
```

### `PhyslibQuantumMechanics.NuclearSize.integrable_inv_max`

```lean
theorem PhyslibQuantumMechanics.NuclearSize.integrable_inv_max {μ : MeasureTheory.Measure ℝ}
  [MeasureTheory.IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r) :
  MeasureTheory.Integrable (fun s => 1 / max r s) μ
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hr : 0 < r`

### `PhyslibQuantumMechanics.NuclearSize.integral_deficit`

```lean
theorem PhyslibQuantumMechanics.NuclearSize.integral_deficit {μ : MeasureTheory.Measure ℝ}
  [MeasureTheory.IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r) :
  ∫ (s : ℝ), PhyslibQuantumMechanics.NuclearSize.deficit s r ∂μ = 1 / r - ∫ (s : ℝ), 1 / max r s ∂μ
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hr : 0 < r`

### `PhyslibQuantumMechanics.NuclearSize.integrableOn_deficit`

```lean
theorem PhyslibQuantumMechanics.NuclearSize.integrableOn_deficit {n : ℝ → ℝ} (hm : Measurable n) {M : ℝ}
  (hM : ∀ (r : ℝ), 0 < r → |n r| ≤ M) {s : ℝ} (hs : 0 ≤ s) :
  MeasureTheory.IntegrableOn
    (fun r => 4 * Real.pi * r ^ 2 * n r * PhyslibQuantumMechanics.NuclearSize.deficit s r)
    (Set.Ioi 0) MeasureTheory.volume
```

Hypotheses:

- `hm : Measurable n`
- `hM : ∀ (r : ℝ), 0 < r → |n r| ≤ M`
- `hs : 0 ≤ s`

### `PhyslibQuantumMechanics.NuclearSize.integrable_deficit_prod`

```lean
theorem PhyslibQuantumMechanics.NuclearSize.integrable_deficit_prod {μ : MeasureTheory.Measure ℝ}
  [MeasureTheory.IsProbabilityMeasure μ] (hμ : ∀ᵐ (s : ℝ) ∂μ, 0 ≤ s)
  (h2 : MeasureTheory.Integrable (fun s => s ^ 2) μ) {n : ℝ → ℝ} (hm : Measurable n) {M : ℝ}
  (hM : ∀ (r : ℝ), 0 < r → |n r| ≤ M) :
  MeasureTheory.Integrable
    (fun p => 4 * Real.pi * p.1 ^ 2 * n p.1 * PhyslibQuantumMechanics.NuclearSize.deficit p.2 p.1)
    ((MeasureTheory.volume.restrict (Set.Ioi 0)).prod μ)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hμ : ∀ᵐ (s : ℝ) ∂μ, 0 ≤ s`
- `h2 : MeasureTheory.Integrable (fun s => s ^ 2) μ`
- `hm : Measurable n`
- `hM : ∀ (r : ℝ), 0 < r → |n r| ≤ M`

### `PhyslibQuantumMechanics.NuclearSize.lostAttraction_eq`

**Average over the charge.** The loss to a spherical charge is the mean of the losses to its
shells.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.lostAttraction_eq {μ : MeasureTheory.Measure ℝ}
  [MeasureTheory.IsProbabilityMeasure μ] (hμ : ∀ᵐ (s : ℝ) ∂μ, 0 ≤ s)
  (h2 : MeasureTheory.Integrable (fun s => s ^ 2) μ) {n : ℝ → ℝ} (hm : Measurable n) {M : ℝ}
  (hM : ∀ (r : ℝ), 0 < r → |n r| ≤ M) :
  PhyslibQuantumMechanics.NuclearSize.lostAttraction μ n =
    ∫ (s : ℝ), PhyslibQuantumMechanics.NuclearSize.shellLoss n s ∂μ
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hμ : ∀ᵐ (s : ℝ) ∂μ, 0 ≤ s`
- `h2 : MeasureTheory.Integrable (fun s => s ^ 2) μ`
- `hm : Measurable n`
- `hM : ∀ (r : ℝ), 0 < r → |n r| ≤ M`

### `PhyslibQuantumMechanics.NuclearSize.lostAttraction_const`

**The size correction.** For a constant electron density `n₀` the lost attraction is exactly
`(2π/3) n₀ ⟨r²⟩`: only the mean square radius of the charge counts, not its shape.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.lostAttraction_const {μ : MeasureTheory.Measure ℝ}
  [MeasureTheory.IsProbabilityMeasure μ] (hμ : ∀ᵐ (s : ℝ) ∂μ, 0 ≤ s)
  (h2 : MeasureTheory.Integrable (fun s => s ^ 2) μ) (n₀ : ℝ) :
  (PhyslibQuantumMechanics.NuclearSize.lostAttraction μ fun x => n₀) =
    2 * Real.pi / 3 * n₀ * ∫ (s : ℝ), s ^ 2 ∂μ
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hμ : ∀ᵐ (s : ℝ) ∂μ, 0 ≤ s`
- `h2 : MeasureTheory.Integrable (fun s => s ^ 2) μ`

### `PhyslibQuantumMechanics.NuclearSize.lostAttraction_cusp`

**The next term.** Let the electron density near the nucleus be `n₀ + n₁ r` up to `K r²`. Then the
lost attraction is `(2π/3) n₀ ⟨r²⟩ + (π/3) n₁ ⟨r³⟩` up to `(π/5) K ⟨r⁴⟩`. In an atom `n₁ = -2Z n₀` by
Kato's cusp condition, which is not used here.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.lostAttraction_cusp {μ : MeasureTheory.Measure ℝ}
  [MeasureTheory.IsProbabilityMeasure μ] (hμ : ∀ᵐ (s : ℝ) ∂μ, 0 ≤ s)
  (h2 : MeasureTheory.Integrable (fun s => s ^ 2) μ)
  (h3 : MeasureTheory.Integrable (fun s => s ^ 3) μ)
  (h4 : MeasureTheory.Integrable (fun s => s ^ 4) μ) {n : ℝ → ℝ} (hm : Measurable n) {M : ℝ}
  (hM : ∀ (r : ℝ), 0 < r → |n r| ≤ M) {n₀ n₁ K : ℝ}
  (hn : ∀ (r : ℝ), 0 < r → |n r - (n₀ + n₁ * r)| ≤ K * r ^ 2) :
  |PhyslibQuantumMechanics.NuclearSize.lostAttraction μ n -
        (2 * Real.pi / 3 * n₀ * ∫ (s : ℝ), s ^ 2 ∂μ + Real.pi / 3 * n₁ * ∫ (s : ℝ), s ^ 3 ∂μ)| ≤
    Real.pi / 5 * K * ∫ (s : ℝ), s ^ 4 ∂μ
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hμ : ∀ᵐ (s : ℝ) ∂μ, 0 ≤ s`
- `h2 : MeasureTheory.Integrable (fun s => s ^ 2) μ`
- `h3 : MeasureTheory.Integrable (fun s => s ^ 3) μ`
- `h4 : MeasureTheory.Integrable (fun s => s ^ 4) μ`
- `hm : Measurable n`
- `hM : ∀ (r : ℝ), 0 < r → |n r| ≤ M`
- `hn : ∀ (r : ℝ), 0 < r → |n r - (n₀ + n₁ * r)| ≤ K * r ^ 2`

### `PhyslibQuantumMechanics.NuclearSize.lostAttraction_sub_le`

**Error of the size correction.** If the electron density differs from its value `n₀` at the
nucleus by at most `K r`, the lost attraction differs from `(2π/3) n₀ ⟨r²⟩` by at most
`(π/3) K ⟨r³⟩`.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.lostAttraction_sub_le {μ : MeasureTheory.Measure ℝ}
  [MeasureTheory.IsProbabilityMeasure μ] (hμ : ∀ᵐ (s : ℝ) ∂μ, 0 ≤ s)
  (h2 : MeasureTheory.Integrable (fun s => s ^ 2) μ)
  (h3 : MeasureTheory.Integrable (fun s => s ^ 3) μ) {n : ℝ → ℝ} (hm : Measurable n) {M : ℝ}
  (hM : ∀ (r : ℝ), 0 < r → |n r| ≤ M) {n₀ K : ℝ} (hn : ∀ (r : ℝ), 0 < r → |n r - n₀| ≤ K * r) :
  |PhyslibQuantumMechanics.NuclearSize.lostAttraction μ n -
        2 * Real.pi / 3 * n₀ * ∫ (s : ℝ), s ^ 2 ∂μ| ≤
    Real.pi / 3 * K * ∫ (s : ℝ), s ^ 3 ∂μ
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hμ : ∀ᵐ (s : ℝ) ∂μ, 0 ≤ s`
- `h2 : MeasureTheory.Integrable (fun s => s ^ 2) μ`
- `h3 : MeasureTheory.Integrable (fun s => s ^ 3) μ`
- `hm : Measurable n`
- `hM : ∀ (r : ℝ), 0 < r → |n r| ≤ M`
- `hn : ∀ (r : ℝ), 0 < r → |n r - n₀| ≤ K * r`

### `PhyslibQuantumMechanics.NuclearSize.lostAttraction_le_of_vanish`

**States that avoid the nucleus.** If the electron density is at most `K rᵐ`, as for `m = 2l` with
orbital angular momentum `l`, the loss is at most `4π K ⟨r^(m+2)⟩/((m+2)(m+3))`.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.lostAttraction_le_of_vanish {μ : MeasureTheory.Measure ℝ}
  [MeasureTheory.IsProbabilityMeasure μ] (hμ : ∀ᵐ (s : ℝ) ∂μ, 0 ≤ s)
  (h2 : MeasureTheory.Integrable (fun s => s ^ 2) μ) {m : ℕ}
  (hmm : MeasureTheory.Integrable (fun s => s ^ (m + 2)) μ) {n : ℝ → ℝ} (hm : Measurable n) {M : ℝ}
  (hM : ∀ (r : ℝ), 0 < r → |n r| ≤ M) {K : ℝ} (hn : ∀ (r : ℝ), 0 < r → |n r| ≤ K * r ^ m) :
  |PhyslibQuantumMechanics.NuclearSize.lostAttraction μ n| ≤
    4 * Real.pi * K / ((↑m + 2) * (↑m + 3)) * ∫ (s : ℝ), s ^ (m + 2) ∂μ
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hμ : ∀ᵐ (s : ℝ) ∂μ, 0 ≤ s`
- `h2 : MeasureTheory.Integrable (fun s => s ^ 2) μ`
- `hmm : MeasureTheory.Integrable (fun s => s ^ (m + 2)) μ`
- `hm : Measurable n`
- `hM : ∀ (r : ℝ), 0 < r → |n r| ≤ M`
- `hn : ∀ (r : ℝ), 0 < r → |n r| ≤ K * r ^ m`

### `PhyslibQuantumMechanics.NuclearSize.lostAttraction_nonneg`

The lost attraction is not negative when the electron density is not.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.lostAttraction_nonneg {μ : MeasureTheory.Measure ℝ}
  [MeasureTheory.IsProbabilityMeasure μ] {n : ℝ → ℝ} (hn : ∀ (r : ℝ), 0 < r → 0 ≤ n r) :
  0 ≤ PhyslibQuantumMechanics.NuclearSize.lostAttraction μ n
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hn : ∀ (r : ℝ), 0 < r → 0 ≤ n r`
