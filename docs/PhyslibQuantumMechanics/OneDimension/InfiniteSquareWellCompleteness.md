# Every state of the infinite square well is a sum of its levels

Module `PhyslibQuantumMechanics.OneDimension.InfiniteSquareWellCompleteness`, source [`PhyslibQuantumMechanics/OneDimension/InfiniteSquareWellCompleteness.lean`](../../../PhyslibQuantumMechanics/OneDimension/InfiniteSquareWellCompleteness.lean).

## Overview

The levels `ψₙ(x) = √(2/L) sin(nπx/L)` are complete on `[0, L]`. A square-integrable `f` is
extended to `[-L, L]` as an odd function, and Mathlib's Parseval theorem for Fourier series on a
circle of length `2L` is applied to the extension; its coefficients are the sine coefficients.

## Key results

* `hasSum_norm_sq_coeff` : `∑ₙ |⟨ψₙ, f⟩|² = ∫₀ᴸ |f|²` for every square-integrable `f`.
* `tendsto_integral_sub_partialSum` : `∫₀ᴸ |f - ∑_{n<N} ⟨ψₙ, f⟩ ψₙ|² → 0`.
* `coeff_eq_zero_of_symmetric` : a state even about the centre has no even levels.
* `hasSum_sq_positionElement` : `∑ₖ ⟨k|x|n⟩² = ⟨n|x²|n⟩`.
* `hasSum_sq_momentumElement` : `∑ₖ |⟨k|p|n⟩|² = ⟨n|p²|n⟩ = (nπħ/L)²`.
* `hasSum_cosCoeff` : Parseval for the cosines, for a function with mean zero.
* `hasSum_mean_energy` : `∑ₙ Eₙ |⟨ψₙ, f⟩|² = (ħ²/2m) ∫₀ᴸ |f'|²` for a wave that vanishes at both
  walls; `f` may have corners.

Sums run over all natural numbers; the term `n = 0` is zero because `ψ₀ = 0`.

## Hypotheses

`L > 0` and `f` square integrable on `(0, L]`. No boundary condition on `f` is needed.

### `PhyslibQuantumMechanics.InfiniteSquareWell.coeff`

The amplitude `⟨ψₙ, f⟩ = ∫₀ᴸ ψₙ f`.

```lean
def PhyslibQuantumMechanics.InfiniteSquareWell.coeff (L : ℝ) (f : ℝ → ℂ) (n : ℕ) : ℂ
```

Definition:

```lean
noncomputable def coeff (L : ℝ) (f : ℝ → ℂ) (n : ℕ) : ℂ :=
  ∫ x in (0 : ℝ)..L, (eigenfunction L n x : ℂ) * f x
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.coeff_zero`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.coeff_zero (L : ℝ) (f : ℝ → ℂ) :
  PhyslibQuantumMechanics.InfiniteSquareWell.coeff L f 0 = 0
```

## A. The odd extension

## B. Parseval and convergence

### `PhyslibQuantumMechanics.InfiniteSquareWell.hasSum_norm_sq_coeff`

**Completeness of the levels.** For every square-integrable `f` on the well the squared
amplitudes add up to the whole norm: `∑ₙ |⟨ψₙ, f⟩|² = ∫₀ᴸ |f|²`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.hasSum_norm_sq_coeff {L : ℝ} {f : ℝ → ℂ} (hL : 0 < L)
  (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioc 0 L))) :
  HasSum (fun n => ‖PhyslibQuantumMechanics.InfiniteSquareWell.coeff L f n‖ ^ 2)
    (∫ (x : ℝ) in 0..L, ‖f x‖ ^ 2)
```

Hypotheses:

- `hL : 0 < L`
- `hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioc 0 L))`

### `PhyslibQuantumMechanics.InfiniteSquareWell.memLp_ofReal_continuous`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.memLp_ofReal_continuous {g : ℝ → ℝ} (hg : Continuous g)
  (L : ℝ) : MeasureTheory.MemLp (fun x => ↑(g x)) 2 (MeasureTheory.volume.restrict (Set.Ioc 0 L))
```

Hypotheses:

- `hg : Continuous g`

### `PhyslibQuantumMechanics.InfiniteSquareWell.partialSum`

`∑_{n<N} ⟨ψₙ, f⟩ ψₙ(x)`.

```lean
def PhyslibQuantumMechanics.InfiniteSquareWell.partialSum (L : ℝ) (f : ℝ → ℂ) (N : ℕ) (x : ℝ) : ℂ
```

Definition:

```lean
noncomputable def partialSum (L : ℝ) (f : ℝ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N, coeff L f n * (eigenfunction L n x : ℂ)
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.intervalIntegrable_eigenfunction_mul`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.intervalIntegrable_eigenfunction_mul {L : ℝ} {f : ℝ → ℂ}
  (hL : 0 < L) (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioc 0 L)))
  (n : ℕ) :
  IntervalIntegrable
    (fun x => ↑(PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n x) * f x)
    MeasureTheory.volume 0 L
```

Hypotheses:

- `hL : 0 < L`
- `hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioc 0 L))`

### `PhyslibQuantumMechanics.InfiniteSquareWell.memLp_partialSum`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.memLp_partialSum {L : ℝ} {f : ℝ → ℂ} (N : ℕ) :
  MeasureTheory.MemLp (PhyslibQuantumMechanics.InfiniteSquareWell.partialSum L f N) 2
    (MeasureTheory.volume.restrict (Set.Ioc 0 L))
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.coeff_partialSum`

The partial sum has the first `N` amplitudes of `f` and no others.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.coeff_partialSum {L : ℝ} {f : ℝ → ℂ} (hL : 0 < L)
  (N n : ℕ) :
  PhyslibQuantumMechanics.InfiniteSquareWell.coeff L
      (PhyslibQuantumMechanics.InfiniteSquareWell.partialSum L f N) n =
    if n < N then PhyslibQuantumMechanics.InfiniteSquareWell.coeff L f n else 0
```

Hypotheses:

- `hL : 0 < L`

### `PhyslibQuantumMechanics.InfiniteSquareWell.integral_sub_partialSum`

What the first `N` levels miss: `∫ |f - S_N|² = ∫ |f|² - ∑_{n<N} |⟨ψₙ, f⟩|²`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.integral_sub_partialSum {L : ℝ} {f : ℝ → ℂ} (hL : 0 < L)
  (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioc 0 L))) (N : ℕ) :
  ∫ (x : ℝ) in 0..L, ‖f x - PhyslibQuantumMechanics.InfiniteSquareWell.partialSum L f N x‖ ^ 2 =
    (∫ (x : ℝ) in 0..L, ‖f x‖ ^ 2) -
      ∑ n ∈ Finset.range N, ‖PhyslibQuantumMechanics.InfiniteSquareWell.coeff L f n‖ ^ 2
```

Hypotheses:

- `hL : 0 < L`
- `hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioc 0 L))`

### `PhyslibQuantumMechanics.InfiniteSquareWell.tendsto_integral_sub_partialSum`

**Every state is the sum of its levels**, in mean square:
`∫₀ᴸ |f - ∑_{n<N} ⟨ψₙ, f⟩ ψₙ|² → 0`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.tendsto_integral_sub_partialSum {L : ℝ} {f : ℝ → ℂ}
  (hL : 0 < L) (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioc 0 L))) :
  Filter.Tendsto
    (fun N =>
      ∫ (x : ℝ) in 0..L, ‖f x - PhyslibQuantumMechanics.InfiniteSquareWell.partialSum L f N x‖ ^ 2)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hL : 0 < L`
- `hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioc 0 L))`

## C. Symmetric states

### `PhyslibQuantumMechanics.InfiniteSquareWell.coeff_eq_zero_of_symmetric`

**A state even about the centre has no even levels.**

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.coeff_eq_zero_of_symmetric {L : ℝ} {f : ℝ → ℂ}
  (hL : L ≠ 0) (hs : ∀ (x : ℝ), f (L - x) = f x) {n : ℕ} (hn : Even n) :
  PhyslibQuantumMechanics.InfiniteSquareWell.coeff L f n = 0
```

Hypotheses:

- `hL : L ≠ 0`
- `hs : ∀ (x : ℝ), f (L - x) = f x`
- `hn : Even n`

### `PhyslibQuantumMechanics.InfiniteSquareWell.coeff_eq_zero_of_antisymmetric`

A state odd about the centre has no odd levels.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.coeff_eq_zero_of_antisymmetric {L : ℝ} {f : ℝ → ℂ}
  (hL : L ≠ 0) (hs : ∀ (x : ℝ), f (L - x) = -f x) {n : ℕ} (hn : Odd n) :
  PhyslibQuantumMechanics.InfiniteSquareWell.coeff L f n = 0
```

Hypotheses:

- `hL : L ≠ 0`
- `hs : ∀ (x : ℝ), f (L - x) = -f x`
- `hn : Odd n`

## D. Sum rules

### `PhyslibQuantumMechanics.InfiniteSquareWell.coeff_ofReal`

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.coeff_ofReal (L : ℝ) (g : ℝ → ℝ) (n : ℕ) :
  PhyslibQuantumMechanics.InfiniteSquareWell.coeff L (fun x => ↑(g x)) n =
    ↑(∫ (x : ℝ) in 0..L, PhyslibQuantumMechanics.InfiniteSquareWell.eigenfunction L n x * g x)
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.hasSum_sq_positionElement`

**Position sum rule.** `∑ₖ ⟨k|x|n⟩² = ⟨n|x²|n⟩ = L²(1/3 - 1/(2n²π²))`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.hasSum_sq_positionElement {L : ℝ} (hL : 0 < L) {n : ℕ}
  (hn : 1 ≤ n) :
  HasSum (fun k => PhyslibQuantumMechanics.InfiniteSquareWell.positionElement L k n ^ 2)
    (L ^ 2 * (1 / 3 - 1 / (2 * ↑n ^ 2 * Real.pi ^ 2)))
```

Hypotheses:

- `hL : 0 < L`
- `hn : 1 ≤ n`

### `PhyslibQuantumMechanics.InfiniteSquareWell.hasSum_sq_momentumElement`

**Momentum sum rule.** `∑ₖ |⟨k|p|n⟩|² = ⟨n|p²|n⟩ = (nπħ/L)²`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.hasSum_sq_momentumElement {L : ℝ} (hL : 0 < L) (ħ : ℝ)
  {n : ℕ} (hn : 1 ≤ n) :
  HasSum (fun k => ‖PhyslibQuantumMechanics.InfiniteSquareWell.momentumElement ħ L k n‖ ^ 2)
    ((↑n * Real.pi * ħ / L) ^ 2)
```

Hypotheses:

- `hL : 0 < L`
- `hn : 1 ≤ n`

## E. Cosines, and the mean energy

### `PhyslibQuantumMechanics.InfiniteSquareWell.cosCoeff`

The cosine amplitude `∫₀ᴸ √(2/L) cos(nπx/L) f`.

```lean
def PhyslibQuantumMechanics.InfiniteSquareWell.cosCoeff (L : ℝ) (f : ℝ → ℂ) (n : ℕ) : ℂ
```

Definition:

```lean
noncomputable def cosCoeff (L : ℝ) (f : ℝ → ℂ) (n : ℕ) : ℂ :=
  ∫ x in (0 : ℝ)..L, ((√(2 / L) * cos (wavenumber L n * x) : ℝ) : ℂ) * f x
```

### `PhyslibQuantumMechanics.InfiniteSquareWell.hasSum_cosCoeff`

**Parseval for the cosines.** If `∫₀ᴸ f = 0`, then `∑ₙ |∫ √(2/L) cos(nπx/L) f|² = ∫₀ᴸ |f|²`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.hasSum_cosCoeff {L : ℝ} {f : ℝ → ℂ} (hL : 0 < L)
  (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioc 0 L)))
  (h0 : ∫ (x : ℝ) in 0..L, f x = 0) :
  HasSum (fun n => ‖PhyslibQuantumMechanics.InfiniteSquareWell.cosCoeff L f n‖ ^ 2)
    (∫ (x : ℝ) in 0..L, ‖f x‖ ^ 2)
```

Hypotheses:

- `hL : 0 < L`
- `hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioc 0 L))`
- `h0 : ∫ (x : ℝ) in 0..L, f x = 0`

### `PhyslibQuantumMechanics.InfiniteSquareWell.wavenumber_mul_coeff`

Integration by parts for one level: `kₙ ⟨ψₙ, f⟩` is the cosine amplitude of the slope.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.wavenumber_mul_coeff {L : ℝ} {f : ℝ → ℂ} (hL : 0 < L)
  {g : ℝ → ℂ} (cf : ContinuousOn f (Set.Icc 0 L))
  (df : ∀ x ∈ Set.Ioo 0 L, HasDerivWithinAt f (g x) (Set.Ioi x) x)
  (hg : IntervalIntegrable g MeasureTheory.volume 0 L) (h0 : f 0 = 0) (h1 : f L = 0) (n : ℕ) :
  ↑(PhyslibQuantumMechanics.InfiniteSquareWell.wavenumber L n) *
      PhyslibQuantumMechanics.InfiniteSquareWell.coeff L f n =
    PhyslibQuantumMechanics.InfiniteSquareWell.cosCoeff L g n
```

Hypotheses:

- `hL : 0 < L`
- `cf : ContinuousOn f (Set.Icc 0 L)`
- `df : ∀ x ∈ Set.Ioo 0 L, HasDerivWithinAt f (g x) (Set.Ioi x) x`
- `hg : IntervalIntegrable g MeasureTheory.volume 0 L`
- `h0 : f 0 = 0`
- `h1 : f L = 0`

### `PhyslibQuantumMechanics.InfiniteSquareWell.hasSum_mean_energy`

**Mean energy from the levels and from the slope.** Let `f` be continuous on `[0, L]`, vanish at
both walls, and have the slope `g`, square integrable, to the right of each inner point. Then
`∑ₙ Eₙ |⟨ψₙ, f⟩|² = (ħ²/2m) ∫₀ᴸ |g|²`.

```lean
theorem PhyslibQuantumMechanics.InfiniteSquareWell.hasSum_mean_energy {L : ℝ} {f : ℝ → ℂ} (hL : 0 < L)
  (ħ m : ℝ) {g : ℝ → ℂ} (cf : ContinuousOn f (Set.Icc 0 L))
  (df : ∀ x ∈ Set.Ioo 0 L, HasDerivWithinAt f (g x) (Set.Ioi x) x)
  (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Ioc 0 L))) (h0 : f 0 = 0)
  (h1 : f L = 0) :
  HasSum
    (fun n =>
      PhyslibQuantumMechanics.InfiniteSquareWell.energy ħ m L n *
        ‖PhyslibQuantumMechanics.InfiniteSquareWell.coeff L f n‖ ^ 2)
    (ħ ^ 2 / (2 * m) * ∫ (x : ℝ) in 0..L, ‖g x‖ ^ 2)
```

Hypotheses:

- `hL : 0 < L`
- `cf : ContinuousOn f (Set.Icc 0 L)`
- `df : ∀ x ∈ Set.Ioo 0 L, HasDerivWithinAt f (g x) (Set.Ioi x) x`
- `hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Ioc 0 L))`
- `h0 : f 0 = 0`
- `h1 : f L = 0`
