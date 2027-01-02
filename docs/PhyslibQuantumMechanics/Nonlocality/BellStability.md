# Stability of coincidence correlations under amplitude errors

Module `PhyslibQuantumMechanics.Nonlocality.BellStability`, source [`PhyslibQuantumMechanics/Nonlocality/BellStability.lean`](../../../PhyslibQuantumMechanics/Nonlocality/BellStability.lean).

## Overview

Suppose approximate pair amplitudes predict a coincidence count R. Sum the
squared errors in the four amplitudes over the unresolved modes with the
same response weights as the counts. Write ε for an upper bound on the
square root of this sum.

The splitter preserves the error norm. Group the outputs into equal and
unequal ports. Their square roots of counts form a two-component vector
whose displacement is at most ε. The normalised correlation depends only
on the direction of this vector. This gives a bound using the reference
count, which can be known when the actual count is still uncertain.

## Key results

* `total_pos_of_error` ensures a positive actual count when ε² < R.
* `observed_error_le` bounds the error in each correlation by 2ε/√R.
* `bellS_error_le` bounds the CHSH error by 8ε/√R for any four settings.
* `robust_violation` gives a sufficient margin for the measured value to
  remain outside the local interval.
* `unequal_robust` certifies the two-mode example for a relative error of 3%.

## Hypotheses

Each mode has a fixed nonnegative response, common to all settings and
output ports. Both sets of amplitudes use the same balanced splitters and
the same responses. The estimates require positive reference and actual
counts. The margin test deduces positivity from the error budget. To infer
a violation from normalised coincidences one also needs fair sampling, as
in `Unresolved.local_bound`.

## Normalised contrast for two groups of outputs

### `PhyslibQuantumMechanics.Bell.Unresolved.pairTotal_pos_of_error`

A sufficiently close perturbation cannot make every channel dark.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.pairTotal_pos_of_error.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] {u v : Fin 2 → Fin 2 → E}
  (h : PhyslibQuantumMechanics.Bell.pairTotal (u - v) < PhyslibQuantumMechanics.Bell.pairTotal v) :
  0 < PhyslibQuantumMechanics.Bell.pairTotal u
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Bell.pairTotal (u - v) < PhyslibQuantumMechanics.Bell.pairTotal v`

### `PhyslibQuantumMechanics.Bell.Unresolved.pairCorr_error_le`

Correlations of two sets of pair amplitudes at arbitrary phases.
Here `v` is the reference and `ε` bounds the norm of the amplitude errors.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.pairCorr_error_le.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {u v : Fin 2 → Fin 2 → E} {ε : ℝ}
  (hu : 0 < PhyslibQuantumMechanics.Bell.pairTotal u)
  (hv : 0 < PhyslibQuantumMechanics.Bell.pairTotal v) (he : 0 ≤ ε)
  (h : PhyslibQuantumMechanics.Bell.pairTotal (u - v) ≤ ε ^ 2) (a b : ℝ) :
  |PhyslibQuantumMechanics.Bell.pairCorr u a b - PhyslibQuantumMechanics.Bell.pairCorr v a b| ≤
    2 * ε / √(PhyslibQuantumMechanics.Bell.pairTotal v)
```

Hypotheses:

- `hu : 0 < PhyslibQuantumMechanics.Bell.pairTotal u`
- `hv : 0 < PhyslibQuantumMechanics.Bell.pairTotal v`
- `he : 0 ≤ ε`
- `h : PhyslibQuantumMechanics.Bell.pairTotal (u - v) ≤ ε ^ 2`

## Several unresolved modes

### `PhyslibQuantumMechanics.Bell.Unresolved.ensemble_error`

The squared error in the direct sum is exactly the sum of squared errors
in the input channels, with the same detector response as the counts.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.ensemble_error.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type u_2} [Fintype ι] {η : ι → ℝ}
  (hη : ∀ (k : ι), 0 ≤ η k) (Φ Ψ : ι → Fin 2 → Fin 2 → E) :
  PhyslibQuantumMechanics.Bell.pairTotal
      (PhyslibQuantumMechanics.Bell.Unresolved.ensemble η Φ -
        PhyslibQuantumMechanics.Bell.Unresolved.ensemble η Ψ) =
    PhyslibQuantumMechanics.Bell.Unresolved.total η (Φ - Ψ)
```

Hypotheses:

- `hη : ∀ (k : ι), 0 ≤ η k`

### `PhyslibQuantumMechanics.Bell.Unresolved.total_pos_of_error`

The actual count is positive whenever the sum of squared amplitude
errors is smaller than the reference count.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.total_pos_of_error.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type u_2} [Fintype ι] {η : ι → ℝ}
  {Φ Ψ : ι → Fin 2 → Fin 2 → E} (hη : ∀ (k : ι), 0 ≤ η k)
  (h :
    PhyslibQuantumMechanics.Bell.Unresolved.total η (Φ - Ψ) <
      PhyslibQuantumMechanics.Bell.Unresolved.total η Ψ) :
  0 < PhyslibQuantumMechanics.Bell.Unresolved.total η Φ
```

Hypotheses:

- `hη : ∀ (k : ι), 0 ≤ η k`
- `h : PhyslibQuantumMechanics.Bell.Unresolved.total η (Φ - Ψ) < PhyslibQuantumMechanics.Bell.Unresolved.total η Ψ`

### `PhyslibQuantumMechanics.Bell.Unresolved.observed_error_le`

The measured correlation changes by at most twice the relative error
in the amplitudes, with the reference intensity in the denominator.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.observed_error_le.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ε : ℝ} {ι : Type u_2} [Fintype ι] {η : ι → ℝ}
  {Φ Ψ : ι → Fin 2 → Fin 2 → E} (hη : ∀ (k : ι), 0 ≤ η k)
  (hp : 0 < PhyslibQuantumMechanics.Bell.Unresolved.total η Φ)
  (hr : 0 < PhyslibQuantumMechanics.Bell.Unresolved.total η Ψ) (he : 0 ≤ ε)
  (h : PhyslibQuantumMechanics.Bell.Unresolved.total η (Φ - Ψ) ≤ ε ^ 2) (a b : ℝ) :
  |PhyslibQuantumMechanics.Bell.Unresolved.observed η Φ a b -
        PhyslibQuantumMechanics.Bell.Unresolved.observed η Ψ a b| ≤
    2 * ε / √(PhyslibQuantumMechanics.Bell.Unresolved.total η Ψ)
```

Hypotheses:

- `hη : ∀ (k : ι), 0 ≤ η k`
- `hp : 0 < PhyslibQuantumMechanics.Bell.Unresolved.total η Φ`
- `hr : 0 < PhyslibQuantumMechanics.Bell.Unresolved.total η Ψ`
- `he : 0 ≤ ε`
- `h : PhyslibQuantumMechanics.Bell.Unresolved.total η (Φ - Ψ) ≤ ε ^ 2`

### `PhyslibQuantumMechanics.Bell.Unresolved.bellS_error_le`

At any four common settings, the errors in the four correlations
contribute at most eight times the relative amplitude error to CHSH.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.bellS_error_le.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ε : ℝ} {ι : Type u_2} [Fintype ι] {η : ι → ℝ}
  {Φ Ψ : ι → Fin 2 → Fin 2 → E} (hη : ∀ (k : ι), 0 ≤ η k)
  (hp : 0 < PhyslibQuantumMechanics.Bell.Unresolved.total η Φ)
  (hr : 0 < PhyslibQuantumMechanics.Bell.Unresolved.total η Ψ) (he : 0 ≤ ε)
  (h : PhyslibQuantumMechanics.Bell.Unresolved.total η (Φ - Ψ) ≤ ε ^ 2) (a₀ a₁ b₀ b₁ : ℝ) :
  |PhyslibQuantumMechanics.Bell.bellS (PhyslibQuantumMechanics.Bell.Unresolved.observed η Φ) a₀ a₁
          b₀ b₁ -
        PhyslibQuantumMechanics.Bell.bellS (PhyslibQuantumMechanics.Bell.Unresolved.observed η Ψ) a₀
          a₁ b₀ b₁| ≤
    8 * ε / √(PhyslibQuantumMechanics.Bell.Unresolved.total η Ψ)
```

Hypotheses:

- `hη : ∀ (k : ι), 0 ≤ η k`
- `hp : 0 < PhyslibQuantumMechanics.Bell.Unresolved.total η Φ`
- `hr : 0 < PhyslibQuantumMechanics.Bell.Unresolved.total η Ψ`
- `he : 0 ≤ ε`
- `h : PhyslibQuantumMechanics.Bell.Unresolved.total η (Φ - Ψ) ≤ ε ^ 2`

### `PhyslibQuantumMechanics.Bell.Unresolved.robust_violation`

**A margin for a violation.** Given a reference prediction Ψ and an
error budget, one can guarantee both a positive mean count and a CHSH value
outside the local interval without knowing the actual total count.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.robust_violation.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ε : ℝ} {ι : Type u_2} [Fintype ι] {η : ι → ℝ}
  {Φ Ψ : ι → Fin 2 → Fin 2 → E} (hη : ∀ (k : ι), 0 ≤ η k) (he : 0 ≤ ε)
  (h : PhyslibQuantumMechanics.Bell.Unresolved.total η (Φ - Ψ) ≤ ε ^ 2)
  (hs : ε ^ 2 < PhyslibQuantumMechanics.Bell.Unresolved.total η Ψ) {a₀ a₁ b₀ b₁ : ℝ}
  (hmargin :
    2 + 8 * ε / √(PhyslibQuantumMechanics.Bell.Unresolved.total η Ψ) <
      |PhyslibQuantumMechanics.Bell.bellS (PhyslibQuantumMechanics.Bell.Unresolved.observed η Ψ) a₀
          a₁ b₀ b₁|) :
  0 < PhyslibQuantumMechanics.Bell.Unresolved.total η Φ ∧
    2 <
      |PhyslibQuantumMechanics.Bell.bellS (PhyslibQuantumMechanics.Bell.Unresolved.observed η Φ) a₀
          a₁ b₀ b₁|
```

Hypotheses:

- `hη : ∀ (k : ι), 0 ≤ η k`
- `he : 0 ≤ ε`
- `h : PhyslibQuantumMechanics.Bell.Unresolved.total η (Φ - Ψ) ≤ ε ^ 2`
- `hs : ε ^ 2 < PhyslibQuantumMechanics.Bell.Unresolved.total η Ψ`
- `hmargin : 2 + 8 * ε / √(PhyslibQuantumMechanics.Bell.Unresolved.total η Ψ) < |PhyslibQuantumMechanics.Bell.bellS (PhyslibQuantumMechanics.Bell.Unresolved.observed η Ψ) a₀ a₁ b₀ b₁|`

### `PhyslibQuantumMechanics.Bell.Unresolved.unequal_robust`

The opposite-phase example still exceeds the local bound if the norm
of the combined amplitude error is at most three per cent of the norm of
the reference amplitudes. The error includes changes in magnitude and phase.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.unequal_robust {Φ : Bool → Fin 2 → Fin 2 → ℂ}
  (h :
    PhyslibQuantumMechanics.Bell.Unresolved.total (fun x => 1)
        (Φ - PhyslibQuantumMechanics.Bell.Unresolved.opposite 3 1) ≤
      (3 / 100) ^ 2 *
        PhyslibQuantumMechanics.Bell.Unresolved.total (fun x => 1)
          (PhyslibQuantumMechanics.Bell.Unresolved.opposite 3 1)) :
  0 < PhyslibQuantumMechanics.Bell.Unresolved.total (fun x => 1) Φ ∧
    2 <
      |PhyslibQuantumMechanics.Bell.bellS
          (PhyslibQuantumMechanics.Bell.Unresolved.observed (fun x => 1) Φ) 0 (Real.pi / 2)
          (3 * Real.pi / 4) (5 * Real.pi / 4)|
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Bell.Unresolved.total (fun x => 1) (Φ - PhyslibQuantumMechanics.Bell.Unresolved.opposite 3 1) ≤ (3 / 100) ^ 2 * PhyslibQuantumMechanics.Bell.Unresolved.total (fun x => 1) (PhyslibQuantumMechanics.Bell.Unresolved.opposite 3 1)`
