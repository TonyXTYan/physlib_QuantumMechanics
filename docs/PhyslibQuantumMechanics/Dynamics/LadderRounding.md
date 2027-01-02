# Fixed-point rounding after a Taylor step

Module `PhyslibQuantumMechanics.Dynamics.LadderRounding`, source [`PhyslibQuantumMechanics/Dynamics/LadderRounding.lean`](../../../PhyslibQuantumMechanics/Dynamics/LadderRounding.lean).

## Overview

Keep the initial state exactly. After each full Taylor step round both components
of each amplitude down to the grid with spacing `2⁻⁴⁸`. This is floor division,
including for negative numbers. Each real component changes by less than one
grid spacing, so the Euclidean error on `m` sites is at most `√(2m) / 2⁴⁸`.

## Key results

* `norm_sq_roundCutoff_sub_le` bounds rounding for any number of fractional bits.
* `roundedLadderIterate_step_le` gives a per-step discrepancy of at most `3 × 10⁻¹⁴`
  on the 32 sites from −15 through 16.

## Hypotheses

The polynomial itself is evaluated exactly. Rounding is applied only once per
step, with no overflow, no saturation and no rounding of intermediate terms.

### `PhyslibQuantumMechanics.Bragg.dyadicFloor`

Floor to a binary grid with `bits` fractional bits.

```lean
def PhyslibQuantumMechanics.Bragg.dyadicFloor (bits : ℕ) (r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def dyadicFloor (bits : ℕ) (r : ℝ) : ℝ :=
  (⌊r * (2 : ℝ) ^ bits⌋ : ℝ) / (2 : ℝ) ^ bits
```

### `PhyslibQuantumMechanics.Bragg.dyadicFloor_bounds`

Rounding downward changes a real coordinate by less than one grid spacing.

```lean
theorem PhyslibQuantumMechanics.Bragg.dyadicFloor_bounds (bits : ℕ) (r : ℝ) :
  PhyslibQuantumMechanics.Bragg.dyadicFloor bits r ≤ r ∧
    r < PhyslibQuantumMechanics.Bragg.dyadicFloor bits r + 1 / 2 ^ bits
```

### `PhyslibQuantumMechanics.Bragg.roundCutoff`

Independently round down the real and imaginary parts of each amplitude.

```lean
def PhyslibQuantumMechanics.Bragg.roundCutoff {l u : ℤ} (bits : ℕ)
  (x : PhyslibQuantumMechanics.Bragg.CutoffState l u) :
  PhyslibQuantumMechanics.Bragg.CutoffState l u
```

Definition:

```lean
noncomputable def roundCutoff (bits : ℕ) (x : CutoffState l u) : CutoffState l u :=
  fun i => ⟨dyadicFloor bits (x i).re, dyadicFloor bits (x i).im⟩
```

### `PhyslibQuantumMechanics.Bragg.norm_sq_roundCutoff_sub_le`

Each site contributes at most twice the squared spacing to the squared
Euclidean error.

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_sq_roundCutoff_sub_le {l u : ℤ} (bits : ℕ)
  (x : PhyslibQuantumMechanics.Bragg.CutoffState l u) :
  ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed
          (PhyslibQuantumMechanics.Bragg.roundCutoff bits x - x)‖ ^
      2 ≤
    ↑(u + 1 - l).toNat * (2 * (1 / 2 ^ bits) ^ 2)
```

### `PhyslibQuantumMechanics.Bragg.roundedLadderIterate`

Exact polynomial steps followed by downward rounding to 48 fractional bits.
The initial state is supplied directly.

```lean
def PhyslibQuantumMechanics.Bragg.roundedLadderIterate {l u : ℤ} (ω : ℤ → ℝ) (Ω φ : ℝ) (p : ℕ) (h : ℝ)
  (x : PhyslibQuantumMechanics.Bragg.CutoffState l u) :
  ℕ → PhyslibQuantumMechanics.Bragg.CutoffState l u
```

Definition:

```lean
noncomputable def roundedLadderIterate (ω : ℤ → ℝ) (Ω φ : ℝ) (p : ℕ) (h : ℝ)
    (x : CutoffState l u) : ℕ → CutoffState l u
  | 0 => x
  | n + 1 => roundCutoff 48 (ladderTaylor ω Ω φ p h (roundedLadderIterate ω Ω φ p h x n))
```

### `PhyslibQuantumMechanics.Bragg.roundedLadderIterate_zero`

There is no initial rounding.

```lean
theorem PhyslibQuantumMechanics.Bragg.roundedLadderIterate_zero {l u : ℤ} (ω : ℤ → ℝ) (Ω φ : ℝ) (p : ℕ)
  (h : ℝ) (x : PhyslibQuantumMechanics.Bragg.CutoffState l u) :
  PhyslibQuantumMechanics.Bragg.roundedLadderIterate ω Ω φ p h x 0 = x
```

### `PhyslibQuantumMechanics.Bragg.roundedLadderIterate_step_le`

Rounding contributes at most `3 × 10⁻¹⁴` to one step on any interval
inside the 32-site calculation, uniformly in the input state and pulse parameters.

```lean
theorem PhyslibQuantumMechanics.Bragg.roundedLadderIterate_step_le {l u : ℤ} (ω : ℤ → ℝ) (Ω φ : ℝ) (p : ℕ)
  (h : ℝ) (x : PhyslibQuantumMechanics.Bragg.CutoffState l u) (n : ℕ) (hl : -15 ≤ l) (hu : u ≤ 16) :
  ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed
        (PhyslibQuantumMechanics.Bragg.roundedLadderIterate ω Ω φ p h x (n + 1) -
          PhyslibQuantumMechanics.Bragg.ladderTaylor ω Ω φ p h
            (PhyslibQuantumMechanics.Bragg.roundedLadderIterate ω Ω φ p h x n))‖ ≤
    3 / 10 ^ 14
```

Hypotheses:

- `hl : -15 ≤ l`
- `hu : u ≤ 16`
