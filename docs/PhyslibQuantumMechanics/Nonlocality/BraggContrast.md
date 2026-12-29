# Contrast bounds for fixed Bragg phase scans

Module `PhyslibQuantumMechanics.Nonlocality.BraggContrast`, source [`PhyslibQuantumMechanics/Nonlocality/BraggContrast.lean`](../../../PhyslibQuantumMechanics/Nonlocality/BraggContrast.lean).

## Overview

The signed observable of a calibrated splitter nearly exchanges the
two input modes up to phases. The real part of the overlap with the ideal
column loses at most half the squared column error. The diagonal biases are small and
their sum is nonnegative because a normalised port has at most
unit weight on the two inputs. These facts constrain the exact fringe.

## Key results

* `contrast_lower` gives at least 99.96 per cent of the ideal harmonic
  magnitude for a single pair. `background_bound` controls the offset.
* `fixed_scan_bounds` bounds the background, singles and the real part
  of the complex coefficient. This form survives integration at fixed
  settings, including inputs with vanishing weight.
* `balanced_scan` gives signed CHSH above `2.826` for equal nonzero
  magnitudes at an optimised phase. `nominal_scan` gives a concrete example.

## Hypotheses

The two calibrated reference pulses have intended phase zero. On each
arm only the phase changes during a scan, with constant calibration
offset. The initial amplitudes refer to `|00⟩` and `|11⟩`, and the
measurement scores all rungs before detector losses.

### `PhyslibQuantumMechanics.Bragg.BraggPair.contrast_lower`

The unnormalised harmonic keeps at least 99.96 per cent of the
ideal magnitude for a single pair. Averaging over pairs can introduce
cancellation between different complex coefficients.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.contrast_lower
  (p q : PhyslibQuantumMechanics.Bragg.CertifiedPulse 0) (u w : ℂ) :
  0.9996 * (2 * ‖u‖ * ‖w‖) ≤ ‖PhyslibQuantumMechanics.Bragg.BraggPair.scoreCoefficient p q u w‖
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.background_bound`

The constant part of the joint score is small because both local
diagonal biases enter as a product.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.background_bound
  (p q : PhyslibQuantumMechanics.Bragg.CertifiedPulse 0) (u w : ℂ) :
  |PhyslibQuantumMechanics.Bragg.BraggPair.scoreBackground p q u w| ≤ 4e-4 * (‖u‖ ^ 2 + ‖w‖ ^ 2)
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.fixed_scan_bounds`

Lower bounds at a fixed phase convention. The parameter `τ` trades
the cost of total weight against the cost of squared mismatch. These
linear estimates can be integrated before any normalisation.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.fixed_scan_bounds
  (p q : PhyslibQuantumMechanics.Bragg.CertifiedPulse 0) (u w : ℂ) {τ : ℝ} (hτ : 0 < τ) :
  have T := ‖u‖ ^ 2 + ‖w‖ ^ 2;
  have D := ‖u - w‖ ^ 2;
  have L := τ * T + D / (2 * τ);
  -4e-4 * T ≤ PhyslibQuantumMechanics.Bragg.BraggPair.scoreBackground p q u w ∧
    -2e-2 * L ≤ PhyslibQuantumMechanics.Bragg.BraggPair.singleScore p u w ∧
      -2e-2 * L ≤ PhyslibQuantumMechanics.Bragg.BraggPair.singleScore q u w ∧
        0.9992 * T - D - 4e-2 * L ≤
          -(PhyslibQuantumMechanics.Bragg.BraggPair.scoreCoefficient p q u w).re
```

Hypotheses:

- `hτ : 0 < τ`

### `PhyslibQuantumMechanics.Bragg.BraggPair.balanced_scan`

Equal input magnitudes suffice for signed CHSH above `2.826` after
optimising Bob's common phase shift. The relative input phase is free.
This is a single pair of ladders before detector inefficiency.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.balanced_scan
  (p q : PhyslibQuantumMechanics.Bragg.CertifiedPulse 0) (u w : ℂ) (hT : 0 < ‖u‖ ^ 2 + ‖w‖ ^ 2)
  (heq : ‖u‖ = ‖w‖) (a b : ℝ) :
  ∃ h,
    2.826 <
      PhyslibQuantumMechanics.Bell.bellS (PhyslibQuantumMechanics.Bragg.BraggPair.scanCorr p q u w)
        a (a + Real.pi / 2) (b + h) (b + h + Real.pi / 2)
```

Hypotheses:

- `hT : 0 < ‖u‖ ^ 2 + ‖w‖ ^ 2`
- `heq : ‖u‖ = ‖w‖`

### `PhyslibQuantumMechanics.Bragg.BraggPair.nominal_scan`

Both reference arms can use the resonant lattice at the nominal drive.
The equal superposition is an explicit nonzero input.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.nominal_scan :
  have p := PhyslibQuantumMechanics.Bragg.CertifiedPulse.lattice ⋯ ⋯;
  ∃ h,
    2.826 <
      PhyslibQuantumMechanics.Bell.bellS (PhyslibQuantumMechanics.Bragg.BraggPair.scanCorr p p 1 1)
        0 (Real.pi / 2) h (h + Real.pi / 2)
```
