# The exact two-atom fringe from two infinite Bragg ladders

Module `PhyslibQuantumMechanics.Nonlocality.BraggFringe`, source [`PhyslibQuantumMechanics/Nonlocality/BraggFringe.lean`](../../../PhyslibQuantumMechanics/Nonlocality/BraggFringe.lean).

## Overview

Fix one reference pulse on each arm at intended phase zero. The two
paths to a joint negative score have reference amplitudes `U` and `V`.
Incrementing the drives' phases by `a` and `b` multiplies the first by
`exp(i(a+b))` and leaves the second unchanged. Thus the signed correlation
has a constant background plus one harmonic, with coefficient
`8 conj(U) V` before division by the input weight.

## Key results

* `singleScore_scan` and `jointScore_scan` give the raw scores at any
  pair of settings, even for zero input weight.
* `scanLaw_scores` gives normalisation, constant singles and the exact
  correlation of the four probabilities for positive input weight.
* `scan_max` and `scan_violation_iff` optimise the signed CHSH value over
  a common phase shift of Bob's two settings in quadrature.

## Hypotheses

Prepare `u|00⟩ + w|11⟩` on two distinguishable atoms. Apply independent
local square pulses of duration `25π` as in `CertifiedPulse`. Hold the
frequencies, strength and phase calibration offset fixed on each arm.
Rung one scores `-1` and all others score `+1`, including leakage.
The scores precede detector losses. No coincidence selection is made.

### `PhyslibQuantumMechanics.Bragg.BraggPair.scoreBackground`

Phase-independent part of the raw joint score.

```lean
def PhyslibQuantumMechanics.Bragg.BraggPair.scoreBackground
  (p q : PhyslibQuantumMechanics.Bragg.CertifiedPulse 0) (u w : ℂ) : ℝ
```

Definition:

```lean
def scoreBackground : ℝ :=
  singleScore p u w + singleScore q u w - (‖u‖ ^ 2 + ‖w‖ ^ 2) +
    4 * (‖u * p.negative 0 * q.negative 0‖ ^ 2 + ‖w * p.negative 1 * q.negative 1‖ ^ 2)
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.scoreCoefficient`

Complex coefficient of `exp(-i(a+b))` in the raw joint score.

```lean
def PhyslibQuantumMechanics.Bragg.BraggPair.scoreCoefficient
  (p q : PhyslibQuantumMechanics.Bragg.CertifiedPulse 0) (u w : ℂ) : ℂ
```

Definition:

```lean
def scoreCoefficient : ℂ :=
  8 * conj (u * p.negative 0 * q.negative 0) * (w * p.negative 1 * q.negative 1)
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.singleScore_scan`

Changing the drive phase preserves the single score on either arm.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.singleScore_scan
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse 0) (u w : ℂ) (a : ℝ) :
  PhyslibQuantumMechanics.Bragg.BraggPair.singleScore (p.scan a) u w =
    PhyslibQuantumMechanics.Bragg.BraggPair.singleScore p u w
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.jointScore_scan`

The unnormalised correlation is exactly one harmonic plus a background.
This form can be integrated before dividing by the full incident weight.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.jointScore_scan
  (p q : PhyslibQuantumMechanics.Bragg.CertifiedPulse 0) (u w : ℂ) (a b : ℝ) :
  PhyslibQuantumMechanics.Bragg.BraggPair.jointScore (p.scan a) (q.scan b) u w =
    PhyslibQuantumMechanics.Bell.fringe
      (PhyslibQuantumMechanics.Bragg.BraggPair.scoreBackground p q u w)
      (PhyslibQuantumMechanics.Bragg.BraggPair.scoreCoefficient p q u w) a b
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.scanLaw`

Four probabilities obtained by dividing all port weights by the same
input weight `T`. This describes a probability law for `T > 0`.

```lean
def PhyslibQuantumMechanics.Bragg.BraggPair.scanLaw
  (p q : PhyslibQuantumMechanics.Bragg.CertifiedPulse 0) (u w : ℂ) (a b : ℝ) (i j : Fin 2) : ℝ
```

Definition:

```lean
def scanLaw (a b : ℝ) (i j : Fin 2) : ℝ :=
  outcome (p.scan a) (q.scan b) u w i j / (‖u‖ ^ 2 + ‖w‖ ^ 2)
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.scanCorr`

The measured correlation of the normalised port counts.

```lean
def PhyslibQuantumMechanics.Bragg.BraggPair.scanCorr
  (p q : PhyslibQuantumMechanics.Bragg.CertifiedPulse 0) (u w : ℂ) (a b : ℝ) : ℝ
```

Definition:

```lean
def scanCorr (a b : ℝ) : ℝ := corr (scanLaw p q u w a b)
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.scanLaw_scores`

The probability law for a nonzero input has phase-independent singles.
Its correlation is obtained by dividing both raw coefficients by `T`.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.scanLaw_scores
  (p q : PhyslibQuantumMechanics.Bragg.CertifiedPulse 0) (u w : ℂ) (hT : 0 < ‖u‖ ^ 2 + ‖w‖ ^ 2)
  (a b : ℝ) :
  have T := ‖u‖ ^ 2 + ‖w‖ ^ 2;
  have r := PhyslibQuantumMechanics.Bragg.BraggPair.scanLaw p q u w a b;
  (∀ (i j : Fin 2), 0 ≤ r i j) ∧
    ∑ i, ∑ j, r i j = 1 ∧
      r 0 0 + r 0 1 - r 1 0 - r 1 1 =
          PhyslibQuantumMechanics.Bragg.BraggPair.singleScore p u w / T ∧
        r 0 0 - r 0 1 + r 1 0 - r 1 1 =
            PhyslibQuantumMechanics.Bragg.BraggPair.singleScore q u w / T ∧
          PhyslibQuantumMechanics.Bell.corr r =
            PhyslibQuantumMechanics.Bell.fringe
              (PhyslibQuantumMechanics.Bragg.BraggPair.scoreBackground p q u w / T)
              (PhyslibQuantumMechanics.Bragg.BraggPair.scoreCoefficient p q u w / ↑T) a b
```

Hypotheses:

- `hT : 0 < ‖u‖ ^ 2 + ‖w‖ ^ 2`

### `PhyslibQuantumMechanics.Bragg.BraggPair.scanCorr_eq`

Functional form of the correlation, ready for any choice of settings.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.scanCorr_eq
  (p q : PhyslibQuantumMechanics.Bragg.CertifiedPulse 0) (u w : ℂ) (hT : 0 < ‖u‖ ^ 2 + ‖w‖ ^ 2) :
  PhyslibQuantumMechanics.Bragg.BraggPair.scanCorr p q u w =
    PhyslibQuantumMechanics.Bell.fringe
      (PhyslibQuantumMechanics.Bragg.BraggPair.scoreBackground p q u w / (‖u‖ ^ 2 + ‖w‖ ^ 2))
      (PhyslibQuantumMechanics.Bragg.BraggPair.scoreCoefficient p q u w / ↑(‖u‖ ^ 2 + ‖w‖ ^ 2))
```

Hypotheses:

- `hT : 0 < ‖u‖ ^ 2 + ‖w‖ ^ 2`

### `PhyslibQuantumMechanics.Bragg.BraggPair.scanCorr_one_branch`

With one incident branch absent, scanning either phase leaves the
normalised correlation constant.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.scanCorr_one_branch
  (p q : PhyslibQuantumMechanics.Bragg.CertifiedPulse 0) (u w : ℂ) (hT : 0 < ‖u‖ ^ 2 + ‖w‖ ^ 2)
  (h : u = 0 ∨ w = 0) (a b : ℝ) :
  PhyslibQuantumMechanics.Bragg.BraggPair.scanCorr p q u w a b =
    PhyslibQuantumMechanics.Bragg.BraggPair.scoreBackground p q u w / (‖u‖ ^ 2 + ‖w‖ ^ 2)
```

Hypotheses:

- `hT : 0 < ‖u‖ ^ 2 + ‖w‖ ^ 2`
- `h : u = 0 ∨ w = 0`

### `PhyslibQuantumMechanics.Bragg.BraggPair.scan_max`

Optimising a common shift of Bob's settings gives the signed maximum.
Both stations use two phases separated by `π/2`.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.scan_max
  (p q : PhyslibQuantumMechanics.Bragg.CertifiedPulse 0) (u w : ℂ) (hT : 0 < ‖u‖ ^ 2 + ‖w‖ ^ 2)
  (a b : ℝ) :
  have T := ‖u‖ ^ 2 + ‖w‖ ^ 2;
  have B := PhyslibQuantumMechanics.Bragg.BraggPair.scoreBackground p q u w / T;
  have K := PhyslibQuantumMechanics.Bragg.BraggPair.scoreCoefficient p q u w / ↑T;
  IsGreatest
    (Set.range fun h =>
      PhyslibQuantumMechanics.Bell.bellS (PhyslibQuantumMechanics.Bragg.BraggPair.scanCorr p q u w)
        a (a + Real.pi / 2) (b + h) (b + h + Real.pi / 2))
    (2 * B + 2 * √2 * ‖K‖)
```

Hypotheses:

- `hT : 0 < ‖u‖ ^ 2 + ‖w‖ ^ 2`

### `PhyslibQuantumMechanics.Bragg.BraggPair.scan_violation_iff`

A signed violation for these settings is possible exactly when the
normalised background plus `√2` times the harmonic magnitude exceeds one.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.scan_violation_iff
  (p q : PhyslibQuantumMechanics.Bragg.CertifiedPulse 0) (u w : ℂ) (hT : 0 < ‖u‖ ^ 2 + ‖w‖ ^ 2)
  (a b : ℝ) :
  have T := ‖u‖ ^ 2 + ‖w‖ ^ 2;
  have B := PhyslibQuantumMechanics.Bragg.BraggPair.scoreBackground p q u w / T;
  have K := PhyslibQuantumMechanics.Bragg.BraggPair.scoreCoefficient p q u w / ↑T;
  (∃ h,
      2 <
        PhyslibQuantumMechanics.Bell.bellS
          (PhyslibQuantumMechanics.Bragg.BraggPair.scanCorr p q u w) a (a + Real.pi / 2) (b + h)
          (b + h + Real.pi / 2)) ↔
    1 < B + √2 * ‖K‖
```

Hypotheses:

- `hT : 0 < ‖u‖ ^ 2 + ‖w‖ ^ 2`
