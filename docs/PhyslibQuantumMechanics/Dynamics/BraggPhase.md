# Changing the drive phase on the infinite Bragg ladder

Module `PhyslibQuantumMechanics.Dynamics.BraggPhase`, source [`PhyslibQuantumMechanics/Dynamics/BraggPhase.lean`](../../../PhyslibQuantumMechanics/Dynamics/BraggPhase.lean).

## Overview

Increasing the phase by `h` conjugates the dynamics by the diagonal unitary
whose entry on rung `n` is `exp(i n h)`. For input rung `j`, a transition
to `n` thus gains the factor `exp(i (n-j) h)`. In particular the amplitude
from zero to one picks up `exp(i h)` and the amplitude from one to one
stays fixed.

## Key results

* `IsLadderSolution.phase_shift` transports any strong ladder solution.
* `IsLadderSolution.phase_conjugate` compares solutions after rotating the
  initial state back and the final state forwards.
* `CertifiedPulse.path_phase` gives the factor at every rung and time.
* `CertifiedPulse.negative_scan` specialises it to the negative port.

## Hypotheses

The square drive and all ladder frequencies stay fixed during a scan.
The conjugation uses strong solutions with arbitrary real frequencies.
The port formula uses a calibrated pulse of duration `25π`, with the same
phase calibration offset for all settings. It includes every rung.

### `PhyslibQuantumMechanics.Bragg.rungPhase`

The diagonal unitary with entry `exp(i n h)` on rung `n`.

```lean
def PhyslibQuantumMechanics.Bragg.rungPhase (h : ℝ) :
  ↥PhyslibQuantumMechanics.Bragg.Ladder ≃ₗᵢ[ℂ] ↥PhyslibQuantumMechanics.Bragg.Ladder
```

Definition:

```lean
def rungPhase (h : ℝ) : Ladder ≃ₗᵢ[ℂ] Ladder where
  toLinearMap := (freePhase (fun n => n) h).toLinearMap
  invFun := freePhase (fun n => n) (-h)
  left_inv x := by
    ext n
    change ph (n * -h) * (ph (n * h) * x n) = x n
    rw [mul_neg, ← mul_assoc, ph_neg_mul, one_mul]
  right_inv x := by
    ext n
    change ph (n * h) * (ph (n * -h) * x n) = x n
    rw [mul_neg, ← mul_assoc, ph_mul_neg, one_mul]
  norm_map' := norm_freePhase (fun n => n) h
```

### `PhyslibQuantumMechanics.Bragg.rungPhase_apply`

Each integer labels its own phase, including negative rungs.

```lean
theorem PhyslibQuantumMechanics.Bragg.rungPhase_apply (h : ℝ) (x : ↥PhyslibQuantumMechanics.Bragg.Ladder)
  (n : ℤ) :
  ↑((PhyslibQuantumMechanics.Bragg.rungPhase h) x) n =
    PhyslibQuantumMechanics.Bragg.ph (↑n * h) * ↑x n
```

### `PhyslibQuantumMechanics.Bragg.IsLadderSolution.phase_shift`

Increasing the drive phase rotates the full state and its derivative by
the same diagonal unitary. No bound on the diagonal frequencies is needed.

```lean
theorem PhyslibQuantumMechanics.Bragg.IsLadderSolution.phase_shift {ω : ℤ → ℝ} {Ω φ : ℝ}
  {x : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder}
  (hx : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ x) (h : ℝ) :
  PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω (φ + h) fun t =>
    (PhyslibQuantumMechanics.Bragg.rungPhase h) (x t)
```

Hypotheses:

- `hx : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ x`

### `PhyslibQuantumMechanics.Bragg.IsLadderSolution.phase_conjugate`

For an initial state `y 0`, first apply the inverse unitary, evolve
at phase `φ`, then rotate back. This is evolution at phase `φ + h`.

```lean
theorem PhyslibQuantumMechanics.Bragg.IsLadderSolution.phase_conjugate {ω : ℤ → ℝ} {Ω φ : ℝ}
  {x y : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder} {h : ℝ}
  (hx : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ x)
  (hy : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω (φ + h) y)
  (hi : x 0 = (PhyslibQuantumMechanics.Bragg.rungPhase h).symm (y 0)) (t : ℝ) :
  y t = (PhyslibQuantumMechanics.Bragg.rungPhase h) (x t)
```

Hypotheses:

- `hx : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ x`
- `hy : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω (φ + h) y`
- `hi : x 0 = (PhyslibQuantumMechanics.Bragg.rungPhase h).symm (y 0)`

### `PhyslibQuantumMechanics.Bragg.CertifiedPulse.path_phase`

Exact phase covariance of the transition from input `j` to any output
`n`. The actual phases may differ by any `h` at fixed drive and frequencies.

```lean
theorem PhyslibQuantumMechanics.Bragg.CertifiedPulse.path_phase {α β : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse α)
  (q : PhyslibQuantumMechanics.Bragg.CertifiedPulse β) {h : ℝ} (hω : q.freq = p.freq)
  (hΩ : q.drive = p.drive) (hφ : q.phase = p.phase + h) (j : Fin 2) (t : ℝ) (n : ℤ) :
  ↑(q.path j t) n = PhyslibQuantumMechanics.Bragg.ph ((↑n - ↑↑j) * h) * ↑(p.path j t) n
```

Hypotheses:

- `hω : q.freq = p.freq`
- `hΩ : q.drive = p.drive`
- `hφ : q.phase = p.phase + h`

### `PhyslibQuantumMechanics.Bragg.CertifiedPulse.scan`

Scan the intended phase from zero to `a`. Both the drive and the
difference between actual and intended phase stay fixed.

```lean
def PhyslibQuantumMechanics.Bragg.CertifiedPulse.scan
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse 0) (a : ℝ) :
  PhyslibQuantumMechanics.Bragg.CertifiedPulse a
```

Definition:

```lean
def scan (p : CertifiedPulse 0) (a : ℝ) : CertifiedPulse a :=
  { p with
    phase := p.phase + a
    calibration := by simpa using p.calibration }
```

### `PhyslibQuantumMechanics.Bragg.CertifiedPulse.negative_scan`

At the only negative port, input zero gains the drive phase
increment and input one gains no phase.

```lean
theorem PhyslibQuantumMechanics.Bragg.CertifiedPulse.negative_scan
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse 0) (a : ℝ) (j : Fin 2) :
  (p.scan a).negative j = PhyslibQuantumMechanics.Bragg.ph ((1 - ↑↑j) * a) * p.negative j
```
