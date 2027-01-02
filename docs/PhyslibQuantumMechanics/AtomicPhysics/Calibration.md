# Calibration errors in a driven two-level atom

Module `PhyslibQuantumMechanics.AtomicPhysics.Calibration`, source [`PhyslibQuantumMechanics/AtomicPhysics/Calibration.lean`](../../../PhyslibQuantumMechanics/AtomicPhysics/Calibration.lean).

## Overview

Two sets of parameters may differ in linewidth, detuning and real drive.
Removing the scalar part of each Hamiltonian makes the coherent error a
Euclidean distance in the detuning and drive plane. For the radiative
jump the two square roots of rates combine into an absolute difference
of the rates. Both estimates continue to hold at zero linewidth.

## Key results

* `propagate_error_le` bounds the trace norm of a state difference by
  its initial value plus `t` times `calibrationRate`.
* `population_error_le` bounds the change in the excited population by
  half the same quantity for equal initial traces.
* `jumpRate_error_le` also accounts for the change in the factor Γ
  multiplying the excited population.

## Hypotheses

Compare two fixed parameter settings in the rotating-wave, two-level
Markov model of `DrivenAtom`. The linewidths and elapsed time are
nonnegative. There is one radiative jump and no extra dephasing. The
rate bound is for instantaneous emission, before any detector losses.

### `PhyslibQuantumMechanics.AtomicPhysics.calibrationRate`

Coherent and radiative contributions to the trace-norm error per unit time.

```lean
def PhyslibQuantumMechanics.AtomicPhysics.calibrationRate (Γ Δ Ω Γ' Δ' Ω' : ℝ) : ℝ
```

Definition:

```lean
def calibrationRate (Γ Δ Ω Γ' Δ' Ω' : ℝ) : ℝ :=
  Real.sqrt ((Δ - Δ') ^ 2 + (Ω - Ω') ^ 2) + 2 * |Γ - Γ'|
```

### `PhyslibQuantumMechanics.AtomicPhysics.propagate_error_le`

The time-dependent trace-norm bound for the full density matrix.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.propagate_error_le {Γ Γ' t : ℝ}
  {ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat} (hΓ : 0 ≤ Γ) (hΓ' : 0 ≤ Γ') (ht : 0 ≤ t)
  (hρ : Matrix.PosSemidef ρ) (h1 : Matrix.trace ρ = 1)
  (σ : PhyslibQuantumMechanics.AtomicPhysics.Mat) (Δ Ω Δ' Ω' : ℝ) :
  Matrix.traceNorm
      (PhyslibQuantumMechanics.AtomicPhysics.propagate Γ Δ Ω t ρ -
        PhyslibQuantumMechanics.AtomicPhysics.propagate Γ' Δ' Ω' t σ) ≤
    PhyslibQuantumMechanics.AtomicPhysics.calibrationRate Γ Δ Ω Γ' Δ' Ω' * t +
      Matrix.traceNorm (ρ - σ)
```

Hypotheses:

- `hΓ : 0 ≤ Γ`
- `hΓ' : 0 ≤ Γ'`
- `ht : 0 ≤ t`
- `hρ : Matrix.PosSemidef ρ`
- `h1 : Matrix.trace ρ = 1`

### `PhyslibQuantumMechanics.AtomicPhysics.population_sub_le`

Read the excited population with the observable diag(−1,1). The
constant term cancels between matrices of equal trace.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.population_sub_le
  {ρ σ : PhyslibQuantumMechanics.AtomicPhysics.Mat} (he : Matrix.trace ρ = Matrix.trace σ) :
  |PhyslibQuantumMechanics.AtomicPhysics.population ρ -
        PhyslibQuantumMechanics.AtomicPhysics.population σ| ≤
    Matrix.traceNorm (ρ - σ) / 2
```

Hypotheses:

- `he : Matrix.trace ρ = Matrix.trace σ`

### `PhyslibQuantumMechanics.AtomicPhysics.population_error_le`

The upper-level population changes by at most half the state bound.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.population_error_le {Γ Γ' t : ℝ}
  {ρ σ : PhyslibQuantumMechanics.AtomicPhysics.Mat} (hΓ : 0 ≤ Γ) (hΓ' : 0 ≤ Γ') (ht : 0 ≤ t)
  (hρ : Matrix.PosSemidef ρ) (h1 : Matrix.trace ρ = 1) (h2 : Matrix.trace σ = 1) (Δ Ω Δ' Ω' : ℝ) :
  |PhyslibQuantumMechanics.AtomicPhysics.population
          (PhyslibQuantumMechanics.AtomicPhysics.propagate Γ Δ Ω t ρ) -
        PhyslibQuantumMechanics.AtomicPhysics.population
          (PhyslibQuantumMechanics.AtomicPhysics.propagate Γ' Δ' Ω' t σ)| ≤
    (PhyslibQuantumMechanics.AtomicPhysics.calibrationRate Γ Δ Ω Γ' Δ' Ω' * t +
        Matrix.traceNorm (ρ - σ)) /
      2
```

Hypotheses:

- `hΓ : 0 ≤ Γ`
- `hΓ' : 0 ≤ Γ'`
- `ht : 0 ≤ t`
- `hρ : Matrix.PosSemidef ρ`
- `h1 : Matrix.trace ρ = 1`
- `h2 : Matrix.trace σ = 1`

### `PhyslibQuantumMechanics.AtomicPhysics.jumpRate_error_le`

An error bound on the instantaneous physical decay rate, allowing
both the initial state and the linewidth to change.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.jumpRate_error_le {Γ Γ' t : ℝ}
  {ρ σ : PhyslibQuantumMechanics.AtomicPhysics.Mat} (hΓ : 0 ≤ Γ) (hΓ' : 0 ≤ Γ') (ht : 0 ≤ t)
  (hρ : Matrix.PosSemidef ρ) (h1 : Matrix.trace ρ = 1) (hσ : Matrix.PosSemidef σ)
  (h2 : Matrix.trace σ = 1) (Δ Ω Δ' Ω' : ℝ) :
  |PhyslibQuantumMechanics.AtomicPhysics.jumpRate Γ
          (PhyslibQuantumMechanics.AtomicPhysics.propagate Γ Δ Ω t ρ) -
        PhyslibQuantumMechanics.AtomicPhysics.jumpRate Γ'
          (PhyslibQuantumMechanics.AtomicPhysics.propagate Γ' Δ' Ω' t σ)| ≤
    |Γ - Γ'| +
      min Γ Γ' *
        ((PhyslibQuantumMechanics.AtomicPhysics.calibrationRate Γ Δ Ω Γ' Δ' Ω' * t +
            Matrix.traceNorm (ρ - σ)) /
          2)
```

Hypotheses:

- `hΓ : 0 ≤ Γ`
- `hΓ' : 0 ≤ Γ'`
- `ht : 0 ≤ t`
- `hρ : Matrix.PosSemidef ρ`
- `h1 : Matrix.trace ρ = 1`
- `hσ : Matrix.PosSemidef σ`
- `h2 : Matrix.trace σ = 1`
