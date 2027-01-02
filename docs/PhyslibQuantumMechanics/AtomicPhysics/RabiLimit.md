# Rabi flopping as the zero-linewidth limit

Module `PhyslibQuantumMechanics.AtomicPhysics.RabiLimit`, source [`PhyslibQuantumMechanics/AtomicPhysics/RabiLimit.lean`](../../../PhyslibQuantumMechanics/AtomicPhysics/RabiLimit.lean).

## Overview

The two Hamiltonians use different energy zeros. With Γ = 0 their
excited populations coincide for every time from a ground-state start.
Allowing decay changes this prediction by at most Γt at time t ≥ 0.

## Key results

* `lossless_population` evaluates the matrix exponential through the
  real Bloch equations.
* `rabi_error` compares the radiating atom with any solution of the
  lossless Schrödinger equation in `Rabi`.

## Hypotheses

The drive is real and constant. The Rabi frequency and detuning do
not both vanish. The only source of error in the comparison is the
single Markovian decay channel, with rate Γ ≥ 0.

### `PhyslibQuantumMechanics.AtomicPhysics.lossless_population`

With no radiative decay the master equation gives the usual Rabi probability.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.lossless_population {Ω Δ : ℝ} (hw : Ω ^ 2 + Δ ^ 2 ≠ 0) {t : ℝ}
  (ht : 0 ≤ t) :
  PhyslibQuantumMechanics.AtomicPhysics.population
      (PhyslibQuantumMechanics.AtomicPhysics.propagate 0 Δ Ω t
        PhyslibQuantumMechanics.AtomicPhysics.ground) =
    Ω ^ 2 / (Ω ^ 2 + Δ ^ 2) * Real.sin (PhyslibQuantumMechanics.Rabi.rabiFreq Ω Δ * t / 2) ^ 2
```

Hypotheses:

- `hw : Ω ^ 2 + Δ ^ 2 ≠ 0`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.AtomicPhysics.rabi_error`

Turning on the radiative channel changes the pure-state Rabi prediction
by at most Γt. Both protocols start in the ground state.

```lean
theorem PhyslibQuantumMechanics.AtomicPhysics.rabi_error {Γ Δ Ω ħ t : ℝ} (hΓ : 0 ≤ Γ) (ht : 0 ≤ t)
  (hħ : ħ ≠ 0) (hw : Ω ^ 2 + Δ ^ 2 ≠ 0) {ψ : ℝ → PhyslibQuantumMechanics.Rabi.State}
  (hψ :
    ∀ (s : ℝ),
      HasDerivAt ψ
        ((PhyslibQuantumMechanics.Dynamics.gen ħ (PhyslibQuantumMechanics.Rabi.ham ħ Ω Δ)) (ψ s)) s)
  (h0 : ψ 0 = ![1, 0]) :
  |PhyslibQuantumMechanics.AtomicPhysics.population
          (PhyslibQuantumMechanics.AtomicPhysics.propagate Γ Δ Ω t
            PhyslibQuantumMechanics.AtomicPhysics.ground) -
        Complex.normSq (ψ t 1)| ≤
    Γ * t
```

Hypotheses:

- `hΓ : 0 ≤ Γ`
- `ht : 0 ≤ t`
- `hħ : ħ ≠ 0`
- `hw : Ω ^ 2 + Δ ^ 2 ≠ 0`
- `hψ : ∀ (s : ℝ), HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (PhyslibQuantumMechanics.Rabi.ham ħ Ω Δ)) (ψ s)) s`
- `h0 : ψ 0 = ![1, 0]`
