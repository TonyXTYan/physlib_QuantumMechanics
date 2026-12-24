# Rabi oscillations of a two-level system

Module `PhyslibQuantumMechanics.Dynamics.Rabi`, source [`PhyslibQuantumMechanics/Dynamics/Rabi.lean`](../../../PhyslibQuantumMechanics/Dynamics/Rabi.lean).

## Overview

A two-level atom driven near resonance is described, in the frame rotating with the drive and in
the rotating-wave approximation, by

  `H = (ħ/2) (Δ σ_z + Ω σ_x) = (ħ/2) [[Δ, Ω], [Ω, -Δ]]`,

with Rabi frequency `Ω` and detuning `Δ`.

## Key result

* `rabi` : **Rabi's formula.** Every solution of `i ħ ψ' = H ψ` starting in the ground state
  `ψ(0) = |g⟩ = (1, 0)` has excited-state probability

    `|ψ_e(t)|² = Ω² / (Ω² + Δ²) · sin²(W t / 2)`,  `W = √(Ω² + Δ²)`.

* `rabi_resonant` : on resonance (`Δ = 0`) the population flops completely, `sin²(Ω t / 2)`.

## Hypotheses

The Hamiltonian above is taken as given (rotating frame, rotating-wave approximation). The theorem
is about every solution of the Schrödinger equation, via the uniqueness theorem in
`PhyslibQuantumMechanics.Dynamics`; no form of the solution is assumed.

### `PhyslibQuantumMechanics.Rabi.State`

The two-level state space `ℂ²`.

```lean
abbrev PhyslibQuantumMechanics.Rabi.State : Type
```

Definition:

```lean
abbrev State := Fin 2 → ℂ
```

### `PhyslibQuantumMechanics.Rabi.hamMatrix`

The rotating-frame Hamiltonian `(ħ/2) [[Δ, Ω], [Ω, -Δ]]` as a matrix.

```lean
def PhyslibQuantumMechanics.Rabi.hamMatrix (ħ Ω Δ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ
```

Definition:

```lean
noncomputable def hamMatrix (ħ Ω Δ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(ħ / 2 * Δ : ℝ), (ħ / 2 * Ω : ℝ); (ħ / 2 * Ω : ℝ), (-(ħ / 2 * Δ) : ℝ)]
```

### `PhyslibQuantumMechanics.Rabi.ham`

The Hamiltonian as an operator on `ℂ²`.

```lean
def PhyslibQuantumMechanics.Rabi.ham (ħ Ω Δ : ℝ) :
  PhyslibQuantumMechanics.Rabi.State →L[ℂ] PhyslibQuantumMechanics.Rabi.State
```

Definition:

```lean
noncomputable def ham (ħ Ω Δ : ℝ) : State →L[ℂ] State :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (hamMatrix ħ Ω Δ))
```

### `PhyslibQuantumMechanics.Rabi.rabiFreq`

The generalised Rabi frequency `W = √(Ω² + Δ²)`.

```lean
def PhyslibQuantumMechanics.Rabi.rabiFreq (Ω Δ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def rabiFreq (Ω Δ : ℝ) : ℝ := Real.sqrt (Ω ^ 2 + Δ ^ 2)
```

### `PhyslibQuantumMechanics.Rabi.sol`

The explicit solution from the ground state.

```lean
def PhyslibQuantumMechanics.Rabi.sol (Ω Δ t : ℝ) : PhyslibQuantumMechanics.Rabi.State
```

Definition:

```lean
noncomputable def sol (Ω Δ : ℝ) (t : ℝ) : State :=
  ![(Real.cos (rabiFreq Ω Δ * t / 2) : ℂ) - I * ((Δ / rabiFreq Ω Δ : ℝ) : ℂ) *
      (Real.sin (rabiFreq Ω Δ * t / 2) : ℂ),
    -(I * ((Ω / rabiFreq Ω Δ : ℝ) : ℂ) * (Real.sin (rabiFreq Ω Δ * t / 2) : ℂ))]
```

### `PhyslibQuantumMechanics.Rabi.sol_zero`

```lean
theorem PhyslibQuantumMechanics.Rabi.sol_zero (Ω Δ : ℝ) : PhyslibQuantumMechanics.Rabi.sol Ω Δ 0 = ![1, 0]
```

### `PhyslibQuantumMechanics.Rabi.ham_apply`

```lean
theorem PhyslibQuantumMechanics.Rabi.ham_apply (ħ Ω Δ : ℝ) (v : PhyslibQuantumMechanics.Rabi.State) :
  (PhyslibQuantumMechanics.Rabi.ham ħ Ω Δ) v =
    ![↑(ħ / 2 * Δ) * v 0 + ↑(ħ / 2 * Ω) * v 1, ↑(ħ / 2 * Ω) * v 0 + ↑(-(ħ / 2 * Δ)) * v 1]
```

### `PhyslibQuantumMechanics.Rabi.hasDerivAt_sol`

```lean
theorem PhyslibQuantumMechanics.Rabi.hasDerivAt_sol {ħ Ω Δ : ℝ} (hħ : ħ ≠ 0) (hW : Ω ^ 2 + Δ ^ 2 ≠ 0)
  (t : ℝ) :
  HasDerivAt (PhyslibQuantumMechanics.Rabi.sol Ω Δ)
    ((PhyslibQuantumMechanics.Dynamics.gen ħ (PhyslibQuantumMechanics.Rabi.ham ħ Ω Δ))
      (PhyslibQuantumMechanics.Rabi.sol Ω Δ t))
    t
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hW : Ω ^ 2 + Δ ^ 2 ≠ 0`

### `PhyslibQuantumMechanics.Rabi.rabi`

**Rabi's formula.** Any solution of `i ħ ψ' = H ψ` with `ψ(0) = |g⟩` has excited-state
probability `Ω²/(Ω² + Δ²) · sin²(W t/2)`.

```lean
theorem PhyslibQuantumMechanics.Rabi.rabi {ħ Ω Δ : ℝ} (hħ : ħ ≠ 0) (hW : Ω ^ 2 + Δ ^ 2 ≠ 0)
  {ψ : ℝ → PhyslibQuantumMechanics.Rabi.State}
  (hψ :
    ∀ (t : ℝ),
      HasDerivAt ψ
        ((PhyslibQuantumMechanics.Dynamics.gen ħ (PhyslibQuantumMechanics.Rabi.ham ħ Ω Δ)) (ψ t)) t)
  (h0 : ψ 0 = ![1, 0]) (t : ℝ) :
  Complex.normSq (ψ t 1) =
    Ω ^ 2 / (Ω ^ 2 + Δ ^ 2) * Real.sin (PhyslibQuantumMechanics.Rabi.rabiFreq Ω Δ * t / 2) ^ 2
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hW : Ω ^ 2 + Δ ^ 2 ≠ 0`
- `hψ : ∀ (t : ℝ), HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (PhyslibQuantumMechanics.Rabi.ham ħ Ω Δ)) (ψ t)) t`
- `h0 : ψ 0 = ![1, 0]`

### `PhyslibQuantumMechanics.Rabi.rabi_resonant`

**Resonant Rabi flopping.** With `Δ = 0` and `Ω ≠ 0`, `|ψ_e(t)|² = sin²(|Ω| t / 2)`.

```lean
theorem PhyslibQuantumMechanics.Rabi.rabi_resonant {ħ Ω : ℝ} (hħ : ħ ≠ 0) (hΩ : Ω ≠ 0)
  {ψ : ℝ → PhyslibQuantumMechanics.Rabi.State}
  (hψ :
    ∀ (t : ℝ),
      HasDerivAt ψ
        ((PhyslibQuantumMechanics.Dynamics.gen ħ (PhyslibQuantumMechanics.Rabi.ham ħ Ω 0)) (ψ t)) t)
  (h0 : ψ 0 = ![1, 0]) (t : ℝ) : Complex.normSq (ψ t 1) = Real.sin (|Ω| * t / 2) ^ 2
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hΩ : Ω ≠ 0`
- `hψ : ∀ (t : ℝ), HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (PhyslibQuantumMechanics.Rabi.ham ħ Ω 0)) (ψ t)) t`
- `h0 : ψ 0 = ![1, 0]`
