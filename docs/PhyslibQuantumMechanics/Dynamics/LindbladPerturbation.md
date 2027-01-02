# Sensitivity to the Hamiltonian and jumps

Module `PhyslibQuantumMechanics.Dynamics.LindbladPerturbation`, source [`PhyslibQuantumMechanics/Dynamics/LindbladPerturbation.lean`](../../../PhyslibQuantumMechanics/Dynamics/LindbladPerturbation.lean).

## Overview

Small errors in a Hamiltonian or decay rate change the predicted state.
One can compare the two master equations in the trace norm, starting
with the difference between their generators. The resulting bound
grows at most linearly with the duration.

## Key results

* `evolve_add_scalar` allows one to choose the energy zero before comparing Hamiltonians.
* `rateBound_of_rates` replaces square-root amplitudes by rate differences
  for fixed jump directions.
* `generator_sub_le` measures the effect of perturbing the Hamiltonian
  and each individual jump.
* `evolve_sub_evolve_le` bounds the final trace norm of the difference
  between two evolved states with possibly different initial data.

## Hypotheses

Both systems are finite, with fixed Hermitian Hamiltonians in angular-frequency
units and aligned lists of jumps. Use a zero matrix for a missing jump.
The first input is positive of trace one. Any second input is allowed.
Time is nonnegative and all matrix norms on the parameters are operator
norms. The comparison depends on the chosen representation of the jumps.

### `PhyslibQuantumMechanics.Lindblad.generator_add_scalar`

A scalar energy shift cancels in the commutator.

```lean
theorem PhyslibQuantumMechanics.Lindblad.generator_add_scalar.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [DecidableEq ι] [Fintype κ] (H : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ) (c : ℂ) :
  PhyslibQuantumMechanics.Lindblad.generator (H + c • 1) J =
    PhyslibQuantumMechanics.Lindblad.generator H J
```

### `PhyslibQuantumMechanics.Lindblad.evolve_add_scalar`

The choice of energy zero has no effect on the density matrix.

```lean
theorem PhyslibQuantumMechanics.Lindblad.evolve_add_scalar.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [DecidableEq ι] [Fintype κ] (H : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ) (c : ℂ)
  (t : ℝ) :
  PhyslibQuantumMechanics.Lindblad.evolve (H + c • 1) J t =
    PhyslibQuantumMechanics.Lindblad.evolve H J t
```

### `PhyslibQuantumMechanics.Lindblad.rateBound`

Error rate from changes in the Hamiltonian and jump amplitudes.
Each jump includes its own square root of rate.

```lean
def PhyslibQuantumMechanics.Lindblad.rateBound.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] (H K : Matrix ι ι ℂ) (J L : κ → Matrix ι ι ℂ) : ℝ
```

Definition:

```lean
def rateBound (H K : M) (J L : κ → M) : ℝ :=
  2 * (‖H - K‖ + ∑ k, (‖J k‖ + ‖L k‖) * ‖J k - L k‖)
```

### `PhyslibQuantumMechanics.Lindblad.rateBound_nonneg`

The error rate is nonnegative.

```lean
theorem PhyslibQuantumMechanics.Lindblad.rateBound_nonneg.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [DecidableEq ι] [Fintype κ] (H K : Matrix ι ι ℂ) (J L : κ → Matrix ι ι ℂ) :
  0 ≤ PhyslibQuantumMechanics.Lindblad.rateBound H K J L
```

### `PhyslibQuantumMechanics.Lindblad.rateBound_of_rates`

For a fixed family of bare jump operators the bound is linear in the
absolute differences of the rates, even if one or more rates vanish.

```lean
theorem PhyslibQuantumMechanics.Lindblad.rateBound_of_rates.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [DecidableEq ι] [Fintype κ] (H K : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ) {a b : κ → ℝ}
  (ha : ∀ (k : κ), 0 ≤ a k) (hb : ∀ (k : κ), 0 ≤ b k) :
  (PhyslibQuantumMechanics.Lindblad.rateBound H K (fun k => ↑√(a k) • J k) fun k => ↑√(b k) • J k) =
    2 * (‖H - K‖ + ∑ k, |a k - b k| * ‖J k‖ ^ 2)
```

Hypotheses:

- `ha : ∀ (k : κ), 0 ≤ a k`
- `hb : ∀ (k : κ), 0 ≤ b k`

### `PhyslibQuantumMechanics.Lindblad.generator_sub_le`

A uniform trace-norm bound on the difference of two generators.

```lean
theorem PhyslibQuantumMechanics.Lindblad.generator_sub_le.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [DecidableEq ι] [Fintype κ] {H K : Matrix ι ι ℂ} (hH : H.IsHermitian)
  (hK : K.IsHermitian) (J L : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
  ((PhyslibQuantumMechanics.Lindblad.generator H J) ρ -
        (PhyslibQuantumMechanics.Lindblad.generator K L) ρ).traceNorm ≤
    PhyslibQuantumMechanics.Lindblad.rateBound H K J L * ρ.traceNorm
```

Hypotheses:

- `hH : H.IsHermitian`
- `hK : K.IsHermitian`

### `PhyslibQuantumMechanics.Lindblad.evolve_sub_evolve_le`

The state error after a finite time is bounded by the initial error
plus the duration times the error rate. Only `ρ` needs to be a state.

```lean
theorem PhyslibQuantumMechanics.Lindblad.evolve_sub_evolve_le.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty ι] {H K : Matrix ι ι ℂ} (hH : H.IsHermitian)
  (hK : K.IsHermitian) (J L : κ → Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t) {ρ : Matrix ι ι ℂ}
  (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (σ : Matrix ι ι ℂ) :
  ((PhyslibQuantumMechanics.Lindblad.evolve H J t) ρ -
        (PhyslibQuantumMechanics.Lindblad.evolve K L t) σ).traceNorm ≤
    PhyslibQuantumMechanics.Lindblad.rateBound H K J L * t + (ρ - σ).traceNorm
```

Hypotheses:

- `[Nonempty ι]`
- `hH : H.IsHermitian`
- `hK : K.IsHermitian`
- `ht : 0 ≤ t`
- `hρ : ρ.PosSemidef`
- `htr : ρ.trace = 1`
