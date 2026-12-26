# A two-level Bragg pulse is a beam splitter with a controllable phase

Module `PhyslibQuantumMechanics.Dynamics.BraggPulse`, source [`PhyslibQuantumMechanics/Dynamics/BraggPulse.lean`](../../../PhyslibQuantumMechanics/Dynamics/BraggPulse.lean).

## Overview

An optical lattice (two counter-propagating laser beams with relative phase `φ`) couples two
momentum states of an atom, `|0⟩ = |p⟩` and `|1⟩ = |p + ħK⟩`. Kept to these two states, the
Hamiltonian is

  `H = (ħ/2) [[Δ, Ω e^{-iφ}], [Ω e^{iφ}, -Δ]]`,

with two-photon Rabi frequency `Ω` and detuning `Δ`. This file solves it for every initial state.
How good the two-state restriction is, is the subject of
`PhyslibQuantumMechanics.Dynamics.BraggLadder`, and `PhyslibQuantumMechanics.Dynamics.TwoBeams`
derives `Ω`, `Δ` and `φ` from the two beams and an excited state.

## Key results

* `eq_pulse_of_hasDerivAt` : every solution of `i ħ ψ' = H ψ` is `ψ(t) = pulse(t) ψ(0)`, with the
  explicit matrix `pulse`.
* `pulse_mem_unitaryGroup` : the pulse is a unitary `2 × 2` matrix, i.e. a lossless beam splitter
  between the two momentum states.
* `normSq_pulse_reflect`, `normSq_pulse_transmit` : reflectivity `Ω²/W² sin²(Wt/2)`,
  `W = √(Ω² + Δ²)`, and transmissivity one minus that.
* `pulse_half`, `pulse_pi` : on resonance, `Ω t = π/2` gives the 50:50 splitter
  `(1/√2) [[1, -i e^{-iφ}], [-i e^{iφ}, 1]]` and `Ω t = π` the mirror.
* `pulse_phase` : the laser phase enters only as `diag(1, e^{iφ}) · pulse₀ · diag(1, e^{-iφ})`.

## Hypotheses

Two momentum states only, constant `Ω`, `Δ`, `φ` during the pulse (square pulse).

### `PhyslibQuantumMechanics.Bragg.ph`

The laser phase factor `e^{iφ}`.

```lean
def PhyslibQuantumMechanics.Bragg.ph (φ : ℝ) : ℂ
```

Definition:

```lean
noncomputable def ph (φ : ℝ) : ℂ := Complex.exp (φ * I)
```

### `PhyslibQuantumMechanics.Bragg.conj_ph`

```lean
theorem PhyslibQuantumMechanics.Bragg.conj_ph (φ : ℝ) :
  (starRingEnd ℂ) (PhyslibQuantumMechanics.Bragg.ph φ) = PhyslibQuantumMechanics.Bragg.ph (-φ)
```

### `PhyslibQuantumMechanics.Bragg.ph_add`

```lean
theorem PhyslibQuantumMechanics.Bragg.ph_add (φ θ : ℝ) :
  PhyslibQuantumMechanics.Bragg.ph (φ + θ) =
    PhyslibQuantumMechanics.Bragg.ph φ * PhyslibQuantumMechanics.Bragg.ph θ
```

### `PhyslibQuantumMechanics.Bragg.ph_zero`

```lean
theorem PhyslibQuantumMechanics.Bragg.ph_zero : PhyslibQuantumMechanics.Bragg.ph 0 = 1
```

### `PhyslibQuantumMechanics.Bragg.ph_mul_neg`

```lean
theorem PhyslibQuantumMechanics.Bragg.ph_mul_neg (φ : ℝ) :
  PhyslibQuantumMechanics.Bragg.ph φ * PhyslibQuantumMechanics.Bragg.ph (-φ) = 1
```

### `PhyslibQuantumMechanics.Bragg.ph_neg_mul`

```lean
theorem PhyslibQuantumMechanics.Bragg.ph_neg_mul (φ : ℝ) :
  PhyslibQuantumMechanics.Bragg.ph (-φ) * PhyslibQuantumMechanics.Bragg.ph φ = 1
```

### `PhyslibQuantumMechanics.Bragg.normSq_ph`

```lean
theorem PhyslibQuantumMechanics.Bragg.normSq_ph (φ : ℝ) :
  Complex.normSq (PhyslibQuantumMechanics.Bragg.ph φ) = 1
```

### `PhyslibQuantumMechanics.Bragg.norm_ph`

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_ph (φ : ℝ) : ‖PhyslibQuantumMechanics.Bragg.ph φ‖ = 1
```

### `PhyslibQuantumMechanics.Bragg.ph_re`

```lean
theorem PhyslibQuantumMechanics.Bragg.ph_re (φ : ℝ) : (PhyslibQuantumMechanics.Bragg.ph φ).re = Real.cos φ
```

### `PhyslibQuantumMechanics.Bragg.hamMatrix`

The two-level Bragg Hamiltonian `(ħ/2) [[Δ, Ω e^{-iφ}], [Ω e^{iφ}, -Δ]]` as a matrix.

```lean
def PhyslibQuantumMechanics.Bragg.hamMatrix (ħ Ω Δ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ
```

Definition:

```lean
noncomputable def hamMatrix (ħ Ω Δ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((ħ / 2 * Δ : ℝ) : ℂ), ((ħ / 2 * Ω : ℝ) : ℂ) * ph (-φ);
    ((ħ / 2 * Ω : ℝ) : ℂ) * ph φ, ((-(ħ / 2 * Δ) : ℝ) : ℂ)]
```

### `PhyslibQuantumMechanics.Bragg.ham`

The Hamiltonian as an operator on `ℂ²`.

```lean
def PhyslibQuantumMechanics.Bragg.ham (ħ Ω Δ φ : ℝ) :
  PhyslibQuantumMechanics.Rabi.State →L[ℂ] PhyslibQuantumMechanics.Rabi.State
```

Definition:

```lean
noncomputable def ham (ħ Ω Δ φ : ℝ) : State →L[ℂ] State :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (hamMatrix ħ Ω Δ φ))
```

### `PhyslibQuantumMechanics.Bragg.ham_zero_phase`

At zero laser phase this is the Rabi Hamiltonian of `PhyslibQuantumMechanics.Rabi`.

```lean
theorem PhyslibQuantumMechanics.Bragg.ham_zero_phase (ħ Ω Δ : ℝ) :
  PhyslibQuantumMechanics.Bragg.ham ħ Ω Δ 0 = PhyslibQuantumMechanics.Rabi.ham ħ Ω Δ
```

### `PhyslibQuantumMechanics.Bragg.hamMatrix_isHermitian`

The Hamiltonian matrix is Hermitian.

```lean
theorem PhyslibQuantumMechanics.Bragg.hamMatrix_isHermitian (ħ Ω Δ φ : ℝ) :
  (PhyslibQuantumMechanics.Bragg.hamMatrix ħ Ω Δ φ).IsHermitian
```

### `PhyslibQuantumMechanics.Bragg.ham_apply`

```lean
theorem PhyslibQuantumMechanics.Bragg.ham_apply (ħ Ω Δ φ : ℝ) (v : PhyslibQuantumMechanics.Rabi.State) :
  (PhyslibQuantumMechanics.Bragg.ham ħ Ω Δ φ) v =
    ![↑(ħ / 2 * Δ) * v 0 + ↑(ħ / 2 * Ω) * PhyslibQuantumMechanics.Bragg.ph (-φ) * v 1,
      ↑(ħ / 2 * Ω) * PhyslibQuantumMechanics.Bragg.ph φ * v 0 + ↑(-(ħ / 2 * Δ)) * v 1]
```

### `PhyslibQuantumMechanics.Bragg.pc`

`cos (W t / 2)`, `W = √(Ω² + Δ²)`, as a complex number.

```lean
def PhyslibQuantumMechanics.Bragg.pc (Ω Δ t : ℝ) : ℂ
```

Definition:

```lean
noncomputable def pc (Ω Δ t : ℝ) : ℂ := (Real.cos (rabiFreq Ω Δ * t / 2) : ℂ)
```

### `PhyslibQuantumMechanics.Bragg.ps`

`sin (W t / 2)`, `W = √(Ω² + Δ²)`, as a complex number.

```lean
def PhyslibQuantumMechanics.Bragg.ps (Ω Δ t : ℝ) : ℂ
```

Definition:

```lean
noncomputable def ps (Ω Δ t : ℝ) : ℂ := (Real.sin (rabiFreq Ω Δ * t / 2) : ℂ)
```

### `PhyslibQuantumMechanics.Bragg.pulse`

**The pulse matrix**: with `W = √(Ω² + Δ²)`, `C = cos(Wt/2)`, `S = sin(Wt/2)`,
`[[C - i(Δ/W)S, -i(Ω/W)e^{-iφ}S], [-i(Ω/W)e^{iφ}S, C + i(Δ/W)S]]`.

```lean
def PhyslibQuantumMechanics.Bragg.pulse (Ω Δ φ t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ
```

Definition:

```lean
noncomputable def pulse (Ω Δ φ t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![pc Ω Δ t - I * ((Δ / rabiFreq Ω Δ : ℝ) : ℂ) * ps Ω Δ t,
      -(I * ((Ω / rabiFreq Ω Δ : ℝ) : ℂ) * ph (-φ) * ps Ω Δ t);
    -(I * ((Ω / rabiFreq Ω Δ : ℝ) : ℂ) * ph φ * ps Ω Δ t),
      pc Ω Δ t + I * ((Δ / rabiFreq Ω Δ : ℝ) : ℂ) * ps Ω Δ t]
```

### `PhyslibQuantumMechanics.Bragg.pulse_mulVec`

```lean
theorem PhyslibQuantumMechanics.Bragg.pulse_mulVec (Ω Δ φ t : ℝ) (a : PhyslibQuantumMechanics.Rabi.State) :
  (PhyslibQuantumMechanics.Bragg.pulse Ω Δ φ t).mulVec a =
    ![(PhyslibQuantumMechanics.Bragg.pc Ω Δ t -
            Complex.I * ↑(Δ / PhyslibQuantumMechanics.Rabi.rabiFreq Ω Δ) *
              PhyslibQuantumMechanics.Bragg.ps Ω Δ t) *
          a 0 +
        -(Complex.I * ↑(Ω / PhyslibQuantumMechanics.Rabi.rabiFreq Ω Δ) *
                PhyslibQuantumMechanics.Bragg.ph (-φ) *
              PhyslibQuantumMechanics.Bragg.ps Ω Δ t) *
          a 1,
      -(Complex.I * ↑(Ω / PhyslibQuantumMechanics.Rabi.rabiFreq Ω Δ) *
                PhyslibQuantumMechanics.Bragg.ph φ *
              PhyslibQuantumMechanics.Bragg.ps Ω Δ t) *
          a 0 +
        (PhyslibQuantumMechanics.Bragg.pc Ω Δ t +
            Complex.I * ↑(Δ / PhyslibQuantumMechanics.Rabi.rabiFreq Ω Δ) *
              PhyslibQuantumMechanics.Bragg.ps Ω Δ t) *
          a 1]
```

### `PhyslibQuantumMechanics.Bragg.rabiFreq_pos`

```lean
theorem PhyslibQuantumMechanics.Bragg.rabiFreq_pos {Ω Δ : ℝ} (hW : Ω ^ 2 + Δ ^ 2 ≠ 0) :
  0 < PhyslibQuantumMechanics.Rabi.rabiFreq Ω Δ
```

Hypotheses:

- `hW : Ω ^ 2 + Δ ^ 2 ≠ 0`

### `PhyslibQuantumMechanics.Bragg.rabiFreq_sq`

```lean
theorem PhyslibQuantumMechanics.Bragg.rabiFreq_sq (Ω Δ : ℝ) :
  PhyslibQuantumMechanics.Rabi.rabiFreq Ω Δ ^ 2 = Ω ^ 2 + Δ ^ 2
```

### `PhyslibQuantumMechanics.Bragg.pulse_zero`

```lean
theorem PhyslibQuantumMechanics.Bragg.pulse_zero (Ω Δ φ : ℝ) :
  PhyslibQuantumMechanics.Bragg.pulse Ω Δ φ 0 = 1
```

### `PhyslibQuantumMechanics.Bragg.hasDerivAt_pc`

```lean
theorem PhyslibQuantumMechanics.Bragg.hasDerivAt_pc (Ω Δ t : ℝ) :
  HasDerivAt (PhyslibQuantumMechanics.Bragg.pc Ω Δ)
    (-(PhyslibQuantumMechanics.Bragg.ps Ω Δ t * (↑(PhyslibQuantumMechanics.Rabi.rabiFreq Ω Δ) / 2)))
    t
```

### `PhyslibQuantumMechanics.Bragg.hasDerivAt_ps`

```lean
theorem PhyslibQuantumMechanics.Bragg.hasDerivAt_ps (Ω Δ t : ℝ) :
  HasDerivAt (PhyslibQuantumMechanics.Bragg.ps Ω Δ)
    (PhyslibQuantumMechanics.Bragg.pc Ω Δ t * (↑(PhyslibQuantumMechanics.Rabi.rabiFreq Ω Δ) / 2)) t
```

### `PhyslibQuantumMechanics.Bragg.ratio_sq`

```lean
theorem PhyslibQuantumMechanics.Bragg.ratio_sq {Ω Δ : ℝ} (hW : Ω ^ 2 + Δ ^ 2 ≠ 0) :
  ↑(Ω / PhyslibQuantumMechanics.Rabi.rabiFreq Ω Δ) ^ 2 +
      ↑(Δ / PhyslibQuantumMechanics.Rabi.rabiFreq Ω Δ) ^ 2 =
    1
```

Hypotheses:

- `hW : Ω ^ 2 + Δ ^ 2 ≠ 0`

### `PhyslibQuantumMechanics.Bragg.hasDerivAt_pulse`

The pulse matrix solves the Schrödinger equation.

```lean
theorem PhyslibQuantumMechanics.Bragg.hasDerivAt_pulse {ħ Ω Δ : ℝ} (φ : ℝ) (hħ : ħ ≠ 0)
  (hW : Ω ^ 2 + Δ ^ 2 ≠ 0) (a : PhyslibQuantumMechanics.Rabi.State) (t : ℝ) :
  HasDerivAt (fun s => (PhyslibQuantumMechanics.Bragg.pulse Ω Δ φ s).mulVec a)
    ((PhyslibQuantumMechanics.Dynamics.gen ħ (PhyslibQuantumMechanics.Bragg.ham ħ Ω Δ φ))
      ((PhyslibQuantumMechanics.Bragg.pulse Ω Δ φ t).mulVec a))
    t
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hW : Ω ^ 2 + Δ ^ 2 ≠ 0`

### `PhyslibQuantumMechanics.Bragg.eq_pulse_of_hasDerivAt`

**Every solution is the pulse matrix acting on the initial state.** If `i ħ ψ' = H ψ` then
`ψ(t) = pulse(t) ψ(0)`.

```lean
theorem PhyslibQuantumMechanics.Bragg.eq_pulse_of_hasDerivAt {ħ Ω Δ : ℝ} (φ : ℝ) (hħ : ħ ≠ 0)
  (hW : Ω ^ 2 + Δ ^ 2 ≠ 0) {ψ : ℝ → PhyslibQuantumMechanics.Rabi.State}
  (hψ :
    ∀ (t : ℝ),
      HasDerivAt ψ
        ((PhyslibQuantumMechanics.Dynamics.gen ħ (PhyslibQuantumMechanics.Bragg.ham ħ Ω Δ φ)) (ψ t))
        t)
  (t : ℝ) : ψ t = (PhyslibQuantumMechanics.Bragg.pulse Ω Δ φ t).mulVec (ψ 0)
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hW : Ω ^ 2 + Δ ^ 2 ≠ 0`
- `hψ : ∀ (t : ℝ), HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (PhyslibQuantumMechanics.Bragg.ham ħ Ω Δ φ)) (ψ t)) t`

### `PhyslibQuantumMechanics.Bragg.evol_apply_eq_pulse`

The time-evolution operator is the pulse matrix.

```lean
theorem PhyslibQuantumMechanics.Bragg.evol_apply_eq_pulse {ħ Ω Δ : ℝ} (φ : ℝ) (hħ : ħ ≠ 0)
  (hW : Ω ^ 2 + Δ ^ 2 ≠ 0) (a : PhyslibQuantumMechanics.Rabi.State) (t : ℝ) :
  (PhyslibQuantumMechanics.Dynamics.evol ħ (PhyslibQuantumMechanics.Bragg.ham ħ Ω Δ φ) t) a =
    (PhyslibQuantumMechanics.Bragg.pulse Ω Δ φ t).mulVec a
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hW : Ω ^ 2 + Δ ^ 2 ≠ 0`

### `PhyslibQuantumMechanics.Bragg.pc_sq_add_ps_sq`

```lean
theorem PhyslibQuantumMechanics.Bragg.pc_sq_add_ps_sq (Ω Δ t : ℝ) :
  PhyslibQuantumMechanics.Bragg.pc Ω Δ t ^ 2 + PhyslibQuantumMechanics.Bragg.ps Ω Δ t ^ 2 = 1
```

### `PhyslibQuantumMechanics.Bragg.pulse_mem_unitaryGroup`

**A Bragg pulse is a lossless beam splitter**: the pulse matrix is unitary.

```lean
theorem PhyslibQuantumMechanics.Bragg.pulse_mem_unitaryGroup {Ω Δ : ℝ} (φ t : ℝ) (hW : Ω ^ 2 + Δ ^ 2 ≠ 0) :
  PhyslibQuantumMechanics.Bragg.pulse Ω Δ φ t ∈ Matrix.unitaryGroup (Fin 2) ℂ
```

Hypotheses:

- `hW : Ω ^ 2 + Δ ^ 2 ≠ 0`

### `PhyslibQuantumMechanics.Bragg.normSq_pulse_reflect`

Reflectivity (fraction diffracted into the other momentum state): `Ω²/W² · sin²(Wt/2)`.

```lean
theorem PhyslibQuantumMechanics.Bragg.normSq_pulse_reflect (Ω Δ φ t : ℝ) :
  Complex.normSq (PhyslibQuantumMechanics.Bragg.pulse Ω Δ φ t 1 0) =
    Ω ^ 2 / (Ω ^ 2 + Δ ^ 2) * Real.sin (PhyslibQuantumMechanics.Rabi.rabiFreq Ω Δ * t / 2) ^ 2
```

### `PhyslibQuantumMechanics.Bragg.normSq_pulse_transmit`

Transmissivity (fraction left in the initial momentum state) `= 1 - reflectivity`.

```lean
theorem PhyslibQuantumMechanics.Bragg.normSq_pulse_transmit {Ω Δ : ℝ} (φ t : ℝ) (hW : Ω ^ 2 + Δ ^ 2 ≠ 0) :
  Complex.normSq (PhyslibQuantumMechanics.Bragg.pulse Ω Δ φ t 0 0) =
    1 - Ω ^ 2 / (Ω ^ 2 + Δ ^ 2) * Real.sin (PhyslibQuantumMechanics.Rabi.rabiFreq Ω Δ * t / 2) ^ 2
```

Hypotheses:

- `hW : Ω ^ 2 + Δ ^ 2 ≠ 0`

### `PhyslibQuantumMechanics.Bragg.pulse_phase`

**The laser phase is a phase between the two arms**:
`pulse_φ = diag(1, e^{iφ}) · pulse₀ · diag(1, e^{-iφ})`.

```lean
theorem PhyslibQuantumMechanics.Bragg.pulse_phase (Ω Δ φ t : ℝ) :
  PhyslibQuantumMechanics.Bragg.pulse Ω Δ φ t =
    Matrix.diagonal ![1, PhyslibQuantumMechanics.Bragg.ph φ] *
        PhyslibQuantumMechanics.Bragg.pulse Ω Δ 0 t *
      Matrix.diagonal ![1, PhyslibQuantumMechanics.Bragg.ph (-φ)]
```

### `PhyslibQuantumMechanics.Bragg.splitter`

The 50:50 Bragg beam splitter with laser phase `φ`:
`(1/√2) [[1, -i e^{-iφ}], [-i e^{iφ}, 1]]`.

```lean
def PhyslibQuantumMechanics.Bragg.splitter (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ
```

Definition:

```lean
noncomputable def splitter (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((Real.sqrt 2 / 2 : ℝ) : ℂ), -(I * ph (-φ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ));
    -(I * ph φ * ((Real.sqrt 2 / 2 : ℝ) : ℂ)), ((Real.sqrt 2 / 2 : ℝ) : ℂ)]
```

### `PhyslibQuantumMechanics.Bragg.rabiFreq_zero_right`

```lean
theorem PhyslibQuantumMechanics.Bragg.rabiFreq_zero_right {Ω : ℝ} (hΩ : 0 < Ω) :
  PhyslibQuantumMechanics.Rabi.rabiFreq Ω 0 = Ω
```

Hypotheses:

- `hΩ : 0 < Ω`

### `PhyslibQuantumMechanics.Bragg.pulse_half`

**π/2 pulse.** On resonance with `Ω t = π/2` the pulse is the 50:50 splitter.

```lean
theorem PhyslibQuantumMechanics.Bragg.pulse_half {Ω t : ℝ} (φ : ℝ) (hΩ : 0 < Ω) (ht : Ω * t = Real.pi / 2) :
  PhyslibQuantumMechanics.Bragg.pulse Ω 0 φ t = PhyslibQuantumMechanics.Bragg.splitter φ
```

Hypotheses:

- `hΩ : 0 < Ω`
- `ht : Ω * t = Real.pi / 2`

### `PhyslibQuantumMechanics.Bragg.pulse_pi`

**π pulse.** On resonance with `Ω t = π` the two momentum states are swapped, with phases
`-i e^{±iφ}`: a mirror.

```lean
theorem PhyslibQuantumMechanics.Bragg.pulse_pi {Ω t : ℝ} (φ : ℝ) (hΩ : 0 < Ω) (ht : Ω * t = Real.pi) :
  PhyslibQuantumMechanics.Bragg.pulse Ω 0 φ t =
    !![0, -(Complex.I * PhyslibQuantumMechanics.Bragg.ph (-φ));
      -(Complex.I * PhyslibQuantumMechanics.Bragg.ph φ), 0]
```

Hypotheses:

- `hΩ : 0 < Ω`
- `ht : Ω * t = Real.pi`

### `PhyslibQuantumMechanics.Bragg.splitter_mem_unitaryGroup`

The 50:50 Bragg splitter is unitary.

```lean
theorem PhyslibQuantumMechanics.Bragg.splitter_mem_unitaryGroup (φ : ℝ) :
  PhyslibQuantumMechanics.Bragg.splitter φ ∈ Matrix.unitaryGroup (Fin 2) ℂ
```
