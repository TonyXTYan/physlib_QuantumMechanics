# A Bragg pulse of any shape

Module `PhyslibQuantumMechanics.Dynamics.ShapedPulse`, source [`PhyslibQuantumMechanics/Dynamics/ShapedPulse.lean`](../../../PhyslibQuantumMechanics/Dynamics/ShapedPulse.lean).

## Overview

`BraggPulse` solves a square pulse. Here the two-photon Rabi frequency `Ω(t) ≥ 0` changes during the pulse, `0 ≤ t ≤ T`, and the
detuning `Δ` and the laser phase `φ` stay the same. On the two momentum states

  `H(t) = (ħ/2) [[Δ, Ω(t) e^{-iφ}], [Ω(t) e^{iφ}, -Δ]]`.

There is no closed solution for a general shape, so the pulse matrix is the solution of the Schrödinger equation from the unit matrix.

## Key results

* `PulseShape` : the shape of a pulse, with its `duration`, `strength` and `area`.
* `PulseShape.hasDerivAt_matrix`, `PulseShape.eq_matrix_of_hasDerivAt` : **the Schrödinger equation has exactly one solution for each start**,
  `ψ(t) = matrix(t) ψ(0)`.
* `PulseShape.matrix_mem_unitaryGroup` : the pulse is a lossless beam splitter.
* `PulseShape.square_matrix` : for a square pulse the matrix is `pulse`.
* `PulseShape.stay_zero`, `PulseShape.move_zero` : on resonance only the area counts.
* `PulseShape.stay_neg`, `PulseShape.move_neg` : the opposite detuning.
* `PulseShape.move_symm` : a pulse that is the same forwards and backwards in time adds no phase to the atoms it moves.

## Hypotheses

Two momentum states only. `Ω` is real, non-negative and continuous while the pulse is on, and it may jump at the start and at the end.

### `PhyslibQuantumMechanics.Bragg.PulseShape`

**The shape of a pulse**: it is on from `0` to `duration`, with the Rabi frequency `strength t`. Only the values in this time count, so any
shape that is continuous while the pulse is on fits.

```lean
structure PhyslibQuantumMechanics.Bragg.PulseShape : Type
```

Definition:

```lean
structure PulseShape where
  duration : ℝ
  strength : ℝ → ℝ
  duration_nonneg : 0 ≤ duration
  cont : Continuous strength
  nonneg : ∀ t, 0 ≤ strength t
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.area`

The area of the pulse, `∫ Ω dt`.

```lean
def PhyslibQuantumMechanics.Bragg.PulseShape.area (S : PhyslibQuantumMechanics.Bragg.PulseShape) : ℝ
```

Definition:

```lean
noncomputable def area : ℝ := ∫ t in (0 : ℝ)..S.duration, S.strength t
```

## A. The two amplitudes

### `PhyslibQuantumMechanics.Bragg.PulseShape.Solves`

The equations of motion of the two amplitudes for the laser phase `0`.

```lean
structure PhyslibQuantumMechanics.Bragg.PulseShape.Solves (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ : ℝ) (p r : ℝ → ℂ) : Prop
```

Definition:

```lean
structure Solves (Δ : ℝ) (p r : ℝ → ℂ) : Prop where
  left : ∀ t ∈ Icc 0 S.duration, HasDerivAt p (-(I / 2) * (Δ * p t + S.strength t * r t)) t
  right : ∀ t ∈ Icc 0 S.duration, HasDerivAt r (-(I / 2) * (S.strength t * p t - Δ * r t)) t
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.hasDerivAt_normSq`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.hasDerivAt_normSq {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
  (h : HasDerivAt f f' t) :
  HasDerivAt (fun s => Complex.normSq (f s)) (2 * ((starRingEnd ℂ) (f t) * f').re) t
```

Hypotheses:

- `h : HasDerivAt f f' t`

### `PhyslibQuantumMechanics.Bragg.PulseShape.hasDerivAt_conj`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.hasDerivAt_conj {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
  (h : HasDerivAt f f' t) : HasDerivAt (fun s => (starRingEnd ℂ) (f s)) ((starRingEnd ℂ) f') t
```

Hypotheses:

- `h : HasDerivAt f f' t`

### `PhyslibQuantumMechanics.Bragg.PulseShape.Solves.normSq_add`

No atoms are lost during the pulse.

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.Solves.normSq_add
  {S : PhyslibQuantumMechanics.Bragg.PulseShape} {Δ : ℝ} {p r : ℝ → ℂ} (h : S.Solves Δ p r) {t : ℝ}
  (ht : t ∈ Set.Icc 0 S.duration) :
  Complex.normSq (p t) + Complex.normSq (r t) = Complex.normSq (p 0) + Complex.normSq (r 0)
```

Hypotheses:

- `h : S.Solves Δ p r`
- `ht : t ∈ Set.Icc 0 S.duration`

### `PhyslibQuantumMechanics.Bragg.PulseShape.Solves.sub`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.Solves.sub {S : PhyslibQuantumMechanics.Bragg.PulseShape}
  {Δ : ℝ} {p r p' r' : ℝ → ℂ} (h : S.Solves Δ p r) (h' : S.Solves Δ p' r') :
  S.Solves Δ (fun t => p t - p' t) fun t => r t - r' t
```

Hypotheses:

- `h : S.Solves Δ p r`
- `h' : S.Solves Δ p' r'`

### `PhyslibQuantumMechanics.Bragg.PulseShape.Solves.unique`

**The start fixes the solution.**

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.Solves.unique
  {S : PhyslibQuantumMechanics.Bragg.PulseShape} {Δ : ℝ} {p r p' r' : ℝ → ℂ} (h : S.Solves Δ p r)
  (h' : S.Solves Δ p' r') (hp : p 0 = p' 0) (hr : r 0 = r' 0) {t : ℝ}
  (ht : t ∈ Set.Icc 0 S.duration) : p t = p' t ∧ r t = r' t
```

Hypotheses:

- `h : S.Solves Δ p r`
- `h' : S.Solves Δ p' r'`
- `hp : p 0 = p' 0`
- `hr : r 0 = r' 0`
- `ht : t ∈ Set.Icc 0 S.duration`

### `PhyslibQuantumMechanics.Bragg.PulseShape.exists_solves`

**There is a solution.**

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.exists_solves
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) (Δ : ℝ) : ∃ p r, p 0 = 1 ∧ r 0 = 0 ∧ S.Solves Δ p r
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.stay`

The amplitude of the atoms that stay in their momentum, up to the time `t`.

```lean
def PhyslibQuantumMechanics.Bragg.PulseShape.stay (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ t : ℝ) : ℂ
```

Definition:

```lean
noncomputable def stay (t : ℝ) : ℂ := (S.exists_solves Δ).choose t
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.move`

The amplitude of the atoms that change their momentum, up to the time `t`, for the laser phase `0`.

```lean
def PhyslibQuantumMechanics.Bragg.PulseShape.move (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ t : ℝ) : ℂ
```

Definition:

```lean
noncomputable def move (t : ℝ) : ℂ := (S.exists_solves Δ).choose_spec.choose t
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.stay_start`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.stay_start (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ : ℝ) : S.stay Δ 0 = 1
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.move_start`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.move_start (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ : ℝ) : S.move Δ 0 = 0
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.solves`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.solves (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ : ℝ) : S.Solves Δ (S.stay Δ) (S.move Δ)
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.normSq_stay_add`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.normSq_stay_add
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) (Δ : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 S.duration) :
  Complex.normSq (S.stay Δ t) + Complex.normSq (S.move Δ t) = 1
```

Hypotheses:

- `ht : t ∈ Set.Icc 0 S.duration`

### `PhyslibQuantumMechanics.Bragg.PulseShape.stay_neg`

The opposite detuning.

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.stay_neg (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 S.duration) :
  S.stay (-Δ) t = (starRingEnd ℂ) (S.stay Δ t) ∧ S.move (-Δ) t = -(starRingEnd ℂ) (S.move Δ t)
```

Hypotheses:

- `ht : t ∈ Set.Icc 0 S.duration`

## B. The pulse matrix

### `PhyslibQuantumMechanics.Bragg.PulseShape.matrix`

**The pulse up to the time `t`** as a matrix on the two momentum states, for the laser phase `φ`.

```lean
def PhyslibQuantumMechanics.Bragg.PulseShape.matrix (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ φ t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ
```

Definition:

```lean
noncomputable def matrix (φ t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![S.stay Δ t, -(ph (-φ) * conj (S.move Δ t)); ph φ * S.move Δ t, conj (S.stay Δ t)]
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.matrix_start`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.matrix_start (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ φ : ℝ) : S.matrix Δ φ 0 = 1
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.matrix_mulVec`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.matrix_mulVec
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) (Δ φ t : ℝ)
  (a : PhyslibQuantumMechanics.Rabi.State) :
  (S.matrix Δ φ t).mulVec a =
    ![S.stay Δ t * a 0 - PhyslibQuantumMechanics.Bragg.ph (-φ) * (starRingEnd ℂ) (S.move Δ t) * a 1,
      PhyslibQuantumMechanics.Bragg.ph φ * S.move Δ t * a 0 + (starRingEnd ℂ) (S.stay Δ t) * a 1]
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.matrix_mem_unitaryGroup`

**A pulse of any shape is a lossless beam splitter.**

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.matrix_mem_unitaryGroup
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) (Δ φ : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 S.duration) :
  S.matrix Δ φ t ∈ Matrix.unitaryGroup (Fin 2) ℂ
```

Hypotheses:

- `ht : t ∈ Set.Icc 0 S.duration`

### `PhyslibQuantumMechanics.Bragg.PulseShape.solves_of_hasDerivAt`

A solution in the momentum states gives one for the laser phase `0`.

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.solves_of_hasDerivAt
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) (Δ : ℝ) {ħ φ : ℝ} (hħ : ħ ≠ 0)
  {ψ : ℝ → PhyslibQuantumMechanics.Rabi.State}
  (hψ :
    ∀ t ∈ Set.Icc 0 S.duration,
      HasDerivAt ψ
        ((PhyslibQuantumMechanics.Dynamics.gen ħ
            (PhyslibQuantumMechanics.Bragg.ham ħ (S.strength t) Δ φ))
          (ψ t))
        t) :
  S.Solves Δ (fun t => ψ t 0) fun t => PhyslibQuantumMechanics.Bragg.ph (-φ) * ψ t 1
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hψ : ∀ t ∈ Set.Icc 0 S.duration, HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (PhyslibQuantumMechanics.Bragg.ham ħ (S.strength t) Δ φ)) (ψ t)) t`

### `PhyslibQuantumMechanics.Bragg.PulseShape.hasDerivAt_matrix`

**The pulse matrix solves the Schrödinger equation** for any initial state.

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.hasDerivAt_matrix
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) (Δ : ℝ) {ħ φ : ℝ} (hħ : ħ ≠ 0)
  (a : PhyslibQuantumMechanics.Rabi.State) {t : ℝ} (ht : t ∈ Set.Icc 0 S.duration) :
  HasDerivAt (fun s => (S.matrix Δ φ s).mulVec a)
    ((PhyslibQuantumMechanics.Dynamics.gen ħ
        (PhyslibQuantumMechanics.Bragg.ham ħ (S.strength t) Δ φ))
      ((S.matrix Δ φ t).mulVec a))
    t
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `ht : t ∈ Set.Icc 0 S.duration`

### `PhyslibQuantumMechanics.Bragg.PulseShape.eq_matrix_of_hasDerivAt`

**Every solution is the pulse matrix acting on the initial state.**

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.eq_matrix_of_hasDerivAt
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) (Δ : ℝ) {ħ φ : ℝ} (hħ : ħ ≠ 0)
  {ψ : ℝ → PhyslibQuantumMechanics.Rabi.State}
  (hψ :
    ∀ t ∈ Set.Icc 0 S.duration,
      HasDerivAt ψ
        ((PhyslibQuantumMechanics.Dynamics.gen ħ
            (PhyslibQuantumMechanics.Bragg.ham ħ (S.strength t) Δ φ))
          (ψ t))
        t)
  {t : ℝ} (ht : t ∈ Set.Icc 0 S.duration) : ψ t = (S.matrix Δ φ t).mulVec (ψ 0)
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hψ : ∀ t ∈ Set.Icc 0 S.duration, HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (PhyslibQuantumMechanics.Bragg.ham ħ (S.strength t) Δ φ)) (ψ t)) t`
- `ht : t ∈ Set.Icc 0 S.duration`

## C. Square pulses and resonance

### `PhyslibQuantumMechanics.Bragg.PulseShape.square`

The square pulse.

```lean
def PhyslibQuantumMechanics.Bragg.PulseShape.square {Ω T : ℝ} (hΩ : 0 ≤ Ω) (hT : 0 ≤ T) :
  PhyslibQuantumMechanics.Bragg.PulseShape
```

Definition:

```lean
def square {Ω T : ℝ} (hΩ : 0 ≤ Ω) (hT : 0 ≤ T) : PulseShape := ⟨T, fun _ => Ω, hT, continuous_const, fun _ => hΩ⟩
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.square_matrix`

**For a square pulse this is the matrix of `BraggPulse`.**

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.square_matrix (Δ : ℝ) {Ω T : ℝ} (hΩ : 0 < Ω) (hT : 0 ≤ T)
  (φ : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
  (PhyslibQuantumMechanics.Bragg.PulseShape.square ⋯ hT).matrix Δ φ t =
    PhyslibQuantumMechanics.Bragg.pulse Ω Δ φ t
```

Hypotheses:

- `hΩ : 0 < Ω`
- `hT : 0 ≤ T`
- `ht : t ∈ Set.Icc 0 T`

### `PhyslibQuantumMechanics.Bragg.PulseShape.before`

The area of the pulse up to the time `t`.

```lean
def PhyslibQuantumMechanics.Bragg.PulseShape.before (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def before (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, S.strength s
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.after`

The area that is left after the time `t`.

```lean
def PhyslibQuantumMechanics.Bragg.PulseShape.after (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def after (t : ℝ) : ℝ := ∫ s in t..S.duration, S.strength s
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.hasDerivAt_before`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.hasDerivAt_before
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) (t : ℝ) : HasDerivAt S.before (S.strength t) t
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.before_add_after`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.before_add_after
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) (t : ℝ) : S.before t + S.after t = S.area
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.hasDerivAt_after`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.hasDerivAt_after
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) (t : ℝ) : HasDerivAt S.after (-S.strength t) t
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.continuous_before`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.continuous_before
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) : Continuous S.before
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.continuous_after`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.continuous_after
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) : Continuous S.after
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.before_nonneg`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.before_nonneg
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ S.before t
```

Hypotheses:

- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Bragg.PulseShape.after_nonneg`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.after_nonneg (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  {t : ℝ} (ht : t ≤ S.duration) : 0 ≤ S.after t
```

Hypotheses:

- `ht : t ≤ S.duration`

### `PhyslibQuantumMechanics.Bragg.PulseShape.before_start`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.before_start
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) : S.before 0 = 0
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.after_end`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.after_end (S : PhyslibQuantumMechanics.Bragg.PulseShape) :
  S.after S.duration = 0
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.after_start`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.after_start
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) : S.after 0 = S.area
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.before_end`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.before_end (S : PhyslibQuantumMechanics.Bragg.PulseShape) :
  S.before S.duration = S.area
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.stay_zero`

**On resonance only the area counts.**

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.stay_zero (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  {t : ℝ} (ht : t ∈ Set.Icc 0 S.duration) :
  S.stay 0 t = ↑(Real.cos (S.before t / 2)) ∧
    S.move 0 t = -(Complex.I * ↑(Real.sin (S.before t / 2)))
```

Hypotheses:

- `ht : t ∈ Set.Icc 0 S.duration`

## D. Backwards in time

### `PhyslibQuantumMechanics.Bragg.PulseShape.IsSymmetric`

The pulse is the same forwards and backwards in time.

```lean
def PhyslibQuantumMechanics.Bragg.PulseShape.IsSymmetric
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) : Prop
```

Definition:

```lean
def IsSymmetric : Prop := ∀ t ∈ Icc 0 S.duration, S.strength (S.duration - t) = S.strength t
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.later`

The amplitude `P` of what the pulse does after the time `t`.

```lean
def PhyslibQuantumMechanics.Bragg.PulseShape.later (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ t : ℝ) : ℂ
```

Definition:

```lean
noncomputable def later (t : ℝ) : ℂ := S.stay Δ S.duration * conj (S.stay Δ t) + conj (S.move Δ S.duration) * S.move Δ t
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.laterMove`

The amplitude `R` of what the pulse does after the time `t`.

```lean
def PhyslibQuantumMechanics.Bragg.PulseShape.laterMove (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ t : ℝ) : ℂ
```

Definition:

```lean
noncomputable def laterMove (t : ℝ) : ℂ := S.move Δ S.duration * conj (S.stay Δ t) - conj (S.stay Δ S.duration) * S.move Δ t
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.later_start`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.later_start (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ : ℝ) : S.later Δ 0 = S.stay Δ S.duration
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.laterMove_start`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.laterMove_start
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) (Δ : ℝ) : S.laterMove Δ 0 = S.move Δ S.duration
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.end_mem`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.end_mem (S : PhyslibQuantumMechanics.Bragg.PulseShape) :
  S.duration ∈ Set.Icc 0 S.duration
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.later_end`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.later_end (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ : ℝ) : S.later Δ S.duration = 1
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.laterMove_end`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.laterMove_end
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) (Δ : ℝ) : S.laterMove Δ S.duration = 0
```

### `PhyslibQuantumMechanics.Bragg.PulseShape.hasDerivAt_later`

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.hasDerivAt_later
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) (Δ : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 S.duration) :
  HasDerivAt (S.later Δ)
      (Complex.I / 2 * (↑Δ * S.later Δ t - ↑(S.strength t) * (starRingEnd ℂ) (S.laterMove Δ t))) t ∧
    HasDerivAt (S.laterMove Δ)
      (Complex.I / 2 * (↑Δ * S.laterMove Δ t + ↑(S.strength t) * (starRingEnd ℂ) (S.later Δ t))) t
```

Hypotheses:

- `ht : t ∈ Set.Icc 0 S.duration`

### `PhyslibQuantumMechanics.Bragg.PulseShape.move_symm`

**A pulse that is the same forwards and backwards in time adds no phase to the atoms it moves.**

```lean
theorem PhyslibQuantumMechanics.Bragg.PulseShape.move_symm (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ : ℝ) (h : S.IsSymmetric) : (S.move Δ S.duration).re = 0
```

Hypotheses:

- `h : S.IsSymmetric`
