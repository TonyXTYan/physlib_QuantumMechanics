# Spin precession and the rotating frame

Module `PhyslibQuantumMechanics.Dynamics.SpinPrecession`, source [`PhyslibQuantumMechanics/Dynamics/SpinPrecession.lean`](../../../PhyslibQuantumMechanics/Dynamics/SpinPrecession.lean).

## Overview

A spin one half in a steady field along the unit vector `n` has `H = (ħω/2) n·σ`. More generally a
Hamiltonian `H = ħa N` with `N² = 1` evolves as `cos(at) - i N sin(at)`.

## Key results

* `evol_of_mul_self_eq_one`, `evol_of_sq` : `e^{-iKt/ħ} = cos(Wt/ħ) - (i/W) K sin(Wt/ħ)` when
  `K² = W²`.
* `hasDerivAt_arrow` : `ds/dt = ω n × s` for the arrow of every solution, any axis `n`.
* `precession_x`, `precession_y`, `precession_z` : from up along `x` in a field along `z`,
  `s = (cos ωt, sin ωt, 0)`.
* `return_amplitude`, `return_probability` : from up along `z` in a field tilted by `δ`, the
  amplitude to be found up is `cos(ωt/2) - i cos δ sin(ωt/2)` and the probability is
  `1 - sin²δ sin²(ωt/2)`.
* `full_turn`, `two_turns` : a turn by `2π` multiplies the state by `-1`, a turn by `4π` by `+1`.
* `rotating_frame`, `flip_probability` : a weak field turning at `ω` about `z` becomes the steady
  Hamiltonian of `Rabi` with detuning `ω₀ - ω`, and the exact flip probability is Rabi's formula.

## Hypotheses

Steady field and unit axis for precession. The turning field has the exact form
`(ħΩ/2) (σ₁ cos ωt + σ₂ sin ωt)`; no rotating-wave approximation is made for it. A field that
oscillates along one line is not treated.

## A. Hamiltonians whose square is a number

### `PhyslibQuantumMechanics.SpinPrecession.evol_of_mul_self_eq_one`

**Closed form.** If `N² = 1` and `H = ħa N`, then
`e^{-iHt/ħ} v = cos(at) v - i sin(at) N v`.

```lean
theorem PhyslibQuantumMechanics.SpinPrecession.evol_of_mul_self_eq_one.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {ħ : ℝ} (hħ : ħ ≠ 0) (a : ℝ)
  {N : E →L[ℂ] E} (hN : N * N = 1) (t : ℝ) (v : E) :
  (PhyslibQuantumMechanics.Dynamics.evol ħ (↑(ħ * a) • N) t) v =
    ↑(Real.cos (a * t)) • v - (Complex.I * ↑(Real.sin (a * t))) • N v
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : ħ ≠ 0`
- `hN : N * N = 1`

### `PhyslibQuantumMechanics.SpinPrecession.evol_of_sq`

If `K² = W²` with `W ≠ 0`, then `e^{-iKt/ħ} = cos(Wt/ħ) - (i/W) K sin(Wt/ħ)`.

```lean
theorem PhyslibQuantumMechanics.SpinPrecession.evol_of_sq.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E] {ħ W : ℝ} (hħ : ħ ≠ 0) (hW : W ≠ 0) {K : E →L[ℂ] E}
  (hK : K * K = ↑(W ^ 2) • 1) (t : ℝ) (v : E) :
  (PhyslibQuantumMechanics.Dynamics.evol ħ K t) v =
    ↑(Real.cos (W * t / ħ)) • v - (Complex.I / ↑W * ↑(Real.sin (W * t / ħ))) • K v
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : ħ ≠ 0`
- `hW : W ≠ 0`
- `hK : K * K = ↑(W ^ 2) • 1`

## B. A steady field

### `PhyslibQuantumMechanics.SpinPrecession.op`

A 2×2 matrix as an operator.

```lean
def PhyslibQuantumMechanics.SpinPrecession.op (A : Matrix (Fin 2) (Fin 2) ℂ) :
  PhyslibQuantumMechanics.SpinHalf.State →L[ℂ] PhyslibQuantumMechanics.SpinHalf.State
```

Definition:

```lean
noncomputable def op (A : Matrix (Fin 2) (Fin 2) ℂ) : State →L[ℂ] State :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' A)
```

### `PhyslibQuantumMechanics.SpinPrecession.op_apply`

```lean
theorem PhyslibQuantumMechanics.SpinPrecession.op_apply (A : Matrix (Fin 2) (Fin 2) ℂ)
  (v : PhyslibQuantumMechanics.SpinHalf.State) :
  (PhyslibQuantumMechanics.SpinPrecession.op A) v = A.mulVec v
```

### `PhyslibQuantumMechanics.SpinPrecession.fieldHam`

`H = (ħω/2) (x σ₁ + y σ₂ + z σ₃)`.

```lean
def PhyslibQuantumMechanics.SpinPrecession.fieldHam (ħ ω x y z : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.State →L[ℂ] PhyslibQuantumMechanics.SpinHalf.State
```

Definition:

```lean
noncomputable def fieldHam (ħ ω x y z : ℝ) : State →L[ℂ] State :=
  ((ħ * (ω / 2) : ℝ) : ℂ) • op (axisMatrix x y z)
```

### `PhyslibQuantumMechanics.SpinPrecession.evol_fieldHam`

Evolution in a steady field along a unit vector.

```lean
theorem PhyslibQuantumMechanics.SpinPrecession.evol_fieldHam {ħ : ℝ} (hħ : ħ ≠ 0) (ω : ℝ) {x y z : ℝ}
  (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1) (t : ℝ) (v : PhyslibQuantumMechanics.SpinHalf.State) :
  (PhyslibQuantumMechanics.Dynamics.evol ħ
        (PhyslibQuantumMechanics.SpinPrecession.fieldHam ħ ω x y z) t)
      v =
    ↑(Real.cos (ω * t / 2)) • v -
      (Complex.I * ↑(Real.sin (ω * t / 2))) •
        (PhyslibQuantumMechanics.SpinHalf.axisMatrix x y z).mulVec v
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hn : x ^ 2 + y ^ 2 + z ^ 2 = 1`

### `PhyslibQuantumMechanics.SpinPrecession.full_turn`

**A full turn** (`ωt = 2π`) multiplies every spin state by `-1`.

```lean
theorem PhyslibQuantumMechanics.SpinPrecession.full_turn {ħ : ℝ} (hħ : ħ ≠ 0) {ω x y z t : ℝ}
  (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1) (ht : ω * t = 2 * Real.pi)
  (v : PhyslibQuantumMechanics.SpinHalf.State) :
  (PhyslibQuantumMechanics.Dynamics.evol ħ
        (PhyslibQuantumMechanics.SpinPrecession.fieldHam ħ ω x y z) t)
      v =
    -v
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hn : x ^ 2 + y ^ 2 + z ^ 2 = 1`
- `ht : ω * t = 2 * Real.pi`

### `PhyslibQuantumMechanics.SpinPrecession.two_turns`

**Two turns** (`ωt = 4π`) restore the state.

```lean
theorem PhyslibQuantumMechanics.SpinPrecession.two_turns {ħ : ℝ} (hħ : ħ ≠ 0) {ω x y z t : ℝ}
  (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1) (ht : ω * t = 4 * Real.pi)
  (v : PhyslibQuantumMechanics.SpinHalf.State) :
  (PhyslibQuantumMechanics.Dynamics.evol ħ
        (PhyslibQuantumMechanics.SpinPrecession.fieldHam ħ ω x y z) t)
      v =
    v
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hn : x ^ 2 + y ^ 2 + z ^ 2 = 1`
- `ht : ω * t = 4 * Real.pi`

### `PhyslibQuantumMechanics.SpinPrecession.evol_up_x`

Up along `x` in a field along `z`: `ψ(t) = (e^{-iωt/2}, e^{iωt/2})/√2`, written with cosines
and sines.

```lean
theorem PhyslibQuantumMechanics.SpinPrecession.evol_up_x {ħ : ℝ} (hħ : ħ ≠ 0) (ω t : ℝ) :
  (PhyslibQuantumMechanics.Dynamics.evol ħ
        (PhyslibQuantumMechanics.SpinPrecession.fieldHam ħ ω 0 0 1) t)
      (PhyslibQuantumMechanics.SpinHalf.up (Real.pi / 2) 0) =
    ![↑(√2 / 2) * (↑(Real.cos (ω * t / 2)) - Complex.I * ↑(Real.sin (ω * t / 2))),
      ↑(√2 / 2) * (↑(Real.cos (ω * t / 2)) + Complex.I * ↑(Real.sin (ω * t / 2)))]
```

Hypotheses:

- `hħ : ħ ≠ 0`

### `PhyslibQuantumMechanics.SpinPrecession.sqrt_two_half_sq`

```lean
theorem PhyslibQuantumMechanics.SpinPrecession.sqrt_two_half_sq : √2 / 2 * (√2 / 2) = 1 / 2
```

### `PhyslibQuantumMechanics.SpinPrecession.precession_x`

`sₓ = cos ωt`.

```lean
theorem PhyslibQuantumMechanics.SpinPrecession.precession_x {ħ : ℝ} (hħ : ħ ≠ 0) (ω t : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.sx
      ((PhyslibQuantumMechanics.Dynamics.evol ħ
          (PhyslibQuantumMechanics.SpinPrecession.fieldHam ħ ω 0 0 1) t)
        (PhyslibQuantumMechanics.SpinHalf.up (Real.pi / 2) 0)) =
    Real.cos (ω * t)
```

Hypotheses:

- `hħ : ħ ≠ 0`

### `PhyslibQuantumMechanics.SpinPrecession.precession_y`

`s_y = sin ωt`.

```lean
theorem PhyslibQuantumMechanics.SpinPrecession.precession_y {ħ : ℝ} (hħ : ħ ≠ 0) (ω t : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.sy
      ((PhyslibQuantumMechanics.Dynamics.evol ħ
          (PhyslibQuantumMechanics.SpinPrecession.fieldHam ħ ω 0 0 1) t)
        (PhyslibQuantumMechanics.SpinHalf.up (Real.pi / 2) 0)) =
    Real.sin (ω * t)
```

Hypotheses:

- `hħ : ħ ≠ 0`

### `PhyslibQuantumMechanics.SpinPrecession.precession_z`

`s_z = 0`.

```lean
theorem PhyslibQuantumMechanics.SpinPrecession.precession_z {ħ : ℝ} (hħ : ħ ≠ 0) (ω t : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.sz
      ((PhyslibQuantumMechanics.Dynamics.evol ħ
          (PhyslibQuantumMechanics.SpinPrecession.fieldHam ħ ω 0 0 1) t)
        (PhyslibQuantumMechanics.SpinHalf.up (Real.pi / 2) 0)) =
    0
```

Hypotheses:

- `hħ : ħ ≠ 0`

### `PhyslibQuantumMechanics.SpinPrecession.hasDerivAt_arrow`

**The arrow turns about the field.** For every solution of `iħψ' = Hψ` with
`H = (ħω/2) n·σ`, `ds/dt = ω n × s`.

```lean
theorem PhyslibQuantumMechanics.SpinPrecession.hasDerivAt_arrow {ħ : ℝ} (hħ : ħ ≠ 0) (ω x y z : ℝ)
  {ψ : ℝ → PhyslibQuantumMechanics.SpinHalf.State}
  (hψ :
    ∀ (t : ℝ),
      HasDerivAt ψ
        ((PhyslibQuantumMechanics.Dynamics.gen ħ
            (PhyslibQuantumMechanics.SpinPrecession.fieldHam ħ ω x y z))
          (ψ t))
        t)
  (t : ℝ) :
  HasDerivAt (fun t => PhyslibQuantumMechanics.SpinHalf.sx (ψ t))
      (ω *
        (y * PhyslibQuantumMechanics.SpinHalf.sz (ψ t) -
          z * PhyslibQuantumMechanics.SpinHalf.sy (ψ t)))
      t ∧
    HasDerivAt (fun t => PhyslibQuantumMechanics.SpinHalf.sy (ψ t))
        (ω *
          (z * PhyslibQuantumMechanics.SpinHalf.sx (ψ t) -
            x * PhyslibQuantumMechanics.SpinHalf.sz (ψ t)))
        t ∧
      HasDerivAt (fun t => PhyslibQuantumMechanics.SpinHalf.sz (ψ t))
        (ω *
          (x * PhyslibQuantumMechanics.SpinHalf.sy (ψ t) -
            y * PhyslibQuantumMechanics.SpinHalf.sx (ψ t)))
        t
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hψ : ∀ (t : ℝ), HasDerivAt ψ ((PhyslibQuantumMechanics.Dynamics.gen ħ (PhyslibQuantumMechanics.SpinPrecession.fieldHam ħ ω x y z)) (ψ t)) t`

## C. A tilted field

### `PhyslibQuantumMechanics.SpinPrecession.tiltedHam`

`H = (ħω/2) n·σ` with `n` tilted by `δ` from `z` in the direction `φ`.

```lean
def PhyslibQuantumMechanics.SpinPrecession.tiltedHam (ħ ω «δ» φ : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.State →L[ℂ] PhyslibQuantumMechanics.SpinHalf.State
```

Definition:

```lean
noncomputable def tiltedHam (ħ ω δ φ : ℝ) : State →L[ℂ] State :=
  fieldHam ħ ω (Real.sin δ * Real.cos φ) (Real.sin δ * Real.sin φ) (Real.cos δ)
```

### `PhyslibQuantumMechanics.SpinPrecession.tilted_unit`

```lean
theorem PhyslibQuantumMechanics.SpinPrecession.tilted_unit («δ» φ : ℝ) :
  (Real.sin «δ» * Real.cos φ) ^ 2 + (Real.sin «δ» * Real.sin φ) ^ 2 + Real.cos «δ» ^ 2 = 1
```

### `PhyslibQuantumMechanics.SpinPrecession.energy_weights`

**Energy weights in a tilted field.** From up along `z` the energies `±ħω/2` have
probabilities `cos²(δ/2)` and `sin²(δ/2)`.

```lean
theorem PhyslibQuantumMechanics.SpinPrecession.energy_weights (ħ ω «δ» φ : ℝ) :
  (PhyslibQuantumMechanics.SpinPrecession.tiltedHam ħ ω «δ» φ)
        (PhyslibQuantumMechanics.SpinHalf.up «δ» φ) =
      ↑(ħ * (ω / 2)) • PhyslibQuantumMechanics.SpinHalf.up «δ» φ ∧
    (PhyslibQuantumMechanics.SpinPrecession.tiltedHam ħ ω «δ» φ)
          (PhyslibQuantumMechanics.SpinHalf.down «δ» φ) =
        ↑(-(ħ * (ω / 2))) • PhyslibQuantumMechanics.SpinHalf.down «δ» φ ∧
      PhyslibQuantumMechanics.SpinHalf.prob (PhyslibQuantumMechanics.SpinHalf.up «δ» φ) ![1, 0] =
          Real.cos («δ» / 2) ^ 2 ∧
        PhyslibQuantumMechanics.SpinHalf.prob (PhyslibQuantumMechanics.SpinHalf.down «δ» φ)
            ![1, 0] =
          Real.sin («δ» / 2) ^ 2
```

### `PhyslibQuantumMechanics.SpinPrecession.mean_energy_tilted`

`⟨H⟩ = (ħω/2) cos δ` in the state up along `z`.

```lean
theorem PhyslibQuantumMechanics.SpinPrecession.mean_energy_tilted (ħ ω «δ» φ : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.amp ![1, 0]
      ((PhyslibQuantumMechanics.SpinPrecession.tiltedHam ħ ω «δ» φ) ![1, 0]) =
    ↑(ħ * ω / 2 * Real.cos «δ»)
```

### `PhyslibQuantumMechanics.SpinPrecession.spread_energy_tilted`

`(ΔE)² = ((ħω/2) sin δ)²`: the squared length of `(H - ⟨H⟩)ψ` for up along `z`.

```lean
theorem PhyslibQuantumMechanics.SpinPrecession.spread_energy_tilted (ħ ω «δ» φ : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.nsq
      ((PhyslibQuantumMechanics.SpinPrecession.tiltedHam ħ ω «δ» φ) ![1, 0] -
        ↑(ħ * ω / 2 * Real.cos «δ») • ![1, 0]) =
    (ħ * ω / 2 * Real.sin «δ») ^ 2
```

### `PhyslibQuantumMechanics.SpinPrecession.return_amplitude`

**Overlap with the initial state** for up along `z` in a field tilted by `δ`:
`cos(ωt/2) - i cos δ sin(ωt/2)`.

```lean
theorem PhyslibQuantumMechanics.SpinPrecession.return_amplitude {ħ : ℝ} (hħ : ħ ≠ 0) (ω «δ» φ t : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.amp ![1, 0]
      ((PhyslibQuantumMechanics.Dynamics.evol ħ
          (PhyslibQuantumMechanics.SpinPrecession.tiltedHam ħ ω «δ» φ) t)
        ![1, 0]) =
    ↑(Real.cos (ω * t / 2)) - Complex.I * ↑(Real.cos «δ») * ↑(Real.sin (ω * t / 2))
```

Hypotheses:

- `hħ : ħ ≠ 0`

### `PhyslibQuantumMechanics.SpinPrecession.return_probability`

**Return probability** `1 - sin²δ sin²(ωt/2)`.

```lean
theorem PhyslibQuantumMechanics.SpinPrecession.return_probability {ħ : ℝ} (hħ : ħ ≠ 0) (ω «δ» φ t : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.prob ![1, 0]
      ((PhyslibQuantumMechanics.Dynamics.evol ħ
          (PhyslibQuantumMechanics.SpinPrecession.tiltedHam ħ ω «δ» φ) t)
        ![1, 0]) =
    1 - Real.sin «δ» ^ 2 * Real.sin (ω * t / 2) ^ 2
```

Hypotheses:

- `hħ : ħ ≠ 0`

### `PhyslibQuantumMechanics.SpinPrecession.return_probability_sixty`

A field tilted by 60 degrees: `P = 1 - (3/4) sin²(ωt/2)`.

```lean
theorem PhyslibQuantumMechanics.SpinPrecession.return_probability_sixty {ħ : ℝ} (hħ : ħ ≠ 0) (ω φ t : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.prob ![1, 0]
      ((PhyslibQuantumMechanics.Dynamics.evol ħ
          (PhyslibQuantumMechanics.SpinPrecession.tiltedHam ħ ω (Real.pi / 3) φ) t)
        ![1, 0]) =
    1 - 3 / 4 * Real.sin (ω * t / 2) ^ 2
```

Hypotheses:

- `hħ : ħ ≠ 0`

## D. Two levels with a coupling

### `PhyslibQuantumMechanics.SpinPrecession.example_three_six`

`ε ((3, 6), (6, -2))` from the first state: the second has probability
`(144/169) sin²(13εt/2ħ)`. The solution is written for `H - ε/2`, which differs from `H` by a
common phase.

```lean
theorem PhyslibQuantumMechanics.SpinPrecession.example_three_six {ħ ε : ℝ} (hħ : ħ ≠ 0) (hε : ε ≠ 0)
  (t : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.prob ![0, 1]
      ((PhyslibQuantumMechanics.Dynamics.evol ħ
          (PhyslibQuantumMechanics.SpinPrecession.op
            (PhyslibQuantumMechanics.SpinHalf.axisMatrix (6 * ε) 0 (5 / 2 * ε)))
          t)
        ![1, 0]) =
    144 / 169 * Real.sin (13 / 2 * ε * t / ħ) ^ 2
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hε : ε ≠ 0`

### `PhyslibQuantumMechanics.SpinPrecession.example_three_one`

`H = ħω diag(3, 1)` from `(1, -i)/√2`: the results `±q` of `Q = q σ₁`, with states
`(1, ±1)/√2`, have probabilities `(1 ± sin 2ωt)/2`. The two amplitudes carry the phases of the
energies `3ħω` and `ħω`.

```lean
theorem PhyslibQuantumMechanics.SpinPrecession.example_three_one (ω t : ℝ) :
  Complex.normSq
        (↑(√2 / 2) * (↑(√2 / 2) * Complex.exp (↑(-(3 * ω * t)) * Complex.I)) +
          ↑(√2 / 2) * (-Complex.I * ↑(√2 / 2) * Complex.exp (↑(-(ω * t)) * Complex.I))) =
      (1 + Real.sin (2 * ω * t)) / 2 ∧
    Complex.normSq
        (↑(√2 / 2) * (↑(√2 / 2) * Complex.exp (↑(-(3 * ω * t)) * Complex.I)) -
          ↑(√2 / 2) * (-Complex.I * ↑(√2 / 2) * Complex.exp (↑(-(ω * t)) * Complex.I))) =
      (1 - Real.sin (2 * ω * t)) / 2
```

## E. The rotating frame

### `PhyslibQuantumMechanics.SpinPrecession.turningHam`

`H(t) = (ħ/2) (ω₀ σ₃ + Ω (σ₁ cos ωt + σ₂ sin ωt))` applied to a state.

```lean
def PhyslibQuantumMechanics.SpinPrecession.turningHam (ħ ω₀ Ω ω t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ
```

Definition:

```lean
noncomputable def turningHam (ħ ω₀ Ω ω t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((ħ / 2 : ℝ) : ℂ) • axisMatrix (Ω * Real.cos (ω * t)) (Ω * Real.sin (ω * t)) ω₀
```

### `PhyslibQuantumMechanics.SpinPrecession.toFrame`

The state seen from the frame turning at `ω` about `z`.

```lean
def PhyslibQuantumMechanics.SpinPrecession.toFrame (ω t : ℝ)
  (ψ : PhyslibQuantumMechanics.SpinHalf.State) : PhyslibQuantumMechanics.SpinHalf.State
```

Definition:

```lean
noncomputable def toFrame (ω t : ℝ) (ψ : State) : State :=
  ![exp ((ω * t / 2 : ℝ) * I) * ψ 0, exp ((-(ω * t / 2) : ℝ) * I) * ψ 1]
```

### `PhyslibQuantumMechanics.SpinPrecession.rotating_frame`

**The rotating frame.** If `iħψ' = H(t)ψ` with the turning field, then the state in the frame
turning with the field obeys the steady equation of `Rabi` with detuning `Δ = ω₀ - ω`.

```lean
theorem PhyslibQuantumMechanics.SpinPrecession.rotating_frame {ħ : ℝ} (hħ : ħ ≠ 0) (ω₀ Ω ω : ℝ)
  {ψ : ℝ → PhyslibQuantumMechanics.SpinHalf.State}
  (hψ :
    ∀ (t : ℝ),
      HasDerivAt ψ
        (-(Complex.I / ↑ħ) •
          (PhyslibQuantumMechanics.SpinPrecession.turningHam ħ ω₀ Ω ω t).mulVec (ψ t))
        t)
  (t : ℝ) :
  HasDerivAt (fun t => PhyslibQuantumMechanics.SpinPrecession.toFrame ω t (ψ t))
    ((PhyslibQuantumMechanics.Dynamics.gen ħ (PhyslibQuantumMechanics.Rabi.ham ħ Ω (ω₀ - ω)))
      (PhyslibQuantumMechanics.SpinPrecession.toFrame ω t (ψ t)))
    t
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hψ : ∀ (t : ℝ), HasDerivAt ψ (-(Complex.I / ↑ħ) • (PhyslibQuantumMechanics.SpinPrecession.turningHam ħ ω₀ Ω ω t).mulVec (ψ t)) t`

### `PhyslibQuantumMechanics.SpinPrecession.flip_probability`

**Spin flip in a turning field.** From up along `z`, every solution has
`P(down) = Ω²/(Ω² + (ω₀-ω)²) sin²(Wt/2)` with `W = √(Ω² + (ω₀-ω)²)`.

```lean
theorem PhyslibQuantumMechanics.SpinPrecession.flip_probability {ħ ω₀ Ω ω : ℝ} (hħ : ħ ≠ 0)
  (hW : Ω ^ 2 + (ω₀ - ω) ^ 2 ≠ 0) {ψ : ℝ → PhyslibQuantumMechanics.SpinHalf.State}
  (hψ :
    ∀ (t : ℝ),
      HasDerivAt ψ
        (-(Complex.I / ↑ħ) •
          (PhyslibQuantumMechanics.SpinPrecession.turningHam ħ ω₀ Ω ω t).mulVec (ψ t))
        t)
  (h0 : ψ 0 = ![1, 0]) (t : ℝ) :
  Complex.normSq (ψ t 1) =
    Ω ^ 2 / (Ω ^ 2 + (ω₀ - ω) ^ 2) *
      Real.sin (PhyslibQuantumMechanics.Rabi.rabiFreq Ω (ω₀ - ω) * t / 2) ^ 2
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hW : Ω ^ 2 + (ω₀ - ω) ^ 2 ≠ 0`
- `hψ : ∀ (t : ℝ), HasDerivAt ψ (-(Complex.I / ↑ħ) • (PhyslibQuantumMechanics.SpinPrecession.turningHam ħ ω₀ Ω ω t).mulVec (ψ t)) t`
- `h0 : ψ 0 = ![1, 0]`

### `PhyslibQuantumMechanics.SpinPrecession.flip_resonant`

On resonance (`ω = ω₀`) the spin flips completely, at `|Ω|t = π`.

```lean
theorem PhyslibQuantumMechanics.SpinPrecession.flip_resonant {ħ ω₀ Ω : ℝ} (hħ : ħ ≠ 0) (hΩ : Ω ≠ 0)
  {ψ : ℝ → PhyslibQuantumMechanics.SpinHalf.State}
  (hψ :
    ∀ (t : ℝ),
      HasDerivAt ψ
        (-(Complex.I / ↑ħ) •
          (PhyslibQuantumMechanics.SpinPrecession.turningHam ħ ω₀ Ω ω₀ t).mulVec (ψ t))
        t)
  (h0 : ψ 0 = ![1, 0]) (t : ℝ) : Complex.normSq (ψ t 1) = Real.sin (|Ω| * t / 2) ^ 2
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hΩ : Ω ≠ 0`
- `hψ : ∀ (t : ℝ), HasDerivAt ψ (-(Complex.I / ↑ħ) • (PhyslibQuantumMechanics.SpinPrecession.turningHam ħ ω₀ Ω ω₀ t).mulVec (ψ t)) t`
- `h0 : ψ 0 = ![1, 0]`
