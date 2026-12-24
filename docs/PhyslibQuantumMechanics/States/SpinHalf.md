# Spin one half: measurement along any axis

Module `PhyslibQuantumMechanics.States.SpinHalf`, source [`PhyslibQuantumMechanics/States/SpinHalf.lean`](../../../PhyslibQuantumMechanics/States/SpinHalf.lean).

## Overview

A spin state is a column `ψ = (a, b)` of amplitudes for up and down along `z`. The spin component
along the unit vector `n = (sin θ cos φ, sin θ sin φ, cos θ)` is `(ħ/2) n·σ`, and results are given
here in units of `ħ/2`.

## Key results

* `axisMatrix_eq_pauli` : `x σ₁ + y σ₂ + z σ₃` in terms of Physlib's Pauli matrices.
* `axisMatrix_mulVec_up`, `axisMatrix_mulVec_down` : the eigenvectors of `n·σ` are
  `(cos(θ/2), e^{iφ} sin(θ/2))` and `(sin(θ/2), -e^{iφ} cos(θ/2))`, with eigenvalues `±1`.
* `amp_axisMatrix` : `⟨n·σ⟩ = n·s` with the arrow `s = (2Re(a*b), 2Im(a*b), |a|² - |b|²)`.
* `prob_up`, `prob_down` : `P(±n) = (|ψ|² ± n·s)/2`.
* `arrow_length`, `exists_certain_axis` : the arrow of a pure state has length one, and there is
  always one axis along which the result is certain.
* `prob_after_z_test`, `prob_with_records` : an ignored test along `z` removes the cross term, and
  records `A`, `B` of the two ways multiply it by `⟨A, B⟩`.
* `up_add_two_pi` : turning the axis by 360 degrees changes the sign of the column.

### `PhyslibQuantumMechanics.SpinHalf.State`

Amplitudes for up and down along `z`.

```lean
abbrev PhyslibQuantumMechanics.SpinHalf.State : Type
```

Definition:

```lean
abbrev State := Fin 2 → ℂ
```

### `PhyslibQuantumMechanics.SpinHalf.amp`

The amplitude `⟨u, v⟩`, conjugate-linear in `u`.

```lean
def PhyslibQuantumMechanics.SpinHalf.amp (u v : PhyslibQuantumMechanics.SpinHalf.State) : ℂ
```

Definition:

```lean
noncomputable def amp (u v : State) : ℂ := conj (u 0) * v 0 + conj (u 1) * v 1
```

### `PhyslibQuantumMechanics.SpinHalf.amp_eq_dotProduct`

```lean
theorem PhyslibQuantumMechanics.SpinHalf.amp_eq_dotProduct (u v : PhyslibQuantumMechanics.SpinHalf.State) :
  PhyslibQuantumMechanics.SpinHalf.amp u v = star u ⬝ᵥ v
```

### `PhyslibQuantumMechanics.SpinHalf.prob`

The probability `|⟨u, v⟩|²`.

```lean
def PhyslibQuantumMechanics.SpinHalf.prob (u v : PhyslibQuantumMechanics.SpinHalf.State) : ℝ
```

Definition:

```lean
noncomputable def prob (u v : State) : ℝ := normSq (amp u v)
```

### `PhyslibQuantumMechanics.SpinHalf.nsq`

The squared norm `|a|² + |b|²`.

```lean
def PhyslibQuantumMechanics.SpinHalf.nsq (ψ : PhyslibQuantumMechanics.SpinHalf.State) : ℝ
```

Definition:

```lean
noncomputable def nsq (ψ : State) : ℝ := normSq (ψ 0) + normSq (ψ 1)
```

### `PhyslibQuantumMechanics.SpinHalf.sx`

The components of the arrow (Bloch vector) of a state.

```lean
def PhyslibQuantumMechanics.SpinHalf.sx (ψ : PhyslibQuantumMechanics.SpinHalf.State) : ℝ
```

Definition:

```lean
noncomputable def sx (ψ : State) : ℝ := 2 * (conj (ψ 0) * ψ 1).re
```

### `PhyslibQuantumMechanics.SpinHalf.sy`

The `y` component of the arrow.

```lean
def PhyslibQuantumMechanics.SpinHalf.sy (ψ : PhyslibQuantumMechanics.SpinHalf.State) : ℝ
```

Definition:

```lean
noncomputable def sy (ψ : State) : ℝ := 2 * (conj (ψ 0) * ψ 1).im
```

### `PhyslibQuantumMechanics.SpinHalf.sz`

The `z` component of the arrow.

```lean
def PhyslibQuantumMechanics.SpinHalf.sz (ψ : PhyslibQuantumMechanics.SpinHalf.State) : ℝ
```

Definition:

```lean
noncomputable def sz (ψ : State) : ℝ := normSq (ψ 0) - normSq (ψ 1)
```

## A. The matrix `x σ₁ + y σ₂ + z σ₃`

### `PhyslibQuantumMechanics.SpinHalf.axisMatrix`

The matrix `x σ₁ + y σ₂ + z σ₃`.

```lean
def PhyslibQuantumMechanics.SpinHalf.axisMatrix (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ
```

Definition:

```lean
noncomputable def axisMatrix (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(z : ℂ), x - I * y; x + I * y, -z]
```

### `PhyslibQuantumMechanics.SpinHalf.axisMatrix_eq_pauli`

`axisMatrix` is the combination of Physlib's Pauli matrices.

```lean
theorem PhyslibQuantumMechanics.SpinHalf.axisMatrix_eq_pauli (x y z : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.axisMatrix x y z =
    ↑x • PauliMatrix.pauliMatrix (Sum.inr 0) + ↑y • PauliMatrix.pauliMatrix (Sum.inr 1) +
      ↑z • PauliMatrix.pauliMatrix (Sum.inr 2)
```

### `PhyslibQuantumMechanics.SpinHalf.axisMatrix_mulVec`

```lean
theorem PhyslibQuantumMechanics.SpinHalf.axisMatrix_mulVec (x y z : ℝ)
  (ψ : PhyslibQuantumMechanics.SpinHalf.State) :
  (PhyslibQuantumMechanics.SpinHalf.axisMatrix x y z).mulVec ψ =
    ![↑z * ψ 0 + (↑x - Complex.I * ↑y) * ψ 1, (↑x + Complex.I * ↑y) * ψ 0 - ↑z * ψ 1]
```

### `PhyslibQuantumMechanics.SpinHalf.axisMatrix_isHermitian`

```lean
theorem PhyslibQuantumMechanics.SpinHalf.axisMatrix_isHermitian (x y z : ℝ) :
  (PhyslibQuantumMechanics.SpinHalf.axisMatrix x y z).IsHermitian
```

### `PhyslibQuantumMechanics.SpinHalf.axisMatrix_mul_self`

`(d·σ)² = |d|²`.

```lean
theorem PhyslibQuantumMechanics.SpinHalf.axisMatrix_mul_self (x y z : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.axisMatrix x y z *
      PhyslibQuantumMechanics.SpinHalf.axisMatrix x y z =
    ↑(x ^ 2 + y ^ 2 + z ^ 2) • 1
```

### `PhyslibQuantumMechanics.SpinHalf.amp_axisMatrix`

**Mean spin.** `⟨ψ, (x σ₁ + y σ₂ + z σ₃) ψ⟩ = x sₓ + y s_y + z s_z`.

```lean
theorem PhyslibQuantumMechanics.SpinHalf.amp_axisMatrix (x y z : ℝ)
  (ψ : PhyslibQuantumMechanics.SpinHalf.State) :
  PhyslibQuantumMechanics.SpinHalf.amp ψ
      ((PhyslibQuantumMechanics.SpinHalf.axisMatrix x y z).mulVec ψ) =
    ↑(x * PhyslibQuantumMechanics.SpinHalf.sx ψ + y * PhyslibQuantumMechanics.SpinHalf.sy ψ +
        z * PhyslibQuantumMechanics.SpinHalf.sz ψ)
```

### `PhyslibQuantumMechanics.SpinHalf.arrow_length`

**The arrow has length `|ψ|²`**, so length one for a normalised pure state.

```lean
theorem PhyslibQuantumMechanics.SpinHalf.arrow_length (ψ : PhyslibQuantumMechanics.SpinHalf.State) :
  PhyslibQuantumMechanics.SpinHalf.sx ψ ^ 2 + PhyslibQuantumMechanics.SpinHalf.sy ψ ^ 2 +
      PhyslibQuantumMechanics.SpinHalf.sz ψ ^ 2 =
    PhyslibQuantumMechanics.SpinHalf.nsq ψ ^ 2
```

## B. Eigenvectors along any axis

### `PhyslibQuantumMechanics.SpinHalf.up`

Up along the axis with polar angles `θ`, `φ`.

```lean
def PhyslibQuantumMechanics.SpinHalf.up (θ φ : ℝ) : PhyslibQuantumMechanics.SpinHalf.State
```

Definition:

```lean
noncomputable def up (θ φ : ℝ) : State :=
  ![(Real.cos (θ / 2) : ℂ), exp (φ * I) * (Real.sin (θ / 2) : ℂ)]
```

### `PhyslibQuantumMechanics.SpinHalf.down`

Down along the axis with polar angles `θ`, `φ`.

```lean
def PhyslibQuantumMechanics.SpinHalf.down (θ φ : ℝ) : PhyslibQuantumMechanics.SpinHalf.State
```

Definition:

```lean
noncomputable def down (θ φ : ℝ) : State :=
  ![(Real.sin (θ / 2) : ℂ), -(exp (φ * I) * (Real.cos (θ / 2) : ℂ))]
```

### `PhyslibQuantumMechanics.SpinHalf.spinAlong`

The spin matrix along the axis `(θ, φ)`.

```lean
def PhyslibQuantumMechanics.SpinHalf.spinAlong (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ
```

Definition:

```lean
noncomputable def spinAlong (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  axisMatrix (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) (Real.cos θ)
```

### `PhyslibQuantumMechanics.SpinHalf.exp_phase`

```lean
theorem PhyslibQuantumMechanics.SpinHalf.exp_phase (φ : ℝ) :
  Complex.exp (↑φ * Complex.I) = ↑(Real.cos φ) + ↑(Real.sin φ) * Complex.I
```

### `PhyslibQuantumMechanics.SpinHalf.cos_eq_half`

```lean
theorem PhyslibQuantumMechanics.SpinHalf.cos_eq_half (θ : ℝ) :
  Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2
```

### `PhyslibQuantumMechanics.SpinHalf.sin_eq_half`

```lean
theorem PhyslibQuantumMechanics.SpinHalf.sin_eq_half (θ : ℝ) :
  Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2)
```

### `PhyslibQuantumMechanics.SpinHalf.axisMatrix_mulVec_up`

`n·σ` has eigenvalue `+1` on `up`.

```lean
theorem PhyslibQuantumMechanics.SpinHalf.axisMatrix_mulVec_up (θ φ : ℝ) :
  (PhyslibQuantumMechanics.SpinHalf.spinAlong θ φ).mulVec
      (PhyslibQuantumMechanics.SpinHalf.up θ φ) =
    PhyslibQuantumMechanics.SpinHalf.up θ φ
```

### `PhyslibQuantumMechanics.SpinHalf.axisMatrix_mulVec_down`

`n·σ` has eigenvalue `-1` on `down`.

```lean
theorem PhyslibQuantumMechanics.SpinHalf.axisMatrix_mulVec_down (θ φ : ℝ) :
  (PhyslibQuantumMechanics.SpinHalf.spinAlong θ φ).mulVec
      (PhyslibQuantumMechanics.SpinHalf.down θ φ) =
    -PhyslibQuantumMechanics.SpinHalf.down θ φ
```

### `PhyslibQuantumMechanics.SpinHalf.nsq_up`

```lean
theorem PhyslibQuantumMechanics.SpinHalf.nsq_up (θ φ : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.nsq (PhyslibQuantumMechanics.SpinHalf.up θ φ) = 1
```

### `PhyslibQuantumMechanics.SpinHalf.nsq_down`

```lean
theorem PhyslibQuantumMechanics.SpinHalf.nsq_down (θ φ : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.nsq (PhyslibQuantumMechanics.SpinHalf.down θ φ) = 1
```

### `PhyslibQuantumMechanics.SpinHalf.prob_self`

```lean
theorem PhyslibQuantumMechanics.SpinHalf.prob_self (ψ : PhyslibQuantumMechanics.SpinHalf.State) :
  PhyslibQuantumMechanics.SpinHalf.prob ψ ψ = PhyslibQuantumMechanics.SpinHalf.nsq ψ ^ 2
```

### `PhyslibQuantumMechanics.SpinHalf.amp_up_down`

Up and down along one axis exclude each other.

```lean
theorem PhyslibQuantumMechanics.SpinHalf.amp_up_down (θ φ : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.amp (PhyslibQuantumMechanics.SpinHalf.up θ φ)
      (PhyslibQuantumMechanics.SpinHalf.down θ φ) =
    0
```

### `PhyslibQuantumMechanics.SpinHalf.prob_up`

**Probability of up along any axis**, `P(+n) = (|ψ|² + n·s)/2`.

```lean
theorem PhyslibQuantumMechanics.SpinHalf.prob_up (θ φ : ℝ) (ψ : PhyslibQuantumMechanics.SpinHalf.State) :
  PhyslibQuantumMechanics.SpinHalf.prob (PhyslibQuantumMechanics.SpinHalf.up θ φ) ψ =
    (PhyslibQuantumMechanics.SpinHalf.nsq ψ +
        (Real.sin θ * Real.cos φ * PhyslibQuantumMechanics.SpinHalf.sx ψ +
            Real.sin θ * Real.sin φ * PhyslibQuantumMechanics.SpinHalf.sy ψ +
          Real.cos θ * PhyslibQuantumMechanics.SpinHalf.sz ψ)) /
      2
```

### `PhyslibQuantumMechanics.SpinHalf.prob_down`

**Probability of down along any axis**, `P(-n) = (|ψ|² - n·s)/2`.

```lean
theorem PhyslibQuantumMechanics.SpinHalf.prob_down (θ φ : ℝ) (ψ : PhyslibQuantumMechanics.SpinHalf.State) :
  PhyslibQuantumMechanics.SpinHalf.prob (PhyslibQuantumMechanics.SpinHalf.down θ φ) ψ =
    (PhyslibQuantumMechanics.SpinHalf.nsq ψ -
        (Real.sin θ * Real.cos φ * PhyslibQuantumMechanics.SpinHalf.sx ψ +
            Real.sin θ * Real.sin φ * PhyslibQuantumMechanics.SpinHalf.sy ψ +
          Real.cos θ * PhyslibQuantumMechanics.SpinHalf.sz ψ)) /
      2
```

### `PhyslibQuantumMechanics.SpinHalf.prob_up_add_down`

The two results along an axis exhaust all cases.

```lean
theorem PhyslibQuantumMechanics.SpinHalf.prob_up_add_down (θ φ : ℝ)
  (ψ : PhyslibQuantumMechanics.SpinHalf.State) :
  PhyslibQuantumMechanics.SpinHalf.prob (PhyslibQuantumMechanics.SpinHalf.up θ φ) ψ +
      PhyslibQuantumMechanics.SpinHalf.prob (PhyslibQuantumMechanics.SpinHalf.down θ φ) ψ =
    PhyslibQuantumMechanics.SpinHalf.nsq ψ
```

### `PhyslibQuantumMechanics.SpinHalf.prob_up_eq_cross_term`

`P(+n) = |a|² cos²(θ/2) + |b|² sin²(θ/2) + sin θ Re(e^{-iφ} a* b)`.

```lean
theorem PhyslibQuantumMechanics.SpinHalf.prob_up_eq_cross_term (θ φ : ℝ)
  (ψ : PhyslibQuantumMechanics.SpinHalf.State) :
  PhyslibQuantumMechanics.SpinHalf.prob (PhyslibQuantumMechanics.SpinHalf.up θ φ) ψ =
    Complex.normSq (ψ 0) * Real.cos (θ / 2) ^ 2 + Complex.normSq (ψ 1) * Real.sin (θ / 2) ^ 2 +
      Real.sin θ * (Complex.exp (-(↑φ * Complex.I)) * ((starRingEnd ℂ) (ψ 0) * ψ 1)).re
```

## C. Special axes

### `PhyslibQuantumMechanics.SpinHalf.up_zero`

Up along `z`.

```lean
theorem PhyslibQuantumMechanics.SpinHalf.up_zero (φ : ℝ) : PhyslibQuantumMechanics.SpinHalf.up 0 φ = ![1, 0]
```

### `PhyslibQuantumMechanics.SpinHalf.prob_z_up`

```lean
theorem PhyslibQuantumMechanics.SpinHalf.prob_z_up (ψ : PhyslibQuantumMechanics.SpinHalf.State) :
  PhyslibQuantumMechanics.SpinHalf.prob ![1, 0] ψ = Complex.normSq (ψ 0)
```

### `PhyslibQuantumMechanics.SpinHalf.prob_z_down`

```lean
theorem PhyslibQuantumMechanics.SpinHalf.prob_z_down (ψ : PhyslibQuantumMechanics.SpinHalf.State) :
  PhyslibQuantumMechanics.SpinHalf.prob ![0, 1] ψ = Complex.normSq (ψ 1)
```

### `PhyslibQuantumMechanics.SpinHalf.prob_x_up`

`P(+x) = |a + b|²/2`.

```lean
theorem PhyslibQuantumMechanics.SpinHalf.prob_x_up (ψ : PhyslibQuantumMechanics.SpinHalf.State) :
  PhyslibQuantumMechanics.SpinHalf.prob (PhyslibQuantumMechanics.SpinHalf.up (Real.pi / 2) 0) ψ =
    Complex.normSq (ψ 0 + ψ 1) / 2
```

### `PhyslibQuantumMechanics.SpinHalf.prob_y_up`

`P(+y) = |a - ib|²/2`.

```lean
theorem PhyslibQuantumMechanics.SpinHalf.prob_y_up (ψ : PhyslibQuantumMechanics.SpinHalf.State) :
  PhyslibQuantumMechanics.SpinHalf.prob
      (PhyslibQuantumMechanics.SpinHalf.up (Real.pi / 2) (Real.pi / 2)) ψ =
    Complex.normSq (ψ 0 - Complex.I * ψ 1) / 2
```

### `PhyslibQuantumMechanics.SpinHalf.up_x`

Up along `x` is `(1, 1)/√2`.

```lean
theorem PhyslibQuantumMechanics.SpinHalf.up_x :
  PhyslibQuantumMechanics.SpinHalf.up (Real.pi / 2) 0 = ![↑(√2 / 2), ↑(√2 / 2)]
```

### `PhyslibQuantumMechanics.SpinHalf.up_y`

Up along `y` is `(1, i)/√2`.

```lean
theorem PhyslibQuantumMechanics.SpinHalf.up_y :
  PhyslibQuantumMechanics.SpinHalf.up (Real.pi / 2) (Real.pi / 2) =
    ![↑(√2 / 2), Complex.I * ↑(√2 / 2)]
```

### `PhyslibQuantumMechanics.SpinHalf.sx_up`

```lean
theorem PhyslibQuantumMechanics.SpinHalf.sx_up (θ φ : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.sx (PhyslibQuantumMechanics.SpinHalf.up θ φ) =
    Real.sin θ * Real.cos φ
```

### `PhyslibQuantumMechanics.SpinHalf.sy_up`

```lean
theorem PhyslibQuantumMechanics.SpinHalf.sy_up (θ φ : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.sy (PhyslibQuantumMechanics.SpinHalf.up θ φ) =
    Real.sin θ * Real.sin φ
```

### `PhyslibQuantumMechanics.SpinHalf.sz_up`

```lean
theorem PhyslibQuantumMechanics.SpinHalf.sz_up (θ φ : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.sz (PhyslibQuantumMechanics.SpinHalf.up θ φ) = Real.cos θ
```

### `PhyslibQuantumMechanics.SpinHalf.prob_up_up`

**Two axes.** After up along `n`, the chance of up along `n'` is `(1 + n·n')/2`.

```lean
theorem PhyslibQuantumMechanics.SpinHalf.prob_up_up (θ φ θ' φ' : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.prob (PhyslibQuantumMechanics.SpinHalf.up θ' φ')
      (PhyslibQuantumMechanics.SpinHalf.up θ φ) =
    (1 +
        (Real.sin θ' * Real.cos φ' * (Real.sin θ * Real.cos φ) +
            Real.sin θ' * Real.sin φ' * (Real.sin θ * Real.sin φ) +
          Real.cos θ' * Real.cos θ)) /
      2
```

### `PhyslibQuantumMechanics.SpinHalf.prob_up_of_z_up`

After up along `z`, up along an axis tilted by `θ` has probability `cos²(θ/2)`.

```lean
theorem PhyslibQuantumMechanics.SpinHalf.prob_up_of_z_up (θ φ : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.prob (PhyslibQuantumMechanics.SpinHalf.up θ φ) ![1, 0] =
    Real.cos (θ / 2) ^ 2
```

### `PhyslibQuantumMechanics.SpinHalf.prob_up_of_z_down`

After down along `z`, up along an axis tilted by `θ` has probability `sin²(θ/2)`.

```lean
theorem PhyslibQuantumMechanics.SpinHalf.prob_up_of_z_down (θ φ : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.prob (PhyslibQuantumMechanics.SpinHalf.up θ φ) ![0, 1] =
    Real.sin (θ / 2) ^ 2
```

### `PhyslibQuantumMechanics.SpinHalf.mean_of_z_up`

After up along `z` the mean result along an axis tilted by `θ` is `cos θ`.

```lean
theorem PhyslibQuantumMechanics.SpinHalf.mean_of_z_up (θ φ : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.prob (PhyslibQuantumMechanics.SpinHalf.up θ φ) ![1, 0] -
      PhyslibQuantumMechanics.SpinHalf.prob (PhyslibQuantumMechanics.SpinHalf.down θ φ) ![1, 0] =
    Real.cos θ
```

### `PhyslibQuantumMechanics.SpinHalf.prob_repeat`

**Repeating a test** along the same axis gives the same result with certainty.

```lean
theorem PhyslibQuantumMechanics.SpinHalf.prob_repeat (θ φ : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.prob (PhyslibQuantumMechanics.SpinHalf.up θ φ)
        (PhyslibQuantumMechanics.SpinHalf.up θ φ) =
      1 ∧
    PhyslibQuantumMechanics.SpinHalf.prob (PhyslibQuantumMechanics.SpinHalf.down θ φ)
        (PhyslibQuantumMechanics.SpinHalf.up θ φ) =
      0
```

### `PhyslibQuantumMechanics.SpinHalf.prob_erase`

**A test along another axis erases the first result.** Up along `z`, then up along `x`, then
down along `z`: the last two steps have probability `1/2 · 1/2 = 1/4`.

```lean
theorem PhyslibQuantumMechanics.SpinHalf.prob_erase :
  PhyslibQuantumMechanics.SpinHalf.prob (PhyslibQuantumMechanics.SpinHalf.up (Real.pi / 2) 0)
        ![1, 0] *
      PhyslibQuantumMechanics.SpinHalf.prob ![0, 1]
        (PhyslibQuantumMechanics.SpinHalf.up (Real.pi / 2) 0) =
    1 / 4
```

### `PhyslibQuantumMechanics.SpinHalf.exists_certain_axis`

**Every pure state has one certain axis.**

```lean
theorem PhyslibQuantumMechanics.SpinHalf.exists_certain_axis {ψ : PhyslibQuantumMechanics.SpinHalf.State}
  (h : PhyslibQuantumMechanics.SpinHalf.nsq ψ = 1) :
  ∃ θ φ, PhyslibQuantumMechanics.SpinHalf.prob (PhyslibQuantumMechanics.SpinHalf.up θ φ) ψ = 1
```

Hypotheses:

- `h : PhyslibQuantumMechanics.SpinHalf.nsq ψ = 1`

## D. A test in between, and records

### `PhyslibQuantumMechanics.SpinHalf.prob_after_z_test`

**An ignored test along `z` removes the cross term.** Adding the two ways through `z` gives
`|a|² cos²(θ/2) + |b|² sin²(θ/2)`.

```lean
theorem PhyslibQuantumMechanics.SpinHalf.prob_after_z_test (θ φ : ℝ)
  (ψ : PhyslibQuantumMechanics.SpinHalf.State) :
  PhyslibQuantumMechanics.SpinHalf.prob ![1, 0] ψ *
        PhyslibQuantumMechanics.SpinHalf.prob (PhyslibQuantumMechanics.SpinHalf.up θ φ) ![1, 0] +
      PhyslibQuantumMechanics.SpinHalf.prob ![0, 1] ψ *
        PhyslibQuantumMechanics.SpinHalf.prob (PhyslibQuantumMechanics.SpinHalf.up θ φ) ![0, 1] =
    Complex.normSq (ψ 0) * Real.cos (θ / 2) ^ 2 + Complex.normSq (ψ 1) * Real.sin (θ / 2) ^ 2
```

### `PhyslibQuantumMechanics.SpinHalf.prob_back_after_z_test`

**Back to the first axis after an ignored `z` test**: `1 - sin²θ/2`.

```lean
theorem PhyslibQuantumMechanics.SpinHalf.prob_back_after_z_test (θ φ : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.prob ![1, 0] (PhyslibQuantumMechanics.SpinHalf.up θ φ) *
        PhyslibQuantumMechanics.SpinHalf.prob (PhyslibQuantumMechanics.SpinHalf.up θ φ) ![1, 0] +
      PhyslibQuantumMechanics.SpinHalf.prob ![0, 1] (PhyslibQuantumMechanics.SpinHalf.up θ φ) *
        PhyslibQuantumMechanics.SpinHalf.prob (PhyslibQuantumMechanics.SpinHalf.up θ φ) ![0, 1] =
    1 - Real.sin θ ^ 2 / 2
```

### `PhyslibQuantumMechanics.SpinHalf.prob_with_records`

**Records of the way.** Let the two ways leave a second system in the states `A` and `B`. The
amplitude for up along `(θ, φ)` is then the vector `cos(θ/2) a A + e^{-iφ} sin(θ/2) b B`, and
its squared length carries the cross term `sin θ Re(e^{-iφ} a* b ⟨A, B⟩)`.

```lean
theorem PhyslibQuantumMechanics.SpinHalf.prob_with_records.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (θ φ : ℝ) (ψ : PhyslibQuantumMechanics.SpinHalf.State) (A B : E) :
  ‖(↑(Real.cos (θ / 2)) * ψ 0) • A +
          (Complex.exp (-(↑φ * Complex.I)) * ↑(Real.sin (θ / 2)) * ψ 1) • B‖ ^
      2 =
    Complex.normSq (ψ 0) * Real.cos (θ / 2) ^ 2 * ‖A‖ ^ 2 +
        Complex.normSq (ψ 1) * Real.sin (θ / 2) ^ 2 * ‖B‖ ^ 2 +
      Real.sin θ *
        (Complex.exp (-(↑φ * Complex.I)) * ((starRingEnd ℂ) (ψ 0) * ψ 1) * inner ℂ A B).re
```

### `PhyslibQuantumMechanics.SpinHalf.prob_equator`

**On the equator.** With weights `p`, `1 - p` and relative phase `α`,
`P(+) = 1/2 + √(p(1-p)) cos(α - φ)`.

```lean
theorem PhyslibQuantumMechanics.SpinHalf.prob_equator {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (α φ : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.prob (PhyslibQuantumMechanics.SpinHalf.up (Real.pi / 2) φ)
      ![↑√p, Complex.exp (↑α * Complex.I) * ↑√(1 - p)] =
    1 / 2 + √(p * (1 - p)) * Real.cos (α - φ)
```

Hypotheses:

- `hp : 0 ≤ p`
- `hp1 : p ≤ 1`

### `PhyslibQuantumMechanics.SpinHalf.arrow_mixture`

**After a `z` test** the state is a mixture of up and down with weights `p`, `1 - p`; its arrow
is the weighted mean `(0, 0, 2p - 1)`, of length `|2p - 1|`.

```lean
theorem PhyslibQuantumMechanics.SpinHalf.arrow_mixture (p : ℝ) :
  p * PhyslibQuantumMechanics.SpinHalf.sx ![1, 0] +
        (1 - p) * PhyslibQuantumMechanics.SpinHalf.sx ![0, 1] =
      0 ∧
    p * PhyslibQuantumMechanics.SpinHalf.sy ![1, 0] +
          (1 - p) * PhyslibQuantumMechanics.SpinHalf.sy ![0, 1] =
        0 ∧
      p * PhyslibQuantumMechanics.SpinHalf.sz ![1, 0] +
          (1 - p) * PhyslibQuantumMechanics.SpinHalf.sz ![0, 1] =
        2 * p - 1
```

### `PhyslibQuantumMechanics.SpinHalf.up_add_two_pi`

**Turning the axis by 360 degrees** gives minus the column, although the axis is the same.

```lean
theorem PhyslibQuantumMechanics.SpinHalf.up_add_two_pi (θ φ : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.up (θ + 2 * Real.pi) φ = -PhyslibQuantumMechanics.SpinHalf.up θ φ
```

### `PhyslibQuantumMechanics.SpinHalf.prob_phase`

The overall sign, or any common phase, changes no probability.

```lean
theorem PhyslibQuantumMechanics.SpinHalf.prob_phase (u ψ : PhyslibQuantumMechanics.SpinHalf.State) (α : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.prob u (Complex.exp (↑α * Complex.I) • ψ) =
    PhyslibQuantumMechanics.SpinHalf.prob u ψ
```

### `PhyslibQuantumMechanics.SpinHalf.prob_z_relative_phase`

A phase between the two amplitudes does not show in a test along `z`.

```lean
theorem PhyslibQuantumMechanics.SpinHalf.prob_z_relative_phase (a b : ℂ) (α : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.prob ![1, 0] ![a, Complex.exp (↑α * Complex.I) * b] =
      Complex.normSq a ∧
    PhyslibQuantumMechanics.SpinHalf.prob ![0, 1] ![a, Complex.exp (↑α * Complex.I) * b] =
      Complex.normSq b
```
