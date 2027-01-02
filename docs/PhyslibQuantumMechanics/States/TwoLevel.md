# Two-level Hamiltonians

Module `PhyslibQuantumMechanics.States.TwoLevel`, source [`PhyslibQuantumMechanics/States/TwoLevel.lean`](../../../PhyslibQuantumMechanics/States/TwoLevel.lean).

## Overview

Every Hermitian 2×2 matrix is `ε + d·σ` with one real number `ε` and one real vector `d`, so its
energies are `ε ± |d|`. This file gives that decomposition, the eigenvalue equations for two columns of a real two-level
matrix, and small facts on Hermitian and unitary matrices.

## Key results

* `exists_unique_axis` : the numbers `ε`, `d` exist and are unique.
* `eigenvalue_iff` : the energies are exactly `ε + |d|` and `ε - |d|`.
* `real_mulVec_upper`, `real_mulVec_lower` : for `((E₀+δ, g), (g, E₀-δ))` with
  `W² = δ² + g²` the columns `(g, W-δ)` and `(W-δ, -g)` satisfy the equations for `E₀ ± W`. They are eigenvectors when
  `g ≠ 0` or `W ≠ δ`. Otherwise both vanish.
* `eigenvalue_of_hermitian_unitary` : a matrix that is Hermitian and unitary has only the
  eigenvalues `1` and `-1`.
* `complex_mean_of_real_eigenvalues` : real eigenvalues do not make the averages real.
* `normSq_superposition_eq_mixture_add` : a superposition differs from the mixture with the same
  weights by the cross term `2√(p(1-p)) Re(x* y)`.
* `double_angle_coupling` : a coupling `β k² e^{-2iφ}` gives a vector `d` that turns twice when the
  direction of `k` turns once.

## A. `ε + d·σ`

### `PhyslibQuantumMechanics.TwoLevel.shifted`

The matrix `ε + x σ₁ + y σ₂ + z σ₃`.

```lean
def PhyslibQuantumMechanics.TwoLevel.shifted (ε x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ
```

Definition:

```lean
noncomputable def shifted (ε x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (ε : ℂ) • 1 + axisMatrix x y z
```

### `PhyslibQuantumMechanics.TwoLevel.shifted_eq`

```lean
theorem PhyslibQuantumMechanics.TwoLevel.shifted_eq (ε x y z : ℝ) :
  PhyslibQuantumMechanics.TwoLevel.shifted ε x y z =
    !![↑ε + ↑z, ↑x - Complex.I * ↑y; ↑x + Complex.I * ↑y, ↑ε - ↑z]
```

### `PhyslibQuantumMechanics.TwoLevel.shifted_isHermitian`

```lean
theorem PhyslibQuantumMechanics.TwoLevel.shifted_isHermitian (ε x y z : ℝ) :
  (PhyslibQuantumMechanics.TwoLevel.shifted ε x y z).IsHermitian
```

### `PhyslibQuantumMechanics.TwoLevel.exists_unique_axis`

**Every Hermitian 2×2 matrix is `ε + d·σ` for exactly one `ε` and one `d`.**

```lean
theorem PhyslibQuantumMechanics.TwoLevel.exists_unique_axis {A : Matrix (Fin 2) (Fin 2) ℂ}
  (hA : A.IsHermitian) :
  ∃! p, A = PhyslibQuantumMechanics.TwoLevel.shifted p.1 p.2.1 p.2.2.1 p.2.2.2
```

Hypotheses:

- `hA : A.IsHermitian`

### `PhyslibQuantumMechanics.TwoLevel.det_shifted`

```lean
theorem PhyslibQuantumMechanics.TwoLevel.det_shifted (ε x y z : ℝ) :
  (PhyslibQuantumMechanics.TwoLevel.shifted ε x y z).det = ↑(ε ^ 2 - (x ^ 2 + y ^ 2 + z ^ 2))
```

### `PhyslibQuantumMechanics.TwoLevel.eigenvalue_iff`

**The energies of `ε + d·σ` are exactly `ε ± |d|`.**

```lean
theorem PhyslibQuantumMechanics.TwoLevel.eigenvalue_iff (ε x y z μ : ℝ) :
  (∃ v, v ≠ 0 ∧ (PhyslibQuantumMechanics.TwoLevel.shifted ε x y z).mulVec v = ↑μ • v) ↔
    μ = ε + √(x ^ 2 + y ^ 2 + z ^ 2) ∨ μ = ε - √(x ^ 2 + y ^ 2 + z ^ 2)
```

## B. Real two-level matrices

### `PhyslibQuantumMechanics.TwoLevel.realHam`

The matrix `((E₀+δ, g), (g, E₀-δ))`.

```lean
def PhyslibQuantumMechanics.TwoLevel.realHam (E₀ «δ» g : ℝ) : Matrix (Fin 2) (Fin 2) ℂ
```

Definition:

```lean
noncomputable def realHam (E₀ δ g : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((E₀ + δ : ℝ) : ℂ), (g : ℂ); (g : ℂ), ((E₀ - δ : ℝ) : ℂ)]
```

### `PhyslibQuantumMechanics.TwoLevel.realHam_eq`

```lean
theorem PhyslibQuantumMechanics.TwoLevel.realHam_eq (E₀ «δ» g : ℝ) :
  PhyslibQuantumMechanics.TwoLevel.realHam E₀ «δ» g =
    PhyslibQuantumMechanics.TwoLevel.shifted E₀ g 0 «δ»
```

### `PhyslibQuantumMechanics.TwoLevel.real_mulVec_upper`

The column `(g, W-δ)` satisfies the equation for `E₀ + W` and is an eigenvector if nonzero.

```lean
theorem PhyslibQuantumMechanics.TwoLevel.real_mulVec_upper {«δ» g W : ℝ} (hW : W ^ 2 = «δ» ^ 2 + g ^ 2)
  (E₀ : ℝ) :
  (PhyslibQuantumMechanics.TwoLevel.realHam E₀ «δ» g).mulVec ![↑g, ↑(W - «δ»)] =
    ↑(E₀ + W) • ![↑g, ↑(W - «δ»)]
```

Hypotheses:

- `hW : W ^ 2 = «δ» ^ 2 + g ^ 2`

### `PhyslibQuantumMechanics.TwoLevel.real_mulVec_lower`

The column `(W-δ, -g)` satisfies the equation for `E₀ - W` and is an eigenvector if nonzero.

```lean
theorem PhyslibQuantumMechanics.TwoLevel.real_mulVec_lower {«δ» g W : ℝ} (hW : W ^ 2 = «δ» ^ 2 + g ^ 2)
  (E₀ : ℝ) :
  (PhyslibQuantumMechanics.TwoLevel.realHam E₀ «δ» g).mulVec ![↑(W - «δ»), -↑g] =
    ↑(E₀ - W) • ![↑(W - «δ»), -↑g]
```

Hypotheses:

- `hW : W ^ 2 = «δ» ^ 2 + g ^ 2`

### `PhyslibQuantumMechanics.TwoLevel.amp_upper_lower`

The two columns are orthogonal.

```lean
theorem PhyslibQuantumMechanics.TwoLevel.amp_upper_lower («δ» g W : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.amp ![↑g, ↑(W - «δ»)] ![↑(W - «δ»), -↑g] = 0
```

### `PhyslibQuantumMechanics.TwoLevel.double_angle_coupling`

**A coupling that turns twice.** `β k² e^{-2iφ}` off the diagonal is `d·σ` with
`d = βk² (cos 2φ, sin 2φ, 0)`.

```lean
theorem PhyslibQuantumMechanics.TwoLevel.double_angle_coupling (β k φ : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.axisMatrix (β * k ^ 2 * Real.cos (2 * φ))
      (β * k ^ 2 * Real.sin (2 * φ)) 0 =
    !![0, ↑β * ↑k ^ 2 * Complex.exp (-(2 * ↑φ * Complex.I));
      ↑β * ↑k ^ 2 * Complex.exp (2 * ↑φ * Complex.I), 0]
```

### `PhyslibQuantumMechanics.TwoLevel.double_angle_coupling_quarter`

After a quarter turn of `k` the vector `d` is reversed.

```lean
theorem PhyslibQuantumMechanics.TwoLevel.double_angle_coupling_quarter (β k φ : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.axisMatrix (β * k ^ 2 * Real.cos (2 * (φ + Real.pi / 2)))
      (β * k ^ 2 * Real.sin (2 * (φ + Real.pi / 2))) 0 =
    -PhyslibQuantumMechanics.SpinHalf.axisMatrix (β * k ^ 2 * Real.cos (2 * φ))
        (β * k ^ 2 * Real.sin (2 * φ)) 0
```

## C. Hermitian and unitary matrices

### `PhyslibQuantumMechanics.TwoLevel.eigenvalue_of_hermitian_unitary`

**Hermitian and unitary together** leave only the eigenvalues `1` and `-1`.

```lean
theorem PhyslibQuantumMechanics.TwoLevel.eigenvalue_of_hermitian_unitary.{u_1} {n : Type u_1} [Fintype n]
  [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian) (hU : A.conjTranspose * A = 1) {v : n → ℂ}
  (hv : v ≠ 0) {μ : ℂ} (h : A.mulVec v = μ • v) : μ = 1 ∨ μ = -1
```

Hypotheses:

- `hA : A.IsHermitian`
- `hU : A.conjTranspose * A = 1`
- `hv : v ≠ 0`
- `h : A.mulVec v = μ • v`

### `PhyslibQuantumMechanics.TwoLevel.complex_mean_of_real_eigenvalues`

**Real eigenvalues are not enough.** `((1, 2), (0, -1))` has the eigenvalues `1` and `-1`, but
its average in the state `(1, i)/√2` is `i`.

```lean
theorem PhyslibQuantumMechanics.TwoLevel.complex_mean_of_real_eigenvalues :
  !![1, 2; 0, -1].mulVec ![1, 0] = 1 • ![1, 0] ∧
    !![1, 2; 0, -1].mulVec ![1, -1] = -1 • ![1, -1] ∧
      PhyslibQuantumMechanics.SpinHalf.amp ![1, Complex.I]
            (!![1, 2; 0, -1].mulVec ![1, Complex.I]) /
          2 =
        Complex.I
```

## D. Superposition against mixture

### `PhyslibQuantumMechanics.TwoLevel.normSq_superposition_eq_mixture_add`

**Superposition and mixture.** With weights `p`, `1 - p` on two states whose amplitudes for
some result are `x` and `y`, the superposition has the probability of the mixture plus
`2√(p(1-p)) Re(x* y)`.

```lean
theorem PhyslibQuantumMechanics.TwoLevel.normSq_superposition_eq_mixture_add {p : ℝ} (hp : 0 ≤ p)
  (hp1 : p ≤ 1) (x y : ℂ) :
  Complex.normSq (↑√p * x + ↑√(1 - p) * y) =
    p * Complex.normSq x + (1 - p) * Complex.normSq y +
      2 * √(p * (1 - p)) * ((starRingEnd ℂ) x * y).re
```

Hypotheses:

- `hp : 0 ≤ p`
- `hp1 : p ≤ 1`

### `PhyslibQuantumMechanics.TwoLevel.energy_counts_same`

For the two levels themselves the cross term is absent, so energy counts cannot tell the two
apart.

```lean
theorem PhyslibQuantumMechanics.TwoLevel.energy_counts_same {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
  PhyslibQuantumMechanics.SpinHalf.prob ![1, 0] ![↑√p, ↑√(1 - p)] = p ∧
    PhyslibQuantumMechanics.SpinHalf.prob ![0, 1] ![↑√p, ↑√(1 - p)] = 1 - p
```

Hypotheses:

- `hp : 0 ≤ p`
- `hp1 : p ≤ 1`

### `PhyslibQuantumMechanics.TwoLevel.overlap_third_two_thirds`

Weights `1/3`, `2/3` in phase have overlap `(3 + 2√2)/6 ≈ 0.971` with the equal
superposition.

```lean
theorem PhyslibQuantumMechanics.TwoLevel.overlap_third_two_thirds :
  ((√(1 / 3) + √(2 / 3)) / √2) ^ 2 = (3 + 2 * √2) / 6
```
