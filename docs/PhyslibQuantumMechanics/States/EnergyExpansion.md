# Superpositions of energy eigenstates

Module `PhyslibQuantumMechanics.States.EnergyExpansion`, source [`PhyslibQuantumMechanics/States/EnergyExpansion.lean`](../../../PhyslibQuantumMechanics/States/EnergyExpansion.lean).

## Overview

Let `e i` be orthonormal vectors with `H (e i) = ε i • e i` and take the state `ψ = ∑ cᵢ eᵢ`.
The probabilities of the energies are `|cᵢ|²`, and every energy average is a sum weighted by them.
The operator `H` is only a linear map here, so it may be an unbounded operator restricted to an
invariant space of nice states.

## Key results

* `coeff_eq_inner`, `norm_sq_superposition` : `cⱼ = ⟨eⱼ, ψ⟩` and `‖ψ‖² = ∑ |cᵢ|²`.
* `inner_energy`, `norm_sq_energy_sub` : `⟨H⟩ = ∑ |cᵢ|² εᵢ` and `‖(H - μ)ψ‖² = ∑ |cᵢ|² (εᵢ - μ)²`.
* `energy_variance` : `(ΔE)² = ∑ |cᵢ|² εᵢ² - ⟨E⟩²` for a normalised state.
* `hasSum_energy`, `hasSum_energy_sq` : the same for infinitely many levels.
* `hasDerivAt_evolve`, `evolve_eq_evol` : `ψ(t) = ∑ cᵢ e^{-iεᵢt/ħ} eᵢ` solves `iħ ψ' = H ψ`, and for
  a bounded `H` it is `exp(-itH/ħ) ψ(0)`.
* `evol_eq_sum` : `exp(-itH/ħ) = ∑ |eᵢ⟩ e^{-iεᵢt/ħ} ⟨eᵢ|` for an orthonormal basis of eigenvectors.
* `twoLevel_mean`, `twoLevel_variance`, `twoLevel_spread` : for weights `p` and `1 - p` on two
  values the spread is `√(p(1-p))` times the gap, which is half the gap for equal weights.
* `sum_norm_sq_inner_eq_of_subspace` : the probability of a degenerate value is `‖P ψ‖²`, whatever
  orthonormal basis of the eigenspace is used.
* `norm_inner_phase_smul`, `inner_phase_smul` : a common phase changes no probability and no average.
* `isSelfAdjoint_of_norm_evol` : if `exp(-itH/ħ)` keeps every norm, then `H` is self-adjoint.

## A. Finite superpositions

### `PhyslibQuantumMechanics.States.superposition`

The superposition `∑_{i ∈ s} cᵢ eᵢ`.

```lean
def PhyslibQuantumMechanics.States.superposition.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ι : Type u_2} (e : ι → E) (s : Finset ι) (c : ι → ℂ) : E
```

Definition:

```lean
noncomputable def superposition (e : ι → E) (s : Finset ι) (c : ι → ℂ) : E := ∑ i ∈ s, c i • e i
```

### `PhyslibQuantumMechanics.States.coeff_eq_inner`

Each coefficient is an overlap: `⟨eⱼ, ψ⟩ = cⱼ`.

```lean
theorem PhyslibQuantumMechanics.States.coeff_eq_inner.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ι : Type u_2} {e : ι → E} {s : Finset ι} (he : Orthonormal ℂ e)
  (c : ι → ℂ) {j : ι} (hj : j ∈ s) :
  inner ℂ (e j) (PhyslibQuantumMechanics.States.superposition e s c) = c j
```

Hypotheses:

- `he : Orthonormal ℂ e`
- `hj : j ∈ s`

### `PhyslibQuantumMechanics.States.inner_superposition`

The overlap of two superpositions is `∑ conj(cᵢ) dᵢ`.

```lean
theorem PhyslibQuantumMechanics.States.inner_superposition.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ι : Type u_2} {e : ι → E} {s : Finset ι} (he : Orthonormal ℂ e)
  (c d : ι → ℂ) :
  inner ℂ (PhyslibQuantumMechanics.States.superposition e s c)
      (PhyslibQuantumMechanics.States.superposition e s d) =
    ∑ i ∈ s, (starRingEnd ℂ) (c i) * d i
```

Hypotheses:

- `he : Orthonormal ℂ e`

### `PhyslibQuantumMechanics.States.norm_sq_superposition`

`‖ψ‖² = ∑ |cᵢ|²`.

```lean
theorem PhyslibQuantumMechanics.States.norm_sq_superposition.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type u_2} {e : ι → E} {s : Finset ι}
  (he : Orthonormal ℂ e) (c : ι → ℂ) :
  ‖PhyslibQuantumMechanics.States.superposition e s c‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2
```

Hypotheses:

- `he : Orthonormal ℂ e`

### `PhyslibQuantumMechanics.States.map_superposition`

A linear map acts level by level.

```lean
theorem PhyslibQuantumMechanics.States.map_superposition.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ι : Type u_2} {e : ι → E} {s : Finset ι} {H : E →ₗ[ℂ] E} {ε : ι → ℝ}
  (hH : ∀ i ∈ s, H (e i) = ↑(ε i) • e i) (c : ι → ℂ) :
  H (PhyslibQuantumMechanics.States.superposition e s c) =
    PhyslibQuantumMechanics.States.superposition e s fun i => ↑(ε i) * c i
```

Hypotheses:

- `hH : ∀ i ∈ s, H (e i) = ↑(ε i) • e i`

### `PhyslibQuantumMechanics.States.inner_energy`

**Mean energy.** `⟨ψ, H ψ⟩ = ∑ |cᵢ|² εᵢ`.

```lean
theorem PhyslibQuantumMechanics.States.inner_energy.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ι : Type u_2} {e : ι → E} {s : Finset ι} (he : Orthonormal ℂ e)
  {H : E →ₗ[ℂ] E} {ε : ι → ℝ} (hH : ∀ i ∈ s, H (e i) = ↑(ε i) • e i) (c : ι → ℂ) :
  inner ℂ (PhyslibQuantumMechanics.States.superposition e s c)
      (H (PhyslibQuantumMechanics.States.superposition e s c)) =
    ↑(∑ i ∈ s, ‖c i‖ ^ 2 * ε i)
```

Hypotheses:

- `he : Orthonormal ℂ e`
- `hH : ∀ i ∈ s, H (e i) = ↑(ε i) • e i`

### `PhyslibQuantumMechanics.States.norm_sq_energy_sub`

**Spread about any number.** `‖(H - μ) ψ‖² = ∑ |cᵢ|² (εᵢ - μ)²`.

```lean
theorem PhyslibQuantumMechanics.States.norm_sq_energy_sub.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ι : Type u_2} {e : ι → E} {s : Finset ι} (he : Orthonormal ℂ e)
  {H : E →ₗ[ℂ] E} {ε : ι → ℝ} (hH : ∀ i ∈ s, H (e i) = ↑(ε i) • e i) (c : ι → ℂ) (μ : ℝ) :
  ‖H (PhyslibQuantumMechanics.States.superposition e s c) -
          ↑μ • PhyslibQuantumMechanics.States.superposition e s c‖ ^
      2 =
    ∑ i ∈ s, ‖c i‖ ^ 2 * (ε i - μ) ^ 2
```

Hypotheses:

- `he : Orthonormal ℂ e`
- `hH : ∀ i ∈ s, H (e i) = ↑(ε i) • e i`

### `PhyslibQuantumMechanics.States.sum_weight_sub_mean_sq`

Expanding the square: for weights that add up to one the spread about the mean is
`∑ wᵢ εᵢ² - (∑ wᵢ εᵢ)²`.

```lean
theorem PhyslibQuantumMechanics.States.sum_weight_sub_mean_sq.{u_2} {ι : Type u_2} {s : Finset ι}
  (w ε : ι → ℝ) (hw : ∑ i ∈ s, w i = 1) :
  ∑ i ∈ s, w i * (ε i - ∑ j ∈ s, w j * ε j) ^ 2 = ∑ i ∈ s, w i * ε i ^ 2 - (∑ i ∈ s, w i * ε i) ^ 2
```

Hypotheses:

- `hw : ∑ i ∈ s, w i = 1`

### `PhyslibQuantumMechanics.States.energy_variance`

**Energy spread.** For a normalised superposition with mean energy `μ = ∑ |cᵢ|² εᵢ`,
`(ΔE)² = ‖(H - μ)ψ‖² = ∑ |cᵢ|² εᵢ² - μ²`.

```lean
theorem PhyslibQuantumMechanics.States.energy_variance.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ι : Type u_2} {e : ι → E} {s : Finset ι} (he : Orthonormal ℂ e)
  {H : E →ₗ[ℂ] E} {ε : ι → ℝ} (hH : ∀ i ∈ s, H (e i) = ↑(ε i) • e i) (c : ι → ℂ)
  (hc : ∑ i ∈ s, ‖c i‖ ^ 2 = 1) :
  ‖H (PhyslibQuantumMechanics.States.superposition e s c) -
          ↑(∑ i ∈ s, ‖c i‖ ^ 2 * ε i) • PhyslibQuantumMechanics.States.superposition e s c‖ ^
      2 =
    ∑ i ∈ s, ‖c i‖ ^ 2 * ε i ^ 2 - (∑ i ∈ s, ‖c i‖ ^ 2 * ε i) ^ 2
```

Hypotheses:

- `he : Orthonormal ℂ e`
- `hH : ∀ i ∈ s, H (e i) = ↑(ε i) • e i`
- `hc : ∑ i ∈ s, ‖c i‖ ^ 2 = 1`

## B. Infinitely many levels

### `PhyslibQuantumMechanics.States.hasSum_energy`

**Mean energy with infinitely many levels.** Let `b` be an orthonormal (Hilbert) basis and let
`φ` play the role of `H ψ`, so that `⟨bᵢ, φ⟩ = εᵢ ⟨bᵢ, ψ⟩`. Then `⟨ψ, H ψ⟩ = ∑ |⟨bᵢ, ψ⟩|² εᵢ`, and
the series converges.

```lean
theorem PhyslibQuantumMechanics.States.hasSum_energy.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ι : Type u_2} (b : HilbertBasis ι ℂ E) {ε : ι → ℝ} {ψ φ : E}
  (h : ∀ (i : ι), inner ℂ (b i) φ = ↑(ε i) * inner ℂ (b i) ψ) :
  HasSum (fun i => ↑(‖inner ℂ (b i) ψ‖ ^ 2 * ε i)) (inner ℂ ψ φ)
```

Hypotheses:

- `h : ∀ (i : ι), inner ℂ (b i) φ = ↑(ε i) * inner ℂ (b i) ψ`

### `PhyslibQuantumMechanics.States.hasSum_probability`

The probabilities add up to `‖ψ‖²`.

```lean
theorem PhyslibQuantumMechanics.States.hasSum_probability.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ι : Type u_2} (b : HilbertBasis ι ℂ E) (ψ : E) :
  HasSum (fun i => ‖inner ℂ (b i) ψ‖ ^ 2) (‖ψ‖ ^ 2)
```

### `PhyslibQuantumMechanics.States.hasSum_energy_sq`

`‖H ψ‖² = ∑ |⟨bᵢ, ψ⟩|² εᵢ²`.

```lean
theorem PhyslibQuantumMechanics.States.hasSum_energy_sq.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ι : Type u_2} (b : HilbertBasis ι ℂ E) {ε : ι → ℝ} {ψ φ : E}
  (h : ∀ (i : ι), inner ℂ (b i) φ = ↑(ε i) * inner ℂ (b i) ψ) :
  HasSum (fun i => ‖inner ℂ (b i) ψ‖ ^ 2 * ε i ^ 2) (‖φ‖ ^ 2)
```

Hypotheses:

- `h : ∀ (i : ι), inner ℂ (b i) φ = ↑(ε i) * inner ℂ (b i) ψ`

## C. Evolution in time

### `PhyslibQuantumMechanics.States.evolve`

The state `∑ cᵢ e^{-iεᵢt/ħ} eᵢ`.

```lean
def PhyslibQuantumMechanics.States.evolve.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ι : Type u_2} (ħ : ℝ) (ε : ι → ℝ) (e : ι → E) (s : Finset ι) (c : ι → ℂ)
  (t : ℝ) : E
```

Definition:

```lean
noncomputable def evolve (ħ : ℝ) (ε : ι → ℝ) (e : ι → E) (s : Finset ι) (c : ι → ℂ) (t : ℝ) : E :=
  superposition e s fun i => exp (-(I * ε i / ħ) * t) * c i
```

### `PhyslibQuantumMechanics.States.norm_phase`

```lean
theorem PhyslibQuantumMechanics.States.norm_phase (ħ x t : ℝ) :
  ‖Complex.exp (-(Complex.I * ↑x / ↑ħ) * ↑t)‖ = 1
```

### `PhyslibQuantumMechanics.States.evolve_zero`

```lean
theorem PhyslibQuantumMechanics.States.evolve_zero.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ι : Type u_2} {e : ι → E} {s : Finset ι} (ħ : ℝ) (ε : ι → ℝ)
  (c : ι → ℂ) :
  PhyslibQuantumMechanics.States.evolve ħ ε e s c 0 =
    PhyslibQuantumMechanics.States.superposition e s c
```

### `PhyslibQuantumMechanics.States.norm_coeff_evolve`

The probability of each level stays fixed.

```lean
theorem PhyslibQuantumMechanics.States.norm_coeff_evolve.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ι : Type u_2} {e : ι → E} {s : Finset ι} (he : Orthonormal ℂ e) (ħ : ℝ)
  (ε : ι → ℝ) (c : ι → ℂ) (t : ℝ) {j : ι} (hj : j ∈ s) :
  ‖inner ℂ (e j) (PhyslibQuantumMechanics.States.evolve ħ ε e s c t)‖ = ‖c j‖
```

Hypotheses:

- `he : Orthonormal ℂ e`
- `hj : j ∈ s`

### `PhyslibQuantumMechanics.States.inner_energy_evolve`

The mean energy stays fixed.

```lean
theorem PhyslibQuantumMechanics.States.inner_energy_evolve.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ι : Type u_2} {e : ι → E} {s : Finset ι} (he : Orthonormal ℂ e)
  {H : E →ₗ[ℂ] E} {ε : ι → ℝ} (hH : ∀ i ∈ s, H (e i) = ↑(ε i) • e i) (ħ : ℝ) (c : ι → ℂ) (t : ℝ) :
  inner ℂ (PhyslibQuantumMechanics.States.evolve ħ ε e s c t)
      (H (PhyslibQuantumMechanics.States.evolve ħ ε e s c t)) =
    ↑(∑ i ∈ s, ‖c i‖ ^ 2 * ε i)
```

Hypotheses:

- `he : Orthonormal ℂ e`
- `hH : ∀ i ∈ s, H (e i) = ↑(ε i) • e i`

### `PhyslibQuantumMechanics.States.hasDerivAt_evolve`

**Every superposition of levels solves the evolution equation**, `iħ ψ'(t) = H ψ(t)`.

```lean
theorem PhyslibQuantumMechanics.States.hasDerivAt_evolve.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ι : Type u_2} {e : ι → E} {s : Finset ι} {H : E →ₗ[ℂ] E} {ε : ι → ℝ}
  (hH : ∀ i ∈ s, H (e i) = ↑(ε i) • e i) {ħ : ℝ} (hħ : ħ ≠ 0) (c : ι → ℂ) (t : ℝ) :
  ∃ ψ',
    HasDerivAt (PhyslibQuantumMechanics.States.evolve ħ ε e s c) ψ' t ∧
      (Complex.I * ↑ħ) • ψ' = H (PhyslibQuantumMechanics.States.evolve ħ ε e s c t)
```

Hypotheses:

- `hH : ∀ i ∈ s, H (e i) = ↑(ε i) • e i`
- `hħ : ħ ≠ 0`

### `PhyslibQuantumMechanics.States.evolve_eq_evol`

For a bounded `H` the sum over levels is `exp(-itH/ħ)` applied to the initial state.

```lean
theorem PhyslibQuantumMechanics.States.evolve_eq_evol.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ι : Type u_2} {e : ι → E} {s : Finset ι} [CompleteSpace E]
  {H : E →L[ℂ] E} {ε : ι → ℝ} (hH : ∀ i ∈ s, H (e i) = ↑(ε i) • e i) (ħ : ℝ) (c : ι → ℂ) (t : ℝ) :
  PhyslibQuantumMechanics.States.evolve ħ ε e s c t =
    (PhyslibQuantumMechanics.Dynamics.evol ħ H t)
      (PhyslibQuantumMechanics.States.superposition e s c)
```

Hypotheses:

- `[CompleteSpace E]`
- `hH : ∀ i ∈ s, H (e i) = ↑(ε i) • e i`

### `PhyslibQuantumMechanics.States.evol_eq_sum`

**Spectral form of the evolution operator.** If the vectors of an orthonormal basis are
eigenvectors, then `exp(-itH/ħ) ψ = ∑ e^{-iεᵢt/ħ} ⟨eᵢ, ψ⟩ eᵢ`.

```lean
theorem PhyslibQuantumMechanics.States.evol_eq_sum.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ι : Type u_2} [CompleteSpace E] [Fintype ι] (b : OrthonormalBasis ι ℂ E)
  {H : E →L[ℂ] E} {ε : ι → ℝ} (hH : ∀ (i : ι), H (b i) = ↑(ε i) • b i) (ħ t : ℝ) (ψ : E) :
  (PhyslibQuantumMechanics.Dynamics.evol ħ H t) ψ =
    ∑ i, (Complex.exp (-(Complex.I * ↑(ε i) / ↑ħ) * ↑t) * inner ℂ (b i) ψ) • b i
```

Hypotheses:

- `[CompleteSpace E]`
- `hH : ∀ (i : ι), H (b i) = ↑(ε i) • b i`

### `PhyslibQuantumMechanics.States.isSelfAdjoint_of_norm_evol`

**Converse of the conservation of probability.** If `exp(-itH/ħ)` keeps the norm of every
state, then the bounded operator `H` is self-adjoint.

```lean
theorem PhyslibQuantumMechanics.States.isSelfAdjoint_of_norm_evol.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ħ : ℝ} (hħ : ħ ≠ 0)
  {H : E →L[ℂ] E} (h : ∀ (t : ℝ) (ψ : E), ‖(PhyslibQuantumMechanics.Dynamics.evol ħ H t) ψ‖ = ‖ψ‖) :
  IsSelfAdjoint H
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : ħ ≠ 0`
- `h : ∀ (t : ℝ) (ψ : E), ‖(PhyslibQuantumMechanics.Dynamics.evol ħ H t) ψ‖ = ‖ψ‖`

## D. Two values

### `PhyslibQuantumMechanics.States.twoLevel_mean`

The mean of the values `x`, `y` with weights `p`, `1 - p`.

```lean
theorem PhyslibQuantumMechanics.States.twoLevel_mean (p x y : ℝ) : p * x + (1 - p) * y = y - p * (y - x)
```

### `PhyslibQuantumMechanics.States.twoLevel_variance`

The variance of two values is `p (1 - p)` times the squared gap.

```lean
theorem PhyslibQuantumMechanics.States.twoLevel_variance (p x y : ℝ) :
  p * x ^ 2 + (1 - p) * y ^ 2 - (p * x + (1 - p) * y) ^ 2 = p * (1 - p) * (y - x) ^ 2
```

### `PhyslibQuantumMechanics.States.twoLevel_spread`

**The spread of two values** is `√(p (1 - p))` times the gap.

```lean
theorem PhyslibQuantumMechanics.States.twoLevel_spread (p x y : ℝ) :
  √(p * x ^ 2 + (1 - p) * y ^ 2 - (p * x + (1 - p) * y) ^ 2) = √(p * (1 - p)) * |y - x|
```

### `PhyslibQuantumMechanics.States.twoLevel_spread_half`

With equal weights the spread is half the gap.

```lean
theorem PhyslibQuantumMechanics.States.twoLevel_spread_half (x y : ℝ) :
  √(1 / 2 * x ^ 2 + 1 / 2 * y ^ 2 - (1 / 2 * x + 1 / 2 * y) ^ 2) = |y - x| / 2
```

### `PhyslibQuantumMechanics.States.twoLevel_spread_le`

No weights on two values give a spread larger than half the gap.

```lean
theorem PhyslibQuantumMechanics.States.twoLevel_spread_le (p x y : ℝ) :
  √(p * x ^ 2 + (1 - p) * y ^ 2 - (p * x + (1 - p) * y) ^ 2) ≤ |y - x| / 2
```

## E. Degenerate values and phases

### `PhyslibQuantumMechanics.States.sum_norm_sq_inner_eq_of_subspace`

**A degenerate value.** For any orthonormal basis `b` of a subspace `K` (for instance the
eigenspace of one value) the squared amplitudes add up to `‖P_K ψ‖²`.

```lean
theorem PhyslibQuantumMechanics.States.sum_norm_sq_inner_eq_of_subspace.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type u_2} [Fintype ι] {K : Submodule ℂ E}
  [K.HasOrthogonalProjection] (b : OrthonormalBasis ι ℂ ↥K) (ψ : E) :
  ∑ i, ‖inner ℂ (↑(b i)) ψ‖ ^ 2 = ‖K.orthogonalProjectionOnto ψ‖ ^ 2
```

Hypotheses:

- `[K.HasOrthogonalProjection]`

### `PhyslibQuantumMechanics.States.sum_norm_sq_inner_congr`

The probability of a degenerate value does not depend on how its eigenspace is split.

```lean
theorem PhyslibQuantumMechanics.States.sum_norm_sq_inner_congr.{u_1, u_2, u_3} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type u_2} {κ : Type u_3} [Fintype ι]
  [Fintype κ] {K : Submodule ℂ E} [K.HasOrthogonalProjection] (b : OrthonormalBasis ι ℂ ↥K)
  (b' : OrthonormalBasis κ ℂ ↥K) (ψ : E) :
  ∑ i, ‖inner ℂ (↑(b i)) ψ‖ ^ 2 = ∑ j, ‖inner ℂ (↑(b' j)) ψ‖ ^ 2
```

Hypotheses:

- `[K.HasOrthogonalProjection]`

### `PhyslibQuantumMechanics.States.norm_inner_phase_smul`

A common phase changes no probability.

```lean
theorem PhyslibQuantumMechanics.States.norm_inner_phase_smul.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (φ ψ : E) (α : ℝ) :
  ‖inner ℂ φ (Complex.exp (↑α * Complex.I) • ψ)‖ = ‖inner ℂ φ ψ‖
```

### `PhyslibQuantumMechanics.States.inner_phase_smul`

A common phase changes no average.

```lean
theorem PhyslibQuantumMechanics.States.inner_phase_smul.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (A : E →ₗ[ℂ] E) (ψ : E) (α : ℝ) :
  inner ℂ (Complex.exp (↑α * Complex.I) • ψ) (A (Complex.exp (↑α * Complex.I) • ψ)) =
    inner ℂ ψ (A ψ)
```

### `PhyslibQuantumMechanics.States.norm_sq_add_amplitudes`

**Two indistinguishable ways.** `|a + b|² = |a|² + |b|² + 2 Re(conj a · b)`.

```lean
theorem PhyslibQuantumMechanics.States.norm_sq_add_amplitudes (a b : ℂ) :
  ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * ((starRingEnd ℂ) a * b).re
```

### `PhyslibQuantumMechanics.States.norm_sq_add_phase`

Two ways of equal size with relative phase `θ`: `|a + a e^{iθ}|² = 2|a|²(1 + cos θ)`.

```lean
theorem PhyslibQuantumMechanics.States.norm_sq_add_phase (a : ℂ) (θ : ℝ) :
  ‖a + a * Complex.exp (↑θ * Complex.I)‖ ^ 2 = 2 * ‖a‖ ^ 2 * (1 + Real.cos θ)
```
