# Energy spread and the speed of change

Module `PhyslibQuantumMechanics.Dynamics.EnergyTime`, source [`PhyslibQuantumMechanics/Dynamics/EnergyTime.lean`](../../../PhyslibQuantumMechanics/Dynamics/EnergyTime.lean).

## Overview

How fast an average, or the overlap with the initial state, can change when the energy spread is
`ΔE = ‖(H - ⟨H⟩)ψ‖`.

## Key results

* `expectation_const_of_commute` : if `AH = HA`, then `⟨A⟩` is constant.
* `expectation_eigenvector_const` : in an energy eigenstate every average is constant.
* `uncertainty_energy` : `(ħ/2) |d⟨A⟩/dt| ≤ ΔA ΔE`.
* `spread_evol` : `ΔE` is constant in time.
* `abs_deriv_survival_le` : `|dP/dt| ≤ (2ΔE/ħ) √(P(1-P))` for `P = |⟨ψ₀, ψ(t)⟩|²`.
* `orthogonal_time` : **Mandelstam-Tamm bound.** If `ψ(T)` is orthogonal to `ψ₀`, `T ≥ 0`, then
  `πħ/2 ≤ ΔE T`.
* `two_level_survival`, `two_level_orthogonal_iff`, `two_level_limit` : for weights `p₁`, `p₂` on
  two levels `P = 1 - 4p₁p₂ sin²(θ/2)`; equal weights reach zero, first at `T = πħ/(E₂-E₁)`,
  which attains the bound.
* `three_level_survival` : three equal, evenly spaced levels are first orthogonal at `θ = 2π/3`.

## Hypotheses

`H` and `A` are bounded self-adjoint operators and `ψ₀` has norm one.

### `PhyslibQuantumMechanics.Dynamics.inner_symm_of_isSelfAdjoint`

```lean
theorem PhyslibQuantumMechanics.Dynamics.inner_symm_of_isSelfAdjoint.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →L[ℂ] E}
  (hA : IsSelfAdjoint A) (x y : E) : inner ℂ (A x) y = inner ℂ x (A y)
```

Hypotheses:

- `[CompleteSpace E]`
- `hA : IsSelfAdjoint A`

### `PhyslibQuantumMechanics.Dynamics.mean`

The real average `⟨A⟩ = Re ⟨ψ, A ψ⟩`.

```lean
def PhyslibQuantumMechanics.Dynamics.mean.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (A : E →L[ℂ] E) (ψ : E) : ℝ
```

Definition:

```lean
noncomputable def mean (A : E →L[ℂ] E) (ψ : E) : ℝ := (⟪ψ, A ψ⟫).re
```

### `PhyslibQuantumMechanics.Dynamics.spread`

The spread `ΔA = ‖(A - ⟨A⟩) ψ‖`.

```lean
def PhyslibQuantumMechanics.Dynamics.spread.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (A : E →L[ℂ] E) (ψ : E) : ℝ
```

Definition:

```lean
noncomputable def spread (A : E →L[ℂ] E) (ψ : E) : ℝ := ‖A ψ - (mean A ψ : ℂ) • ψ‖
```

### `PhyslibQuantumMechanics.Dynamics.spread_nonneg`

```lean
theorem PhyslibQuantumMechanics.Dynamics.spread_nonneg.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (A : E →L[ℂ] E) (ψ : E) : 0 ≤ PhyslibQuantumMechanics.Dynamics.spread A ψ
```

### `PhyslibQuantumMechanics.Dynamics.inner_eq_mean`

For a self-adjoint `A` the average is real.

```lean
theorem PhyslibQuantumMechanics.Dynamics.inner_eq_mean.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (ψ : E) :
  inner ℂ ψ (A ψ) = ↑(PhyslibQuantumMechanics.Dynamics.mean A ψ)
```

Hypotheses:

- `[CompleteSpace E]`
- `hA : IsSelfAdjoint A`

### `PhyslibQuantumMechanics.Dynamics.spread_sq`

`(ΔA)² = ‖Aψ‖² - ⟨A⟩²` for a unit vector.

```lean
theorem PhyslibQuantumMechanics.Dynamics.spread_sq.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) {ψ : E}
  (hψ : ‖ψ‖ = 1) :
  PhyslibQuantumMechanics.Dynamics.spread A ψ ^ 2 =
    ‖A ψ‖ ^ 2 - PhyslibQuantumMechanics.Dynamics.mean A ψ ^ 2
```

Hypotheses:

- `[CompleteSpace E]`
- `hA : IsSelfAdjoint A`
- `hψ : ‖ψ‖ = 1`

## A. What stays constant

### `PhyslibQuantumMechanics.Dynamics.expectation_const_of_commute`

**Conserved averages.** If `A` commutes with `H`, then `⟨A⟩` is constant.

```lean
theorem PhyslibQuantumMechanics.Dynamics.expectation_const_of_commute.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ħ : ℝ} {H A : E →L[ℂ] E}
  (hH : IsSelfAdjoint H) (h : Commute H A) (ψ₀ : E) (t : ℝ) :
  inner ℂ ((PhyslibQuantumMechanics.Dynamics.evol ħ H t) ψ₀)
      (A ((PhyslibQuantumMechanics.Dynamics.evol ħ H t) ψ₀)) =
    inner ℂ ψ₀ (A ψ₀)
```

Hypotheses:

- `[CompleteSpace E]`
- `hH : IsSelfAdjoint H`
- `h : Commute H A`

### `PhyslibQuantumMechanics.Dynamics.expectation_eigenvector_const`

**Stationary states.** In an energy eigenstate every average is constant, also when `A` does
not commute with `H`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.expectation_eigenvector_const.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ħ : ℝ} {H : E →L[ℂ] E} {φ : E}
  {e : ℝ} (h : H φ = ↑e • φ) (A : E →L[ℂ] E) (t : ℝ) :
  inner ℂ ((PhyslibQuantumMechanics.Dynamics.evol ħ H t) φ)
      (A ((PhyslibQuantumMechanics.Dynamics.evol ħ H t) φ)) =
    inner ℂ φ (A φ)
```

Hypotheses:

- `[CompleteSpace E]`
- `h : H φ = ↑e • φ`

### `PhyslibQuantumMechanics.Dynamics.mean_evol`

`⟨H⟩` is constant.

```lean
theorem PhyslibQuantumMechanics.Dynamics.mean_evol.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {ħ : ℝ} {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (ψ₀ : E)
  (t : ℝ) :
  PhyslibQuantumMechanics.Dynamics.mean H ((PhyslibQuantumMechanics.Dynamics.evol ħ H t) ψ₀) =
    PhyslibQuantumMechanics.Dynamics.mean H ψ₀
```

Hypotheses:

- `[CompleteSpace E]`
- `hH : IsSelfAdjoint H`

### `PhyslibQuantumMechanics.Dynamics.spread_evol`

The energy spread is constant.

```lean
theorem PhyslibQuantumMechanics.Dynamics.spread_evol.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {ħ : ℝ} {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (ψ₀ : E)
  (t : ℝ) :
  PhyslibQuantumMechanics.Dynamics.spread H ((PhyslibQuantumMechanics.Dynamics.evol ħ H t) ψ₀) =
    PhyslibQuantumMechanics.Dynamics.spread H ψ₀
```

Hypotheses:

- `[CompleteSpace E]`
- `hH : IsSelfAdjoint H`

## B. The energy-time relation

### `PhyslibQuantumMechanics.Dynamics.norm_inner_commutator_le`

`|⟨[H, A]⟩| ≤ 2 ΔA ΔH`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.norm_inner_commutator_le.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {H A : E →L[ℂ] E}
  (hH : IsSelfAdjoint H) (hA : IsSelfAdjoint A) (ψ : E) :
  ‖inner ℂ ψ ((H * A - A * H) ψ)‖ ≤
    2 * (PhyslibQuantumMechanics.Dynamics.spread A ψ * PhyslibQuantumMechanics.Dynamics.spread H ψ)
```

Hypotheses:

- `[CompleteSpace E]`
- `hH : IsSelfAdjoint H`
- `hA : IsSelfAdjoint A`

### `PhyslibQuantumMechanics.Dynamics.hasDerivAt_mean`

```lean
theorem PhyslibQuantumMechanics.Dynamics.hasDerivAt_mean.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {ħ : ℝ} {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
  (A : E →L[ℂ] E) (ψ₀ : E) (t : ℝ) :
  HasDerivAt
    (fun s =>
      PhyslibQuantumMechanics.Dynamics.mean A ((PhyslibQuantumMechanics.Dynamics.evol ħ H s) ψ₀))
    (Complex.I / ↑ħ *
        inner ℂ ((PhyslibQuantumMechanics.Dynamics.evol ħ H t) ψ₀)
          ((H * A - A * H) ((PhyslibQuantumMechanics.Dynamics.evol ħ H t) ψ₀))).re
    t
```

Hypotheses:

- `[CompleteSpace E]`
- `hH : IsSelfAdjoint H`

### `PhyslibQuantumMechanics.Dynamics.abs_deriv_mean_le`

**Energy-time relation.** `|d⟨A⟩/dt| ≤ (2/ħ) ΔA ΔE`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.abs_deriv_mean_le.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {ħ : ℝ} {H A : E →L[ℂ] E} (hħ : 0 < ħ)
  (hH : IsSelfAdjoint H) (hA : IsSelfAdjoint A) (ψ₀ : E) (t : ℝ) :
  |deriv
        (fun s =>
          PhyslibQuantumMechanics.Dynamics.mean A
            ((PhyslibQuantumMechanics.Dynamics.evol ħ H s) ψ₀))
        t| ≤
    2 / ħ *
      (PhyslibQuantumMechanics.Dynamics.spread A
          ((PhyslibQuantumMechanics.Dynamics.evol ħ H t) ψ₀) *
        PhyslibQuantumMechanics.Dynamics.spread H ψ₀)
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `hH : IsSelfAdjoint H`
- `hA : IsSelfAdjoint A`

### `PhyslibQuantumMechanics.Dynamics.uncertainty_energy`

The same as `(ħ/2) |d⟨A⟩/dt| ≤ ΔA ΔE`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.uncertainty_energy.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {ħ : ℝ} {H A : E →L[ℂ] E} (hħ : 0 < ħ)
  (hH : IsSelfAdjoint H) (hA : IsSelfAdjoint A) (ψ₀ : E) (t : ℝ) :
  ħ / 2 *
      |deriv
          (fun s =>
            PhyslibQuantumMechanics.Dynamics.mean A
              ((PhyslibQuantumMechanics.Dynamics.evol ħ H s) ψ₀))
          t| ≤
    PhyslibQuantumMechanics.Dynamics.spread A ((PhyslibQuantumMechanics.Dynamics.evol ħ H t) ψ₀) *
      PhyslibQuantumMechanics.Dynamics.spread H ψ₀
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `hH : IsSelfAdjoint H`
- `hA : IsSelfAdjoint A`

## C. How fast a state can leave itself

### `PhyslibQuantumMechanics.Dynamics.projector`

The projector `|φ⟩⟨φ|`.

```lean
def PhyslibQuantumMechanics.Dynamics.projector.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (φ : E) : E →L[ℂ] E
```

Definition:

```lean
noncomputable def projector (φ : E) : E →L[ℂ] E := (innerSL ℂ φ).smulRight φ
```

### `PhyslibQuantumMechanics.Dynamics.projector_apply`

```lean
theorem PhyslibQuantumMechanics.Dynamics.projector_apply.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (φ ψ : E) :
  (PhyslibQuantumMechanics.Dynamics.projector φ) ψ = inner ℂ φ ψ • φ
```

### `PhyslibQuantumMechanics.Dynamics.isSelfAdjoint_projector`

```lean
theorem PhyslibQuantumMechanics.Dynamics.isSelfAdjoint_projector.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] (φ : E) :
  IsSelfAdjoint (PhyslibQuantumMechanics.Dynamics.projector φ)
```

Hypotheses:

- `[CompleteSpace E]`

### `PhyslibQuantumMechanics.Dynamics.survival`

The probability `P(t) = |⟨ψ₀, ψ(t)⟩|²` to find the initial state again.

```lean
def PhyslibQuantumMechanics.Dynamics.survival.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (ħ : ℝ) (H : E →L[ℂ] E) (ψ₀ : E) (t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def survival (ħ : ℝ) (H : E →L[ℂ] E) (ψ₀ : E) (t : ℝ) : ℝ :=
  ‖⟪ψ₀, evol ħ H t ψ₀⟫‖ ^ 2
```

### `PhyslibQuantumMechanics.Dynamics.mean_projector`

```lean
theorem PhyslibQuantumMechanics.Dynamics.mean_projector.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (φ ψ : E) :
  PhyslibQuantumMechanics.Dynamics.mean (PhyslibQuantumMechanics.Dynamics.projector φ) ψ =
    ‖inner ℂ φ ψ‖ ^ 2
```

### `PhyslibQuantumMechanics.Dynamics.survival_nonneg`

```lean
theorem PhyslibQuantumMechanics.Dynamics.survival_nonneg.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {H : E →L[ℂ] E} (ψ₀ : E) (t : ℝ) :
  0 ≤ PhyslibQuantumMechanics.Dynamics.survival ħ H ψ₀ t
```

### `PhyslibQuantumMechanics.Dynamics.survival_le_one`

```lean
theorem PhyslibQuantumMechanics.Dynamics.survival_le_one.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {ħ : ℝ} {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) {ψ₀ : E}
  (h1 : ‖ψ₀‖ = 1) (t : ℝ) : PhyslibQuantumMechanics.Dynamics.survival ħ H ψ₀ t ≤ 1
```

Hypotheses:

- `[CompleteSpace E]`
- `hH : IsSelfAdjoint H`
- `h1 : ‖ψ₀‖ = 1`

### `PhyslibQuantumMechanics.Dynamics.differentiableAt_survival`

```lean
theorem PhyslibQuantumMechanics.Dynamics.differentiableAt_survival.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ħ : ℝ} {H : E →L[ℂ] E}
  (hH : IsSelfAdjoint H) (ψ₀ : E) (t : ℝ) :
  DifferentiableAt ℝ (PhyslibQuantumMechanics.Dynamics.survival ħ H ψ₀) t
```

Hypotheses:

- `[CompleteSpace E]`
- `hH : IsSelfAdjoint H`

### `PhyslibQuantumMechanics.Dynamics.abs_deriv_survival_le`

**The speed limit.** `|dP/dt| ≤ (2ΔE/ħ) √(P(1-P))`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.abs_deriv_survival_le.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {ħ : ℝ} {H : E →L[ℂ] E} (hħ : 0 < ħ)
  (hH : IsSelfAdjoint H) {ψ₀ : E} (h1 : ‖ψ₀‖ = 1) (t : ℝ) :
  |deriv (PhyslibQuantumMechanics.Dynamics.survival ħ H ψ₀) t| ≤
    2 * PhyslibQuantumMechanics.Dynamics.spread H ψ₀ / ħ *
      √(PhyslibQuantumMechanics.Dynamics.survival ħ H ψ₀ t *
          (1 - PhyslibQuantumMechanics.Dynamics.survival ħ H ψ₀ t))
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `hH : IsSelfAdjoint H`
- `h1 : ‖ψ₀‖ = 1`

### `PhyslibQuantumMechanics.Dynamics.orthogonal_time`

**Mandelstam-Tamm bound.** If the state is orthogonal to the initial one at a time `T ≥ 0`,
then `πħ/2 ≤ ΔE T`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.orthogonal_time.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {ħ : ℝ} {H : E →L[ℂ] E} (hħ : 0 < ħ)
  (hH : IsSelfAdjoint H) {ψ₀ : E} (h1 : ‖ψ₀‖ = 1) {T : ℝ} (hT : 0 ≤ T)
  (h0 : inner ℂ ψ₀ ((PhyslibQuantumMechanics.Dynamics.evol ħ H T) ψ₀) = 0) :
  Real.pi * ħ / 2 ≤ PhyslibQuantumMechanics.Dynamics.spread H ψ₀ * T
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `hH : IsSelfAdjoint H`
- `h1 : ‖ψ₀‖ = 1`
- `hT : 0 ≤ T`
- `h0 : inner ℂ ψ₀ ((PhyslibQuantumMechanics.Dynamics.evol ħ H T) ψ₀) = 0`

## D. Two and three levels

### `PhyslibQuantumMechanics.Dynamics.two_level_survival`

**Survival of a two-level state.** With weights `p₁ + p₂ = 1` and relative phase `θ`,
`|p₁ + p₂ e^{-iθ}|² = 1 - 4p₁p₂ sin²(θ/2)`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.two_level_survival {p₁ p₂ : ℝ} (hp : p₁ + p₂ = 1) (θ : ℝ) :
  Complex.normSq (↑p₁ + ↑p₂ * Complex.exp (-(↑θ * Complex.I))) =
    1 - 4 * p₁ * p₂ * Real.sin (θ / 2) ^ 2
```

Hypotheses:

- `hp : p₁ + p₂ = 1`

### `PhyslibQuantumMechanics.Dynamics.two_level_survival_ge`

The survival never drops below `(p₁ - p₂)²`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.two_level_survival_ge {p₁ p₂ : ℝ} (hp : p₁ + p₂ = 1) (h₁ : 0 ≤ p₁)
  (h₂ : 0 ≤ p₂) (θ : ℝ) :
  (p₁ - p₂) ^ 2 ≤ Complex.normSq (↑p₁ + ↑p₂ * Complex.exp (-(↑θ * Complex.I)))
```

Hypotheses:

- `hp : p₁ + p₂ = 1`
- `h₁ : 0 ≤ p₁`
- `h₂ : 0 ≤ p₂`

### `PhyslibQuantumMechanics.Dynamics.two_level_survival_min`

The lowest survival `(p₁ - p₂)²` is reached at `θ = π`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.two_level_survival_min {p₁ p₂ : ℝ} (hp : p₁ + p₂ = 1) :
  Complex.normSq (↑p₁ + ↑p₂ * Complex.exp (-(↑Real.pi * Complex.I))) = (p₁ - p₂) ^ 2
```

Hypotheses:

- `hp : p₁ + p₂ = 1`

### `PhyslibQuantumMechanics.Dynamics.two_level_survival_equal`

With equal weights the survival is `cos²(θ/2)`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.two_level_survival_equal (θ : ℝ) :
  Complex.normSq (↑(1 / 2) + ↑(1 / 2) * Complex.exp (-(↑θ * Complex.I))) = Real.cos (θ / 2) ^ 2
```

### `PhyslibQuantumMechanics.Dynamics.two_level_orthogonal_iff`

Two levels can reach an orthogonal state only with equal weights.

```lean
theorem PhyslibQuantumMechanics.Dynamics.two_level_orthogonal_iff {p₁ p₂ : ℝ} (hp : p₁ + p₂ = 1)
  (h₁ : 0 ≤ p₁) (h₂ : 0 ≤ p₂) : (∃ θ, ↑p₁ + ↑p₂ * Complex.exp (-(↑θ * Complex.I)) = 0) ↔ p₁ = p₂
```

Hypotheses:

- `hp : p₁ + p₂ = 1`
- `h₁ : 0 ≤ p₁`
- `h₂ : 0 ≤ p₂`

### `PhyslibQuantumMechanics.Dynamics.two_level_first_zero`

With equal weights the overlap is not zero before the relative phase reaches `π`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.two_level_first_zero {θ : ℝ} (h0 : 0 ≤ θ) (hθ : θ < Real.pi) :
  Complex.normSq (↑(1 / 2) + ↑(1 / 2) * Complex.exp (-(↑θ * Complex.I))) ≠ 0
```

Hypotheses:

- `h0 : 0 ≤ θ`
- `hθ : θ < Real.pi`

### `PhyslibQuantumMechanics.Dynamics.two_level_limit`

**Two equal levels attain the bound.** With `ΔE = (E₂-E₁)/2` and the time `T = πħ/(E₂-E₁)` at
which the relative phase is `π`, `ΔE T = πħ/2`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.two_level_limit {E₁ E₂ : ℝ} (h : E₁ < E₂) (ħ : ℝ) :
  (E₂ - E₁) / 2 * (Real.pi * ħ / (E₂ - E₁)) = Real.pi * ħ / 2
```

Hypotheses:

- `h : E₁ < E₂`

### `PhyslibQuantumMechanics.Dynamics.three_level_survival`

**Three equal, evenly spaced levels.** `|1 + e^{-iθ} + e^{-2iθ}|²/9 = (1 + 2cos θ)²/9`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.three_level_survival (θ : ℝ) :
  Complex.normSq (1 + Complex.exp (-(↑θ * Complex.I)) + Complex.exp (-(2 * ↑θ * Complex.I))) / 9 =
    (1 + 2 * Real.cos θ) ^ 2 / 9
```

### `PhyslibQuantumMechanics.Dynamics.three_level_first_zero`

Three equal levels are orthogonal to the start at `θ = 2π/3` and at no earlier phase, so the
first time is `2πħ/(3δ)` for a spacing `δ`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.three_level_first_zero :
  (1 + 2 * Real.cos (2 * Real.pi / 3)) ^ 2 / 9 = 0 ∧
    ∀ (θ : ℝ), 0 ≤ θ → θ < 2 * Real.pi / 3 → 0 < (1 + 2 * Real.cos θ) ^ 2 / 9
```
