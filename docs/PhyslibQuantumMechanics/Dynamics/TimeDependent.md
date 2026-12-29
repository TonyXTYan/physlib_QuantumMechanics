# A linear equation of motion whose generator changes in time

Module `PhyslibQuantumMechanics.Dynamics.TimeDependent`, source [`PhyslibQuantumMechanics/Dynamics/TimeDependent.lean`](../../../PhyslibQuantumMechanics/Dynamics/TimeDependent.lean).

## Overview

`TimeEvolution` treats a Hamiltonian that stays the same. Here the generator `A t` may change, and `x' = A(t) x` has no solution in
closed form.

## Key results

* `exists_solution` : **`x' = A(t) x` has a solution for all times** and any start, if `A` is continuous and bounded.
* `exists_solution_of_continuous_apply` : it suffices that `A(t) x(t)` is continuous along every
  continuous path, as for the interaction picture of the infinite Bragg ladder.
* `sqrt_le_add_integral`, `sqrt_le_integral` : the square root of a quantity whose rate is at most `2g√F` changes by at most `∫ g`.

## Hypotheses

The generator is a bounded operator on a complete space, with one bound for all times.

### `PhyslibQuantumMechanics.Dynamics.exists_solution_of_continuous_apply`

A uniformly bounded linear generator continuous along paths gives a global solution.
This includes generators whose dependence on time need not be continuous in operator norm.

```lean
theorem PhyslibQuantumMechanics.Dynamics.exists_solution_of_continuous_apply.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {A : ℝ → E →L[ℝ] E}
  (cA : ∀ (x : ℝ → E), Continuous x → Continuous fun t => (A t) (x t)) {C : ℝ}
  (hC : ∀ (t : ℝ), ‖A t‖ ≤ C) (x₀ : E) : ∃ α, α 0 = x₀ ∧ ∀ (t : ℝ), HasDerivAt α ((A t) (α t)) t
```

Hypotheses:

- `[CompleteSpace E]`
- `cA : ∀ (x : ℝ → E), Continuous x → Continuous fun t => (A t) (x t)`
- `hC : ∀ (t : ℝ), ‖A t‖ ≤ C`

### `PhyslibQuantumMechanics.Dynamics.exists_solution`

A linear equation with a bounded generator continuous in operator norm has a solution for all times.

```lean
theorem PhyslibQuantumMechanics.Dynamics.exists_solution.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {A : ℝ → E →L[ℝ] E} (cA : Continuous A) {C : ℝ}
  (hC : ∀ (t : ℝ), ‖A t‖ ≤ C) (x₀ : E) : ∃ α, α 0 = x₀ ∧ ∀ (t : ℝ), HasDerivAt α ((A t) (α t)) t
```

Hypotheses:

- `[CompleteSpace E]`
- `cA : Continuous A`
- `hC : ∀ (t : ℝ), ‖A t‖ ≤ C`

### `PhyslibQuantumMechanics.Dynamics.sqrt_le_add_integral`

**A bound on the growth.** If `F ≥ 0` changes at a rate of at most `2g√F`, then `√F` changes by at most `∫ g`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.sqrt_le_add_integral {F F' g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
  (F0 : ∀ (s : ℝ), 0 ≤ F s) (dF : ∀ s ∈ Set.Icc a b, HasDerivAt F (F' s) s) (cg : Continuous g)
  (g0 : ∀ (s : ℝ), 0 ≤ g s) (hF' : ∀ s ∈ Set.Icc a b, |F' s| ≤ 2 * g s * √(F s)) :
  √(F a) ≤ √(F b) + ∫ (s : ℝ) in a..b, g s
```

Hypotheses:

- `hab : a ≤ b`
- `F0 : ∀ (s : ℝ), 0 ≤ F s`
- `dF : ∀ s ∈ Set.Icc a b, HasDerivAt F (F' s) s`
- `cg : Continuous g`
- `g0 : ∀ (s : ℝ), 0 ≤ g s`
- `hF' : ∀ s ∈ Set.Icc a b, |F' s| ≤ 2 * g s * √(F s)`

### `PhyslibQuantumMechanics.Dynamics.sqrt_le_integral`

The same for a quantity that vanishes at the time `b`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.sqrt_le_integral {F F' g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
  (F0 : ∀ (s : ℝ), 0 ≤ F s) (dF : ∀ s ∈ Set.Icc a b, HasDerivAt F (F' s) s) (cg : Continuous g)
  (g0 : ∀ (s : ℝ), 0 ≤ g s) (hF' : ∀ s ∈ Set.Icc a b, |F' s| ≤ 2 * g s * √(F s)) (hb : F b = 0) :
  √(F a) ≤ ∫ (s : ℝ) in a..b, g s
```

Hypotheses:

- `hab : a ≤ b`
- `F0 : ∀ (s : ℝ), 0 ≤ F s`
- `dF : ∀ s ∈ Set.Icc a b, HasDerivAt F (F' s) s`
- `cg : Continuous g`
- `g0 : ∀ (s : ℝ), 0 ≤ g s`
- `hF' : ∀ s ∈ Set.Icc a b, |F' s| ≤ 2 * g s * √(F s)`
- `hb : F b = 0`
