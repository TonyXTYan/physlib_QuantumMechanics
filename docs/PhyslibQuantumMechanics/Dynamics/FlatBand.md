# A discrete state coupled to a band of constant spectral weight

Module `PhyslibQuantumMechanics.Dynamics.FlatBand`, source [`PhyslibQuantumMechanics/Dynamics/FlatBand.lean`](../../../PhyslibQuantumMechanics/Dynamics/FlatBand.lean).

## Overview

On the interval `[-1,1]` the free Hamiltonian multiplies by energy. On the
orthogonal complement it vanishes. The initial state is a unit vector supported
on `[2,3]`. A rank-two perturbation couples this state to the constant function
on the energy band. Only this one direction in the zero-energy subspace couples
to the band.

## Key results

* `selfAdjoint_H₀` and `selfAdjoint_V` establish self-adjointness of both operators.
* `norm_x`, `H₀_x` and `inner_x_V_x` give the initial conditions.
* `correlation` derives the spectral representation with unit weight on the band.
* `goldenRule` gives the coefficient 2π for the exact probability of leaving x.
* `inverse_square` exhibits the limit with coupling 1/t².

## Hypotheses

The Hilbert space is complex L² of the real line with Lebesgue measure. Both
operators are bounded and the units are chosen so that ħ = 1.

### `PhyslibQuantumMechanics.Dynamics.FlatBand.Space`

Energy representation, including an auxiliary region for the initial state.

```lean
abbrev PhyslibQuantumMechanics.Dynamics.FlatBand.Space : AddSubgroup (ℝ →ₘ[MeasureTheory.volume] ℂ)
```

Definition:

```lean
abbrev Space := Lp ℂ 2 (volume : Measure ℝ)
```

### `PhyslibQuantumMechanics.Dynamics.FlatBand.W`

Unit spectral weight on the closed energy interval and zero elsewhere.

```lean
def PhyslibQuantumMechanics.Dynamics.FlatBand.W : ℝ → ℝ
```

Definition:

```lean
def W : ℝ → ℝ := (Icc (-1) 1).indicator fun _ => 1
```

### `PhyslibQuantumMechanics.Dynamics.FlatBand.measurable_W`

The density is measurable.

```lean
theorem PhyslibQuantumMechanics.Dynamics.FlatBand.measurable_W :
  Measurable PhyslibQuantumMechanics.Dynamics.FlatBand.W
```

### `PhyslibQuantumMechanics.Dynamics.FlatBand.integrable_W`

The band has finite width, so the density is integrable.

```lean
theorem PhyslibQuantumMechanics.Dynamics.FlatBand.integrable_W :
  MeasureTheory.Integrable PhyslibQuantumMechanics.Dynamics.FlatBand.W MeasureTheory.volume
```

### `PhyslibQuantumMechanics.Dynamics.FlatBand.abs_W_le_one`

The spectral density is bounded by one at every energy.

```lean
theorem PhyslibQuantumMechanics.Dynamics.FlatBand.abs_W_le_one (e : ℝ) :
  |PhyslibQuantumMechanics.Dynamics.FlatBand.W e| ≤ 1
```

### `PhyslibQuantumMechanics.Dynamics.FlatBand.continuousAt_W`

The density is continuous at the initial energy.

```lean
theorem PhyslibQuantumMechanics.Dynamics.FlatBand.continuousAt_W :
  ContinuousAt PhyslibQuantumMechanics.Dynamics.FlatBand.W 0
```

### `PhyslibQuantumMechanics.Dynamics.FlatBand.W_zero`

There is nonzero spectral weight at resonance.

```lean
theorem PhyslibQuantumMechanics.Dynamics.FlatBand.W_zero : PhyslibQuantumMechanics.Dynamics.FlatBand.W 0 = 1
```

### `PhyslibQuantumMechanics.Dynamics.FlatBand.x`

The normalised incoming state, supported away from the band.

```lean
def PhyslibQuantumMechanics.Dynamics.FlatBand.x : ↥PhyslibQuantumMechanics.Dynamics.FlatBand.Space
```

Definition:

```lean
def x : Space := indicatorConstLp 2 (measurableSet_Icc (a := (2 : ℝ)) (b := 3))
  measure_Icc_lt_top.ne 1
```

### `PhyslibQuantumMechanics.Dynamics.FlatBand.band`

The constant vector on the band, with squared norm two.

```lean
def PhyslibQuantumMechanics.Dynamics.FlatBand.band : ↥PhyslibQuantumMechanics.Dynamics.FlatBand.Space
```

Definition:

```lean
def band : Space := indicatorConstLp 2 (measurableSet_Icc (a := (-1 : ℝ)) (b := 1))
  measure_Icc_lt_top.ne 1
```

### `PhyslibQuantumMechanics.Dynamics.FlatBand.norm_x`

The incoming interval has length one.

```lean
theorem PhyslibQuantumMechanics.Dynamics.FlatBand.norm_x : ‖PhyslibQuantumMechanics.Dynamics.FlatBand.x‖ = 1
```

### `PhyslibQuantumMechanics.Dynamics.FlatBand.V`

The two-way coupling between the incoming state and the constant band vector.

```lean
def PhyslibQuantumMechanics.Dynamics.FlatBand.V :
  ↥PhyslibQuantumMechanics.Dynamics.FlatBand.Space →L[ℂ]
    ↥PhyslibQuantumMechanics.Dynamics.FlatBand.Space
```

Definition:

```lean
def V : Space →L[ℂ] Space :=
  InnerProductSpace.rankOne ℂ band x + InnerProductSpace.rankOne ℂ x band
```

### `PhyslibQuantumMechanics.Dynamics.FlatBand.selfAdjoint_V`

The two terms in the coupling are adjoints of each other.

```lean
theorem PhyslibQuantumMechanics.Dynamics.FlatBand.selfAdjoint_V :
  IsSelfAdjoint PhyslibQuantumMechanics.Dynamics.FlatBand.V
```

### `PhyslibQuantumMechanics.Dynamics.FlatBand.V_x`

Acting on the incoming state gives the constant band vector.

```lean
theorem PhyslibQuantumMechanics.Dynamics.FlatBand.V_x :
  PhyslibQuantumMechanics.Dynamics.FlatBand.V PhyslibQuantumMechanics.Dynamics.FlatBand.x =
    PhyslibQuantumMechanics.Dynamics.FlatBand.band
```

### `PhyslibQuantumMechanics.Dynamics.FlatBand.inner_x_V_x`

The perturbation has no diagonal amplitude on the initial state.

```lean
theorem PhyslibQuantumMechanics.Dynamics.FlatBand.inner_x_V_x :
  inner ℂ PhyslibQuantumMechanics.Dynamics.FlatBand.x
      (PhyslibQuantumMechanics.Dynamics.FlatBand.V PhyslibQuantumMechanics.Dynamics.FlatBand.x) =
    0
```

### `PhyslibQuantumMechanics.Dynamics.FlatBand.H₀`

Multiplication by the energy on the band, extended by zero off the band.

```lean
def PhyslibQuantumMechanics.Dynamics.FlatBand.H₀ :
  ↥PhyslibQuantumMechanics.Dynamics.FlatBand.Space →L[ℂ]
    ↥PhyslibQuantumMechanics.Dynamics.FlatBand.Space
```

Definition:

```lean
def H₀ : Space →L[ℂ] Space := energyMap.mkContinuous 1 (by
  intro φ
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [mulEnergy_ae φ] with e he
  exact he ▸ mul_bound φ e)
```

### `PhyslibQuantumMechanics.Dynamics.FlatBand.selfAdjoint_H₀`

The free Hamiltonian multiplies by a real function.

```lean
theorem PhyslibQuantumMechanics.Dynamics.FlatBand.selfAdjoint_H₀ :
  IsSelfAdjoint PhyslibQuantumMechanics.Dynamics.FlatBand.H₀
```

### `PhyslibQuantumMechanics.Dynamics.FlatBand.H₀_x`

The initial state is an eigenvector at energy zero.

```lean
theorem PhyslibQuantumMechanics.Dynamics.FlatBand.H₀_x :
  PhyslibQuantumMechanics.Dynamics.FlatBand.H₀ PhyslibQuantumMechanics.Dynamics.FlatBand.x = 0
```

### `PhyslibQuantumMechanics.Dynamics.FlatBand.correlation`

**The free correlation is the Fourier integral of the band density.**
The initial energy is zero and ħ = 1.

```lean
theorem PhyslibQuantumMechanics.Dynamics.FlatBand.correlation (s : ℝ) :
  inner ℂ (PhyslibQuantumMechanics.Dynamics.FlatBand.V PhyslibQuantumMechanics.Dynamics.FlatBand.x)
      ((PhyslibQuantumMechanics.Dynamics.evol 1 PhyslibQuantumMechanics.Dynamics.FlatBand.H₀ (-s))
        (PhyslibQuantumMechanics.Dynamics.FlatBand.V PhyslibQuantumMechanics.Dynamics.FlatBand.x)) =
    ∫ (e : ℝ),
      ↑(PhyslibQuantumMechanics.Dynamics.FlatBand.W e) * Complex.exp (Complex.I * ↑(e / 1) * ↑s)
```

### `PhyslibQuantumMechanics.Dynamics.FlatBand.goldenRule`

**A nonzero golden-rule coefficient.** Fix the coupling during each run.
As the duration increases and the product of coupling and duration tends to
zero, the scaled departure probability tends to 2π.

```lean
theorem PhyslibQuantumMechanics.Dynamics.FlatBand.goldenRule {g : ℝ → ℝ}
  (hg : ∀ᶠ (t : ℝ) in Filter.atTop, 0 < g t)
  (hs : Filter.Tendsto (fun t => g t * t) Filter.atTop (nhds 0)) :
  Filter.Tendsto
    (fun t =>
      PhyslibQuantumMechanics.Dynamics.Transitions.departure 1
          PhyslibQuantumMechanics.Dynamics.FlatBand.H₀ PhyslibQuantumMechanics.Dynamics.FlatBand.V
          PhyslibQuantumMechanics.Dynamics.FlatBand.x (g t) t /
        (g t ^ 2 * t))
    Filter.atTop (nhds (2 * Real.pi))
```

Hypotheses:

- `hg : ∀ᶠ (t : ℝ) in Filter.atTop, 0 < g t`
- `hs : Filter.Tendsto (fun t => g t * t) Filter.atTop (nhds 0)`

### `PhyslibQuantumMechanics.Dynamics.FlatBand.inverse_square`

A family of experiments with coupling 1/t² and duration t. The departure
probability times t³ tends to 2π, with no remaining spectral hypotheses.

```lean
theorem PhyslibQuantumMechanics.Dynamics.FlatBand.inverse_square :
  Filter.Tendsto
    (fun t =>
      PhyslibQuantumMechanics.Dynamics.Transitions.departure 1
          PhyslibQuantumMechanics.Dynamics.FlatBand.H₀ PhyslibQuantumMechanics.Dynamics.FlatBand.V
          PhyslibQuantumMechanics.Dynamics.FlatBand.x (1 / t ^ 2) t *
        t ^ 3)
    Filter.atTop (nhds (2 * Real.pi))
```
