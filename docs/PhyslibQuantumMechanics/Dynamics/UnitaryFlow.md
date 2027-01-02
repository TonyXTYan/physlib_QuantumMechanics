# A unitary flow from the inverse of its generator

Module `PhyslibQuantumMechanics.Dynamics.UnitaryFlow`, source [`PhyslibQuantumMechanics/Dynamics/UnitaryFlow.lean`](../../../PhyslibQuantumMechanics/Dynamics/UnitaryFlow.lean).

## Overview

Let `R` be a bounded self-adjoint operator whose values come close to every vector. The function `x e^{-it/x}` is
continuous, also at zero, so `R e^{-it/R}` is defined by the continuous functional calculus. It keeps the norm of
`R x`, so there is a map `U t` with `U t (R x) = R e^{-it/R} x`. These maps are the flow in time with the generator
`1/R`.

The same file is in `physlib_ColdAtoms` as `Scattering/UnitaryFlow`. It is repeated here because that
library builds on this one.

## Key results

* `damped`, `smoothed` : `x e^{-it/x}` and `R e^{-it/R}`.
* `norm_smoothed` : `‖R e^{-it/R} x‖ = ‖R x‖`.
* `hasDerivAt_smoothed` : the slope of `R² e^{-it/R} x` in time is `-i R e^{-it/R} x`.
* `exists_flow` : **the flow**: linear, keeps the norm, adds up in time, continuous in time, and
  `i ∂(R U)/∂t = U`.

### `PhyslibQuantumMechanics.Dynamics.UnitaryFlow.phase`

The phase `e^{-it/x}`.

```lean
def PhyslibQuantumMechanics.Dynamics.UnitaryFlow.phase (t x : ℝ) : ℂ
```

Definition:

```lean
noncomputable def phase (t : ℝ) (x : ℝ) : ℂ := Complex.exp ((-(t / x) : ℝ) * Complex.I)
```

### `PhyslibQuantumMechanics.Dynamics.UnitaryFlow.norm_phase`

```lean
theorem PhyslibQuantumMechanics.Dynamics.UnitaryFlow.norm_phase (t x : ℝ) :
  ‖PhyslibQuantumMechanics.Dynamics.UnitaryFlow.phase t x‖ = 1
```

### `PhyslibQuantumMechanics.Dynamics.UnitaryFlow.phase_zero`

```lean
theorem PhyslibQuantumMechanics.Dynamics.UnitaryFlow.phase_zero (x : ℝ) :
  PhyslibQuantumMechanics.Dynamics.UnitaryFlow.phase 0 x = 1
```

### `PhyslibQuantumMechanics.Dynamics.UnitaryFlow.phase_mul`

```lean
theorem PhyslibQuantumMechanics.Dynamics.UnitaryFlow.phase_mul (s t x : ℝ) :
  PhyslibQuantumMechanics.Dynamics.UnitaryFlow.phase s x *
      PhyslibQuantumMechanics.Dynamics.UnitaryFlow.phase t x =
    PhyslibQuantumMechanics.Dynamics.UnitaryFlow.phase (s + t) x
```

### `PhyslibQuantumMechanics.Dynamics.UnitaryFlow.conj_phase_mul`

```lean
theorem PhyslibQuantumMechanics.Dynamics.UnitaryFlow.conj_phase_mul (t x : ℝ) :
  (starRingEnd ℂ) (PhyslibQuantumMechanics.Dynamics.UnitaryFlow.phase t x) *
      PhyslibQuantumMechanics.Dynamics.UnitaryFlow.phase t x =
    1
```

### `PhyslibQuantumMechanics.Dynamics.UnitaryFlow.continuousAt_phase`

```lean
theorem PhyslibQuantumMechanics.Dynamics.UnitaryFlow.continuousAt_phase (t : ℝ) {x : ℝ} (hx : x ≠ 0) :
  ContinuousAt (PhyslibQuantumMechanics.Dynamics.UnitaryFlow.phase t) x
```

Hypotheses:

- `hx : x ≠ 0`

### `PhyslibQuantumMechanics.Dynamics.UnitaryFlow.damped`

`x e^{-it/x}`, continued by zero.

```lean
def PhyslibQuantumMechanics.Dynamics.UnitaryFlow.damped (t : ℝ) (z : ℂ) : ℂ
```

Definition:

```lean
noncomputable def damped (t : ℝ) (z : ℂ) : ℂ := z.re * phase t z.re
```

### `PhyslibQuantumMechanics.Dynamics.UnitaryFlow.continuous_damped`

```lean
theorem PhyslibQuantumMechanics.Dynamics.UnitaryFlow.continuous_damped (t : ℝ) :
  Continuous (PhyslibQuantumMechanics.Dynamics.UnitaryFlow.damped t)
```

### `PhyslibQuantumMechanics.Dynamics.UnitaryFlow.norm_exp_sub_one_le`

`|e^{-iu} - 1| ≤ |u|`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.UnitaryFlow.norm_exp_sub_one_le (u : ℝ) :
  ‖Complex.exp (↑u * Complex.I) - 1‖ ≤ |u|
```

### `PhyslibQuantumMechanics.Dynamics.UnitaryFlow.norm_damped_sub_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.UnitaryFlow.norm_damped_sub_le (s t : ℝ) (z : ℂ) :
  ‖PhyslibQuantumMechanics.Dynamics.UnitaryFlow.damped s z -
        PhyslibQuantumMechanics.Dynamics.UnitaryFlow.damped t z‖ ≤
    |s - t|
```

### `PhyslibQuantumMechanics.Dynamics.UnitaryFlow.norm_exp_sub_one_sub_le`

`|e^{-iu} - 1 + iu| ≤ u²`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.UnitaryFlow.norm_exp_sub_one_sub_le (u : ℝ) :
  ‖Complex.exp (↑u * Complex.I) - 1 - ↑u * Complex.I‖ ≤ u ^ 2
```

### `PhyslibQuantumMechanics.Dynamics.UnitaryFlow.norm_damped_deriv_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.UnitaryFlow.norm_damped_deriv_le (s t : ℝ) (z : ℂ) :
  ‖↑z.re * PhyslibQuantumMechanics.Dynamics.UnitaryFlow.damped s z -
          ↑z.re * PhyslibQuantumMechanics.Dynamics.UnitaryFlow.damped t z -
        (↑(s - t) * -Complex.I) • PhyslibQuantumMechanics.Dynamics.UnitaryFlow.damped t z‖ ≤
    (s - t) ^ 2
```

### `PhyslibQuantumMechanics.Dynamics.UnitaryFlow.smoothed`

`R e^{-it/R}`.

```lean
def PhyslibQuantumMechanics.Dynamics.UnitaryFlow.smoothed.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (R : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H
```

Definition:

```lean
noncomputable def smoothed (R : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H := cfc (damped t) R
```

### `PhyslibQuantumMechanics.Dynamics.UnitaryFlow.eq_cfc_re`

```lean
theorem PhyslibQuantumMechanics.Dynamics.UnitaryFlow.eq_cfc_re.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H} (hR : IsSelfAdjoint R) :
  cfc (fun z => ↑z.re) R = R
```

Hypotheses:

- `[CompleteSpace H]`
- `hR : IsSelfAdjoint R`

### `PhyslibQuantumMechanics.Dynamics.UnitaryFlow.mul_smoothed`

```lean
theorem PhyslibQuantumMechanics.Dynamics.UnitaryFlow.mul_smoothed.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H}
  (hR : IsSelfAdjoint R) (t : ℝ) :
  R * PhyslibQuantumMechanics.Dynamics.UnitaryFlow.smoothed R t =
    cfc (fun z => ↑z.re * PhyslibQuantumMechanics.Dynamics.UnitaryFlow.damped t z) R
```

Hypotheses:

- `[CompleteSpace H]`
- `hR : IsSelfAdjoint R`

### `PhyslibQuantumMechanics.Dynamics.UnitaryFlow.smoothed_mul_smoothed`

```lean
theorem PhyslibQuantumMechanics.Dynamics.UnitaryFlow.smoothed_mul_smoothed.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H}
  (hR : IsSelfAdjoint R) (s t : ℝ) :
  PhyslibQuantumMechanics.Dynamics.UnitaryFlow.smoothed R s *
      PhyslibQuantumMechanics.Dynamics.UnitaryFlow.smoothed R t =
    R * PhyslibQuantumMechanics.Dynamics.UnitaryFlow.smoothed R (s + t)
```

Hypotheses:

- `[CompleteSpace H]`
- `hR : IsSelfAdjoint R`

### `PhyslibQuantumMechanics.Dynamics.UnitaryFlow.smoothed_comp`

```lean
theorem PhyslibQuantumMechanics.Dynamics.UnitaryFlow.smoothed_comp.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H}
  (hR : IsSelfAdjoint R) (s t : ℝ) (x : H) :
  (PhyslibQuantumMechanics.Dynamics.UnitaryFlow.smoothed R s)
      ((PhyslibQuantumMechanics.Dynamics.UnitaryFlow.smoothed R t) x) =
    R ((PhyslibQuantumMechanics.Dynamics.UnitaryFlow.smoothed R (s + t)) x)
```

Hypotheses:

- `[CompleteSpace H]`
- `hR : IsSelfAdjoint R`

### `PhyslibQuantumMechanics.Dynamics.UnitaryFlow.smoothed_apply_comm`

```lean
theorem PhyslibQuantumMechanics.Dynamics.UnitaryFlow.smoothed_apply_comm.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H} (t : ℝ) (x : H)
  (hR : IsSelfAdjoint R) :
  (PhyslibQuantumMechanics.Dynamics.UnitaryFlow.smoothed R t) (R x) =
    R ((PhyslibQuantumMechanics.Dynamics.UnitaryFlow.smoothed R t) x)
```

Hypotheses:

- `[CompleteSpace H]`
- `hR : IsSelfAdjoint R`

### `PhyslibQuantumMechanics.Dynamics.UnitaryFlow.smoothed_zero`

```lean
theorem PhyslibQuantumMechanics.Dynamics.UnitaryFlow.smoothed_zero.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H}
  (hR : IsSelfAdjoint R) : PhyslibQuantumMechanics.Dynamics.UnitaryFlow.smoothed R 0 = R
```

Hypotheses:

- `[CompleteSpace H]`
- `hR : IsSelfAdjoint R`

### `PhyslibQuantumMechanics.Dynamics.UnitaryFlow.norm_smoothed`

```lean
theorem PhyslibQuantumMechanics.Dynamics.UnitaryFlow.norm_smoothed.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H}
  (hR : IsSelfAdjoint R) (t : ℝ) (x : H) :
  ‖(PhyslibQuantumMechanics.Dynamics.UnitaryFlow.smoothed R t) x‖ = ‖R x‖
```

Hypotheses:

- `[CompleteSpace H]`
- `hR : IsSelfAdjoint R`

### `PhyslibQuantumMechanics.Dynamics.UnitaryFlow.norm_smoothed_sub_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.UnitaryFlow.norm_smoothed_sub_le.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H} (s t : ℝ)
  (x : H) :
  ‖(PhyslibQuantumMechanics.Dynamics.UnitaryFlow.smoothed R s) x -
        (PhyslibQuantumMechanics.Dynamics.UnitaryFlow.smoothed R t) x‖ ≤
    |s - t| * ‖x‖
```

Hypotheses:

- `[CompleteSpace H]`

### `PhyslibQuantumMechanics.Dynamics.UnitaryFlow.norm_cfc_comb_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.UnitaryFlow.norm_cfc_comb_le.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H}
  (hR : IsSelfAdjoint R) {f g h : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
  (c : ℂ) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ (z : ℂ), ‖f z - g z - c • h z‖ ≤ C) :
  ‖cfc f R - cfc g R - c • cfc h R‖ ≤ C
```

Hypotheses:

- `[CompleteSpace H]`
- `hR : IsSelfAdjoint R`
- `hf : Continuous f`
- `hg : Continuous g`
- `hh : Continuous h`
- `hC : 0 ≤ C`
- `hb : ∀ (z : ℂ), ‖f z - g z - c • h z‖ ≤ C`

### `PhyslibQuantumMechanics.Dynamics.UnitaryFlow.norm_smoothed_deriv_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.UnitaryFlow.norm_smoothed_deriv_le.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H}
  (hR : IsSelfAdjoint R) (s t : ℝ) (x : H) :
  ‖R ((PhyslibQuantumMechanics.Dynamics.UnitaryFlow.smoothed R s) x) -
          R ((PhyslibQuantumMechanics.Dynamics.UnitaryFlow.smoothed R t) x) -
        ↑(s - t) • -Complex.I • (PhyslibQuantumMechanics.Dynamics.UnitaryFlow.smoothed R t) x‖ ≤
    (s - t) ^ 2 * ‖x‖
```

Hypotheses:

- `[CompleteSpace H]`
- `hR : IsSelfAdjoint R`

### `PhyslibQuantumMechanics.Dynamics.UnitaryFlow.hasDerivAt_smoothed`

```lean
theorem PhyslibQuantumMechanics.Dynamics.UnitaryFlow.hasDerivAt_smoothed.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H}
  (hR : IsSelfAdjoint R) (t : ℝ) (x : H) :
  HasDerivAt (fun t => R ((PhyslibQuantumMechanics.Dynamics.UnitaryFlow.smoothed R t) x))
    (-Complex.I • (PhyslibQuantumMechanics.Dynamics.UnitaryFlow.smoothed R t) x) t
```

Hypotheses:

- `[CompleteSpace H]`
- `hR : IsSelfAdjoint R`

### `PhyslibQuantumMechanics.Dynamics.UnitaryFlow.exists_flow`

**A unitary flow from the inverse of its generator.** For a self-adjoint `R` with dense range there are maps
`U t` that keep the norm, add up in time, move every start continuously, and follow `i ∂(R U)/∂t = U`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.UnitaryFlow.exists_flow.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H} (hR : IsSelfAdjoint R)
  (hd : DenseRange ⇑R) :
  ∃ U,
    (∀ (x : H), (U 0) x = x) ∧
      (∀ (s t : ℝ) (x : H), (U s) ((U t) x) = (U (s + t)) x) ∧
        (∀ (t : ℝ) (x : H), ‖(U t) x‖ = ‖x‖) ∧
          (∀ (x : H), Continuous fun t => (U t) x) ∧
            (∀ (t : ℝ) (x : H), R ((U t) x) = (U t) (R x)) ∧
              ∀ (x : H) (t : ℝ), HasDerivAt (fun t => R ((U t) x)) (-Complex.I • (U t) x) t
```

Hypotheses:

- `[CompleteSpace H]`
- `hR : IsSelfAdjoint R`
- `hd : DenseRange ⇑R`
