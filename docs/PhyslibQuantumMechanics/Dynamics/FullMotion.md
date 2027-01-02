# The full motion of a collision, its bound states, and its mean over time

Module `PhyslibQuantumMechanics.Dynamics.FullMotion`, source [`PhyslibQuantumMechanics/Dynamics/FullMotion.lean`](../../../PhyslibQuantumMechanics/Dynamics/FullMotion.lean).

## Overview

`FreeFlight` follows a collision from a frame that moves along with the free motion. This file adds
the motion itself, in a fixed frame. A bound state is one that only turns its phase. The file also
takes means of a state over the time, with weights that fall off exponentially. They leave out
energies that are too high, and they let one compare the full motion with the free one.

## Key results

* `Collision.ofForce` : a collision with any bounded force.
* `Collision.evolve` : the full motion, `evolve_add`, `continuous_evolve`.
* `Collision.IsBound` : a state that only turns its phase.
* `Collision.orthogonal_step` : a state at right angles to all bound states is at right angles to
  every state that only turns its phase in a single step of time.
* `blur` : the mean of a state over the time, `tendsto_blur_zero`, `tendsto_blur_atTop`.
* `Collision.blur_evolve_eq` : **the means for the full and for the free motion differ only by what
  the force does to the mean.**

## Hypotheses

Those of `Collision`: a bounded force of any strength on a complete space.

### The mean of a state over the time

### `PhyslibQuantumMechanics.Dynamics.blur`

The mean of `U t x` over times of the size `δ`.

```lean
def PhyslibQuantumMechanics.Dynamics.blur.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (U : ℝ → H ≃ₗᵢ[ℂ] H) («δ» : ℝ) (x : H) : H
```

Definition:

```lean
def blur (U : ℝ → H ≃ₗᵢ[ℂ] H) (δ : ℝ) (x : H) : H :=
  ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) • U (δ * u) x
```

### `PhyslibQuantumMechanics.Dynamics.integrable_weight`

```lean
theorem PhyslibQuantumMechanics.Dynamics.integrable_weight :
  MeasureTheory.IntegrableOn (fun u => Real.exp (-u)) (Set.Ioi 0) MeasureTheory.volume
```

### `PhyslibQuantumMechanics.Dynamics.integral_weight`

```lean
theorem PhyslibQuantumMechanics.Dynamics.integral_weight : ∫ (u : ℝ) in Set.Ioi 0, Real.exp (-u) = 1
```

### `PhyslibQuantumMechanics.Dynamics.continuous_blur_integrand`

```lean
theorem PhyslibQuantumMechanics.Dynamics.continuous_blur_integrand.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {U : ℝ → H ≃ₗᵢ[ℂ] H}
  (hU : ∀ (x : H), Continuous fun t => (U t) x) («δ» : ℝ) (x : H) :
  Continuous fun u => ↑(Real.exp (-u)) • (U («δ» * u)) x
```

Hypotheses:

- `hU : ∀ (x : H), Continuous fun t => (U t) x`

### `PhyslibQuantumMechanics.Dynamics.norm_blur_integrand`

```lean
theorem PhyslibQuantumMechanics.Dynamics.norm_blur_integrand.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {U : ℝ → H ≃ₗᵢ[ℂ] H} («δ» : ℝ) (x : H) (u : ℝ) :
  ‖↑(Real.exp (-u)) • (U («δ» * u)) x‖ = Real.exp (-u) * ‖x‖
```

### `PhyslibQuantumMechanics.Dynamics.integrable_blur`

```lean
theorem PhyslibQuantumMechanics.Dynamics.integrable_blur.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {U : ℝ → H ≃ₗᵢ[ℂ] H} (hU : ∀ (x : H), Continuous fun t => (U t) x)
  («δ» : ℝ) (x : H) :
  MeasureTheory.IntegrableOn (fun u => ↑(Real.exp (-u)) • (U («δ» * u)) x) (Set.Ioi 0)
    MeasureTheory.volume
```

Hypotheses:

- `hU : ∀ (x : H), Continuous fun t => (U t) x`

### `PhyslibQuantumMechanics.Dynamics.norm_blur_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.norm_blur_le.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {U : ℝ → H ≃ₗᵢ[ℂ] H} («δ» : ℝ) (x : H) :
  ‖PhyslibQuantumMechanics.Dynamics.blur U «δ» x‖ ≤ ‖x‖
```

### `PhyslibQuantumMechanics.Dynamics.blur_sub`

```lean
theorem PhyslibQuantumMechanics.Dynamics.blur_sub.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {U : ℝ → H ≃ₗᵢ[ℂ] H} (hU : ∀ (x : H), Continuous fun t => (U t) x)
  («δ» : ℝ) (x y : H) :
  PhyslibQuantumMechanics.Dynamics.blur U «δ» (x - y) =
    PhyslibQuantumMechanics.Dynamics.blur U «δ» x - PhyslibQuantumMechanics.Dynamics.blur U «δ» y
```

Hypotheses:

- `hU : ∀ (x : H), Continuous fun t => (U t) x`

### `PhyslibQuantumMechanics.Dynamics.blur_map`

A map that commutes with the motion commutes with the mean.

```lean
theorem PhyslibQuantumMechanics.Dynamics.blur_map.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {U : ℝ → H ≃ₗᵢ[ℂ] H} (hU : ∀ (x : H), Continuous fun t => (U t) x)
  [CompleteSpace H] {U' : ℝ → H ≃ₗᵢ[ℂ] H} (A : H →L[ℂ] H)
  (hA : ∀ (t : ℝ) (x : H), A ((U t) x) = (U' t) (A x)) («δ» : ℝ) (x : H) :
  A (PhyslibQuantumMechanics.Dynamics.blur U «δ» x) =
    PhyslibQuantumMechanics.Dynamics.blur U' «δ» (A x)
```

Hypotheses:

- `hU : ∀ (x : H), Continuous fun t => (U t) x`
- `[CompleteSpace H]`
- `hA : ∀ (t : ℝ) (x : H), A ((U t) x) = (U' t) (A x)`

### `PhyslibQuantumMechanics.Dynamics.tendsto_blur_zero`

**Means over short times change nothing.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.tendsto_blur_zero.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {U : ℝ → H ≃ₗᵢ[ℂ] H} (hU : ∀ (x : H), Continuous fun t => (U t) x)
  [CompleteSpace H] (h0 : ∀ (x : H), (U 0) x = x) (x : H) :
  Filter.Tendsto (fun «δ» => PhyslibQuantumMechanics.Dynamics.blur U «δ» x) (nhds 0) (nhds x)
```

Hypotheses:

- `hU : ∀ (x : H), Continuous fun t => (U t) x`
- `[CompleteSpace H]`
- `h0 : ∀ (x : H), (U 0) x = x`

### `PhyslibQuantumMechanics.Dynamics.blur_later`

The mean some time later.

```lean
theorem PhyslibQuantumMechanics.Dynamics.blur_later.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {U : ℝ → H ≃ₗᵢ[ℂ] H} (hU : ∀ (x : H), Continuous fun t => (U t) x)
  [CompleteSpace H] (hadd : ∀ (s t : ℝ) (x : H), (U (s + t)) x = (U s) ((U t) x)) («δ» : ℝ) (x : H)
  (a : ℝ) :
  (U («δ» * a)) (PhyslibQuantumMechanics.Dynamics.blur U «δ» x) =
    ↑(Real.exp a) •
      (PhyslibQuantumMechanics.Dynamics.blur U «δ» x -
        ∫ (u : ℝ) in 0..a, ↑(Real.exp (-u)) • (U («δ» * u)) x)
```

Hypotheses:

- `hU : ∀ (x : H), Continuous fun t => (U t) x`
- `[CompleteSpace H]`
- `hadd : ∀ (s t : ℝ) (x : H), (U (s + t)) x = (U s) ((U t) x)`

### `PhyslibQuantumMechanics.Dynamics.norm_blur_later_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.norm_blur_later_le.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {U : ℝ → H ≃ₗᵢ[ℂ] H} (hU : ∀ (x : H), Continuous fun t => (U t) x)
  [CompleteSpace H] (hadd : ∀ (s t : ℝ) (x : H), (U (s + t)) x = (U s) ((U t) x)) («δ» : ℝ) (x : H)
  {a : ℝ} (ha : 0 ≤ a) :
  ‖(U («δ» * a)) (PhyslibQuantumMechanics.Dynamics.blur U «δ» x) -
        PhyslibQuantumMechanics.Dynamics.blur U «δ» x‖ ≤
    (Real.exp a - 1 + Real.exp a * a) * ‖x‖
```

Hypotheses:

- `hU : ∀ (x : H), Continuous fun t => (U t) x`
- `[CompleteSpace H]`
- `hadd : ∀ (s t : ℝ) (x : H), (U (s + t)) x = (U s) ((U t) x)`
- `ha : 0 ≤ a`

### `PhyslibQuantumMechanics.Dynamics.tendsto_blur_atTop`

**Means over long times leave only what stands still.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.tendsto_blur_atTop.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {U : ℝ → H ≃ₗᵢ[ℂ] H} (hU : ∀ (x : H), Continuous fun t => (U t) x)
  [CompleteSpace H] (hadd : ∀ (s t : ℝ) (x : H), (U (s + t)) x = (U s) ((U t) x)) {x : H}
  (hx : ∀ (v : H), (∀ (t : ℝ), (U t) v = v) → inner ℂ v x = 0) :
  Filter.Tendsto (fun «δ» => PhyslibQuantumMechanics.Dynamics.blur U «δ» x) Filter.atTop (nhds 0)
```

Hypotheses:

- `hU : ∀ (x : H), Continuous fun t => (U t) x`
- `[CompleteSpace H]`
- `hadd : ∀ (s t : ℝ) (x : H), (U (s + t)) x = (U s) ((U t) x)`
- `hx : ∀ (v : H), (∀ (t : ℝ), (U t) v = v) → inner ℂ v x = 0`

### The motion in a fixed frame

### `PhyslibQuantumMechanics.Dynamics.Collision.IsMotion.shift`

Waiting for the time `s` gives another motion.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.IsMotion.shift.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  {χ : ℝ → H} (h : C.IsMotion χ) (s : ℝ) : C.IsMotion fun t => (C.free s) (χ (t + s))
```

Hypotheses:

- `h : C.IsMotion χ`

### `PhyslibQuantumMechanics.Dynamics.Collision.IsMotion.inner_eq`

Overlaps of two motions don't change.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.IsMotion.inner_eq.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  {χ η : ℝ → H} (h : C.IsMotion χ) (h' : C.IsMotion η) (s t : ℝ) :
  inner ℂ (χ s) (η s) = inner ℂ (χ t) (η t)
```

Hypotheses:

- `h : C.IsMotion χ`
- `h' : C.IsMotion η`

### `PhyslibQuantumMechanics.Dynamics.Collision.ofForce`

**A collision with any bounded force `F`**, next to a free motion.

```lean
def PhyslibQuantumMechanics.Dynamics.Collision.ofForce.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (free : ℝ → H ≃ₗᵢ[ℂ] H)
  (free_add : ∀ (s t : ℝ) (x : H), (free (s + t)) x = (free s) ((free t) x))
  (continuous_free : ∀ (x : H), Continuous fun t => (free t) x) (F : H →L[ℂ] H)
  (hF : ∀ (x y : H), inner ℂ (F x) y = inner ℂ x (F y)) {M : ℝ} (hM : 0 < M)
  (hFM : ∀ (x : H), ‖F x‖ ≤ M * ‖x‖) : PhyslibQuantumMechanics.Dynamics.Collision H
```

Definition:

```lean
def ofForce (free : ℝ → H ≃ₗᵢ[ℂ] H) (free_add : ∀ s t x, free (s + t) x = free s (free t x))
    (continuous_free : ∀ x, Continuous fun t => free t x) (F : H →L[ℂ] H)
    (hF : ∀ x y, ⟪F x, y⟫_ℂ = ⟪x, F y⟫_ℂ) {M : ℝ} (hM : 0 < M) (hFM : ∀ x, ‖F x‖ ≤ M * ‖x‖) :
    Collision H where
  free := free
  free_add := free_add
  continuous_free := continuous_free
  reach := (√M : ℂ) • ContinuousLinearMap.id ℂ H
  sign := (M⁻¹ : ℂ) • F
  inner_reach x y := by
    change ⟪(√M : ℂ) • x, y⟫_ℂ = ⟪x, (√M : ℂ) • y⟫_ℂ
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  inner_sign x y := by
    simp only [_root_.smul_apply, inner_smul_left, inner_smul_right, hF, map_inv₀,
      Complex.conj_ofReal]
  norm_sign_le x := by
    rw [_root_.smul_apply, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hM.le, inv_mul_le_iff₀ hM]
    exact hFM x
```

### `PhyslibQuantumMechanics.Dynamics.Collision.ofForce_force`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.ofForce_force.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (free : ℝ → H ≃ₗᵢ[ℂ] H)
  (free_add : ∀ (s t : ℝ) (x : H), (free (s + t)) x = (free s) ((free t) x))
  (continuous_free : ∀ (x : H), Continuous fun t => (free t) x) (F : H →L[ℂ] H)
  (hF : ∀ (x y : H), inner ℂ (F x) y = inner ℂ x (F y)) {M : ℝ} (hM : 0 < M)
  (hFM : ∀ (x : H), ‖F x‖ ≤ M * ‖x‖) (x : H) :
  (PhyslibQuantumMechanics.Dynamics.Collision.ofForce free free_add continuous_free F hF hM
          hFM).force
      x =
    F x
```

Hypotheses:

- `free_add : ∀ (s t : ℝ) (x : H), (free (s + t)) x = (free s) ((free t) x)`
- `continuous_free : ∀ (x : H), Continuous fun t => (free t) x`
- `hF : ∀ (x y : H), inner ℂ (F x) y = inner ℂ x (F y)`
- `hM : 0 < M`
- `hFM : ∀ (x : H), ‖F x‖ ≤ M * ‖x‖`

### `PhyslibQuantumMechanics.Dynamics.Collision.path`

The motion that starts in `x`, seen from the frame that follows the free motion.

```lean
def PhyslibQuantumMechanics.Dynamics.Collision.path.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) [CompleteSpace H]
  (x : H) : ℝ → H
```

Definition:

```lean
def path (x : H) : ℝ → H := (C.exists_motion 0 x).choose
```

### `PhyslibQuantumMechanics.Dynamics.Collision.path_isMotion`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.path_isMotion.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) [CompleteSpace H]
  (x : H) : C.IsMotion (C.path x)
```

Hypotheses:

- `[CompleteSpace H]`

### `PhyslibQuantumMechanics.Dynamics.Collision.path_zero`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.path_zero.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) [CompleteSpace H]
  (x : H) : C.path x 0 = x
```

Hypotheses:

- `[CompleteSpace H]`

### `PhyslibQuantumMechanics.Dynamics.Collision.IsMotion.eq_path`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.IsMotion.eq_path.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : PhyslibQuantumMechanics.Dynamics.Collision H} {χ : ℝ → H} (h : C.IsMotion χ) :
  χ = C.path (χ 0)
```

Hypotheses:

- `[CompleteSpace H]`
- `h : C.IsMotion χ`

### `PhyslibQuantumMechanics.Dynamics.Collision.path_add`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.path_add.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) [CompleteSpace H]
  (x y : H) (t : ℝ) : C.path (x + y) t = C.path x t + C.path y t
```

Hypotheses:

- `[CompleteSpace H]`

### `PhyslibQuantumMechanics.Dynamics.Collision.path_smul`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.path_smul.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) [CompleteSpace H]
  (c : ℂ) (x : H) (t : ℝ) : C.path (c • x) t = c • C.path x t
```

Hypotheses:

- `[CompleteSpace H]`

### `PhyslibQuantumMechanics.Dynamics.Collision.after`

The state that `x` turns into after the time `t`.

```lean
def PhyslibQuantumMechanics.Dynamics.Collision.after.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) [CompleteSpace H]
  (t : ℝ) (x : H) : H
```

Definition:

```lean
def after (t : ℝ) (x : H) : H := C.free t (C.path x t)
```

### `PhyslibQuantumMechanics.Dynamics.Collision.after_add`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.after_add.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) [CompleteSpace H]
  (s t : ℝ) (x : H) : C.after (s + t) x = C.after s (C.after t x)
```

Hypotheses:

- `[CompleteSpace H]`

### `PhyslibQuantumMechanics.Dynamics.Collision.after_zero`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.after_zero.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) [CompleteSpace H]
  (x : H) : C.after 0 x = x
```

Hypotheses:

- `[CompleteSpace H]`

### `PhyslibQuantumMechanics.Dynamics.Collision.evolve`

**The full motion over the time `t`.**

```lean
def PhyslibQuantumMechanics.Dynamics.Collision.evolve.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) [CompleteSpace H]
  (t : ℝ) : H ≃ₗᵢ[ℂ] H
```

Definition:

```lean
def evolve (t : ℝ) : H ≃ₗᵢ[ℂ] H where
  toFun := C.after t
  invFun := C.after (-t)
  left_inv x := by rw [← after_add, neg_add_cancel, after_zero]
  right_inv x := by rw [← after_add, add_neg_cancel, after_zero]
  map_add' x y := by rw [after, path_add, map_add]; rfl
  map_smul' c x := by rw [after, path_smul, map_smul]; rfl
  norm_map' x := by
    change ‖C.after t x‖ = ‖x‖
    rw [after, LinearIsometryEquiv.norm_map, (C.path_isMotion x).norm_eq t 0, path_zero]
```

### `PhyslibQuantumMechanics.Dynamics.Collision.evolve_apply`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.evolve_apply.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) [CompleteSpace H]
  (t : ℝ) (x : H) : (C.evolve t) x = (C.free t) (C.path x t)
```

Hypotheses:

- `[CompleteSpace H]`

### `PhyslibQuantumMechanics.Dynamics.Collision.evolve_add`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.evolve_add.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) [CompleteSpace H]
  (s t : ℝ) (x : H) : (C.evolve (s + t)) x = (C.evolve s) ((C.evolve t) x)
```

Hypotheses:

- `[CompleteSpace H]`

### `PhyslibQuantumMechanics.Dynamics.Collision.evolve_zero`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.evolve_zero.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) [CompleteSpace H]
  (x : H) : (C.evolve 0) x = x
```

Hypotheses:

- `[CompleteSpace H]`

### `PhyslibQuantumMechanics.Dynamics.Collision.continuous_evolve`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.continuous_evolve.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H)
  [CompleteSpace H] (x : H) : Continuous fun t => (C.evolve t) x
```

Hypotheses:

- `[CompleteSpace H]`

### `PhyslibQuantumMechanics.Dynamics.Collision.evolve_iterate`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.evolve_iterate.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H)
  [CompleteSpace H] (s : ℝ) (n : ℕ) (x : H) : (⇑(C.evolve s))^[n] x = (C.evolve (↑n * s)) x
```

Hypotheses:

- `[CompleteSpace H]`

### `PhyslibQuantumMechanics.Dynamics.Collision.path_evolve`

The motion of a state that has moved for the time `t`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.path_evolve.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) [CompleteSpace H]
  (x : H) (s t : ℝ) : C.path ((C.evolve t) x) s = (C.free t) (C.path x (s + t))
```

Hypotheses:

- `[CompleteSpace H]`

### Bound states

### `PhyslibQuantumMechanics.Dynamics.Collision.IsBound`

**A bound state** only turns its phase. Its energy is `E`, over `ħ`.

```lean
def PhyslibQuantumMechanics.Dynamics.Collision.IsBound.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) [CompleteSpace H]
  (v : H) : Prop
```

Definition:

```lean
def IsBound (v : H) : Prop := ∃ E : ℝ, ∀ t, C.evolve t v = cexp (-(E * t : ℝ) * I) • v
```

### `PhyslibQuantumMechanics.Dynamics.Collision.eq_zero_of_periodic`

A periodic function with no Fourier components is zero.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.eq_zero_of_periodic {f : ℝ → ℂ} (hf : Continuous f)
  (hp : Function.Periodic f 1)
  (h : ∀ (n : ℤ), ∫ (t : ℝ) in 0..1, Complex.exp (2 * ↑Real.pi * ↑n * ↑t * Complex.I) * f t = 0) :
  f 0 = 0
```

Hypotheses:

- `hf : Continuous f`
- `hp : Function.Periodic f 1`
- `h : ∀ (n : ℤ), ∫ (t : ℝ) in 0..1, Complex.exp (2 * ↑Real.pi * ↑n * ↑t * Complex.I) * f t = 0`

### `PhyslibQuantumMechanics.Dynamics.Collision.unwind`

The phase of a state with the energy `E`, turned back.

```lean
def PhyslibQuantumMechanics.Dynamics.Collision.unwind.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (C : PhyslibQuantumMechanics.Dynamics.Collision H)
  (v : H) (E t : ℝ) : H
```

Definition:

```lean
def unwind (C : Collision H) (v : H) (E t : ℝ) : H := cexp ((E * t : ℝ) * I) • C.evolve t v
```

### `PhyslibQuantumMechanics.Dynamics.Collision.continuous_unwind`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.continuous_unwind.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H)
  [CompleteSpace H] (v : H) (E : ℝ) : Continuous (C.unwind v E)
```

Hypotheses:

- `[CompleteSpace H]`

### `PhyslibQuantumMechanics.Dynamics.Collision.evolve_unwind`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.evolve_unwind.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) [CompleteSpace H]
  (v : H) (E s t : ℝ) :
  (C.evolve s) (C.unwind v E t) = Complex.exp (-↑(E * s) * Complex.I) • C.unwind v E (t + s)
```

Hypotheses:

- `[CompleteSpace H]`

### `PhyslibQuantumMechanics.Dynamics.Collision.isBound_mean`

The mean of a periodic state is bound.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.isBound_mean.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H) [CompleteSpace H]
  {v : H} {E : ℝ} (hp : Function.Periodic (C.unwind v E) 1) :
  C.IsBound (∫ (t : ℝ) in 0..1, C.unwind v E t)
```

Hypotheses:

- `[CompleteSpace H]`
- `hp : Function.Periodic (C.unwind v E) 1`

### `PhyslibQuantumMechanics.Dynamics.Collision.orthogonal_step`

**States that look bound in steps of the time `1` are made of bound states.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.orthogonal_step.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H)
  [CompleteSpace H] {ψ : H} (hψ : ∀ (v : H), C.IsBound v → inner ℂ v ψ = 0) {v : H} {c : ℂ}
  (hv : (C.evolve 1) v = c • v) : inner ℂ v ψ = 0
```

Hypotheses:

- `[CompleteSpace H]`
- `hψ : ∀ (v : H), C.IsBound v → inner ℂ v ψ = 0`
- `hv : (C.evolve 1) v = c • v`

### The means for the full and for the free motion

### `PhyslibQuantumMechanics.Dynamics.Collision.hasDerivAt_free_blur`

The mean for the free motion has a finite energy.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.hasDerivAt_free_blur.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H)
  [CompleteSpace H] {«δ» : ℝ} (hδ : «δ» ≠ 0) (x : H) :
  HasDerivAt (fun t => (C.free t) (PhyslibQuantumMechanics.Dynamics.blur C.free «δ» x))
    ((↑«δ»)⁻¹ • (PhyslibQuantumMechanics.Dynamics.blur C.free «δ» x - x)) 0
```

Hypotheses:

- `[CompleteSpace H]`
- `hδ : «δ» ≠ 0`

### `PhyslibQuantumMechanics.Dynamics.Collision.hasDerivAt_evolve_blur`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.hasDerivAt_evolve_blur.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H)
  [CompleteSpace H] {«δ» : ℝ} (hδ : «δ» ≠ 0) (x : H) (t : ℝ) :
  HasDerivAt (fun t => (C.evolve t) (PhyslibQuantumMechanics.Dynamics.blur C.free «δ» x))
    ((C.evolve t)
      ((↑«δ»)⁻¹ • (PhyslibQuantumMechanics.Dynamics.blur C.free «δ» x - x) -
        Complex.I • C.force (PhyslibQuantumMechanics.Dynamics.blur C.free «δ» x)))
    t
```

Hypotheses:

- `[CompleteSpace H]`
- `hδ : «δ» ≠ 0`

### `PhyslibQuantumMechanics.Dynamics.Collision.blur_evolve_eq`

**The means for the full and for the free motion differ only by what the force does.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.blur_evolve_eq.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H)
  [CompleteSpace H] {«δ» : ℝ} (hδ : «δ» ≠ 0) (x : H) :
  PhyslibQuantumMechanics.Dynamics.blur C.evolve «δ» x =
    PhyslibQuantumMechanics.Dynamics.blur C.free «δ» x -
      (Complex.I * ↑«δ») •
        PhyslibQuantumMechanics.Dynamics.blur C.evolve «δ»
          (C.force (PhyslibQuantumMechanics.Dynamics.blur C.free «δ» x))
```

Hypotheses:

- `[CompleteSpace H]`
- `hδ : «δ» ≠ 0`

### `PhyslibQuantumMechanics.Dynamics.Collision.norm_blur_sub_le`

The two means are as close as the force is small on the mean.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.norm_blur_sub_le.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (C : PhyslibQuantumMechanics.Dynamics.Collision H)
  [CompleteSpace H] {«δ» : ℝ} (hδ : «δ» ≠ 0) (x : H) :
  ‖PhyslibQuantumMechanics.Dynamics.blur C.evolve «δ» x -
        PhyslibQuantumMechanics.Dynamics.blur C.free «δ» x‖ ≤
    |«δ»| * ‖C.force (PhyslibQuantumMechanics.Dynamics.blur C.free «δ» x)‖
```

Hypotheses:

- `[CompleteSpace H]`
- `hδ : «δ» ≠ 0`
