# The Wigner rotation

Module `PhyslibQuantumMechanics.ReferenceFrames.WignerRotation`, source [`PhyslibQuantumMechanics/ReferenceFrames/WignerRotation.lean`](../../../PhyslibQuantumMechanics/ReferenceFrames/WignerRotation.lean).

## Overview

Boosts along one line make boosts. Boosts in different directions make a boost and a turn. Let `L(u)` be
the boost without a turn that takes a body at rest to the four-velocity `u`; it is Physlib's
`generalizedBoost 0 u`. A Lorentz transformation `Λ` takes a body from `u` to `Λ u`. Seen in the rest
frame of the body, what it does is `W(Λ, u) = L(Λ u)⁻¹ Λ L(u)`. This is a rotation, and it is how the spin
of the body turns.

## Key results

* `move` : orthochronous Lorentz transformations act on four-velocities.
* `wigner_mem_rotations` : **`W(Λ, u)` is a rotation** for every proper orthochronous `Λ`.
* `wigner_mul` : `W(Λ₁ Λ₂, u) = W(Λ₁, Λ₂ u) W(Λ₂, u)`.
* `wigner_of_rotation` : for a rotation `R` it is `R` itself, whatever the velocity.
* `ray`, `wigner_ray` : for boosts along one line it is the identity.
* `wigner_perpendicular` : **for two boosts at right angles it turns the first direction by an angle
  with `cos θ = (γ₁ + γ₂) / (1 + γ₁ γ₂)`.**
* `wigner_perpendicular_ne_one` : so it isn't the identity if neither speed is zero.

## Hypotheses

Units with `c = 1`, in any number of space dimensions. `L(u)` is the usual choice of boost for each
velocity. With another choice the Wigner rotation is another one.

## A. Lorentz transformations act on velocities

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.smul_scalar`

Lorentz transformations are linear.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.smul_scalar {d : ℕ} (Λ : ↑(LorentzGroup d))
  (r : ℝ) (x : Lorentz.Vector d) : Λ • r • x = r • Λ • x
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.move`

The four-velocity of a body after the Lorentz transformation `Λ`.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.move {d : ℕ} (Λ : ↥(LorentzGroup.restricted d))
  (u : ↑(Lorentz.Velocity d)) : ↑(Lorentz.Velocity d)
```

Definition:

```lean
noncomputable def move (Λ : restricted d) (u : Velocity d) : Velocity d :=
  ⟨Λ.1 • u.1, by
    rw [Velocity.mem_iff]
    have h1 : ⟪Λ.1 • u.1, Λ.1 • u.1⟫ₘ = 1 := by simp
    refine ⟨h1, lt_of_le_of_ne ?_ ?_⟩
    · have h := Velocity.zero_le_minkowskiProduct
        (orthochronoustoVelocity (isOrthochronous_inv_iff.2 Λ.2.2)) u
      have e : ⟪(Λ.1⁻¹ • Lorentz.Vector.basis (Sum.inl 0) : Lorentz.Vector d), u.1⟫ₘ = (Λ.1 • u.1).timeComponent := by
        rw [← minkowskiProduct_invariant _ _ Λ.1, smul_inv_smul, minkowskiProduct_basis_left]
        simp [timeComponent, minkowskiMatrix.inl_0_inl_0]
      rw [← e]; exact h
    · intro h0
      have h2 := minkowskiProduct_self_le_timeComponent_sq (Λ.1 • u.1)
      rw [h1, ← h0] at h2
      norm_num at h2⟩
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.move_val`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.move_val {d : ℕ}
  (Λ : ↥(LorentzGroup.restricted d)) (u : ↑(Lorentz.Velocity d)) :
  ↑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.move Λ u) = ↑Λ • ↑u
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.move_one`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.move_one {d : ℕ} (u : ↑(Lorentz.Velocity d)) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.move 1 u = u
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.move_mul`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.move_mul {d : ℕ}
  (Λ₁ Λ₂ : ↥(LorentzGroup.restricted d)) (u : ↑(Lorentz.Velocity d)) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.move (Λ₁ * Λ₂) u =
    PhyslibQuantumMechanics.ReferenceFrames.Relativistic.move Λ₁
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.move Λ₂ u)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.instMulActionSubtypeElemMatrixSumFinOfNatNatRealLorentzGroupMemSubgroupRestrictedVectorVelocity_physlibQuantumMechanics`

```lean
instance PhyslibQuantumMechanics.ReferenceFrames.Relativistic.instMulActionSubtypeElemMatrixSumFinOfNatNatRealLorentzGroupMemSubgroupRestrictedVectorVelocity_physlibQuantumMechanics
  {d : ℕ} : MulAction ↥(LorentzGroup.restricted d) ↑(Lorentz.Velocity d)
```

Definition:

```lean
noncomputable instance : MulAction (restricted d) (Velocity d) where
  smul := move
  one_smul := move_one
  mul_smul := move_mul
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.smul_eq_move`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.smul_eq_move {d : ℕ}
  (Λ : ↥(LorentzGroup.restricted d)) (u : ↑(Lorentz.Velocity d)) :
  Λ • u = PhyslibQuantumMechanics.ReferenceFrames.Relativistic.move Λ u
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.smul_velocity_val`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.smul_velocity_val {d : ℕ}
  (Λ : ↥(LorentzGroup.restricted d)) (u : ↑(Lorentz.Velocity d)) : ↑(Λ • u) = ↑Λ • ↑u
```

## B. The boost to a velocity, and the Wigner rotation

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo`

**The boost `L(u)`** that takes a body at rest to the velocity `u`, without a turn.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo {d : ℕ} (u : ↑(Lorentz.Velocity d)) :
  ↥(LorentzGroup.restricted d)
```

Definition:

```lean
noncomputable def boostTo (u : Velocity d) : restricted d :=
  ⟨generalizedBoost 0 u, generalizedBoost_mem_restricted 0 u⟩
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo_smul_zero`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo_smul_zero {d : ℕ}
  (u : ↑(Lorentz.Velocity d)) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo u • 0 = u
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo_inv_smul`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo_inv_smul {d : ℕ}
  (u : ↑(Lorentz.Velocity d)) :
  (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo u)⁻¹ • u = 0
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo_zero`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo_zero {d : ℕ} :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo 0 = 1
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner`

**The Wigner rotation** `W(Λ, u) = L(Λ u)⁻¹ Λ L(u)`.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner {d : ℕ}
  (Λ : ↥(LorentzGroup.restricted d)) (u : ↑(Lorentz.Velocity d)) : ↥(LorentzGroup.restricted d)
```

Definition:

```lean
noncomputable def wigner (Λ : restricted d) (u : Velocity d) : restricted d :=
  (boostTo (Λ • u))⁻¹ * Λ * boostTo u
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner_smul_zero`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner_smul_zero {d : ℕ}
  (Λ : ↥(LorentzGroup.restricted d)) (u : ↑(Lorentz.Velocity d)) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner Λ u • 0 = 0
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.mem_rotations_of_smul_zero`

A proper Lorentz transformation that leaves a body at rest is a rotation.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.mem_rotations_of_smul_zero {d : ℕ}
  (Λ : ↥(LorentzGroup.restricted d)) (h : Λ • 0 = 0) : ↑Λ ∈ LorentzGroup.Rotations d
```

Hypotheses:

- `h : Λ • 0 = 0`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner_mem_rotations`

**It is a rotation.**

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner_mem_rotations {d : ℕ}
  (Λ : ↥(LorentzGroup.restricted d)) (u : ↑(Lorentz.Velocity d)) :
  ↑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner Λ u) ∈ LorentzGroup.Rotations d
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner_mul`

**Two transformations in a row** turn the spin by the product of the two rotations.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner_mul {d : ℕ}
  (Λ₁ Λ₂ : ↥(LorentzGroup.restricted d)) (u : ↑(Lorentz.Velocity d)) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner (Λ₁ * Λ₂) u =
    PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner Λ₁ (Λ₂ • u) *
      PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner Λ₂ u
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner_one`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner_one {d : ℕ}
  (u : ↑(Lorentz.Velocity d)) : PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner 1 u = 1
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.generalizedBoost_conj`

A transformation takes the boost between two velocities to the boost between their images.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.generalizedBoost_conj {d : ℕ}
  (Λ : ↥(LorentzGroup.restricted d)) (u v : ↑(Lorentz.Velocity d)) :
  ↑Λ * LorentzGroup.generalizedBoost u v * (↑Λ)⁻¹ = LorentzGroup.generalizedBoost (Λ • u) (Λ • v)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner_of_rotation`

**A rotation turns every spin alike**, whatever the velocity.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner_of_rotation {d : ℕ}
  (R : ↥(LorentzGroup.restricted d)) (hR : R • 0 = 0) (u : ↑(Lorentz.Velocity d)) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner R u = R
```

Hypotheses:

- `hR : R • 0 = 0`

## C. Boosts along one line

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceVec`

A direction or displacement in space as a four-vector without a time component.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceVec {d : ℕ}
  (n : EuclideanSpace ℝ (Fin d)) : Lorentz.Vector d
```

Definition:

```lean
def spaceVec (n : EuclideanSpace ℝ (Fin d)) : Lorentz.Vector d := ⟨fun μ => Sum.elim (fun _ => 0) (fun i => n i) μ⟩
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceVec_time`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceVec_time {d : ℕ}
  (n : EuclideanSpace ℝ (Fin d)) :
  (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceVec n).val (Sum.inl 0) = 0
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceVec_space`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceVec_space {d : ℕ}
  (n : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
  (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceVec n).val (Sum.inr i) = n.ofLp i
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.product_spaceVec`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.product_spaceVec {d : ℕ}
  (n m : EuclideanSpace ℝ (Fin d)) :
  (Lorentz.Vector.minkowskiProduct
        (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceVec n))
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceVec m) =
    -inner ℝ n m
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rest`

The four-velocity of a body at rest.

```lean
abbrev PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rest (d : ℕ) : Lorentz.Vector d
```

Definition:

```lean
noncomputable abbrev rest (d : ℕ) : Lorentz.Vector d := (0 : Velocity d).1
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rest_eq`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rest_eq {d : ℕ} :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rest d = Lorentz.Vector.basis (Sum.inl 0)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.product_rest`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.product_rest {d : ℕ} (x : Lorentz.Vector d) :
  (Lorentz.Vector.minkowskiProduct (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rest d))
      x =
    x.val (Sum.inl 0)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray`

The four-velocity of a body that moves along the unit vector `n` with the rapidity `a`.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray {d : ℕ} (n : EuclideanSpace ℝ (Fin d))
  (hn : ‖n‖ = 1) (a : ℝ) : ↑(Lorentz.Velocity d)
```

Definition:

```lean
noncomputable def ray (n : EuclideanSpace ℝ (Fin d)) (hn : ‖n‖ = 1) (a : ℝ) : Velocity d :=
  ⟨cosh a • rest d + sinh a • spaceVec n, by
    have h0 := product_rest (spaceVec n)
    have h1 := product_rest (rest d)
    rw [spaceVec_time] at h0
    have h2 : rest d (Sum.inl 0) = 1 := Velocity.zero_timeComponent
    rw [h2] at h1
    have h3 : ⟪spaceVec n, spaceVec n⟫ₘ = -1 := by
      rw [product_spaceVec, real_inner_self_eq_norm_sq, hn]; norm_num
    rw [Velocity.mem_iff]
    constructor
    · simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h1, h3, h0,
        minkowskiProduct_symm (spaceVec n) (rest d)]
      linarith [cosh_sq a]
    · change 0 < (cosh a • rest d + sinh a • spaceVec n) (Sum.inl 0)
      rw [apply_add, apply_smul, apply_smul, h2, spaceVec_time]
      linarith [cosh_pos a]⟩
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray_val`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray_val {d : ℕ} (n : EuclideanSpace ℝ (Fin d))
  (hn : ‖n‖ = 1) (a : ℝ) :
  ↑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray n hn a) =
    Real.cosh a • PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rest d +
      Real.sinh a • PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceVec n
```

Hypotheses:

- `hn : ‖n‖ = 1`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.product_rest_rest`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.product_rest_rest {d : ℕ} :
  (Lorentz.Vector.minkowskiProduct (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rest d))
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rest d) =
    1
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.product_rest_space`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.product_rest_space {d : ℕ}
  (n : EuclideanSpace ℝ (Fin d)) :
  (Lorentz.Vector.minkowskiProduct (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rest d))
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceVec n) =
    0
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.product_space_rest`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.product_space_rest {d : ℕ}
  (n : EuclideanSpace ℝ (Fin d)) :
  (Lorentz.Vector.minkowskiProduct
        (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceVec n))
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rest d) =
    0
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.product_space_self`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.product_space_self {d : ℕ}
  {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) :
  (Lorentz.Vector.minkowskiProduct
        (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceVec n))
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceVec n) =
    -1
```

Hypotheses:

- `hn : ‖n‖ = 1`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo_ray_smul`

What the boost along `n` does to any four-vector.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo_ray_smul {d : ℕ}
  {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (a : ℝ) (x : Lorentz.Vector d) :
  ↑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo
          (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray n hn a)) •
      x =
    x +
        ((Real.cosh a - 1) *
              (Lorentz.Vector.minkowskiProduct x)
                (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rest d) -
            Real.sinh a *
              (Lorentz.Vector.minkowskiProduct x)
                (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceVec n)) •
          PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rest d +
      (Real.sinh a *
            (Lorentz.Vector.minkowskiProduct x)
              (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rest d) -
          (Real.cosh a - 1) *
            (Lorentz.Vector.minkowskiProduct x)
              (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceVec n)) •
        PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceVec n
```

Hypotheses:

- `hn : ‖n‖ = 1`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo_ray_rest`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo_ray_rest {d : ℕ}
  {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (a : ℝ) :
  ↑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo
          (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray n hn a)) •
      PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rest d =
    Real.cosh a • PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rest d +
      Real.sinh a • PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceVec n
```

Hypotheses:

- `hn : ‖n‖ = 1`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo_ray_space`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo_ray_space {d : ℕ}
  {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (a : ℝ) :
  ↑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo
          (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray n hn a)) •
      PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceVec n =
    Real.sinh a • PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rest d +
      Real.cosh a • PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceVec n
```

Hypotheses:

- `hn : ‖n‖ = 1`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo_ray_perpendicular`

Directions at right angles to the boost stay as they are.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo_ray_perpendicular {d : ℕ}
  {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) {m : EuclideanSpace ℝ (Fin d)} (h : inner ℝ m n = 0)
  (a : ℝ) :
  ↑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo
          (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray n hn a)) •
      PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceVec m =
    PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceVec m
```

Hypotheses:

- `hn : ‖n‖ = 1`
- `h : inner ℝ m n = 0`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo_ray_smul_ray`

**Rapidities along one line add.**

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo_ray_smul_ray {d : ℕ}
  {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (a b : ℝ) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo
        (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray n hn a) •
      PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray n hn b =
    PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray n hn (a + b)
```

Hypotheses:

- `hn : ‖n‖ = 1`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo_ray_mul`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo_ray_mul {d : ℕ}
  {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (a b : ℝ) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo
        (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray n hn a) *
      PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo
        (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray n hn b) =
    PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray n hn (a + b))
```

Hypotheses:

- `hn : ‖n‖ = 1`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner_ray`

**No rotation along one line.**

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner_ray {d : ℕ}
  {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (a b : ℝ) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo
        (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray n hn a))
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray n hn b) =
    1
```

Hypotheses:

- `hn : ‖n‖ = 1`

## D. Two boosts at right angles

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner_perpendicular`

**The cosine of the Wigner angle**: `W` takes the direction `n` to one whose component along `n` is
`(γ₁ + γ₂) / (1 + γ₁ γ₂)`, with `γ₁ = cosh a` and `γ₂ = cosh b`.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner_perpendicular {d : ℕ}
  {n m : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (h : inner ℝ n m = 0) (a b : ℝ) :
  -(Lorentz.Vector.minkowskiProduct
          (↑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner
                (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo
                  (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray m hm b))
                (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray n hn a)) •
            PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceVec n))
        (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceVec n) =
    (Real.cosh a + Real.cosh b) / (1 + Real.cosh a * Real.cosh b)
```

Hypotheses:

- `hn : ‖n‖ = 1`
- `hm : ‖m‖ = 1`
- `h : inner ℝ n m = 0`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner_perpendicular_sin`

**The sine of the Wigner angle**: the component along `m` is `sinh a sinh b / (1 + γ₁ γ₂)`.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner_perpendicular_sin {d : ℕ}
  {n m : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (h : inner ℝ n m = 0) (a b : ℝ) :
  -(Lorentz.Vector.minkowskiProduct
          (↑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner
                (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo
                  (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray m hm b))
                (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray n hn a)) •
            PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceVec n))
        (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spaceVec m) =
    Real.sinh a * Real.sinh b / (1 + Real.cosh a * Real.cosh b)
```

Hypotheses:

- `hn : ‖n‖ = 1`
- `hm : ‖m‖ = 1`
- `h : inner ℝ n m = 0`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner_perpendicular_ne_one`

**Two boosts at right angles always turn the spin**, unless one of them is trivial.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner_perpendicular_ne_one {d : ℕ}
  {n m : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (h : inner ℝ n m = 0) {a b : ℝ}
  (ha : a ≠ 0) (hb : b ≠ 0) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo
        (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray m hm b))
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.ray n hn a) ≠
    1
```

Hypotheses:

- `hn : ‖n‖ = 1`
- `hm : ‖m‖ = 1`
- `h : inner ℝ n m = 0`
- `ha : a ≠ 0`
- `hb : b ≠ 0`
