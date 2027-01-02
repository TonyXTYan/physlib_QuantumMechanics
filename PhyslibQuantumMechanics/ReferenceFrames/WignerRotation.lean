/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Physlib.Relativity.LorentzGroup.Restricted.FromBoostRotation

/-!
# The Wigner rotation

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
-/

namespace PhyslibQuantumMechanics.ReferenceFrames.Relativistic

open Lorentz LorentzGroup Real
open Lorentz.Vector (minkowskiProduct minkowskiProduct_invariant minkowskiProduct_symm
  minkowskiProduct_basis_left minkowskiProduct_toCoord minkowskiProduct_self_le_timeComponent_sq
  timeComponent apply_add apply_smul actionCLM)
open scoped Lorentz.Vector

variable {d : ℕ}

/-! ## A. Lorentz transformations act on velocities -/

/-- Lorentz transformations are linear. -/
theorem smul_scalar (Λ : LorentzGroup d) (r : ℝ) (x : Lorentz.Vector d) : Λ • (r • x) = r • (Λ • x) :=
  (actionCLM Λ).map_smul r x

/-- The four-velocity of a body after the Lorentz transformation `Λ`. -/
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

@[simp] theorem move_val (Λ : restricted d) (u : Velocity d) : (move Λ u).1 = Λ.1 • u.1 := rfl

@[simp] theorem move_one (u : Velocity d) : move 1 u = u := Velocity.ext (one_smul _ _)

theorem move_mul (Λ₁ Λ₂ : restricted d) (u : Velocity d) :
    move (Λ₁ * Λ₂) u = move Λ₁ (move Λ₂ u) := Velocity.ext (mul_smul _ _ _)

noncomputable instance : MulAction (restricted d) (Velocity d) where
  smul := move
  one_smul := move_one
  mul_smul := move_mul

theorem smul_eq_move (Λ : restricted d) (u : Velocity d) : Λ • u = move Λ u := rfl

@[simp] theorem smul_velocity_val (Λ : restricted d) (u : Velocity d) : (Λ • u).1 = Λ.1 • u.1 := rfl

/-! ## B. The boost to a velocity, and the Wigner rotation -/

/-- **The boost `L(u)`** that takes a body at rest to the velocity `u`, without a turn. -/
noncomputable def boostTo (u : Velocity d) : restricted d :=
  ⟨generalizedBoost 0 u, generalizedBoost_mem_restricted 0 u⟩

@[simp] theorem boostTo_smul_zero (u : Velocity d) : boostTo u • (0 : Velocity d) = u :=
  Velocity.ext (generalizedBoost_apply_fst 0 u)

@[simp] theorem boostTo_inv_smul (u : Velocity d) : (boostTo u)⁻¹ • u = 0 := by
  rw [inv_smul_eq_iff, boostTo_smul_zero]

@[simp] theorem boostTo_zero : boostTo (0 : Velocity d) = 1 := Subtype.ext (generalizedBoost_self 0)

/-- **The Wigner rotation** `W(Λ, u) = L(Λ u)⁻¹ Λ L(u)`. -/
noncomputable def wigner (Λ : restricted d) (u : Velocity d) : restricted d :=
  (boostTo (Λ • u))⁻¹ * Λ * boostTo u

@[simp] theorem wigner_smul_zero (Λ : restricted d) (u : Velocity d) :
    wigner Λ u • (0 : Velocity d) = 0 := by
  rw [wigner, mul_smul, mul_smul, boostTo_smul_zero, boostTo_inv_smul]

/-- A proper Lorentz transformation that leaves a body at rest is a rotation. -/
theorem mem_rotations_of_smul_zero (Λ : restricted d) (h : Λ • (0 : Velocity d) = 0) :
    Λ.1 ∈ Rotations d := by
  rw [mem_rotations_iff]
  refine ⟨?_, Λ.2.1⟩
  have h' : toVector Λ.1 = Lorentz.Vector.basis (Sum.inl 0) := congrArg Subtype.val h
  exact (toVector_eq_basis_iff_timeComponent_eq_one _).1 h'

/-- **It is a rotation.** -/
theorem wigner_mem_rotations (Λ : restricted d) (u : Velocity d) : (wigner Λ u).1 ∈ Rotations d :=
  mem_rotations_of_smul_zero _ (wigner_smul_zero Λ u)

/-- **Two transformations in a row** turn the spin by the product of the two rotations. -/
theorem wigner_mul (Λ₁ Λ₂ : restricted d) (u : Velocity d) :
    wigner (Λ₁ * Λ₂) u = wigner Λ₁ (Λ₂ • u) * wigner Λ₂ u := by
  simp only [wigner, mul_smul]; group

@[simp] theorem wigner_one (u : Velocity d) : wigner 1 u = 1 := by simp [wigner]

/-- A transformation takes the boost between two velocities to the boost between their images. -/
theorem generalizedBoost_conj (Λ : restricted d) (u v : Velocity d) :
    Λ.1 * generalizedBoost u v * Λ.1⁻¹ = generalizedBoost (Λ • u) (Λ • v) := by
  apply LorentzGroup.eq_of_action_vector_eq
  intro x
  obtain ⟨y, rfl⟩ : ∃ y, x = Λ.1 • y := ⟨Λ.1⁻¹ • x, (smul_inv_smul _ _).symm⟩
  rw [mul_smul, mul_smul, inv_smul_smul, generalizedBoost_apply_expand,
    generalizedBoost_apply_expand]
  simp only [smul_velocity_val, Lorentz.Vector.smul_sub, ← Lorentz.Vector.smul_add,
    minkowskiProduct_invariant, smul_scalar]
  simp only [Lorentz.Vector.smul_add, smul_scalar]

/-- **A rotation turns every spin alike**, whatever the velocity. -/
theorem wigner_of_rotation (R : restricted d) (hR : R • (0 : Velocity d) = 0) (u : Velocity d) :
    wigner R u = R := by
  have h : boostTo (R • u) = R * boostTo u * R⁻¹ := by
    apply Subtype.ext
    have := generalizedBoost_conj R 0 u
    rw [hR] at this
    exact this.symm
  rw [wigner, h]; group

/-! ## C. Boosts along one line -/

/-- A direction or displacement in space as a four-vector without a time component. -/
def spaceVec (n : EuclideanSpace ℝ (Fin d)) : Lorentz.Vector d := ⟨fun μ => Sum.elim (fun _ => 0) (fun i => n i) μ⟩

@[simp] theorem spaceVec_time (n : EuclideanSpace ℝ (Fin d)) : spaceVec n (Sum.inl 0) = 0 := rfl

@[simp] theorem spaceVec_space (n : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    spaceVec n (Sum.inr i) = n i := rfl

theorem product_spaceVec (n m : EuclideanSpace ℝ (Fin d)) :
    ⟪spaceVec n, spaceVec m⟫ₘ = -inner ℝ n m := by
  rw [minkowskiProduct_toCoord]
  simp [PiLp.inner_apply, mul_comm]

/-- The four-velocity of a body at rest. -/
noncomputable abbrev rest (d : ℕ) : Lorentz.Vector d := (0 : Velocity d).1

theorem rest_eq : rest d = Lorentz.Vector.basis (Sum.inl 0) := rfl

theorem product_rest (x : Lorentz.Vector d) : ⟪rest d, x⟫ₘ = x (Sum.inl 0) := by
  rw [rest_eq, minkowskiProduct_basis_left]; simp [minkowskiMatrix.inl_0_inl_0]

/-- The four-velocity of a body that moves along the unit vector `n` with the rapidity `a`. -/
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

theorem ray_val (n : EuclideanSpace ℝ (Fin d)) (hn : ‖n‖ = 1) (a : ℝ) :
    (ray n hn a).1 = cosh a • rest d + sinh a • spaceVec n := rfl

section Products
variable {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)

theorem product_rest_rest : ⟪rest d, rest d⟫ₘ = 1 := Velocity.minkowskiProduct_self_eq_one 0

theorem product_rest_space (n : EuclideanSpace ℝ (Fin d)) : ⟪rest d, spaceVec n⟫ₘ = 0 :=
  product_rest _

theorem product_space_rest (n : EuclideanSpace ℝ (Fin d)) : ⟪spaceVec n, rest d⟫ₘ = 0 := by
  rw [minkowskiProduct_symm, product_rest_space]

include hn in
theorem product_space_self : ⟪spaceVec n, spaceVec n⟫ₘ = -1 := by
  rw [product_spaceVec, real_inner_self_eq_norm_sq, hn]; norm_num

/-- What the boost along `n` does to any four-vector. -/
theorem boostTo_ray_smul (a : ℝ) (x : Lorentz.Vector d) :
    (boostTo (ray n hn a)).1 • x = x +
      ((cosh a - 1) * ⟪x, rest d⟫ₘ - sinh a * ⟪x, spaceVec n⟫ₘ) • rest d +
      (sinh a * ⟪x, rest d⟫ₘ - (cosh a - 1) * ⟪x, spaceVec n⟫ₘ) • spaceVec n := by
  have hp : (1 : ℝ) + cosh a ≠ 0 := by linarith [cosh_pos a]
  change generalizedBoost 0 (ray n hn a) • x = _
  rw [generalizedBoost_apply_expand, ray_val]
  simp only [map_add, map_smul, smul_eq_mul, product_rest_rest, product_rest_space, mul_one, mul_zero,
    add_zero]
  have hs : sinh a * sinh a = (cosh a - 1) * (1 + cosh a) := by nlinarith [cosh_sq a]
  match_scalars
  · ring
  · field_simp; ring
  · field_simp
    linear_combination (-⟪x, spaceVec n⟫ₘ) * hs

theorem boostTo_ray_rest (a : ℝ) :
    (boostTo (ray n hn a)).1 • rest d = cosh a • rest d + sinh a • spaceVec n :=
  generalizedBoost_apply_fst 0 _

theorem boostTo_ray_space (a : ℝ) :
    (boostTo (ray n hn a)).1 • spaceVec n = sinh a • rest d + cosh a • spaceVec n := by
  rw [boostTo_ray_smul, product_space_rest, product_space_self hn]
  match_scalars <;> ring

/-- Directions at right angles to the boost stay as they are. -/
theorem boostTo_ray_perpendicular {m : EuclideanSpace ℝ (Fin d)} (h : inner ℝ m n = 0) (a : ℝ) :
    (boostTo (ray n hn a)).1 • spaceVec m = spaceVec m := by
  rw [boostTo_ray_smul, product_space_rest, product_spaceVec, h]
  simp

/-- **Rapidities along one line add.** -/
theorem boostTo_ray_smul_ray (a b : ℝ) : boostTo (ray n hn a) • ray n hn b = ray n hn (a + b) := by
  apply Velocity.ext
  rw [smul_velocity_val, ray_val, ray_val, Lorentz.Vector.smul_add, smul_scalar, smul_scalar, boostTo_ray_rest,
    boostTo_ray_space, cosh_add, sinh_add]
  match_scalars <;> ring

theorem boostTo_ray_mul (a b : ℝ) :
    boostTo (ray n hn a) * boostTo (ray n hn b) = boostTo (ray n hn (a + b)) := by
  apply Subtype.ext
  apply LorentzGroup.eq_of_action_vector_eq
  intro x
  change ((boostTo (ray n hn a)).1 * (boostTo (ray n hn b)).1) • x = _
  rw [mul_smul, boostTo_ray_smul hn b, boostTo_ray_smul hn a, boostTo_ray_smul hn (a + b)]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, product_rest_rest,
    product_rest_space, product_space_rest, product_space_self hn, cosh_add, sinh_add]
  match_scalars <;> ring

/-- **No rotation along one line.** -/
theorem wigner_ray (a b : ℝ) : wigner (boostTo (ray n hn a)) (ray n hn b) = 1 := by
  rw [wigner, mul_assoc, boostTo_ray_mul, boostTo_ray_smul_ray, inv_mul_cancel]

end Products

/-! ## D. Two boosts at right angles -/

section Perpendicular
variable {n m : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (h : inner ℝ n m = 0)

include h in
/-- The body moves along `n` with the rapidity `a`, and is then boosted along `m` by the rapidity `b`.
For any direction `x` and any `y`, this is the component of `W x` along `y`. -/
private theorem product_wigner (a b : ℝ) (y : Lorentz.Vector d) :
    ⟪(wigner (boostTo (ray m hm b)) (ray n hn a)).1 • spaceVec n, y⟫ₘ =
      ⟪(sinh a * cosh b) • rest d + (sinh a * sinh b) • spaceVec m + cosh a • spaceVec n,
        (boostTo (boostTo (ray m hm b) • ray n hn a)).1 • y⟫ₘ := by
  rw [← minkowskiProduct_invariant _ y (boostTo (boostTo (ray m hm b) • ray n hn a)).1]
  congr 2
  change (boostTo (boostTo (ray m hm b) • ray n hn a)).1 •
    (((boostTo (boostTo (ray m hm b) • ray n hn a)).1⁻¹ * (boostTo (ray m hm b)).1 *
      (boostTo (ray n hn a)).1) • spaceVec n) = _
  rw [mul_smul, mul_smul, smul_inv_smul, boostTo_ray_space, Lorentz.Vector.smul_add, smul_scalar, smul_scalar,
    boostTo_ray_rest, boostTo_ray_perpendicular hm h]
  match_scalars <;> ring

include h in
private theorem boostTo_image (a b : ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    (boostTo (boostTo (ray m hm b) • ray n hn a)).1 • spaceVec k =
      spaceVec k + ((cosh a * sinh b * inner ℝ k m + sinh a * inner ℝ k n) / (1 + cosh a * cosh b)) •
        ((1 + cosh a * cosh b) • rest d + (cosh a * sinh b) • spaceVec m + sinh a • spaceVec n) := by
  have hw : (boostTo (ray m hm b) • ray n hn a).1 =
      (cosh a * cosh b) • rest d + (cosh a * sinh b) • spaceVec m + sinh a • spaceVec n := by
    rw [smul_velocity_val, ray_val, Lorentz.Vector.smul_add, smul_scalar, smul_scalar, boostTo_ray_rest,
      boostTo_ray_perpendicular hm h]
    match_scalars <;> ring
  change generalizedBoost 0 (boostTo (ray m hm b) • ray n hn a) • spaceVec k = _
  rw [generalizedBoost_apply_expand, hw]
  simp only [map_add, map_smul, smul_eq_mul, product_rest_rest, product_rest_space,
    product_space_rest, product_spaceVec, mul_one, mul_zero, add_zero, zero_add, zero_smul]
  match_scalars <;> ring

include h in
/-- **The cosine of the Wigner angle**: `W` takes the direction `n` to one whose component along `n` is
`(γ₁ + γ₂) / (1 + γ₁ γ₂)`, with `γ₁ = cosh a` and `γ₂ = cosh b`. -/
theorem wigner_perpendicular (a b : ℝ) :
    -⟪(wigner (boostTo (ray m hm b)) (ray n hn a)).1 • spaceVec n, spaceVec n⟫ₘ =
      (cosh a + cosh b) / (1 + cosh a * cosh b) := by
  have hp : 1 + cosh a * cosh b ≠ 0 := by
    have := mul_pos (cosh_pos a) (cosh_pos b); linarith
  have h' : inner ℝ m n = 0 := by rw [real_inner_comm]; exact h
  have hnn : inner ℝ n n = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hmm : inner ℝ m m = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hm, one_pow]
  rw [product_wigner hn hm h, boostTo_image hn hm h]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, product_rest_rest,
    product_rest_space, product_space_rest, product_spaceVec, h, h', hnn, hmm]
  field_simp
  linear_combination (-(sinh a ^ 2 * cosh a)) * cosh_sq b + cosh b * cosh_sq a

include h in
/-- **The sine of the Wigner angle**: the component along `m` is `sinh a sinh b / (1 + γ₁ γ₂)`. -/
theorem wigner_perpendicular_sin (a b : ℝ) :
    -⟪(wigner (boostTo (ray m hm b)) (ray n hn a)).1 • spaceVec n, spaceVec m⟫ₘ =
      sinh a * sinh b / (1 + cosh a * cosh b) := by
  have hp : 1 + cosh a * cosh b ≠ 0 := by
    have := mul_pos (cosh_pos a) (cosh_pos b); linarith
  have h' : inner ℝ m n = 0 := by rw [real_inner_comm]; exact h
  have hnn : inner ℝ n n = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hmm : inner ℝ m m = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hm, one_pow]
  rw [product_wigner hn hm h, boostTo_image hn hm h]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, product_rest_rest,
    product_rest_space, product_space_rest, product_spaceVec, h, h', hnn, hmm]
  field_simp
  linear_combination (-(sinh a * sinh b * cosh a ^ 2)) * cosh_sq b

include h in
/-- **Two boosts at right angles always turn the spin**, unless one of them is trivial. -/
theorem wigner_perpendicular_ne_one {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    wigner (boostTo (ray m hm b)) (ray n hn a) ≠ 1 := by
  intro h1
  have h2 := wigner_perpendicular_sin hn hm h a b
  rw [h1] at h2
  have h3 : ((1 : restricted d).1 • spaceVec n : Lorentz.Vector d) = spaceVec n := one_smul _ _
  rw [h3, product_spaceVec, h, neg_neg, eq_comm, div_eq_zero_iff] at h2
  rcases h2 with h2 | h2
  · rcases mul_eq_zero.1 h2 with h2 | h2
    · exact ha (sinh_eq_zero.1 h2)
    · exact hb (sinh_eq_zero.1 h2)
  · have := mul_pos (cosh_pos a) (cosh_pos b); linarith

end Perpendicular

end PhyslibQuantumMechanics.ReferenceFrames.Relativistic
