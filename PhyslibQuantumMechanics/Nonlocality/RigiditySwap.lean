/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.RigidityQubits

/-!
# Local swap isometry from the two measured reflections

On either arm split the state into the two eigenspaces of the first
observable. Copy the sign to a fresh qubit and act on the negative branch
with the second observable. Each step uses only that arm's operators.
Opposite arms' branches commute. A change of basis on Bob's output then
puts the target pair into the standard Bell convention.

The first observable intertwines exactly. For the second observable the
squared intertwining error is *half* the squared anticommutator on the
input vector. This construction needs no division by a singular operator
and works even when an observable has a trivial eigenspace.
-/

namespace PhyslibQuantumMechanics.CHSH.Rigidity

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Arm
variable (A : Arm E)

/-- The branch that writes zero. -/
def upper : E →ₗ[ℂ] E := (1 / 2 : ℝ) • (LinearMap.id + A.first.toLinearMap)

/-- The branch that writes one. -/
def lower : E →ₗ[ℂ] E :=
  A.second.toLinearMap.comp ((1 / 2 : ℝ) • (LinearMap.id - A.first.toLinearMap))

/-- Project onto the positive eigenspace. -/
lemma upper_apply (u : E) : A.upper u = (1 / 2 : ℝ) • (u + A.first u) := rfl

/-- Project onto the negative eigenspace, then apply the second observable. -/
lemma lower_apply (u : E) :
    A.lower u = (1 / 2 : ℝ) • (A.second u - A.second (A.first u)) := by
  change A.second ((1 / 2 : ℝ) • (u - A.first u)) = _
  rw [map_real, map_sub]

/-- A single local swap preserves the squared norm. -/
theorem split_sq (u : E) : ‖A.upper u‖ ^ 2 + ‖A.lower u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [upper_apply, lower_apply, ← A.second.map_sub]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, LinearIsometry.norm_map]
  have h := parallelogram_law_with_norm ℂ u (A.first u)
  rw [LinearIsometry.norm_map] at h
  linarith only [h]

/-- A prior application of the first observable fixes the zero branch. -/
lemma upper_first (u : E) : A.upper (A.first u) = A.upper u := by
  rw [upper_apply, upper_apply, first_sq, add_comm]

/-- A prior application of the first observable negates the one branch. -/
lemma lower_first (u : E) : A.lower (A.first u) = -A.lower u := by
  rw [lower_apply, lower_apply, first_sq, ← smul_neg, neg_sub]

/-- Interchanging the two branches simulates the second reflection
up to the anticommutator. -/
theorem swap_error (u : E) :
    ‖A.upper (A.second u) - A.lower u‖ ^ 2 + ‖A.lower (A.second u) - A.upper u‖ ^ 2 =
      ‖A.anti u‖ ^ 2 / 2 := by
  have h : A.upper (A.second u) - A.lower u = (1 / 2 : ℝ) • A.anti u := by
    rw [upper_apply, lower_apply, anti]
    module
  have k : A.lower (A.second u) - A.upper u = (-1 / 2 : ℝ) • A.second (A.anti u) := by
    rw [lower_apply, upper_apply, anti, map_add, second_sq, second_sq]
    module
  rw [h, k]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, LinearIsometry.norm_map]
  ring

private theorem commute_upper (f : E →ₗ[ℂ] E)
    (h : ∀ u, A.first (f u) = f (A.first u)) (u : E) :
    A.upper (f u) = f (A.upper u) := by
  rw [upper_apply, upper_apply, f.map_smul_of_tower, map_add, h]

private theorem commute_lower (f : E →ₗ[ℂ] E)
    (h : ∀ u, A.first (f u) = f (A.first u))
    (k : ∀ u, A.second (f u) = f (A.second u)) (u : E) :
    A.lower (f u) = f (A.lower u) := by
  rw [lower_apply, lower_apply, f.map_smul_of_tower, map_sub, h, k, k]

end Arm

namespace Test
variable (D : Test E)

/-- Each component is a product of local branch operators. -/
def raw : E →ₗᵢ[ℂ] Output E where
  toFun u := quad (D.a.upper (D.b.upper u)) (D.a.upper (D.b.lower u))
    (D.a.lower (D.b.upper u)) (D.a.lower (D.b.lower u))
  map_add' u v := by apply output_ext <;> simp
  map_smul' z u := by apply output_ext <;> simp
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖quad _ _ _ _‖ ^ 2 = _
    rw [quad_sq]
    linarith only [D.a.split_sq (D.b.upper u), D.a.split_sq (D.b.lower u), D.b.split_sq u]

/-- Read the four swap amplitudes by applying Bob’s branches first. -/
lemma raw_apply (u : E) :
    D.raw u = quad (D.a.upper (D.b.upper u)) (D.a.upper (D.b.lower u))
      (D.a.lower (D.b.upper u)) (D.a.lower (D.b.lower u)) := rfl

/-- Locality of the construction. Performing the two swaps in the other
order gives exactly the same isometry, for every input state. -/
theorem raw_reversed (u : E) :
    D.raw u = quad (D.b.upper (D.a.upper u)) (D.b.lower (D.a.upper u))
      (D.b.upper (D.a.lower u)) (D.b.lower (D.a.lower u)) := by
  have uf (v) : D.a.first (D.b.upper v) = D.b.upper (D.a.first v) :=
    (D.b.commute_upper D.a.first.toLinearMap (fun w => (D.ff w).symm) v).symm
  have us (v) : D.a.second (D.b.upper v) = D.b.upper (D.a.second v) :=
    (D.b.commute_upper D.a.second.toLinearMap (fun w => (D.sf w).symm) v).symm
  have lf (v) : D.a.first (D.b.lower v) = D.b.lower (D.a.first v) :=
    (D.b.commute_lower D.a.first.toLinearMap (fun w => (D.ff w).symm)
      (fun w => (D.fs w).symm) v).symm
  have ls (v) : D.a.second (D.b.lower v) = D.b.lower (D.a.second v) :=
    (D.b.commute_lower D.a.second.toLinearMap (fun w => (D.sf w).symm)
      (fun w => (D.ss w).symm) v).symm
  rw [raw_apply, D.a.commute_upper _ uf, D.a.commute_upper _ lf,
    D.a.commute_lower _ uf us, D.a.commute_lower _ lf ls]

private lemma raw_za (u : E) : D.raw (D.a.first u) = za (D.raw u) := by
  rw [raw_reversed, raw_reversed, za_apply]
  simp [Arm.upper_first, Arm.lower_first]

private lemma raw_zb (u : E) : D.raw (D.b.first u) = zb (D.raw u) := by
  rw [raw_apply, raw_apply, zb_apply]
  simp [Arm.upper_first, Arm.lower_first]

private lemma raw_xa (u : E) :
    ‖D.raw (D.a.second u) - xa (D.raw u)‖ ^ 2 = ‖D.a.anti u‖ ^ 2 / 2 := by
  rw [raw_reversed, raw_reversed, xa_apply, output_sq]
  simp only [PiLp.sub_apply, quad00, quad01, quad10, quad11, ← map_sub]
  rw [D.b.split_sq, D.b.split_sq, D.a.swap_error]

private lemma raw_xb (u : E) :
    ‖D.raw (D.b.second u) - xb (D.raw u)‖ ^ 2 = ‖D.b.anti u‖ ^ 2 / 2 := by
  rw [raw_apply, raw_apply, xb_apply, output_sq]
  simp only [PiLp.sub_apply, quad00, quad01, quad10, quad11, ← map_sub]
  rw [add_add_add_comm, D.a.split_sq, D.a.split_sq, D.b.swap_error]

/-- Local extraction, followed by a basis change on Bob's qubit. -/
def extract : E →ₗᵢ[ℂ] Output E := rotate.comp D.raw

/-- The basis change on the second qubit follows the two local swaps. -/
lemma extract_apply (u : E) : D.extract u = rotate (D.raw u) := rfl

/-- Alice's first observable is exactly Pauli Z after extraction. -/
theorem extract_first_a (u : E) : D.extract (D.a.first u) = za (D.extract u) := by
  rw [extract_apply, extract_apply, raw_za, rotate_za]

/-- Bob's first observable is exactly the positive tilt after extraction. -/
theorem extract_first_b (u : E) : D.extract (D.b.first u) = plus (D.extract u) := by
  rw [extract_apply, extract_apply, raw_zb, rotate_zb]

/-- The state-dependent error in identifying Alice's second observable with Pauli X. -/
theorem extract_second_a (u : E) :
    ‖D.extract (D.a.second u) - xa (D.extract u)‖ ^ 2 = ‖D.a.anti u‖ ^ 2 / 2 := by
  rw [extract_apply, extract_apply, ← rotate_xa, ← rotate.map_sub,
    LinearIsometry.norm_map, raw_xa]

/-- The state-dependent error in identifying Bob's second observable with the negative tilt. -/
theorem extract_second_b (u : E) :
    ‖D.extract (D.b.second u) - minus (D.extract u)‖ ^ 2 = ‖D.b.anti u‖ ^ 2 / 2 := by
  rw [extract_apply, extract_apply, ← rotate_xb, ← rotate.map_sub,
    LinearIsometry.norm_map, raw_xb]

end Test
end
end PhyslibQuantumMechanics.CHSH.Rigidity
