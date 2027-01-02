/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.SpinBell
import PhyslibQuantumMechanics.Nonlocality.Werner

/-!
# Singlet projectors and Stern–Gerlach readout

The two routes to the joint probabilities agree at every direction.
The four coplanar settings also attain the tensor optimum for every
Werner visibility. A single fixed relabelling makes the score positive.
-/

namespace PhyslibQuantumMechanics.SpinBell

open Real InnerProductSpace TwoQubit

noncomputable section

/-- Spherical polar coordinates of a magnet direction. -/
def axis (θ φ : ℝ) : Axis := !₂[sin θ * cos φ, sin θ * sin φ, cos θ]

theorem axis_unit (θ φ : ℝ) : ‖axis θ φ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp only [length_sq, axis, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_pow]
  simp [← mul_add, sin_sq_add_cos_sq, cos_sq_add_sin_sq]

/-- Comparison of Born traces with projections onto the analyser eigenvectors. -/
theorem projector_eq (θ φ η ψ : ℝ) (a b : Bool) :
    TwoQubit.prob singlet.state (axis θ φ) (axis η ψ) a b =
      prob .singlet θ φ η ψ (if a then 1 else 0) (if b then 1 else 0) := by
  rw [singlet_cell, prob_eq, EuclideanSpace.inner_eq_star_dotProduct]
  cases a <;> cases b <;>
    simp [E, SpinBell.tensor, axis, sign, dotProduct, Fin.sum_univ_three] <;> ring

/-- Choose the z and x axes and their two bisectors. -/
def leftAxis (x : Bool) := axis (if x then π / 2 else 0) 0
def rightAxis (y : Bool) := axis (if y then -(π / 4) else π / 4) 0

theorem table_eq : table singlet.state leftAxis rightAxis = singletTable := by
  funext x y a b
  exact projector_eq _ _ _ _ _ _

/-- A fixed choice of bisectors remains optimal after depolarisation. -/
theorem bisectors_optimal (v : Set.Icc (0 : ℝ) 1) :
    IsGreatest (scores (TwoQubit.tensor (werner v)))
      |Fine.score (table (werner v) leftAxis rightAxis) false false| := by
  rw [table_score, werner, score_scale, ← table_score, table_eq, singlet_score, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ 2 * √2), mul_comm]
  exact werner_max v

theorem recorded (v : Set.Icc (0 : ℝ) 1) (x y a b : Bool) :
    table (werner v) leftAxis rightAxis x y a (!b) =
      Fine.isotropic (v.val * (√2 / 2)) x y a b := by
  have h : table singlet.state leftAxis rightAxis x y a (!b) =
      Fine.isotropic (√2 / 2) x y a b := by rw [table_eq, relabel]
  unfold table at *
  rw [werner, depolarise_prob, h]
  unfold Fine.isotropic
  split <;> ring

end
end PhyslibQuantumMechanics.SpinBell
