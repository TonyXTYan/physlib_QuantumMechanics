/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.RepeaterReadout

/-!
# CHSH thresholds after swapping independent Werner links

For a chain of visibility product v, the corrected score 2√2 v
attains the optimum over non-degenerate spin measurements. The positive
CHSH orientation agrees with the circuit implementation. Locality
here refers to the two-input endpoint table, conditional on a ready
pair. The two-setting threshold does not test source independence.

The four-link example has 97% visibility on each ready link, with
no additional memory or swap errors and no endpoint losses.
-/

namespace PhyslibQuantumMechanics.Repeater

open Network Real InnerProductSpace
noncomputable section

theorem werner_correlation (v : Set.Icc (0 : ℝ) 1) (θ φ η ψ : ℝ) :
    correlation (werner v) θ φ η ψ = v.val * SpinBell.E .phiPlus θ φ η ψ := by
  rw [← mean_tensor]
  norm_num [werner, Weights.mean, Fintype.sum_prod_type, Fin.sum_univ_two,
    Prod.mk_zero_zero, kind, SpinBell.E, SpinBell.tensor]
  ring

/-- Rotating the right analyser by π about the y axis translates to
the singlet convention of `TwoQubit.werner`. -/
theorem singlet_frame (v : Set.Icc (0 : ℝ) 1) (θ φ η ψ : Bool → ℝ) :
    settings (werner v) θ φ η ψ = TwoQubit.table (TwoQubit.werner v)
      (fun x => SpinBell.axis (θ x) (φ x)) (fun y => SpinBell.axis (π - η y) (π - ψ y)) := by
  funext x y a b
  rw [cell, werner_correlation, TwoQubit.table, TwoQubit.werner_cell,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [SpinBell.axis, SpinBell.E, SpinBell.tensor, dotProduct, Fin.sum_univ_three,
    show Circuit.sign = TwoQubit.sign by rfl, sin_sub, cos_sub]
  ring

theorem werner_table (v : Set.Icc (0 : ℝ) 1) :
    table (werner v) = Fine.isotropic (v.val * (√2 / 2)) := by
  funext x y a b
  rw [table, cell, werner_correlation]
  cases x <;> cases y <;> cases a <;> cases b <;>
    norm_num [Circuit.alice, Circuit.bob, Circuit.sign, SpinBell.E, SpinBell.tensor,
      Fine.isotropic, CHSH.win, cos_pi_div_four, sin_pi_div_four] <;> ring

theorem ideal_eq : table perfect = Circuit.ideal := by
  rw [← werner_one, werner_table, Circuit.ideal_eq]
  simp

theorem werner_score (v : Set.Icc (0 : ℝ) 1) :
    Fine.score (table (werner v)) false false = 2 * √2 * v.val := by
  rw [werner_table, Fine.score_isotropic]
  norm_num
  ring

/-- No other four projective directions improve on the chosen bisectors. -/
theorem optimal (v : Set.Icc (0 : ℝ) 1) (θ φ η ψ : Bool → ℝ) :
    |Fine.score (settings (werner v) θ φ η ψ) false false| ≤
      Fine.score (table (werner v)) false false := by
  rw [singlet_frame, TwoQubit.table_score, werner_score]
  exact (TwoQubit.werner_max v).2 ⟨_,_,_,_, SpinBell.axis_unit .., SpinBell.axis_unit ..,
    SpinBell.axis_unit .., SpinBell.axis_unit .., rfl⟩

theorem werner_local (v : Set.Icc (0 : ℝ) 1) :
    table (werner v) ∈ Fine.localPolytope ↔ v.val ≤ √2 / 2 := by
  rw [werner_table, Fine.isotropic_local_iff, abs_of_nonneg (mul_nonneg v.property.1 (by positivity))]
  conv_rhs => rw [← mul_le_mul_iff_left₀ (show 0 < √2 / 2 by positivity), Bell.half_sq]

/-- The strict violation threshold in terms of final pair fidelity. -/
theorem chain_nonlocal (vs : List (Set.Icc (0 : ℝ) 1)) :
    table (chain (vs.map werner)) ∉ Fine.localPolytope ↔
      (1 + 3 * (√2 / 2)) / 4 < fidelity (chain (vs.map werner)) := by
  rw [chain_werner, werner_fidelity, werner_local, not_le]
  constructor <;> intro h <;> linarith

/-- Visibility on each elementary link, conditional on its herald. -/
def visibility : Set.Icc (0 : ℝ) 1 := ⟨0.97, by norm_num⟩

/-- A homogeneous chain of n such links. -/
def run (n : ℕ) := table (chain (List.replicate n (werner visibility)))

theorem run_eq (n : ℕ) : run n = table (werner (visibility^n)) := by
  have h := chain_werner (List.replicate n visibility)
  rw [List.map_replicate, List.prod_replicate] at h
  rw [run, h]

private theorem sqrt_lower : 1.414 < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

/-- Eleven such links violate CHSH, twelve or more give a local table. -/
theorem cutoff (n : ℕ) : run n ∈ Fine.localPolytope ↔ 12 ≤ n := by
  rw [run_eq, werner_local]
  change (0.97:ℝ)^n ≤ √2 / 2 ↔ _
  have h₁ := sqrt_lower
  have h₂ : √2 < 1.415 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  constructor
  · intro h
    by_contra! hlt
    have hu := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 0.97) (by norm_num)
      (show n ≤ 11 by omega)
    norm_num at hu
    linarith
  · intro h
    have hu := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 0.97) (by norm_num) h
    norm_num at hu
    linarith

/-- Four links with three perfect Pauli corrections. -/
def design : Fine.Table := run 4

theorem design_valid : Fine.Valid design := valid _

theorem design_win : (81:ℝ)/100 ≤ CHSH.Settings.uniform.game design := by
  rw [CHSH.Settings.uniform_game design_valid, design, run_eq, werner_score]
  change 81/100 ≤ 1/2 + 2 * √2 * (0.97:ℝ)^4 / 8
  linarith [sqrt_lower]

end
end PhyslibQuantumMechanics.Repeater
