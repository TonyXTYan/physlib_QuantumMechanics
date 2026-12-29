/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.DickeTen
import PhyslibQuantumMechanics.Nonlocality.CollectiveSpin

/-!
# A collective violation with CHSH-local two-spin marginals

On every ordered pair of the symmetric ten-spin preparation measure
cX ± sZ. Mix the preparation with white noise independently of the
settings. The two-spin projection of the white component is maximally
mixed. Its fraction is 1 − v, with the same v for every ordered pair.

A negative collective score rules out one set of local instructions
for all ten spins. Each pair separately still admits local instructions,
even for arbitrary projective axes. The collective test uses the full
ensemble and requires the particle-local hypothesis of `Collective`.
-/

namespace PhyslibQuantumMechanics.Dicke

open TwoQubit Collective Real Matrix
open scoped Kronecker
noncomputable section

/-- Moments in Pauli units. The second moment of the Z sum includes
all ten self terms. -/
theorem moments :
    expect pair σX 1 = 9/16 ∧ expect pair σZ 1 = 0 ∧
    expect pair σZ σZ = -5/48 ∧ expect pair σX σZ = 0 ∧ expect pair σZ σX = 0 := by
  simp only [expect, pair, trace, diag_apply, Matrix.mul_apply, ten_entry,
    kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num [σX, σZ, down, entry, Matrix.one_apply, Complex.div_re, Complex.div_im]

theorem collective_moments :
    10 * expect pair σX 1 = 45/8 ∧ 10 * expect pair σZ 1 = 0 ∧
    10 + 90 * expect pair σZ σZ = 5/8 := by
  obtain ⟨h,g,k,_⟩ := moments
  norm_num [h,g,k]

variable (v : Set.Icc (0:ℝ) 1)

/-- All two-spin probabilities, including preparation noise. -/
def experiment (c s : ℝ) := pairTable (depolarise pair v) c s

theorem probability (c s : ℝ) (x y a b : Bool) :
    experiment v c s x y a b =
      v.val * pairTable pair c s x y a b + (1 - v.val) / 4 := depolarise_prob ..

theorem valid_table {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    Fine.Valid (experiment v c s) := pair_valid _ h

/-- Each isolated pair admits a local model, for any two projective
axes per station, for the entire noise range. -/
theorem noisy_pair_local {A B : Bool → Axis} (ha : ∀ x, ‖A x‖ = 1) (hb : ∀ y, ‖B y‖ = 1) :
    table (depolarise pair v) A B ∈ Fine.localPolytope := by
  refine Fine.mem_localPolytope_iff.mpr ⟨valid _ ha hb, noSignalling .., fun x y => ?_⟩
  have h := (Fine.local_constraints (pair_local ha hb)).2.2 x y
  simp only [Fine.score, TwoQubit.corr] at h ⊢
  change |TwoQubit.score (tensor (depolarise pair v)) _ _ _ _| ≤ 2
  rw [score_scale]
  exact (mul_le_of_le_one_left (abs_nonneg _) v.property.2).trans h

/-- Exact quadratic in the common X component of the two unit axes. -/
theorem collective_score {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    tableScore 10 (experiment v c s) =
      20 - (327/16) * v.val + (75/4) * v.val * (c - 3/10)^2 := by
  obtain ⟨hx,hz,hzz,hxz,hzx⟩ := moments
  have ht : σX.trace = 0 ∧ σZ.trace = 0 := by simp [σX, σZ, trace, Fin.sum_univ_two]
  have he : expect (depolarise pair v) σX σZ = expect (depolarise pair v) σZ σX := by
    simp [depolarise_mean, white_mean, ht, hxz, hzx]
  rw [experiment, pair_score _ _ _ _ he]
  simp [depolarise_mean, white_mean, ht, hx, hz, hzz, witness]
  linear_combination -75/4 * v.val * h

theorem calibrated : (3/10 : ℝ)^2 + (√91 / 10)^2 = 1 := by
  rw [div_pow (√91), Real.sq_sqrt (by norm_num)]
  norm_num

/-- Exact minimum within the common-axis family, including v = 0. -/
theorem minimum :
    IsLeast {r | ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ tableScore 10 (experiment v c s) = r}
      (20 - (327/16) * v.val) := by
  constructor
  · exact ⟨_,_,calibrated, by rw [collective_score v calibrated]; ring⟩
  · rintro r ⟨c,s,h,rfl⟩
    rw [collective_score v h]
    have := v.property.1
    exact le_add_of_nonneg_right (by positivity)

set_option maxRecDepth 4096 in
/-- Threshold for this witness. A nonnegative score alone does not
establish a common ten-spin hidden-variable model. -/
theorem detects_iff :
    (∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ tableScore 10 (experiment v c s) < 0) ↔
      320/327 < v.val := by
  constructor
  · rintro ⟨c,s,h,hs⟩
    rw [collective_score v h] at hs
    have hu : 0 ≤ (75/4) * v.val * (c - 3/10)^2 := by have := v.property.1; positivity
    linarith only [hu, hs]
  · intro hv
    refine ⟨_,_,calibrated,?_⟩
    rw [collective_score v calibrated]
    norm_num
    linarith only [hv]

/-- Opposite verdicts for the two questions about locality on the
same measured pair table. -/
theorem separation (hv : 320/327 < v.val) :
    experiment v (3/10) (√91 / 10) ∈ Fine.localPolytope ∧
      ¬TableLocal 10 (experiment v (3/10) (√91 / 10)) := by
  refine ⟨noisy_pair_local v (axis_unit calibrated) (axis_unit calibrated), fun h => ?_⟩
  have hs := table_local_bound h
  rw [collective_score v calibrated] at hs
  norm_num at hs
  linarith

theorem examples :
    tableScore 10 (experiment 1 (3/10) (√91 / 10)) = -7/16 ∧
    tableScore 10 (experiment ⟨99/100,by norm_num⟩ (3/10) (√91 / 10)) = -373/1600 ∧
    tableScore 10 (experiment ⟨97/100,by norm_num⟩ (3/10) (√91 / 10)) = 281/1600 := by
  norm_num [collective_score _ calibrated]

end
end PhyslibQuantumMechanics.Dicke
