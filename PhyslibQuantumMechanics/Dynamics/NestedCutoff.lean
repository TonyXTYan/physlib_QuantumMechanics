/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.LadderCutoff

/-!
# Comparing two finite Bragg ladders

The residual of the larger interval lies outside both intervals. It is therefore
orthogonal to the difference of the zero-extended states. Only the edge amplitudes
of the smaller interval enter `norm_sub_nested_cutoff_le`. The same orthogonality
gives conservation of the Euclidean norm in `norm_cutoff_eq`.
-/

namespace PhyslibQuantumMechanics.Bragg

open Complex PhyslibQuantumMechanics.Dynamics

variable {ω : ℤ → ℝ} {Ω φ : ℝ} {l u L U : ℤ}

private lemma inner_exterior_zero (hL : L ≤ l) (hU : u ≤ U)
    (a : CutoffState l u) (b : CutoffState L U) (Ω φ : ℝ) :
    inner ℂ (cutoffEmbed a) (cutoffResidual Ω φ b) = 0 := by
  have hl : L - 1 ∉ Set.Icc l u := by rw [Set.mem_Icc]; omega
  have hu : U + 1 ∉ Set.Icc l u := by rw [Set.mem_Icc]; omega
  rw [cutoffResidual, inner_add_right, lp.inner_single_right, lp.inner_single_right,
    cutoffEmbed_apply a (L - 1), cutoffEmbed_apply a (U + 1), dite_eq_right hl,
    dite_eq_right hu, inner_zero_left, inner_zero_left, add_zero]

private lemma nested_inner (hL : L ≤ l) (hU : u ≤ U) (ω : ℤ → ℝ) (Ω φ : ℝ)
    (a : CutoffState l u) (b : CutoffState L U) :
    (inner ℂ (cutoffEmbed b - cutoffEmbed a)
      (cutoffEmbed (gen 1 (cutoffHamiltonian ω Ω φ) b) -
        cutoffEmbed (gen 1 (cutoffHamiltonian ω Ω φ) a))).re =
    -(inner ℂ (cutoffEmbed b - cutoffEmbed a) (cutoffResidual Ω φ a)).im := by
  let db := cutoffEmbed (gen 1 (cutoffHamiltonian ω Ω φ) b)
  have hx (n : ℤ) : I * (db + I • cutoffResidual Ω φ b) n =
      (ω n : ℂ) * cutoffEmbed b n +
      ((Ω / 2 : ℝ) : ℂ) * ph φ * cutoffEmbed b (n - 1) +
      ((Ω / 2 : ℝ) : ℂ) * ph (-φ) * cutoffEmbed b (n + 1) := by
    rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      mul_add, ← mul_assoc I I, I_mul_I]
    unfold db
    rw [cutoff_eq]
    ring
  have h := re_inner_error hx (cutoff_eq ω Ω φ a)
  have hz : inner ℂ (cutoffEmbed b - cutoffEmbed a) (cutoffResidual Ω φ b) = 0 := by
    rw [inner_sub_left, inner_exterior_zero le_rfl le_rfl, inner_exterior_zero hL hU, sub_zero]
  rw [add_sub_right_comm, inner_add_right, inner_smul_right, hz, mul_zero, add_zero] at h
  exact h

variable {a : ℝ → CutoffState l u} {b : ℝ → CutoffState L U}

private lemma cutoff_deriv (ha : IsCutoffSolution ω Ω φ a) (s : ℝ) :
    HasDerivAt (fun r => cutoffEmbed (a r))
      (cutoffEmbed (gen 1 (cutoffHamiltonian ω Ω φ) (a s))) s :=
  (cutoffEmbed.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s (ha s)

/-- A finite ladder conserves the Euclidean norm of its amplitudes at all real times. -/
theorem norm_cutoff_eq (ha : IsCutoffSolution ω Ω φ a) (t : ℝ) :
    ‖cutoffEmbed (a t)‖ = ‖cutoffEmbed (a 0)‖ := by
  have hd : ∀ s, HasDerivAt (fun r => ‖cutoffEmbed (a r)‖ ^ 2) 0 s := by
    intro s
    have h := nested_inner le_rfl le_rfl ω Ω φ (0 : CutoffState l u) (a s)
    simp [cutoffResidual] at h
    exact (error_sq_deriv (cutoff_deriv ha s)).congr_deriv (by rw [h, mul_zero])
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0)

/-- For two nested nonempty intervals with the same initial state and constant drive,
the difference at time `t ≥ 0` is bounded by the integrated edge norm of the smaller
solution times `|Ω|/2`. Either endpoint may be shared. -/
theorem norm_sub_nested_cutoff_le (hlu : l ≤ u) (hL : L ≤ l) (hU : u ≤ U)
    (ha : IsCutoffSolution ω Ω φ a) (hb : IsCutoffSolution ω Ω φ b)
    (hi : cutoffEmbed (b 0) = cutoffEmbed (a 0)) {t : ℝ} (ht : 0 ≤ t) :
    ‖cutoffEmbed (b t) - cutoffEmbed (a t)‖ ≤ |Ω| / 2 * ∫ s in (0 : ℝ)..t, edgeNorm (a s) := by
  have key := norm_le_integral (e := fun r => cutoffEmbed (b r) - cutoffEmbed (a r))
    (ε := fun s => |Ω| / 2 * edgeNorm (a s))
    (continuous_const.mul ha.continuous_edgeNorm) (fun s => by unfold edgeNorm; positivity)
    (fun s => (cutoff_deriv hb s).sub (cutoff_deriv ha s)) (fun s => ?_) ht
  · simpa only [hi, sub_self, norm_zero, zero_add, intervalIntegral.integral_const_mul] using key
  · rw [nested_inner hL hU, ← norm_cutoffResidual hlu Ω φ]
    exact (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans
      ((norm_inner_le_norm _ _).trans_eq (mul_comm _ _)))

end PhyslibQuantumMechanics.Bragg
