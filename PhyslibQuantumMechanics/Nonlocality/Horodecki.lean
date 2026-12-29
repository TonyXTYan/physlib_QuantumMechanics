/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-!
# Optimal CHSH measurements on a real correlation tensor

The two sums and differences of Bob's unit directions are perpendicular.
Their squared lengths add to four. Projecting onto the strongest singular
direction gives a bound by the two largest squared singular values.
The construction in `attain_plane` also handles a direction in the kernel.
-/

namespace PhyslibQuantumMechanics.TwoQubit

open InnerProductSpace Real LinearMap

noncomputable section

/-- Cartesian Bloch coordinates in X,Y,Z order. -/
abbrev Axis := EuclideanSpace ℝ (Fin 3)

/-- The real linear map from Bob's coordinates to Alice's. -/
abbrev Tensor := Axis →ₗ[ℝ] Axis

/-- Signed CHSH score for four analyser directions. -/
def score (T : Tensor) (a c b d : Axis) : ℝ :=
  ⟪a, T b⟫_ℝ + ⟪a, T d⟫_ℝ + ⟪c, T b⟫_ℝ - ⟪c, T d⟫_ℝ

/-- Attainable absolute scores for non-degenerate binary projective measurements. -/
def scores (T : Tensor) : Set ℝ :=
  {s | ∃ a c b d : Axis, ‖a‖ = 1 ∧ ‖c‖ = 1 ∧ ‖b‖ = 1 ∧ ‖d‖ = 1 ∧ |score T a c b d| = s}

/-- Eigenvalues of TᵀT in decreasing order, with multiplicity. -/
def squaredGain (T : Tensor) : Fin 3 → ℝ :=
  (isSymmetric_adjoint_comp_self T).eigenvalues finrank_euclideanSpace_fin

/-- A frame of right singular directions, including zero singular values. -/
def frame (T : Tensor) : OrthonormalBasis (Fin 3) ℝ Axis :=
  (isSymmetric_adjoint_comp_self T).eigenvectorBasis finrank_euclideanSpace_fin

theorem gain_antitone (T : Tensor) : Antitone (squaredGain T) :=
  (isSymmetric_adjoint_comp_self T).eigenvalues_antitone _

theorem spectral (T : Tensor) (i : Fin 3) (x : Axis) :
    ⟪T (frame T i), T x⟫_ℝ = squaredGain T i * ⟪frame T i, x⟫_ℝ := by
  rw [← adjoint_inner_left]
  change ⟪(adjoint T ∘ₗ T) _, x⟫_ℝ = _
  unfold frame squaredGain
  rw [IsSymmetric.apply_eigenvectorBasis, real_inner_smul_left]
  simp

theorem gain_eq (T : Tensor) (i : Fin 3) : squaredGain T i = ‖T (frame T i)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, spectral, OrthonormalBasis.inner_eq_ite]
  simp

private theorem bound_direction (T : Tensor) (x : Axis) :
    ‖T x‖ ^ 2 ≤ squaredGain T 1 * ‖x‖ ^ 2 +
      (squaredGain T 0 - squaredGain T 1) * ⟪frame T 0, x⟫_ℝ ^ 2 := by
  have h : ‖T x‖ ^ 2 = ∑ i, squaredGain T i * ⟪frame T i, x⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← adjoint_inner_left, real_inner_comm,
      ← (frame T).sum_inner_mul_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm (frame T i) x, adjoint_inner_right, spectral]
    ring
  have k := (frame T).sum_inner_mul_inner x x
  simp_rw [real_inner_comm (frame T _) x] at k
  rw [real_inner_self_eq_norm_sq, Fin.sum_univ_three] at k
  rw [h, Fin.sum_univ_three, ← k]
  nlinarith only [mul_nonneg (sub_nonneg.mpr (gain_antitone T (show (1 : Fin 3) ≤ 2 by decide)))
    (sq_nonneg ⟪frame T 2, x⟫_ℝ)]

private def direction (x : Axis) := ‖x‖⁻¹ • x

private theorem norm_dir (x : Axis) : ‖direction x‖ ≤ 1 := by
  by_cases h : x = 0
  · simp [h, direction]
  · simp [direction, norm_smul, norm_ne_zero_iff.mpr h]

private theorem recover (x : Axis) : ‖x‖ • direction x = x := by
  by_cases h : x = 0
  · simp [h]
  · rw [direction, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]

private theorem components {u v e : Axis} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (huv : ⟪u, v⟫_ℝ = 0) (he : ‖e‖ = 1) :
    ⟪e, u⟫_ℝ ^ 2 + ⟪e, v⟫_ℝ ^ 2 ≤ 1 := by
  have h := sq_nonneg ‖e - (⟪e, u⟫_ℝ • u + ⟪e, v⟫_ℝ • v)‖
  rw [norm_sub_sq_real, norm_add_sq_real, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, huv, he] at h
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  nlinarith only [h, mul_nonneg (sq_nonneg ⟪e, u⟫_ℝ)
    (show 0 ≤ 1 - ‖u‖ ^ 2 by nlinarith [norm_nonneg u]),
    mul_nonneg (sq_nonneg ⟪e, v⟫_ℝ) (show 0 ≤ 1 - ‖v‖ ^ 2 by nlinarith [norm_nonneg v])]

/-- Two perpendicular directions capture at most the leading two gains. -/
theorem plane_le (T : Tensor) {x y : Axis} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hxy : ⟪x,y⟫_ℝ = 0) :
    ‖T x‖ ^ 2 + ‖T y‖ ^ 2 ≤ squaredGain T 0 + squaredGain T 1 := by
  have hg : 0 ≤ squaredGain T 1 := by rw [gain_eq]; positivity
  have he := components hx hy hxy ((frame T).orthonormal.1 0)
  have h := sub_nonneg.mpr (gain_antitone T (show (0 : Fin 3) ≤ 1 by decide))
  nlinarith only [bound_direction T x, bound_direction T y, mul_le_mul_of_nonneg_left he h,
    mul_le_mul_of_nonneg_left (show ‖x‖ ^ 2 ≤ 1 by nlinarith [norm_nonneg x]) hg,
    mul_le_mul_of_nonneg_left (show ‖y‖ ^ 2 ≤ 1 by nlinarith [norm_nonneg y]) hg]

theorem score_split (T : Tensor) (a c b d : Axis) :
    score T a c b d = ⟪a, T (b+d)⟫_ℝ + ⟪c, T (b-d)⟫_ℝ := by
  rw [score, map_add, map_sub, inner_add_right, inner_sub_right]
  ring

private theorem image_dir (T : Tensor) (x : Axis) :
    ‖T x‖ = ‖x‖ * ‖T (direction x)‖ := by
  conv_lhs => rw [← recover x, map_smul, norm_smul, Real.norm_eq_abs, abs_norm]

theorem score_le (T : Tensor) {a c b d : Axis}
    (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) (hb : ‖b‖ = 1) (hd : ‖d‖ = 1) :
    |score T a c b d| ≤ 2 * √(squaredGain T 0 + squaredGain T 1) := by
  rw [score_split]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)).trans
  rw [ha, hc, one_mul, one_mul, image_dir T (b+d), image_dir T (b-d)]
  have hp : ‖b+d‖ ^ 2 + ‖b-d‖ ^ 2 = 4 := by
    rw [norm_add_sq_real, norm_sub_sq_real, hb, hd]
    ring
  have horth : ⟪direction (b+d), direction (b-d)⟫_ℝ = 0 := by
    unfold direction
    rw [real_inner_smul_left, real_inner_smul_right, inner_add_left,
      inner_sub_right, inner_sub_right, real_inner_comm d b,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hb, hd]
    ring
  have h := plane_le T (norm_dir _) (norm_dir _) horth
  have h0 := le_trans (by positivity) h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt h0]
  nlinarith only [sq_nonneg (‖b+d‖ * ‖T (direction (b-d))‖ - ‖b-d‖ * ‖T (direction (b+d))‖),
    show (‖b+d‖ ^ 2 + ‖b-d‖ ^ 2) * (‖T (direction (b+d))‖ ^ 2 + ‖T (direction (b-d))‖ ^ 2)
        ≤ 4 * (squaredGain T 0 + squaredGain T 1) by rw [hp]; linarith]

private theorem align (z e : Axis) (he : ‖e‖ = 1) :
    ∃ a : Axis, ‖a‖ = 1 ∧ ⟪a, z⟫_ℝ = ‖z‖ := by
  by_cases h : z = 0
  · exact ⟨e, he, by simp [h]⟩
  have hn := norm_ne_zero_iff.mpr h
  refine ⟨direction z, by simp [direction, norm_smul, hn], ?_⟩
  rw [direction, real_inner_smul_left, real_inner_self_eq_norm_mul_norm,
    ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- Alice aligns with the two images. Bob sets his half-angle by their
lengths. If both lengths vanish any common direction in this plane works. -/
theorem attain_plane (T : Tensor) {x y : Axis} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ho : ⟪x,y⟫_ℝ = 0) :
    2 * √(‖T x‖ ^ 2 + ‖T y‖ ^ 2) ∈ scores T := by
  obtain ⟨a, ha, ha'⟩ := align (T x) x hx
  obtain ⟨c, hc, hc'⟩ := align (T y) y hy
  let r := √(‖T x‖ ^ 2 + ‖T y‖ ^ 2)
  have hr : r ^ 2 = ‖T x‖ ^ 2 + ‖T y‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  by_cases hz : r = 0
  · have hz' : ‖T x‖ = 0 := by nlinarith [sq_nonneg ‖T y‖]
    refine ⟨a, c, x, x, ha, hc, hx, hx, ?_⟩
    change |score T a c x x| = 2 * r
    simp [score, ha', hz', hz]
  let u := ‖T x‖ • x
  let v := ‖T y‖ • y
  have h : ‖u+v‖ = r ∧ ‖u-v‖ = r := by
    have huv : ⟪u,v⟫_ℝ = 0 := by
      unfold u v
      rw [real_inner_smul_left, real_inner_smul_right, ho, mul_zero, mul_zero]
    have hu : ‖u‖ = ‖T x‖ := by simp [u, norm_smul, hx]
    have hv : ‖v‖ = ‖T y‖ := by simp [v, norm_smul, hy]
    constructor
    · exact (sq_eq_sq₀ (norm_nonneg _) hr0).mp (by rw [norm_add_sq_real, huv, hu, hv, hr]; ring)
    · exact (sq_eq_sq₀ (norm_nonneg _) hr0).mp (by rw [norm_sub_sq_real, huv, hu, hv, hr]; ring)
  refine ⟨a, c, r⁻¹ • (u+v), r⁻¹ • (u-v), ha, hc,
    by rw [norm_smul, h.1, Real.norm_eq_abs, abs_inv, abs_of_nonneg hr0, inv_mul_cancel₀ hz],
    by rw [norm_smul, h.2, Real.norm_eq_abs, abs_inv, abs_of_nonneg hr0, inv_mul_cancel₀ hz], ?_⟩
  have hs : score T a c (r⁻¹ • (u+v)) (r⁻¹ • (u-v)) = 2 * r := by
    rw [score_split, ← smul_add, ← smul_sub, show u+v+(u-v) = u+u by abel,
      show u+v-(u-v) = v+v by abel]
    simp only [u, v, map_smul, map_add, real_inner_smul_right, inner_add_right, ha', hc']
    field_simp
    nlinarith
  rw [hs, abs_of_nonneg (by positivity : 0 ≤ 2 * r)]

/-- Horodecki's formula, as a maximum with a witnessing quadruple. -/
theorem horodecki (T : Tensor) :
    IsGreatest (scores T) (2 * √(squaredGain T 0 + squaredGain T 1)) := by
  constructor
  · rw [gain_eq, gain_eq]
    exact attain_plane T ((frame T).orthonormal.1 _) ((frame T).orthonormal.1 _)
      (by simp)
  · rintro _ ⟨a,c,b,d,ha,hc,hb,hd,rfl⟩
    exact score_le T ha hc hb hd

/-- Strict violation is possible precisely above the sum-of-squares boundary. -/
theorem violation_iff (T : Tensor) :
    (∃ s ∈ scores T, 2 < s) ↔ 1 < squaredGain T 0 + squaredGain T 1 := by
  have hn : 0 ≤ squaredGain T 0 + squaredGain T 1 := by rw [gain_eq, gain_eq]; positivity
  have hs := Real.sq_sqrt hn
  constructor
  · rintro ⟨s, hm, h⟩
    nlinarith [(horodecki T).2 hm]
  · intro h
    exact ⟨_, (horodecki T).1, by nlinarith [Real.sqrt_nonneg (squaredGain T 0 + squaredGain T 1)]⟩

end
end PhyslibQuantumMechanics.TwoQubit
