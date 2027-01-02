/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.CollectiveSpin

/-!
# Optimising the collective witness

Take the mean Z spin to vanish and orient X so its mean is nonnegative.
For each choice of c the other coefficient must satisfy c² + s² = 1.
The optimum may be an endpoint, including when there is no squeezing.
The strict threshold in `violation_iff` is for this two-axis family.

`visibility_iff` treats a different question, the tolerance to an
unpolarised background with vanishing distinct-particle correlations
when the axes are kept fixed.
-/

namespace PhyslibQuantumMechanics.Collective

noncomputable section

variable {N X Z ZZ c s : ℝ}

/-- Complete the square without dividing by the reduction N − ZZ
in the second moment relative to uncorrelated unpolarised spins. -/
theorem complete_square (N X ZZ : ℝ) (hc : c ^ 2 + s ^ 2 = 1) :
    2 * (N - ZZ) * witness N X 0 ZZ c s =
      (2 * (N - ZZ) * c - X) ^ 2 + 4 * (N - ZZ) * ZZ - X ^ 2 := by
  unfold witness
  rw [show s ^ 2 = 1 - c ^ 2 by linarith]
  ring

/-- If the formal stationary point is outside the admissible interval,
or the quadratic is concave or constant, c = 1 attains the minimum. -/
theorem endpoint (hx : 0 ≤ X) (he : 2 * (N - ZZ) ≤ X) (hc : c ^ 2 + s ^ 2 = 1) :
    witness N X 0 ZZ 1 0 ≤ witness N X 0 ZZ c s := by
  have hl : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hr : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hp : 0 ≤ X - (N - ZZ) * (1 + c) := by
    rcases le_total 0 (N - ZZ) with h | h
    · nlinarith only [he, mul_nonneg h (sub_nonneg.mpr hr)]
    · exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg h (by linarith)).trans hx)
  unfold witness
  rw [show s ^ 2 = 1 - c ^ 2 by linarith]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hr) hp]

/-- An interior optimum with explicit unit axes. The theorem also
gives the minimum value and its comparison with every other tilt. -/
theorem interior (hx : 0 ≤ X) (hi : X < 2 * (N - ZZ)) :
    let u := X / (2 * (N - ZZ))
    let v := Real.sqrt (1 - u ^ 2)
    u ^ 2 + v ^ 2 = 1 ∧
    witness N X 0 ZZ u v = (4 * (N - ZZ) * ZZ - X ^ 2) / (2 * (N - ZZ)) ∧
    ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 → witness N X 0 ZZ u v ≤ witness N X 0 ZZ c s := by
  intro u v
  have hk : 0 < 2 * (N - ZZ) := hx.trans_lt hi
  have hu : 0 ≤ u := div_nonneg hx hk.le
  have hu' : u < 1 := (div_lt_one hk).mpr hi
  have hv : u ^ 2 + v ^ 2 = 1 := by
    rw [show v ^ 2 = 1 - u ^ 2 from Real.sq_sqrt (by nlinarith)]
    ring
  have h := complete_square N X ZZ hv
  rw [show 2 * (N - ZZ) * u = X from mul_div_cancel₀ X hk.ne', sub_self,
    zero_pow (by decide : 2 ≠ 0), zero_add] at h
  refine ⟨hv, (eq_div_iff hk.ne').mpr ((mul_comm ..).trans h), fun c s hc => ?_⟩
  rw [← mul_le_mul_iff_right₀ hk, complete_square N X ZZ hc, h]
  linarith only [sq_nonneg (2 * (N - ZZ) * c - X)]

/-- Exact threshold with X oriented along the mean spin. The physical
bound X ≤ N excludes violation at the endpoint. Equality at the threshold
does not violate the Bell inequality. -/
theorem violation_iff (hx : 0 ≤ X) (hN : X ≤ N) (ZZ : ℝ) :
    (∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ witness N X 0 ZZ c s < 0) ↔
      ZZ < (N - Real.sqrt (N ^ 2 - X ^ 2)) / 2 := by
  have hsq : 0 ≤ N ^ 2 - X ^ 2 := by nlinarith
  have hs := Real.sq_sqrt hsq
  have hroot := Real.sqrt_nonneg (N ^ 2 - X ^ 2)
  constructor
  · rintro ⟨c, s, hc, hv⟩
    have hi : X < 2 * (N - ZZ) := by
      by_contra! he
      have h := (endpoint hx he hc).trans_lt hv
      unfold witness at h
      linarith
    have h := mul_neg_of_pos_of_neg (hx.trans_lt hi) hv
    rw [complete_square N X ZZ hc] at h
    have h1 : 0 < N - 2 * ZZ := by
      by_contra! hle
      have hz : N - ZZ ≤ ZZ := by linarith
      nlinarith only [mul_le_mul_of_nonneg_left hz (show 0 ≤ N - ZZ by linarith),
        pow_lt_pow_left₀ hi hx (by decide : 2 ≠ 0), h, sq_nonneg (2 * (N - ZZ) * c - X)]
    have h2 : (Real.sqrt (N ^ 2 - X ^ 2)) ^ 2 < (N - 2 * ZZ) ^ 2 := by
      nlinarith only [hs, h, sq_nonneg (2 * (N - ZZ) * c - X)]
    have h3 : Real.sqrt (N ^ 2 - X ^ 2) < N - 2 * ZZ := by nlinarith only [h1, h2]
    linarith
  · intro hz
    have hi : X < 2 * (N - ZZ) := by linarith
    obtain ⟨ha, he, _⟩ := interior hx hi
    refine ⟨_, _, ha, ?_⟩
    rw [he]
    apply div_neg_of_neg_of_pos _ (hx.trans_lt hi)
    have h : Real.sqrt (N ^ 2 - X ^ 2) < N - 2 * ZZ := by linarith
    nlinarith only [hs, pow_lt_pow_left₀ h hroot (by decide : 2 ≠ 0)]

/-- Mix with a background of the same count, zero mean spins and zero
distinct-pair correlations. The mean count is unchanged. -/
theorem visibility (N X Z ZZ c s v : ℝ) :
    witness N (v * X) (v * Z) (v * ZZ + (1 - v) * N) c s =
      v * witness N X Z ZZ c s + (1 - v) * (2 * N) := by
  unfold witness
  ring

/-- Exact fixed-axis visibility threshold for an initially negative score.
For a physical mixture the signal fraction v lies between zero and one. -/
theorem visibility_iff (hN : 0 < N) (hw : witness N X Z ZZ c s < 0) (v : ℝ) :
    witness N (v * X) (v * Z) (v * ZZ + (1 - v) * N) c s < 0 ↔
      2 * N / (2 * N - witness N X Z ZZ c s) < v := by
  rw [visibility, div_lt_iff₀ (by linarith : 0 < 2 * N - witness N X Z ZZ c s)]
  constructor <;> intro h <;> linarith

end
end PhyslibQuantumMechanics.Collective
