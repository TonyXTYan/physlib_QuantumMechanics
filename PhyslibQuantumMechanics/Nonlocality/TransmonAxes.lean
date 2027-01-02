/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.Transmon
import PhyslibQuantumMechanics.Nonlocality.SpinTensor

/-!
# The best plane for a pair of superconducting qubits

The tensor for Φ⁺ after two independent idles is diagonal with entries
(h, −h, k). The optimum uses the X and Z axes when k ≥ h and the X and
Y axes otherwise. The comparison includes the symmetric readout errors.
It is an optimisation over unit Bloch axes, with no filtering.
-/

namespace PhyslibQuantumMechanics.Transmon.Idle

open Real InnerProductSpace
open TwoQubit hiding sign alice bob
open Circuit

noncomputable section

variable (A B : Idle)

/-- The tensor of recorded correlations, ordered X, Y, Z. -/
def tensor : Tensor where
  toFun b := !₂[A.xx B * b 0, -A.xx B * b 1, A.zz B * b 2]
  map_add' := by intros; ext i; fin_cases i <;> simp [mul_add]
  map_smul' := by intros; ext i; fin_cases i <;> simp <;> ring

/-- All polar and azimuthal angles, with the local responses included. -/
theorem tensor_fringe (θ φ η ψ : ℝ) :
    A.wire.fringe B.wire θ φ η ψ =
      ⟪SpinBell.axis θ φ, A.tensor B (SpinBell.axis η ψ)⟫_ℝ := by
  rw [fringe, EuclideanSpace.inner_eq_star_dotProduct]
  simp [tensor, SpinBell.axis, dotProduct, Fin.sum_univ_three, cos_add]
  ring

/-- The four analysers are given by polar and azimuthal angles. -/
def settings (θ φ η ψ : Bool → ℝ) : Fine.Table := fun x y a b =>
  A.wire.prob B.wire (θ x) (φ x) (η y) (ψ y) a b

theorem valid (θ φ η ψ : Bool → ℝ) : Fine.Valid (A.settings B θ φ η ψ) := by
  constructor
  · exact fun _ _ _ _ => pair_nonneg (Noise.built ..) (Noise.built ..)
  · intro x y
    simp only [Fintype.sum_bool, settings, cell, sign, Bool.false_eq_true, ↓reduceIte]
    ring

theorem corr (θ φ η ψ : Bool → ℝ) (x y : Bool) :
    Fine.corr (A.settings B θ φ η ψ) x y =
      A.wire.fringe B.wire (θ x) (φ x) (η y) (ψ y) := by
  simp [Fine.corr, settings, Noise.probability, sign]
  ring

/-- Every score realised by the rotation gates is included in the
tensor optimisation, even though the single-bit means may be biased. -/
theorem realised (θ φ η ψ : Bool → ℝ) :
    |Fine.score (A.settings B θ φ η ψ) false false| ∈ scores (A.tensor B) := by
  refine ⟨_, _, _, _, SpinBell.axis_unit (θ false) (φ false), SpinBell.axis_unit (θ true) (φ true),
    SpinBell.axis_unit (η false) (ψ false), SpinBell.axis_unit (η true) (ψ true), ?_⟩
  simp only [Fine.score, corr, tensor_fringe, Bool.not_false, TwoQubit.score]

private theorem component (i : Fin 3) :
    squaredGain (A.tensor B) i = (A.xx B)^2 +
      ((A.zz B)^2 - (A.xx B)^2) * (frame (A.tensor B) i 2)^2 := by
  have h := length_sq (frame (A.tensor B) i)
  rw [(frame _).orthonormal.1, one_pow] at h
  rw [gain_eq, length_sq]
  simp [tensor] at h ⊢
  linear_combination -(A.xx B)^2 * h

private theorem plane :
    squaredGain (A.tensor B) 0 + squaredGain (A.tensor B) 1 ≤
      (A.xx B)^2 + max ((A.xx B)^2) ((A.zz B)^2) := by
  let z : Axis := !₂[0,0,1]
  have e (x : Axis) : ⟪x,z⟫_ℝ = x 2 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, z]
  have h := (frame (A.tensor B)).sum_inner_mul_inner z z
  simp_rw [real_inner_comm (frame _ _) z, e] at h
  rw [Fin.sum_univ_three, show z 2 = 1 from rfl] at h
  rw [component, component]
  rcases le_total ((A.xx B)^2) ((A.zz B)^2) with hz|hx
  · rw [max_eq_right hz]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz) (sq_nonneg (frame (A.tensor B) 2 2)),
      congrArg (fun t => ((A.zz B)^2 - (A.xx B)^2) * t) h]
  · rw [max_eq_left hx]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (frame (A.tensor B) 0 2)),
      mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (frame (A.tensor B) 1 2))]

/-- Use opposite tilts for Bob in the ZX plane, or use four equatorial
axes. The Z axis is dropped when the transverse response is stronger. -/
def tuned : Fine.Table :=
  if A.zz B ≤ A.xx B then
    A.settings B (fun _ => π/2) alice (fun _ => π/2) (fun y => -bob y)
  else
    let β := arctan (A.xx B / A.zz B)
    A.settings B alice 0 (fun y => if y then -β else β) 0

theorem tuned_valid : Fine.Valid (A.tuned B) := by
  unfold tuned
  split <;> exact valid ..

private theorem tilt {h k : ℝ} (hk : 0 < k) :
    k * cos (arctan (h/k)) + h * sin (arctan (h/k)) = √(h^2 + k^2) := by
  have hh : 0 < 1 + (h/k)^2 := by positivity
  have hs : √(h^2+k^2) = k * √(1 + (h/k)^2) := by
    calc
      _ = √(k^2 * (1 + (h/k)^2)) := by congr 1; field_simp; ring
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le]
  rw [hs, cos_arctan, sin_arctan]
  field_simp
  have hsq := Real.sq_sqrt hh.le
  field_simp at hsq
  nlinarith only [hsq]

/-- Score attained by the two explicit pairs of rotations. -/
theorem tuned_score :
    Fine.score (A.tuned B) false false =
      2 * √((A.xx B)^2 + max ((A.xx B)^2) ((A.zz B)^2)) := by
  unfold tuned
  split
  next hz =>
    rw [max_eq_left (pow_le_pow_left₀ (A.zz_nonneg B) hz 2), ← two_mul,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_sq (A.xx_nonneg B)]
    simp [Fine.score, corr, fringe, alice, bob, cos_add, cos_pi_div_four, sin_pi_div_four]
    ring
  next hx =>
    have hk := lt_of_not_ge hx
    rw [max_eq_right (pow_le_pow_left₀ (A.xx_nonneg B) hk.le 2),
      ← tilt ((A.xx_nonneg B).trans_lt hk)]
    simp [Fine.score, corr, fringe, alice]
    ring

/-- Global optimum with the given noise and symmetric readout. -/
theorem optimal : IsGreatest (scores (A.tensor B)) (Fine.score (A.tuned B) false false) := by
  constructor
  · have hn : 0 ≤ Fine.score (A.tuned B) false false := by rw [tuned_score]; positivity
    rw [← abs_of_nonneg hn]
    unfold tuned
    split <;> exact realised ..
  · intro s hs
    rw [tuned_score]
    exact ((horodecki (A.tensor B)).2 hs).trans
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (A.plane B)) (by norm_num))

/-- Necessary and sufficient condition for a violation with free axes. -/
theorem violation_iff :
    (∃ s ∈ scores (A.tensor B), 2 < s) ↔
      1 < (A.xx B)^2 + max ((A.xx B)^2) ((A.zz B)^2) := by
  have h := A.optimal B
  rw [tuned_score] at h
  constructor
  · rintro ⟨s,hs,hl⟩
    have ht := hl.trans_le (h.2 hs)
    have hu : 1 < √((A.xx B)^2 + max ((A.xx B)^2) ((A.zz B)^2)) := by linarith
    simpa using (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).mp hu
  · intro hl
    refine ⟨_, h.1, ?_⟩
    have hu : 1 < √((A.xx B)^2 + max ((A.xx B)^2) ((A.zz B)^2)) :=
      (Real.lt_sqrt (by norm_num)).mpr (by simpa)
    linarith

end
end PhyslibQuantumMechanics.Transmon.Idle
