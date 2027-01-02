/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.TransmonAxes

/-!
# A Bell experiment with finite relaxation and coherence times

* `fixed_local` tests all eight facets at the original circuit angles.
* `switch_plane` exhibits a local table and a violating table for the same
  decaying pair. The new analysers avoid Z completely.
* `window_win` gives a uniform lower bound throughout a calibration window.
  The two idles need not have matching lifetimes, delays or readout errors.
-/

namespace PhyslibQuantumMechanics.Transmon.Idle

open Real Circuit

noncomputable section

variable (A B : Idle)

/-- Keep the four original rotation circuits. -/
def fixed : Fine.Table := A.wire.table B.wire

theorem fixed_valid : Fine.Valid (A.fixed B) := Noise.valid ..

theorem fixed_score :
    Fine.score (A.fixed B) false false = √2 * (A.zz B + A.xx B) := by
  simp [fixed, Fine.score, Noise.corr_eq, fringe, alice, bob, cos_pi_div_four, sin_pi_div_four]
  ring

/-- Exact criterion for a local model of the fixed four experiments.
The bias in the singles is retained. -/
theorem fixed_local :
    A.fixed B ∈ Fine.localPolytope ↔ A.zz B + A.xx B ≤ √2 := by
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [← mul_le_mul_iff_right₀ (show 0 < √2 by positivity), ← fixed_score,
    ← sq, hr]
  constructor
  · exact fun h => (le_abs_self _).trans ((Fine.local_constraints h).2.2 false false)
  · intro h
    refine Fine.mem_localPolytope_iff.mpr
      ⟨A.fixed_valid B, Noise.noSignalling .., fun x y => ?_⟩
    rw [fixed_score] at h
    have hz := mul_nonneg (sqrt_nonneg 2) (A.zz_nonneg B)
    have hx := mul_nonneg (sqrt_nonneg 2) (A.xx_nonneg B)
    cases x <;> cases y <;>
      simp [fixed, abs_le, Fine.score, Noise.corr_eq, fringe, alice, bob, cos_pi_div_four,
        sin_pi_div_four] <;> constructor <;> linarith

/-- No idle and perfect binary readout. -/
def fresh : Idle := ⟨0,0,0,by norm_num,by norm_num,by norm_num⟩

theorem ideal : fresh.fixed fresh = Circuit.ideal := by
  have hw : fresh.wire = Noise.clean := by simp [wire, q, fresh, Noise.clean]
  rw [fixed, hw, Noise.clean_table]

/-- Only energy relaxation, at t/T₁ = −log(0.72) on each wire.
Coherence is then limited by relaxation, so T₂ = 2T₁. -/
def delayed : Idle :=
  ⟨-log 0.72, -log 0.72 / 2, 0,
    neg_nonneg.mpr (log_nonpos (by norm_num) (by norm_num)), by linarith, by norm_num⟩

theorem delayed_gains :
    delayed.zz delayed = 0.5968 ∧ delayed.xx delayed = 0.72 := by
  have hq : delayed.q = 0.72 := by
    simp only [q, delayed, neg_neg, Real.exp_log (by norm_num : (0:ℝ) < 0.72)]
  have hc : delayed.c * delayed.c = 0.72 := by
    rw [c, ← exp_add, show -delayed.v + -delayed.v = -delayed.u by unfold delayed; dsimp; ring]
    exact hq
  norm_num [zz, xx, g, hq, hc, show delayed.e = 0 from rfl]

/-- The original measurements admit a local model. After changing
to the equatorial plane, the attainable score is 1.44√2 > 2. -/
theorem switch_plane :
    delayed.fixed delayed ∈ Fine.localPolytope ∧
    Fine.score (delayed.tuned delayed) false false = 1.44 * √2 ∧
    2 < Fine.score (delayed.tuned delayed) false false := by
  have hr : 1.414 < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  obtain ⟨hz,hx⟩ := delayed_gains
  have h : Fine.score (delayed.tuned delayed) false false = 1.44 * √2 := by
    rw [tuned_score, hx, hz, max_eq_left (by norm_num), ← two_mul,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_sq (by norm_num)]
    ring
  rw [fixed_local, hz, hx, h]
  exact ⟨by linarith, rfl, by linarith⟩

/-- A longer idle with equal relaxation and coherence times. -/
def late : Idle :=
  ⟨log 2, log 2, 0, log_nonneg (by norm_num), by linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)],
    by norm_num⟩

/-- A control for which no choice of projective axes suffices. -/
theorem late_control : ¬ ∃ s ∈ TwoQubit.scores (late.tensor late), 2 < s := by
  rw [violation_iff]
  norm_num [zz, xx, q, c, g, late, exp_neg, exp_log, max_def]

/-- Each delay is at most two per cent of each lifetime.
Symmetric binary errors are at most one per cent. -/
def Window : Prop := A.u ≤ 0.02 ∧ A.v ≤ 0.02 ∧ A.e ≤ 0.01

theorem margin (ha : A.Window) : 0.98 ≤ A.q ∧ 0.98 ≤ A.c ∧ 0.98 ≤ A.g := by
  unfold q c g
  exact ⟨by linarith [ha.1, add_one_le_exp (-A.u)],
    by linarith [ha.2.1, add_one_le_exp (-A.v)], by linarith [ha.2.2]⟩

/-- Even the original settings achieve at least 82.5% wins throughout
the window, under uniform sampling of setting pairs. -/
theorem window_win (ha : A.Window) (hb : B.Window) :
    0.825 ≤ CHSH.Settings.uniform.game (A.fixed B) := by
  obtain ⟨qa,ca,ga⟩ := A.margin ha
  obtain ⟨qb,cb,gb⟩ := B.margin hb
  have gg := mul_le_mul ga gb (by norm_num) A.g_nonneg
  have hz : 0.98^4 ≤ A.zz B := by
    rw [zz, show (0.98:ℝ)^4 = (0.98 * 0.98) * (0.98 * 0.98) by norm_num]
    exact mul_le_mul gg ((mul_le_mul qa qb (by norm_num) (exp_pos _).le).trans
      (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr A.q_le) (sub_nonneg.mpr B.q_le))))
      (by norm_num) (mul_nonneg A.g_nonneg B.g_nonneg)
  have hx : 0.98^4 ≤ A.xx B := by
    rw [xx, show (0.98:ℝ)^4 = (0.98 * 0.98) * (0.98 * 0.98) by norm_num]
    exact mul_le_mul gg (mul_le_mul ca cb (by norm_num) (exp_pos _).le)
      (by norm_num) (mul_nonneg A.g_nonneg B.g_nonneg)
  rw [CHSH.Settings.uniform_game (A.fixed_valid B), fixed_score]
  have hr : 1.414 ≤ √2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith [mul_le_mul hr (add_le_add hz hx) (by norm_num) (sqrt_nonneg 2)]

/-- Example at the three limits, such as a 1 μs wait with T₁ = T₂ = 50 μs. -/
def exampleIdle : Idle := ⟨0.02, 0.02, 0.01, by norm_num, by norm_num, by norm_num⟩

theorem example_window : exampleIdle.Window := by norm_num [Window, exampleIdle]

end
end PhyslibQuantumMechanics.Transmon.Idle
