/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.FlatBand
import PhyslibQuantumMechanics.Dynamics.WeakCouplingBounds

/-!
# A discrete state at the centre and edge of a flat band

## Overview

The band occupies energies from −1 to 1. Moving just the discrete level from
zero to −1 leaves the band and the coupling unchanged. At the lower edge the
leading rate is now half its value at the centre in the long-time limit.
Explicit bounds on the exact departure probability establish the same
factor of two in a joint limit of long time and weak coupling.

## Key results

* `norm_V` evaluates the norm of the coupling operator.
* `centre_error_le` and `edge_error_le` bound the scaled departure probability
  relative to 2π at the centre and π at the lower edge.
* `edge_goldenRule` gives the exact weak-coupling limit at the lower edge.

## Hypotheses

We use the L² model of `FlatBand` with ħ = 1. The coupling g and duration t
are positive. The limit assumes g(t)t → 0, with g fixed during each run.
-/

namespace PhyslibQuantumMechanics.Dynamics.FlatBand

open Filter MeasureTheory Real Set Transitions
open scoped InnerProductSpace Topology
noncomputable section

variable {g t : ℝ}

private lemma V_band : V band = (2 : ℂ) • x := by
  have h : ⟪x, band⟫_ℂ = 0 := by rw [← V_x, inner_x_V_x]
  have hb : ⟪band, band⟫_ℂ = 2 := by
    rw [band, L2.inner_indicatorConstLp_one_indicatorConstLp_one
      measurableSet_Icc measurableSet_Icc measure_Icc_lt_top.ne measure_Icc_lt_top.ne,
      inter_self, Real.volume_real_Icc]
    norm_num
  simp only [V, add_apply, InnerProductSpace.rankOne_apply, h, hb, zero_smul, zero_add]

private lemma V_cubic : V * V * V = (2 : ℂ) • V := by
  apply ContinuousLinearMap.ext
  intro φ
  have ha : V φ = ⟪x, φ⟫_ℂ • band + ⟪band, φ⟫_ℂ • x := rfl
  rw [clm_mul_apply, clm_mul_apply, smul_apply, ha]
  simp only [map_add, ContinuousLinearMap.map_smul, V_x, V_band, smul_add,
    smul_comm (2 : ℂ) ⟪x, φ⟫_ℂ, smul_comm (2 : ℂ) ⟪band, φ⟫_ℂ]

/-- The operator norm is the square root of the band width. -/
theorem norm_V : ‖V‖ = √2 := by
  have hn : V * V ≠ 0 := by
    intro h
    have hx := congrArg (fun T : Space →L[ℂ] Space => T x) h
    have hne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_x]; norm_num)
    simp [V_x, V_band, hne] at hx
  have hs : IsSelfAdjoint (V * V) := by
    rw [isSelfAdjoint_iff, star_mul, selfAdjoint_V.star_eq]
  have h := IsSelfAdjoint.norm_mul_self (x := V * V) hs
  rw [← mul_assoc, V_cubic, show ((2 : ℂ) • V) * V = (2 : ℂ) • (V * V) from rfl,
    norm_smul, Complex.norm_two, sq] at h
  have hh := mul_right_cancel₀ (norm_ne_zero_iff.mpr hn) h
  rw [IsSelfAdjoint.norm_mul_self (x := V) selfAdjoint_V] at hh
  rw [hh, sqrt_sq (norm_nonneg _)]

/-- Shift only the energy of the discrete state to e. -/
def shifted (e : ℝ) : Space →L[ℂ] Space :=
  H₀ + (e : ℂ) • InnerProductSpace.rankOne ℂ x x

/-- The shift is a real multiple of an orthogonal projection. -/
theorem selfAdjoint_shifted (e : ℝ) : IsSelfAdjoint (shifted e) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', shifted, map_add,
    ContinuousLinearMap.isSelfAdjoint_iff'.mp selfAdjoint_H₀, map_smulₛₗ,
    Complex.conj_ofReal, InnerProductSpace.adjoint_rankOne]

/-- The discrete state has energy e after the shift. -/
theorem shifted_x (e : ℝ) : shifted e x = (e : ℂ) • x := by
  rw [shifted, add_apply, smul_apply, InnerProductSpace.rankOne_apply, H₀_x,
    inner_self_eq_norm_sq_to_K, norm_x]
  simp

/-- The shift has no effect on the free motion of the source Vx, since its
overlap with x vanishes throughout this motion. -/
theorem shifted_density (e : ℝ) : HasDensity 1 (shifted e) (V x) W := by
  have hx : H₀ x = ((0 : ℝ) : ℂ) • x := by simp [H₀_x]
  have hd (t : ℝ) : HasDerivAt (fun s => evol 1 H₀ s (V x))
      (gen 1 (shifted e) (evol 1 H₀ t (V x))) t := by
    have ho : ⟪x, evol 1 H₀ t (V x)⟫_ℂ = 0 := by
      rw [← norm_eq_zero, norm_inner_eigenvector_evol 1 selfAdjoint_H₀ hx, inner_x_V_x, norm_zero]
    refine (hasDerivAt_evol_apply 1 H₀ (V x) t).congr_deriv ?_
    simp only [gen, shifted, smul_apply, add_apply, InnerProductSpace.rankOne_apply,
      ho, zero_smul, smul_zero, add_zero]
  intro s
  have he := eq_evol_of_hasDerivAt 1 (shifted e) hd (-s)
  simp only [evol_zero, one_apply_eq_self] at he
  rw [← he]
  exact correlation s

/-- **Centre of the band.** For any positive g and t, the finite-time error
is bounded by 8/t plus the contribution of higher orders in g. -/
theorem centre_error_le (hg : 0 < g) (ht : 0 < t) :
    let d := g * t * √2
    |departure 1 H₀ V x g t / (g ^ 2 * t) - 2 * π| ≤ 8 / t + 2 * π * d * (2 + d) := by
  have hx : H₀ x = ((0 : ℝ) : ℂ) • x := by simp [H₀_x]
  have hb (E : ℝ) : W E ∈ Icc (0 : ℝ) 1 := by
    by_cases h : E ∈ Icc (-1 : ℝ) 1 <;> simp [W, h]
  have hl (r : ℝ) (hr : 0 < r) (hd : r < 1) : |meanWeight 0 W r - 1| ≤ 0 := by
    have hp : 0 + r ∈ Icc (-1 : ℝ) 1 := by constructor <;> linarith
    have hn : 0 - r ∈ Icc (-1 : ℝ) 1 := by constructor <;> linarith
    rw [meanWeight, W, indicator_of_mem hp, indicator_of_mem hn]
    norm_num
  have h := goldenRule_error_le zero_lt_one selfAdjoint_H₀ selfAdjoint_V hx norm_x
    inner_x_V_x correlation integrable_W measurable_W hb ht hg (right_mem_Icc.mpr zero_le_one)
    zero_lt_one le_rfl hl
  simpa only [norm_V, div_one, mul_one, mul_zero, zero_add, one_mul] using h

/-- **Lower edge of the band.** With the same coupling and the discrete level
at −1, the scaled probability differs from π by at most 2/t plus the contribution
of higher orders in g. -/
theorem edge_error_le (hg : 0 < g) (ht : 0 < t) :
    let d := g * t * √2
    |departure 1 (shifted (-1)) V x g t / (g ^ 2 * t) - π| ≤
      2 / t + 2 * π * d * (2 + d) := by
  have ha := scaled_departure_error_le zero_lt_one (selfAdjoint_shifted (-1)) selfAdjoint_V
    (shifted_x (-1)) norm_x inner_x_V_x (shifted_density (-1))
    integrable_W measurable_W abs_W_le_one ht hg
  simp only [norm_V, div_one, mul_one] at ha
  have hf : |firstRate 1 (-1) W t - π| ≤ 2 / t := by
    have h := bandEdge_error_le zero_lt_one ht (-1) (show (0 : ℝ) < 2 by norm_num) zero_le_one
    rw [show rectangularBand (-1) 2 1 = W by norm_num [rectangularBand, W],
      div_one, mul_one, mul_one] at h
    exact h.trans_eq (by ring)
  exact (abs_sub_le _ (firstRate 1 (-1) W t) _).trans ((add_le_add ha hf).trans_eq (add_comm _ _))

/-- The exact rate in the weak-coupling limit is π, half its value at the centre
of the same band, with no remaining assumptions about the spectrum. -/
theorem edge_goldenRule {g : ℝ → ℝ} (hg : ∀ᶠ t in atTop, 0 < g t)
    (hs : Tendsto (fun t => g t * t) atTop (𝓝 0)) :
    Tendsto (fun t => departure 1 (shifted (-1)) V x (g t) t / (g t ^ 2 * t))
      atTop (𝓝 π) := by
  have hl : Tendsto W (𝓝[<] (-1)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (indicator_of_notMem (show r ∉ Icc (-1 : ℝ) 1 from
      fun h => (mem_Iio.mp hr).not_ge h.1) _).symm
  have hr : Tendsto W (𝓝[>] (-1)) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (show (-1 : ℝ) < 1 by norm_num)] with r hr
    exact (indicator_of_mem (show r ∈ Icc (-1 : ℝ) 1 from ⟨hr.1.le, hr.2⟩)
      (fun _ => (1 : ℝ))).symm
  simpa only [div_one, zero_add, mul_one] using goldenRule_exact_of_sides zero_lt_one
    (selfAdjoint_shifted (-1)) selfAdjoint_V (shifted_x (-1)) norm_x inner_x_V_x
    (shifted_density (-1)) integrable_W measurable_W abs_W_le_one hl hr hg hs

end
end PhyslibQuantumMechanics.Dynamics.FlatBand
