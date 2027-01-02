/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.GoldenRuleBounds
import PhyslibQuantumMechanics.Dynamics.WeakCoupling

/-!
# Finite-time error in the golden rule for exact evolution

## Overview

Starting in an eigenstate of H₀, let P be the probability of leaving that state
after time t under H₀ + gV. The error in P/(g²t) splits into a term from the
Dyson remainder, a term from variation of the spectral density near resonance
and a term from energies outside that interval.

## Key results

* `scaled_departure_error_le` compares P/(g²t) to the leading rate.
* `goldenRule_error_le` compares it directly to the golden-rule coefficient.
* `goldenRule_exact_of_sides` allows a jump at the initial energy.

## Hypotheses

The operators H₀ and V are bounded and self-adjoint, x is a normalised
eigenvector of H₀, and V has zero expectation in x. The free correlation of Vx
has a measurable, bounded, integrable density W. We take ħ, t and g positive.
The limit assumes g(t)t → 0 as t grows, with g fixed throughout each run.
-/

namespace PhyslibQuantumMechanics.Dynamics.Transitions

open Filter MeasureTheory Real Set
open scoped InnerProductSpace Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ħ t g e C A δ η : ℝ} {H₀ V : E →L[ℂ] E} {x : E} {W : ℝ → ℝ}

private lemma sq_error {p q B d : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : 0 ≤ d)
    (hB : q ≤ B) (h : |√p - √q| ≤ √B * d) :
    |p - q| ≤ B * d * (2 + d) := by
  have hs : √p + √q ≤ √B * (2 + d) := by
    linarith [(abs_le.mp h).2, sqrt_le_sqrt hB]
  calc
    _ = (√p + √q) * |√p - √q| := by
      rw [← abs_of_nonneg (add_nonneg (sqrt_nonneg p) (sqrt_nonneg q)),
        ← abs_mul, ← sq_sub_sq, sq_sqrt hp, sq_sqrt hq]
    _ ≤ √B * (2 + d) * (√B * d) := mul_le_mul hs h (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [show √B * (2 + d) * (√B * d) = √B ^ 2 * d * (2 + d) by ring,
        sq_sqrt (hq.trans hB)]

/-- **Exact departure versus first order.** Write B = 2πC/ħ for the rate
of a constant weight C and d = g t ‖V‖/ħ. The error in the scaled probability
is at most B d (2 + d), uniformly in the shape of the spectrum. -/
theorem scaled_departure_error_le (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
    (hx : H₀ x = (e : ℂ) • x) (nx : ‖x‖ = 1) (hz : ⟪x, V x⟫_ℂ = 0)
    (hw : HasDensity ħ H₀ (V x) W) (hi : Integrable W)
    (hm : Measurable W) (hb : ∀ E, |W E| ≤ C) (ht : 0 < t) (hg : 0 < g) :
    let d := g * t * ‖V‖ / ħ
    |departure ħ H₀ V x g t / (g ^ 2 * t) - firstRate ħ e W t| ≤
      2 * π / ħ * C * d * (2 + d) := by
  have hp : 0 ≤ departure ħ H₀ V x g t := by
    have h : ‖⟪x, evol ħ (H₀ + g • V) t x⟫_ℂ‖ ≤ 1 := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [norm_evol_apply ħ (hH.add ((IsSelfAdjoint.all g).smul hV)), nx, one_mul]
    exact sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (norm_nonneg _) h 2)
  have hq : firstRate ħ e W t ∈ Icc 0 (2 * π / ħ * C) := by
    have hc : 0 ≤ C := (abs_nonneg _).trans (hb e)
    rw [firstRate, ← first_norm_sq hħ ht.le hH hx hw hi]
    refine ⟨by positivity, (div_le_iff₀ ht).mpr ?_⟩
    have h := pow_le_pow_left₀ (norm_nonneg _) (first_norm_le hħ ht.le hH hx hw hi hm hb) 2
    rwa [mul_pow, sq_sqrt (by positivity), sq_sqrt ht.le] at h
  refine sq_error (by positivity) hq.1 (by positivity) hq.2 ?_
  exact (scaled_error_le hħ hH hV hx nx hz hw hi hm hb ht hg).trans_eq (by ring)

/-- **Explicit golden-rule error.** If 0 ≤ W ≤ C and the symmetric mean of W
lies within η of A out to detuning δ, the first two terms below bound the error
from the finite observation time. The last term bounds higher orders in g. -/
theorem goldenRule_error_le (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
    (hx : H₀ x = (e : ℂ) • x) (nx : ‖x‖ = 1) (hz : ⟪x, V x⟫_ℂ = 0)
    (hw : HasDensity ħ H₀ (V x) W) (hi : Integrable W)
    (hm : Measurable W) (hb : ∀ E, W E ∈ Icc 0 C) (ht : 0 < t) (hg : 0 < g)
    (hA : A ∈ Icc 0 C) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hloc : ∀ r, 0 < r → r < δ → |meanWeight e W r - A| ≤ η) :
    let d := g * t * ‖V‖ / ħ
    |departure ħ H₀ V x g t / (g ^ 2 * t) - 2 * π / ħ * A| ≤
      2 * π / ħ * η + 8 * C / (δ * t) + 2 * π / ħ * C * d * (2 + d) := by
  have ha := scaled_departure_error_le hħ hH hV hx nx hz hw hi hm
    (fun E => (abs_of_nonneg (hb E).1).trans_le (hb E).2) ht hg
  have hf := firstRate_error_le_of_bounded hħ ht hm hb hA hδ hη hloc
  exact (abs_sub_le _ (firstRate ħ e W t) _).trans ((add_le_add ha hf).trans_eq (add_comm _ _))

/-- **Exact weak-coupling limit at a band edge.** The left and right limits
enter with equal weight, independently of the value assigned at the jump. -/
theorem goldenRule_exact_of_sides (hħ : 0 < ħ) (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
    (hx : H₀ x = (e : ℂ) • x) (nx : ‖x‖ = 1) (hz : ⟪x, V x⟫_ℂ = 0)
    (hw : HasDensity ħ H₀ (V x) W) (hi : Integrable W)
    (hm : Measurable W) (hb : ∀ E, |W E| ≤ C) {L R : ℝ}
    (hl : Tendsto W (𝓝[<] e) (𝓝 L)) (hr : Tendsto W (𝓝[>] e) (𝓝 R))
    {coupling : ℝ → ℝ} (hg : ∀ᶠ t in atTop, 0 < coupling t)
    (hs : Tendsto (fun t => coupling t * t) atTop (𝓝 0)) :
    Tendsto (fun t => departure ħ H₀ V x (coupling t) t / (coupling t ^ 2 * t)) atTop
      (𝓝 (π / ħ * (L + R))) := by
  let d (t : ℝ) := coupling t * t * ‖V‖ / ħ
  have hd : Tendsto d atTop (𝓝 0) := by simpa [d] using (hs.mul_const ‖V‖).div_const ħ
  have hd' : Tendsto (fun t => 2 * π / ħ * C * d t * (2 + d t)) atTop (𝓝 0) := by
    simpa using (hd.const_mul (2 * π / ħ * C)).mul (hd.const_add 2)
  have hi' : Integrable (fun E => W E / (1 + E ^ 2)) := by
    simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.bdd_mul hm.aestronglyMeasurable
      (ae_of_all _ fun E => show ‖W E‖ ≤ C by rw [Real.norm_eq_abs]; exact hb E)
  have hf := tendsto_firstRate_of_sides hħ hm hi' hl hr
  have h : Tendsto (fun t => departure ħ H₀ V x (coupling t) t / (coupling t ^ 2 * t) -
      firstRate ħ e W t) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hd'
    filter_upwards [hg, eventually_gt_atTop 0] with t hg' ht
    rw [Real.dist_eq, sub_zero]
    exact scaled_departure_error_le hħ hH hV hx nx hz hw hi hm hb ht hg'
  simpa only [sub_add_cancel, zero_add] using h.add hf

end
end PhyslibQuantumMechanics.Dynamics.Transitions
