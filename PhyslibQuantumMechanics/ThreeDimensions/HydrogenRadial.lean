/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Polynomial

/-!
# Radial averages in hydrogen

## Overview

Lengths are in units of the Bohr radius and energies in units of the ground-state energy, so the
radial wave `u = rR` with quantum numbers `n`, `l` obeys
`u'' = (l(l+1)/r² - 2/r + 1/n²) u`. The shell probability density is `u²`.

## Key results

* `effective_potential_min` : `l(l+1)/r² - 2/r ≥ -1/(l(l+1))`, reached at `r = l(l+1)`.
* `ground_shell_max`, `ground_mean` : for the ground state the shell probability is largest at
  `r = 1` and `⟨r⟩ = 3/2`.
* `ground_inside` : `P(r < b) = 1 - (2b² + 2b + 1) e^{-2b}`.
* `twoS_normalised`, `twoS_mean`, `twoS_node` : the 2s state has a node at `r = 2` and mean radius
  `6`.
* `mean_radius` : `⟨r⟩ = (3n² - l(l+1))/2` and `⟨1/r⟩ = 1/n²` for every wave `r C(r) e^{-r/n}`, `C` a
  polynomial, that solves the radial equation and is normalised.
* `nodeless_shell_max`, `nodeless_mean` : for `u ∝ rⁿ e^{-r/n}` the largest shell is at `n²` and the
  mean radius is `(2n+1)n/2`.
* `dipole_one_two` : the matrix element of `z` between 1s and 2p is `4!(2/3)⁵/√18 ≈ 0.745`.
-/

namespace PhyslibQuantumMechanics.HydrogenRadial

open Real Set Filter MeasureTheory
open scoped Topology Nat

/-! ## A. The effective potential -/

/-- **Floor of the effective potential.** With `Λ = l(l+1) > 0`,
`Λ/r² - 2/r ≥ -1/Λ`, with equality only at `r = Λ`. -/
theorem effective_potential_min {Λ r : ℝ} (hΛ : 0 < Λ) (hr : 0 < r) :
    -1 / Λ ≤ Λ / r ^ 2 - 2 / r ∧ (Λ / r ^ 2 - 2 / r = -1 / Λ ↔ r = Λ) := by
  have h : Λ / r ^ 2 - 2 / r - -1 / Λ = (r - Λ) ^ 2 / (Λ * r ^ 2) := by field_simp; ring
  constructor
  · have : 0 ≤ (r - Λ) ^ 2 / (Λ * r ^ 2) := by positivity
    linarith
  · rw [← sub_eq_zero, h, div_eq_zero_iff, or_iff_left (by positivity), sq_eq_zero_iff,
      sub_eq_zero]

/-! ## B. Integrals -/

/-- `∫₀^∞ rᵏ e^{-cr} dr = k!/c^{k+1}`. -/
lemma integral_pow_mul_exp {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ k * exp (-c * r) = k ! / c ^ (k + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := k + 1) (r := c) (by positivity) hc
  have h2 : ∫ r in Ioi (0 : ℝ), r ^ k * exp (-c * r) =
      ∫ t in Ioi (0 : ℝ), t ^ ((k : ℝ) + 1 - 1) * exp (-(c * t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ => by
      rw [add_sub_cancel_right, rpow_natCast, neg_mul]
  rw [h2, h, Gamma_nat_eq_factorial, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
    rpow_natCast, one_div, inv_pow]
  ring

lemma integrableOn_pow_mul_exp {c : ℝ} (hc : 0 < c) (k : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ k * exp (-c * r)) (Ioi 0) := by
  by_contra h
  have h1 := integral_undef h
  rw [integral_pow_mul_exp hc] at h1
  have : (0 : ℝ) < k ! / c ^ (k + 1) := by positivity
  linarith

/-! ## C. The ground state -/

/-- **Largest shell.** The shell probability `4r² e^{-2r}` is at most its value at `r = 1`. -/
theorem ground_shell_max {r : ℝ} (hr : 0 ≤ r) :
    4 * r ^ 2 * exp (-2 * r) ≤ 4 * 1 ^ 2 * exp (-2 * 1) := by
  have h : r * exp (-r) ≤ exp (-1) := by
    have h1 := add_one_le_exp (r - 1)
    calc r * exp (-r) ≤ exp (r - 1) * exp (-r) := by gcongr; linarith
      _ = exp (-1) := by rw [← exp_add]; congr 1; ring
  have h2 : ∀ s : ℝ, exp (-2 * s) = exp (-s) ^ 2 := fun s => by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  have h3 : 0 ≤ r * exp (-r) := by positivity
  rw [h2, h2]
  nlinarith [pow_le_pow_left₀ h3 h 2]

/-- The ground state is normalised. -/
theorem ground_normalised : ∫ r in Ioi (0 : ℝ), 4 * (r ^ 2 * exp (-2 * r)) = 1 := by
  rw [integral_const_mul, integral_pow_mul_exp two_pos]; norm_num [Nat.factorial]

/-- **Mean radius of the ground state**, `3/2`. -/
theorem ground_mean : ∫ r in Ioi (0 : ℝ), r * (4 * (r ^ 2 * exp (-2 * r))) = 3 / 2 := by
  have h : ∀ r : ℝ, r * (4 * (r ^ 2 * exp (-2 * r))) = 4 * (r ^ 3 * exp (-2 * r)) := fun r => by ring
  simp_rw [h]
  rw [integral_const_mul, integral_pow_mul_exp two_pos]; norm_num [Nat.factorial]

/-- **Probability inside radius `b`**, `1 - (2b² + 2b + 1) e^{-2b}`. -/
theorem ground_inside (b : ℝ) :
    ∫ r in (0 : ℝ)..b, 4 * (r ^ 2 * exp (-2 * r)) = 1 - (2 * b ^ 2 + 2 * b + 1) * exp (-2 * b) := by
  have hd : ∀ r ∈ uIcc 0 b, HasDerivAt (fun r => -((2 * r ^ 2 + 2 * r + 1) * exp (-2 * r)))
      (4 * (r ^ 2 * exp (-2 * r))) r := fun r _ => by
    have h1 : HasDerivAt (fun r : ℝ => -2 * r) (-2) r := by
      simpa using (hasDerivAt_id r).const_mul (-2)
    have h2 : HasDerivAt (fun r : ℝ => 2 * r ^ 2 + 2 * r + 1) (2 * (2 * r) + 2) r := by
      have h3 : HasDerivAt (fun r : ℝ => 2 * r) 2 r := by simpa using (hasDerivAt_id r).const_mul 2
      have h4 : HasDerivAt (fun r : ℝ => 2 * r ^ 2) (2 * (2 * r)) r := by
        simpa using (hasDerivAt_pow 2 r).const_mul 2
      exact (h4.add h3).add_const 1
    exact ((h2.mul h1.exp).neg).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp; ring

/-- Inside one Bohr radius: `1 - 5e^{-2}`. -/
theorem ground_inside_one :
    ∫ r in (0 : ℝ)..1, 4 * (r ^ 2 * exp (-2 * r)) = 1 - 5 * exp (-2) := by
  rw [ground_inside]; norm_num

/-! ## D. The 2s state -/

/-- The 2s wave `u = r(1 - r/2) e^{-r/2}/√2`. -/
noncomputable def twoS (r : ℝ) : ℝ := 1 / √2 * (r * (1 - r / 2) * exp (-r / 2))

/-- **Its node** is at `r = 2`. -/
theorem twoS_node {r : ℝ} (hr : 0 < r) : twoS r = 0 ↔ r = 2 := by
  have h2 : 1 / √2 ≠ 0 := by positivity
  rw [twoS, mul_eq_zero, or_iff_right h2, mul_eq_zero, or_iff_left (exp_pos _).ne', mul_eq_zero,
    or_iff_right hr.ne']
  constructor <;> intro h <;> linarith

lemma twoS_sq (r : ℝ) : twoS r ^ 2 = 1 / 2 * (r ^ 2 * exp (-1 * r)) - 1 / 2 * (r ^ 3 * exp (-1 * r)) +
    1 / 8 * (r ^ 4 * exp (-1 * r)) := by
  have h2 : (1 / √2) ^ 2 = (1 : ℝ) / 2 := by rw [div_pow, sq_sqrt (by norm_num)]; norm_num
  have h3 : exp (-r / 2) ^ 2 = exp (-1 * r) := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [twoS, mul_pow, h2, mul_pow, h3]; ring

lemma integral_three (k : ℕ) (a b c : ℝ) :
    ∫ r in Ioi (0 : ℝ), (a * (r ^ k * exp (-1 * r)) - b * (r ^ (k + 1) * exp (-1 * r)) +
      c * (r ^ (k + 2) * exp (-1 * r))) =
        a * (k ! : ℕ) - b * ((k + 1)! : ℕ) + c * ((k + 2)! : ℕ) := by
  have i := fun (z : ℝ) (j : ℕ) => (integrableOn_pow_mul_exp one_pos j).const_mul z
  have i1 : Integrable (fun r => a * (r ^ k * exp (-1 * r)) - b * (r ^ (k + 1) * exp (-1 * r)))
      (volume.restrict (Ioi 0)) := (i a k).sub (i b (k + 1))
  rw [integral_add i1 (i c (k + 2)), integral_sub (i a k) (i b (k + 1)), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_pow_mul_exp one_pos,
    integral_pow_mul_exp one_pos, integral_pow_mul_exp one_pos]
  simp

/-- The 2s state is normalised. -/
theorem twoS_normalised : ∫ r in Ioi (0 : ℝ), twoS r ^ 2 = 1 := by
  simp_rw [twoS_sq]
  rw [integral_three 2]; norm_num [Nat.factorial]

/-- **Mean radius of the 2s state**, `6`. -/
theorem twoS_mean : ∫ r in Ioi (0 : ℝ), r * twoS r ^ 2 = 6 := by
  have h : ∀ r : ℝ, r * twoS r ^ 2 = 1 / 2 * (r ^ 3 * exp (-1 * r)) -
      1 / 2 * (r ^ (3 + 1) * exp (-1 * r)) + 1 / 8 * (r ^ (3 + 2) * exp (-1 * r)) := fun r => by
    rw [twoS_sq]; ring
  simp_rw [h]
  rw [integral_three 3]; norm_num [Nat.factorial]

/-- **At the nucleus** the 1s density is eight times the 2s density: `R₁₀(0)² = 4`,
`R₂₀(0)² = 1/2`, as limits of `(u/r)²`. -/
theorem density_ratio_at_origin :
    Tendsto (fun r => (2 * (r * exp (-r))) ^ 2 / twoS r ^ 2) (𝓝[>] 0) (𝓝 8) := by
  have h2 : (1 / √2) ^ 2 = (1 : ℝ) / 2 := by rw [div_pow, sq_sqrt (by norm_num)]; norm_num
  have hc : Tendsto (fun r : ℝ => (2 * exp (-r)) ^ 2 / (1 / √2 * ((1 - r / 2) * exp (-r / 2))) ^ 2)
      (𝓝[>] 0) (𝓝 8) := by
    have hc1 : ContinuousAt (fun r : ℝ =>
        (2 * exp (-r)) ^ 2 / (1 / √2 * ((1 - r / 2) * exp (-r / 2))) ^ 2) 0 := by
      have g1 : ContinuousAt (fun r : ℝ => (2 * exp (-r)) ^ 2) 0 := by fun_prop
      have g2 : ContinuousAt (fun r : ℝ => (1 / √2 * ((1 - r / 2) * exp (-r / 2))) ^ 2) 0 := by
        fun_prop
      exact g1.div g2 (by simp)
    have h3 := hc1.tendsto
    have h4 : (2 * exp (-(0 : ℝ))) ^ 2 / (1 / √2 * ((1 - 0 / 2) * exp (-0 / 2))) ^ 2 = 8 := by
      rw [mul_pow (1 / √2), h2]; norm_num
    rw [h4] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : r ≠ 0 := (mem_Ioi.mp hr).ne'
  rw [twoS, show 2 * (r * exp (-r)) = r * (2 * exp (-r)) by ring,
    show 1 / √2 * (r * (1 - r / 2) * exp (-r / 2)) = r * (1 / √2 * ((1 - r / 2) * exp (-r / 2))) by
      ring, mul_pow r, mul_pow r, mul_div_mul_left _ _ (pow_ne_zero 2 hr')]

/-! ## E. The mean radius of every state -/

lemma tendsto_poly_mul_exp (P : Polynomial ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r => P.eval r * exp (-c * r)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ => c * r) atTop atTop := tendsto_id.const_mul_atTop hc
  have h2 := ((P.comp (Polynomial.C c⁻¹ * Polynomial.X)).tendsto_div_exp_atTop).comp h1
  refine h2.congr fun r => ?_
  simp only [Function.comp_apply, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  rw [inv_mul_cancel_left₀ hc.ne', neg_mul, exp_neg, div_eq_mul_inv]

lemma integrableOn_poly_mul_exp (P : Polynomial ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun r => P.eval r * exp (-c * r)) (Ioi 0) := by
  have h : (fun r => P.eval r * exp (-c * r)) = fun r =>
      ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (r ^ i * exp (-c * r)) := by
    funext r; rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  exact integrable_finsetSum _ fun i _ => (integrableOn_pow_mul_exp hc i).const_mul _

/-- **Mean radius.** Let `u = r C(r) e^{-r/n}` with a polynomial `C` solve
`u'' = (Λ/r² - 2/r + 1/n²) u` for `r > 0`, `Λ = l(l+1)`, and let `∫₀^∞ u² = 1`. Then
`⟨1/r⟩ = 1/n²` and `⟨r⟩ = (3n² - Λ)/2`. The proof integrates the derivatives of
`r u'² - r W u² - u u'` and `r² u'² - r² W u² - 2r u u' + u²`, `W = u''/u`, which vanish at both
ends. -/
theorem mean_radius (C : Polynomial ℝ) {n : ℝ} (Λ : ℝ) (hn : 0 < n) {u u' : ℝ → ℝ}
    (hu : ∀ r, u r = r * C.eval r * exp (-(1 / n) * r)) (hu' : ∀ r, HasDerivAt u (u' r) r)
    (heq : ∀ r, 0 < r → HasDerivAt u' ((Λ / r ^ 2 - 2 / r + 1 / n ^ 2) * u r) r)
    (h1 : ∫ r in Ioi (0 : ℝ), u r ^ 2 = 1) :
    ∫ r in Ioi (0 : ℝ), u r ^ 2 / r = 1 / n ^ 2 ∧
      ∫ r in Ioi (0 : ℝ), r * u r ^ 2 = (3 * n ^ 2 - Λ) / 2 := by
  have hc : 0 < 2 / n := by positivity
  set B : Polynomial ℝ := Polynomial.X * C with hB
  set D : Polynomial ℝ := B.derivative - Polynomial.C (1 / n) * B with hD
  have he : ∀ r : ℝ, exp (-(1 / n) * r) ^ 2 = exp (-(2 / n) * r) := fun r => by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  have huB : ∀ r, u r = B.eval r * exp (-(1 / n) * r) := fun r => by simp [hu, hB]
  have hu'D : ∀ r, u' r = D.eval r * exp (-(1 / n) * r) := fun r => by
    have h2 : HasDerivAt (fun r : ℝ => -(1 / n) * r) (-(1 / n)) r := by
      simpa using (hasDerivAt_id r).const_mul (-(1 / n))
    have h3 := (B.hasDerivAt r).mul h2.exp
    have h4 : HasDerivAt u (B.derivative.eval r * exp (-(1 / n) * r) +
        B.eval r * (exp (-(1 / n) * r) * -(1 / n))) r := by
      have e : u = fun r => B.eval r * exp (-(1 / n) * r) := funext huB
      rw [e]; exact h3
    rw [(hu' r).unique h4, hD]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]; ring
  -- the two functions with known derivative
  let P₁ : Polynomial ℝ := Polynomial.X * D ^ 2 - (Polynomial.C Λ * Polynomial.X * C ^ 2 -
    2 * B ^ 2 + Polynomial.C (1 / n ^ 2) * Polynomial.X * B ^ 2) - B * D
  let P₂ : Polynomial ℝ := Polynomial.X ^ 2 * D ^ 2 - (Polynomial.C Λ - 2 * Polynomial.X +
    Polynomial.C (1 / n ^ 2) * Polynomial.X ^ 2) * B ^ 2 - 2 * Polynomial.X * B * D + B ^ 2
  have e₁ : ∀ r, 0 < r → P₁.eval r * exp (-(2 / n) * r) =
      r * u' r ^ 2 - r * (Λ / r ^ 2 - 2 / r + 1 / n ^ 2) * u r ^ 2 - u r * u' r := fun r hr => by
    have hr' := hr.ne'
    rw [huB, hu'D, ← he]
    have hBr : B.eval r = r * C.eval r := by simp [hB]
    simp only [P₁, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat, hBr]
    generalize exp (-(1 / n) * r) = E
    generalize D.eval r = d
    field_simp
  have e₂ : ∀ r, 0 < r → P₂.eval r * exp (-(2 / n) * r) =
      r ^ 2 * u' r ^ 2 - r ^ 2 * (Λ / r ^ 2 - 2 / r + 1 / n ^ 2) * u r ^ 2 - 2 * r * (u r * u' r) +
        u r ^ 2 := fun r hr => by
    have hr' := hr.ne'
    rw [huB, hu'D, ← he]
    simp only [P₂, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat]
    generalize exp (-(1 / n) * r) = E
    generalize D.eval r = d
    generalize B.eval r = b
    field_simp
  -- their derivatives
  have hW : ∀ r, 0 < r → HasDerivAt (fun r => Λ / r ^ 2 - 2 / r + 1 / n ^ 2)
      (-2 * Λ / r ^ 3 + 2 / r ^ 2) r := fun r hr => by
    have hr' := hr.ne'
    have a1 : HasDerivAt (fun r : ℝ => Λ / r ^ 2) (-2 * Λ / r ^ 3) r :=
      ((hasDerivAt_const r Λ).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr')).congr_deriv (by
        push_cast; field_simp; ring)
    have a2 : HasDerivAt (fun r : ℝ => 2 / r) (-2 / r ^ 2) r :=
      ((hasDerivAt_const r (2 : ℝ)).div (hasDerivAt_id' r) hr').congr_deriv (by ring)
    exact ((a1.sub a2).add_const _).congr_deriv (by ring)
  have d₁ : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (fun r => P₁.eval r * exp (-(2 / n) * r))
      (2 * (u r ^ 2 / r) - 2 / n ^ 2 * u r ^ 2) r := fun r hr => by
    have hr0 : 0 < r := hr
    have hr' := hr0.ne'
    have b1 := ((hasDerivAt_id' r).mul ((heq r hr0).pow 2)).sub
      (((hasDerivAt_id' r).mul (hW r hr0)).mul ((hu' r).pow 2))
    have b2 := b1.sub ((hu' r).mul (heq r hr0))
    refine (b2.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [Pi.pow_apply, Pi.mul_apply]
      push_cast; field_simp; ring
    · filter_upwards [Ioi_mem_nhds hr0] with s hs
      rw [e₁ s hs]; rfl
  have d₂ : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (fun r => P₂.eval r * exp (-(2 / n) * r))
      (6 * u r ^ 2 - 4 / n ^ 2 * (r * u r ^ 2) - 2 * Λ * (u r ^ 2 / r)) r := fun r hr => by
    have hr0 : 0 < r := hr
    have hr' := hr0.ne'
    have b1 := ((hasDerivAt_pow 2 r).mul ((heq r hr0).pow 2)).sub
      (((hasDerivAt_pow 2 r).mul (hW r hr0)).mul ((hu' r).pow 2))
    have b2 := (b1.sub (((hasDerivAt_id' r).const_mul 2).mul ((hu' r).mul (heq r hr0)))).add
      ((hu' r).pow 2)
    refine (b2.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [Pi.pow_apply, Pi.mul_apply]
      push_cast; field_simp; ring
    · filter_upwards [Ioi_mem_nhds hr0] with s hs
      rw [e₂ s hs]; rfl
  -- integrability
  have i0 : IntegrableOn (fun r => u r ^ 2) (Ioi 0) := by
    refine (integrableOn_poly_mul_exp (B ^ 2) hc).congr_fun (fun r _ => ?_) measurableSet_Ioi
    simp only [huB, mul_pow, he, Polynomial.eval_pow]
  have im : IntegrableOn (fun r => u r ^ 2 / r) (Ioi 0) := by
    refine (integrableOn_poly_mul_exp (Polynomial.X * C ^ 2) hc).congr_fun (fun r hr => ?_)
      measurableSet_Ioi
    have hr' : r ≠ 0 := (mem_Ioi.mp hr).ne'
    simp only [hu, mul_pow, he, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X]
    field_simp
  have ip : IntegrableOn (fun r => r * u r ^ 2) (Ioi 0) := by
    refine (integrableOn_poly_mul_exp (Polynomial.X * B ^ 2) hc).congr_fun (fun r _ => ?_)
      measurableSet_Ioi
    simp only [huB, mul_pow, he, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X]
    ring
  have c₁ : P₁.eval 0 * exp (-(2 / n) * 0) = 0 := by simp [P₁, hB]
  have c₂ : P₂.eval 0 * exp (-(2 / n) * 0) = 0 := by simp [P₂, hB]
  have k₁ : IntegrableOn (fun r => 2 * (u r ^ 2 / r) - 2 / n ^ 2 * u r ^ 2) (Ioi 0) :=
    (im.const_mul 2).sub (i0.const_mul _)
  have k₂' : IntegrableOn (fun r => 6 * u r ^ 2 - 4 / n ^ 2 * (r * u r ^ 2)) (Ioi 0) :=
    (i0.const_mul 6).sub (ip.const_mul _)
  have k₂ : IntegrableOn (fun r => 6 * u r ^ 2 - 4 / n ^ 2 * (r * u r ^ 2) -
      2 * Λ * (u r ^ 2 / r)) (Ioi 0) := k₂'.sub (im.const_mul _)
  have hcont : ∀ P : Polynomial ℝ, Continuous fun r => P.eval r * exp (-(2 / n) * r) := fun P =>
    (Polynomial.continuous P).mul (by fun_prop)
  have r₁ := integral_Ioi_of_hasDerivAt_of_tendsto
    (hcont P₁).continuousWithinAt d₁ k₁ (tendsto_poly_mul_exp P₁ hc)
  have r₂ := integral_Ioi_of_hasDerivAt_of_tendsto
    (hcont P₂).continuousWithinAt d₂ k₂ (tendsto_poly_mul_exp P₂ hc)
  rw [c₁, integral_sub (im.const_mul 2) (i0.const_mul _), integral_const_mul, integral_const_mul,
    h1] at r₁
  rw [c₂, integral_sub k₂' (im.const_mul _), integral_sub (i0.const_mul 6) (ip.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, h1] at r₂
  have m1 : ∫ r in Ioi (0 : ℝ), u r ^ 2 / r = 1 / n ^ 2 := by
    have : (2 : ℝ) / n ^ 2 = 2 * (1 / n ^ 2) := by ring
    linarith
  refine ⟨m1, ?_⟩
  rw [m1] at r₂
  have hn' := hn.ne'
  field_simp at r₂
  linarith

/-! ## F. States without nodes -/

/-- **Largest shell of a nodeless state.** `(rⁿ e^{-r/n})²` is largest at `r = n²`. -/
theorem nodeless_shell_max {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    (r ^ n * exp (-(r / n))) ^ 2 ≤ (((n : ℝ) ^ 2) ^ n * exp (-((n : ℝ) ^ 2 / n))) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have key : r * exp (-(r / n ^ 2)) ≤ n ^ 2 * exp (-1) := by
    have h1 := add_one_le_exp (r / n ^ 2 - 1)
    have h2 : r ≤ n ^ 2 * exp (r / n ^ 2 - 1) := by
      rw [sub_add_cancel, div_le_iff₀ (by positivity)] at h1; linarith
    calc r * exp (-(r / n ^ 2)) ≤ n ^ 2 * exp (r / n ^ 2 - 1) * exp (-(r / n ^ 2)) := by gcongr
      _ = n ^ 2 * exp (-1) := by rw [mul_assoc, ← exp_add]; congr 2; ring
  have e1 : r ^ n * exp (-(r / n)) = (r * exp (-(r / n ^ 2))) ^ n := by
    rw [mul_pow, ← exp_nat_mul]; congr 2; field_simp
  have e2 : ((n : ℝ) ^ 2) ^ n * exp (-((n : ℝ) ^ 2 / n)) = (n ^ 2 * exp (-1)) ^ n := by
    rw [mul_pow, ← exp_nat_mul]; congr 2; field_simp
  rw [e1, e2]
  gcongr

/-- **Mean radius of a nodeless state**, `(2n+1)n/2`, as the ratio of `∫ r u²` to `∫ u²`. -/
theorem nodeless_mean {n : ℕ} (hn : 1 ≤ n) :
    (∫ r in Ioi (0 : ℝ), r ^ (2 * n + 1) * exp (-(2 / n) * r)) /
      (∫ r in Ioi (0 : ℝ), r ^ (2 * n) * exp (-(2 / n) * r)) = (2 * n + 1) * n / 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : (0 : ℝ) < 2 / n := by positivity
  rw [integral_pow_mul_exp hc, integral_pow_mul_exp hc, Nat.factorial_succ]
  have h : ((2 * n)! : ℝ) ≠ 0 := by positivity
  push_cast
  rw [pow_succ (2 / (n : ℝ)) (2 * n + 1)]
  field_simp

/-! ## G. The dipole between 1s and 2p -/

/-- **The matrix element of `z` between 1s and 2p**: the radial integral
`∫ r³ R₁₀ R₂₁ dr` with `R₁₀ = 2e^{-r}`, `R₂₁ = r e^{-r/2}/√24`, times the angular factor `1/√3`, is
`4! (2/3)⁵/√18`. -/
theorem dipole_one_two :
    1 / √3 * ∫ r in Ioi (0 : ℝ), r ^ 3 * (2 * exp (-r)) * (r * exp (-r / 2) / √24) =
      24 * (2 / 3) ^ 5 / √18 := by
  have h : ∀ r : ℝ, r ^ 3 * (2 * exp (-r)) * (r * exp (-r / 2) / √24) =
      2 / √24 * (r ^ 4 * exp (-(3 / 2) * r)) := fun r => by
    have : exp (-r) * exp (-r / 2) = exp (-(3 / 2) * r) := by rw [← exp_add]; congr 1; ring
    rw [← this]; ring
  simp_rw [h]
  rw [integral_const_mul, integral_pow_mul_exp (by norm_num)]
  have h1 : √3 * √24 = 2 * √18 := by
    rw [← sqrt_mul (by norm_num), show (3 : ℝ) * 24 = 2 ^ 2 * 18 by norm_num,
      sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  have h2 : √3 ≠ (0 : ℝ) := by positivity
  have h3 : √24 ≠ (0 : ℝ) := by positivity
  have h4 : √18 ≠ (0 : ℝ) := by positivity
  rw [← mul_assoc, div_mul_div_comm, h1]
  norm_num [Nat.factorial]
  field_simp

/-- Its value lies between `0.744` and `0.746`. -/
theorem dipole_value : 0.744 < 24 * (2 / 3) ^ 5 / √18 ∧ 24 * (2 / 3) ^ 5 / √18 < 0.746 := by
  have h : 0 < √(18 : ℝ) := by positivity
  have h2 : √(18 : ℝ) ^ 2 = 18 := sq_sqrt (by norm_num)
  constructor
  · rw [lt_div_iff₀ h]; nlinarith
  · rw [div_lt_iff₀ h]; nlinarith

/-- **The beat between 1s and 2p.** With equal weights and relative phase `θ`, the cross term of the
mean of `z` is `2 · ½ · z₁₂ cos θ`, so `⟨z⟩` swings with amplitude `z₁₂`. -/
theorem dipole_beat (z θ : ℝ) :
    ((1 / √2) ^ 2 * 0 + (1 / √2) ^ 2 * 0 + 2 * (1 / √2 * (1 / √2)) * z * cos θ) = z * cos θ := by
  have : 1 / √2 * (1 / √2) = (1 : ℝ) / 2 := by
    rw [div_mul_div_comm, mul_self_sqrt (by norm_num)]; norm_num
  rw [this]; ring

end PhyslibQuantumMechanics.HydrogenRadial
