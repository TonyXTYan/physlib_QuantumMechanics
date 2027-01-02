/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The effective range of two relativistic particles that meet at a point

## Overview

Two equal particles of mass `m` collide at a point and can do so again before they part. At a low
momentum `k` only two numbers of the collision matter: the scattering length `a` and the effective
range `r`, in `k cot δ = -1/a + r k²/2`. A point has no size, and for Newtonian particles the range
is zero. This file works out what relativity adds.

Relativistic particles get a range of about one Compton wavelength `1/m`, whatever the strength of
the contact. Repeated collisions of the pair give three quarters of it. The two exchanges, in which
new particles are made for a moment, give the rest.

## Key results

* `tendsto_principalValue` : the sum over the momenta in between, compared with its value at rest.
  The pole at `p = k` is cut out on both sides and the gap closes.
* `repeated_range` : `r = 4/(π m) - 1/(a m²)` from repeated collisions, with an error bound.
* `exchange_bounds` : the two exchanges, averaged over the directions.
* `oneLoop_range` : **`r = 16/(3π m) - 1/(a m²)` at one loop**, with an error bound.

## Hypotheses

Units have `ħ = c = 1`. The mass is positive and the scattering length isn't zero. The amplitude is
that of a `φ⁴` contact between equal particles without spin. The rules of perturbation theory that
give its three terms are taken from the textbooks, not proved here: `repeated` and `oneLoop` are
definitions. What is proved is the value of their integrals and the size of what is left out at low
momentum. The term `1/(a m²)` comes from the energy in the normalisation of the amplitude. The value
`16/(3π)` was found by [Jia, hep-th/0401171](https://arxiv.org/abs/hep-th/0401171).
-/

namespace PhyslibQuantumMechanics.QuantumFields.Relativistic

open Filter Topology MeasureTheory Set Real

noncomputable section

/-- The energy of a particle of mass `m` and momentum `p`, with `c = 1`. -/
def shell (m p : ℝ) : ℝ := √(p ^ 2 + m ^ 2)

variable {m k p a : ℝ}

lemma shell_pos (hm : 0 < m) (p : ℝ) : 0 < shell m p := sqrt_pos.2 (by positivity)

lemma shell_sq (m p : ℝ) : shell m p ^ 2 = p ^ 2 + m ^ 2 := sq_sqrt (by positivity)

lemma hasDerivAt_shell (hm : 0 < m) (p : ℝ) : HasDerivAt (shell m) (p / shell m p) p := by
  have h := ((hasDerivAt_pow 2 p).add_const (m ^ 2)).sqrt (by positivity)
  refine h.congr_deriv ?_
  unfold shell
  field_simp
  simp

lemma continuous_shell (m : ℝ) : Continuous (shell m) := by unfold shell; fun_prop

lemma tendsto_shell_div (m : ℝ) : Tendsto (fun p => shell m p / p) atTop (𝓝 1) := by
  have h1 : Tendsto (fun p : ℝ => √(1 + m ^ 2 * (p⁻¹) ^ 2)) atTop (𝓝 √(1 + m ^ 2 * 0 ^ 2)) :=
    ((tendsto_inv_atTop_zero.pow 2).const_mul (m ^ 2)).const_add 1 |>.sqrt
  rw [show √(1 + m ^ 2 * (0 : ℝ) ^ 2) = 1 by simp] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with p hp
  rw [shell, eq_div_iff hp.ne', ← sqrt_sq hp.le, ← sqrt_mul (by positivity), sqrt_sq hp.le]
  congr 1
  field_simp

/-! ### Above threshold -/

/-- An antiderivative of `1/(E_p (p² - k²))`. -/
def above (m k p : ℝ) : ℝ :=
  (2 * k * shell m k)⁻¹ *
    log ((shell m k * p - k * shell m p) / (shell m k * p + k * shell m p))

lemma num_mul_den (m k p : ℝ) : (shell m k * p - k * shell m p) * (shell m k * p + k * shell m p) =
    m ^ 2 * (p ^ 2 - k ^ 2) := by
  linear_combination p ^ 2 * shell_sq m k - k ^ 2 * shell_sq m p

lemma hasDerivAt_above (hm : 0 < m) (hk : 0 < k) (hp : 0 ≤ p) (hpk : p ≠ k) :
    HasDerivAt (above m k) (1 / (shell m p * (p ^ 2 - k ^ 2))) p := by
  have hE := shell_pos hm p
  have hK := shell_pos hm k
  have hne : p ^ 2 - k ^ 2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero (by positivity) (sub_ne_zero.2 hpk)
  have hD : 0 < shell m k * p + k * shell m p := by positivity
  have hN : shell m k * p - k * shell m p ≠ 0 := fun h => by
    have := num_mul_den m k p
    rw [h, zero_mul] at this
    exact mul_ne_zero (pow_ne_zero 2 hm.ne') hne this.symm
  have h1 := (((hasDerivAt_id p).const_mul (shell m k)).sub
    ((hasDerivAt_shell hm p).const_mul k)).div
    (((hasDerivAt_id p).const_mul (shell m k)).add ((hasDerivAt_shell hm p).const_mul k)) hD.ne'
  refine ((h1.log (div_ne_zero hN hD.ne')).const_mul _).congr_deriv ?_
  have e := num_mul_den m k p
  have e1 := shell_sq m p
  simp only [id, Pi.add_apply, Pi.sub_apply, Pi.div_apply]
  have key : (shell m k * p - k * shell m p) * (shell m k * p + k * shell m p) ≠ 0 :=
    mul_ne_zero hN hD.ne'
  rw [show ((shell m k * 1 - k * (p / shell m p)) * (shell m k * p + k * shell m p) -
      (shell m k * p - k * shell m p) * (shell m k * 1 + k * (p / shell m p))) =
      2 * k * shell m k * m ^ 2 / shell m p by
    field_simp
    linear_combination 2 * k * shell m k * e1]
  rw [show (2 * k * shell m k * m ^ 2 / shell m p / (shell m k * p + k * shell m p) ^ 2 /
      ((shell m k * p - k * shell m p) / (shell m k * p + k * shell m p))) =
      2 * k * shell m k * m ^ 2 / shell m p /
        ((shell m k * p - k * shell m p) * (shell m k * p + k * shell m p)) by field_simp, e]
  field_simp

lemma above_zero (hm : 0 < m) (hk : 0 < k) : above m k 0 = 0 := by
  have hE := shell_pos hm 0
  rw [above, mul_zero, zero_sub, zero_add, neg_div, div_self (by positivity)]
  simp

lemma arsinh_eq_log (hm : 0 < m) (k : ℝ) : arsinh (k / m) = log ((shell m k + k) / m) := by
  rw [arsinh]
  congr 1
  rw [shell, show k ^ 2 + m ^ 2 = (1 + (k / m) ^ 2) * m ^ 2 by field_simp; ring,
    sqrt_mul (by positivity), sqrt_sq hm.le]
  field_simp
  ring

lemma tendsto_above (hm : 0 < m) (hk : 0 < k) :
    Tendsto (above m k) atTop (𝓝 (-(arsinh (k / m) / (k * shell m k)))) := by
  have hK := shell_pos hm k
  have hkK : k < shell m k := lt_sqrt_of_sq_lt (by nlinarith [pow_pos hm 2])
  have h := ((tendsto_shell_div m).const_mul k).const_sub (shell m k) |>.div
    (((tendsto_shell_div m).const_mul k).const_add (shell m k)) (by positivity)
  have hpos : (shell m k - k * 1) / (shell m k + k * 1) ≠ 0 :=
    div_ne_zero (by linarith) (by positivity)
  have h2 := (h.log hpos).const_mul (2 * k * shell m k)⁻¹
  have hlim : (2 * k * shell m k)⁻¹ * log ((shell m k - k * 1) / (shell m k + k * 1)) =
      -(arsinh (k / m) / (k * shell m k)) := by
    have e : (shell m k - k * 1) / (shell m k + k * 1) = (((shell m k + k) / m) ^ 2)⁻¹ := by
      have := shell_sq m k
      field_simp
      linear_combination this
    rw [e, log_inv, log_pow, ← arsinh_eq_log hm]
    field_simp
    simp
  rw [hlim] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with p hp
  rw [above]
  congr 2
  simp only [Pi.div_apply]
  field_simp

/-- The jump across the pole goes away as the gap around it closes. -/
lemma tendsto_gap (hm : 0 < m) (hk : 0 < k) :
    Tendsto (fun ε => above m k (k - ε) - above m k (k + ε)) (𝓝[>] 0) (𝓝 0) := by
  have hK := shell_pos hm k
  let D : ℝ → ℝ := fun p => shell m k * p + k * shell m p
  let H : ℝ → ℝ := fun p => log (p + k) - 2 * log (D p)
  have hDk : D k ≠ 0 := by positivity
  have hDc : Continuous D := by have := continuous_shell m; fun_prop
  have hH : ContinuousAt H k := by
    have h1 : ContinuousAt (fun p : ℝ => p + k) k := by fun_prop
    exact (h1.log (by positivity)).sub ((hDc.continuousAt.log hDk).const_mul 2)
  have e1 : Tendsto (fun ε : ℝ => k - ε) (𝓝[>] 0) (𝓝 k) := by
    have : Tendsto (fun ε : ℝ => k - ε) (𝓝 0) (𝓝 (k - 0)) := tendsto_id.const_sub k
    rw [sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have e2 : Tendsto (fun ε : ℝ => k + ε) (𝓝[>] 0) (𝓝 k) := by
    have : Tendsto (fun ε : ℝ => k + ε) (𝓝 0) (𝓝 (k + 0)) := tendsto_id.const_add k
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h := ((hH.tendsto.comp e1).sub (hH.tendsto.comp e2)).const_mul (2 * k * shell m k)⁻¹
  rw [sub_self, mul_zero] at h
  refine h.congr' ?_
  have key : ∀ p, 0 < p → p ≠ k → above m k p =
      (2 * k * shell m k)⁻¹ * (log (m ^ 2) + log (p - k) + H p) := fun p hp hpk => by
    have hE := shell_pos hm p
    have hD : 0 < D p := by positivity
    have e : (shell m k * p - k * shell m p) / D p = m ^ 2 * ((p - k) * (p + k)) / D p ^ 2 := by
      rw [div_eq_div_iff hD.ne' (by positivity)]
      linear_combination D p * num_mul_den m k p
    rw [above, show shell m k * p + k * shell m p = D p from rfl, e, log_div _ (by positivity),
      log_mul (by positivity), log_mul (sub_ne_zero.2 hpk) (by positivity), log_pow (D p) 2]
    · simp only [H]; push_cast; ring
    · exact mul_ne_zero (sub_ne_zero.2 hpk) (by positivity)
    · exact mul_ne_zero (by positivity) (mul_ne_zero (sub_ne_zero.2 hpk) (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hk] with ε hε
  rw [key _ (by linarith [hε.2]) (by linarith [hε.1] : k - ε < k).ne,
    key _ (by linarith [hε.1]) (by linarith [hε.1] : k < k + ε).ne']
  simp only [Function.comp_apply, sub_sub_cancel_left, add_sub_cancel_left, log_neg_eq_log]
  ring

/-- **The sum over the momenta in between, compared with its value at rest.** Both sides of the pole
at `p = k` are cut off at the same distance `ε`, which then goes to `0`. -/
theorem tendsto_principalValue (hm : 0 < m) (hk : 0 < k) :
    Tendsto (fun ε => (∫ p in (0 : ℝ)..(k - ε), 1 / (shell m p * (p ^ 2 - k ^ 2))) +
      ∫ p in Ioi (k + ε), 1 / (shell m p * (p ^ 2 - k ^ 2))) (𝓝[>] 0)
      (𝓝 (-(arsinh (k / m) / (k * shell m k)))) := by
  have h := (tendsto_gap hm hk).const_add (-(arsinh (k / m) / (k * shell m k)))
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hk] with ε hε
  have h1 : ∫ p in (0 : ℝ)..(k - ε), 1 / (shell m p * (p ^ 2 - k ^ 2)) = above m k (k - ε) := by
    have hle : (0 : ℝ) ≤ k - ε := by linarith [hε.2]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := above m k), above_zero hm hk, sub_zero]
    · intro p hp
      rw [uIcc_of_le hle] at hp
      exact hasDerivAt_above hm hk hp.1 (by linarith [hp.2, hε.1] : p < k).ne
    · refine ContinuousOn.intervalIntegrable fun p hp => ?_
      rw [uIcc_of_le hle] at hp
      have hpk : p < k := by linarith [hp.2, hε.1]
      have : p ^ 2 - k ^ 2 ≠ 0 := by nlinarith [hp.1]
      have h3 := (shell_pos hm p).ne'
      have h4 : ContinuousAt (fun p => shell m p * (p ^ 2 - k ^ 2)) p :=
        ((continuous_shell m).mul (by fun_prop)).continuousAt
      exact (continuousAt_const.div h4 (mul_ne_zero h3 this)).continuousWithinAt
  have h2 : ∫ p in Ioi (k + ε), 1 / (shell m p * (p ^ 2 - k ^ 2)) =
      -(arsinh (k / m) / (k * shell m k)) - above m k (k + ε) := by
    refine integral_Ioi_of_hasDerivAt_of_nonneg' (fun p hp => ?_) (fun p hp => ?_)
      (tendsto_above hm hk)
    · have : k < p := by linarith [mem_Ici.1 hp, hε.1]
      exact hasDerivAt_above hm hk (hk.trans this).le this.ne'
    · have : k < p := by linarith [mem_Ioi.1 hp, hε.1]
      have h3 := shell_pos hm p
      have : 0 < p ^ 2 - k ^ 2 := by nlinarith
      positivity
  rw [h1, h2]
  ring

/-! ### Size of the corrections for slow particles -/

lemma sqrt_one_add_le (x : ℝ) : √(1 + x ^ 2) ≤ 1 + x ^ 2 / 2 :=
  sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (x ^ 2)]⟩

lemma le_sqrt_one_add (x : ℝ) : 1 + x ^ 2 / 2 - x ^ 4 / 8 ≤ √(1 + x ^ 2) := by
  by_cases h : 1 + x ^ 2 / 2 - x ^ 4 / 8 ≤ 0
  · exact h.trans (sqrt_nonneg _)
  · refine le_sqrt_of_sq_le ?_
    have h8 : x ^ 2 ≤ 8 := by
      by_contra h'
      push Not at h h'
      nlinarith
    have : 0 ≤ x ^ 6 * (8 - x ^ 2) := mul_nonneg (by positivity) (by linarith)
    nlinarith

lemma arsinh_le_self {x : ℝ} (hx : 0 ≤ x) : arsinh x ≤ x := by
  rw [← arsinh_sinh x, arsinh_le_arsinh, arsinh_sinh]
  exact self_le_sinh_iff.2 hx

lemma le_arsinh {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ arsinh x := by
  let g : ℝ → ℝ := fun y => arsinh y - (y - y ^ 3 / 6)
  have hd : ∀ y, HasDerivAt g ((√(1 + y ^ 2))⁻¹ - (1 - y ^ 2 / 2)) y := fun y => by
    have h := (hasDerivAt_arsinh y).sub ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6))
    exact h.congr_deriv (by norm_num; ring)
  have hmono : Monotone g := monotone_of_hasDerivAt_nonneg hd fun y => by
    have h1 : 0 < √(1 + y ^ 2) := sqrt_pos.2 (by positivity)
    have h2 := sqrt_one_add_le y
    have h3 : (1 + y ^ 2 / 2)⁻¹ ≤ (√(1 + y ^ 2))⁻¹ := inv_anti₀ h1 h2
    have h4 : 1 - y ^ 2 / 2 ≤ (1 + y ^ 2 / 2)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (y ^ 2)]
    exact sub_nonneg.2 (h4.trans h3)
  have := hmono hx
  simp only [g, arsinh_zero] at this
  norm_num at this
  linarith

lemma shell_eq (hm : 0 < m) (k : ℝ) : shell m k = m * √(1 + (k / m) ^ 2) := by
  rw [shell, show k ^ 2 + m ^ 2 = m ^ 2 * (1 + (k / m) ^ 2) by field_simp; ring,
    sqrt_mul (by positivity), sqrt_sq hm.le]

/-- `k cot δ` for the repeated collisions of one pair, with the scattering length `a`. The second
term is the sum over the momenta in between, compared with its value at rest. -/
def repeated (m a k : ℝ) : ℝ := -(shell m k / (m * a)) + 2 / π * (k * arsinh (k / m))

/-- The second term of `repeated` is the limit in `tendsto_principalValue`, with the factors that
the relativistic normalisation and the conservation of probability give it. -/
theorem repeated_eq (hm : 0 < m) (hk : 0 < k) (a : ℝ) :
    repeated m a k = shell m k * (-(1 / (m * a)) -
      2 / π * (k ^ 2 * -(arsinh (k / m) / (k * shell m k)))) := by
  have := shell_pos hm k
  rw [repeated]
  field_simp
  ring

/-- **The effective range from repeated collisions** is `4/(π m) - 1/(a m²)`. -/
theorem repeated_range (hm : 0 < m) (ha : a ≠ 0) (hk : 0 ≤ k) :
    |repeated m a k - (-(1 / a) + (4 / (π * m) - 1 / (a * m ^ 2)) / 2 * k ^ 2)| ≤
      (1 / (3 * π) + 1 / (8 * (|a| * m))) * (k ^ 4 / m ^ 3) := by
  have hπ := pi_pos
  obtain ⟨x, hx, rfl⟩ : ∃ x, 0 ≤ x ∧ k = m * x := ⟨k / m, by positivity, by field_simp⟩
  have e1 := sqrt_one_add_le x
  have e2 := le_sqrt_one_add x
  have e3 := arsinh_le_self hx
  have e4 := le_arsinh hx
  have hxm : m * x / m = x := by field_simp
  have hb : |2 * m / π * (x * (arsinh x - x))| ≤ 1 / (3 * π) * (m * x ^ 4) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * m / π), abs_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hx (by linarith))]
    have : -(x * (arsinh x - x)) ≤ x ^ 4 / 6 := by nlinarith
    calc _ ≤ 2 * m / π * (x ^ 4 / 6) := by gcongr
      _ = _ := by field_simp; ring
  have hc : |-(1 / a) * (√(1 + x ^ 2) - 1 - x ^ 2 / 2)| ≤ 1 / (8 * |a|) * x ^ 4 := by
    rw [abs_mul, abs_neg, abs_div, abs_one]
    have : |√(1 + x ^ 2) - 1 - x ^ 2 / 2| ≤ x ^ 4 / 8 := abs_le.2 ⟨by linarith, by
      have : 0 ≤ x ^ 4 := by positivity
      linarith⟩
    calc _ ≤ 1 / |a| * (x ^ 4 / 8) := by gcongr
      _ = _ := by field_simp
  have e : repeated m a (m * x) -
      (-(1 / a) + (4 / (π * m) - 1 / (a * m ^ 2)) / 2 * (m * x) ^ 2) =
      2 * m / π * (x * (arsinh x - x)) + -(1 / a) * (√(1 + x ^ 2) - 1 - x ^ 2 / 2) := by
    rw [repeated, shell_eq hm, hxm]
    field_simp
    ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add hb hc).trans (le_of_eq ?_))
  have := abs_pos.2 ha
  field_simp

/-! ### The two exchanges -/

/-- The weight of one exchange, at the momentum transfer `τ = -t/m²`. -/
def exchangeLog (τ : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, log (1 + x * (1 - x) * τ)

lemma log_le_and_ge {y : ℝ} (hy : 0 ≤ y) : log (1 + y) ≤ y ∧ y - y ^ 2 / 2 ≤ log (1 + y) := by
  constructor
  · have := log_le_sub_one_of_pos (by linarith : 0 < 1 + y); linarith
  · let g : ℝ → ℝ := fun y => log (1 + y) - (y - y ^ 2 / 2)
    have hd : ∀ z ∈ Ici (0 : ℝ), HasDerivAt g (1 / (1 + z) - (1 - z)) z := fun z hz => by
      have h1 : (1 : ℝ) + z ≠ 0 := by have := mem_Ici.1 hz; positivity
      have h := (((hasDerivAt_id z).const_add 1).log h1).sub
        ((hasDerivAt_id z).sub ((hasDerivAt_pow 2 z).div_const 2))
      exact h.congr_deriv (by norm_num)
    have hm : MonotoneOn g (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
        (fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt)
        fun z hz => ?_
      rw [(hd z (interior_subset hz)).deriv]
      have h0 : 0 ≤ z := interior_subset hz
      have : 1 / (1 + z) - (1 - z) = z ^ 2 / (1 + z) := by field_simp; ring
      rw [this]
      positivity
    have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy
    simp only [g] at this
    norm_num at this
    linarith

/-- For a small momentum transfer one exchange has the weight `τ/6`. -/
lemma exchangeLog_bounds {τ : ℝ} (hτ : 0 ≤ τ) :
    exchangeLog τ ≤ τ / 6 ∧ τ / 6 - τ ^ 2 / 60 ≤ exchangeLog τ := by
  have hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ x * (1 - x) * τ := fun x hx =>
    mul_nonneg (mul_nonneg hx.1 (by linarith [hx.2])) hτ
  have hi : IntervalIntegrable (fun x => log (1 + x * (1 - x) * τ)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    have := hpos x hx
    exact (ContinuousAt.log (by fun_prop) (by positivity)).continuousWithinAt
  have i1 : ∫ x in (0 : ℝ)..1, x * (1 - x) * τ = τ / 6 := by
    have : ∀ x : ℝ, x * (1 - x) * τ = τ * (x ^ 1 - x ^ 2) := fun x => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp) (by simp),
      integral_pow, integral_pow]
    norm_num
    ring
  have i2 : ∫ x in (0 : ℝ)..1, (x * (1 - x) * τ - (x * (1 - x) * τ) ^ 2 / 2) =
      τ / 6 - τ ^ 2 / 60 := by
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), i1]
    have : ∀ x : ℝ, (x * (1 - x) * τ) ^ 2 / 2 = τ ^ 2 / 2 * (x ^ 2 - 2 * x ^ 3 + x ^ 4) :=
      fun x => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _) (by simp), intervalIntegral.integral_sub
      (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
    norm_num
    ring
  constructor
  · rw [← i1]
    exact intervalIntegral.integral_mono_on zero_le_one hi
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => (log_le_and_ge (hpos x hx)).1
  · rw [← i2]
    exact intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _) hi fun x hx => (log_le_and_ge (hpos x hx)).2

lemma continuousOn_exchangeLog : ContinuousOn exchangeLog (Ici 0) := by
  have h : Continuous fun τ : ℝ => ∫ x in (0 : ℝ)..1, log (1 + max (x * (1 - x) * τ) 0) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    refine Continuous.log (by fun_prop) fun q => ?_
    have := le_max_right (q.2 * (1 - q.2) * q.1) 0
    positivity
  refine h.continuousOn.congr fun τ hτ => intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  have h1 : 0 ≤ x * (1 - x) * τ := mul_nonneg (mul_nonneg hx.1 (by linarith [hx.2])) hτ
  simp only [max_eq_left h1]

/-- The two exchanges averaged over the directions of the particles that come out. -/
def exchange (m k : ℝ) : ℝ := ∫ z in (-1 : ℝ)..1, exchangeLog (2 * (k / m) ^ 2 * (1 - z))

lemma exchange_bounds (m k : ℝ) : exchange m k ≤ 2 / 3 * (k / m) ^ 2 ∧
    2 / 3 * (k / m) ^ 2 - 8 / 45 * (k / m) ^ 4 ≤ exchange m k := by
  set x := k / m
  have h0 : ∀ z ∈ Icc (-1 : ℝ) 1, 0 ≤ 2 * x ^ 2 * (1 - z) := fun z hz =>
    mul_nonneg (by positivity) (by linarith [hz.2])
  have hi : IntervalIntegrable (fun z => exchangeLog (2 * x ^ 2 * (1 - z))) volume (-1) 1 := by
    refine (continuousOn_exchangeLog.comp (by fun_prop) fun z hz => ?_).intervalIntegrable
    rw [uIcc_of_le (by norm_num)] at hz
    exact h0 z hz
  have i1 : ∫ z in (-1 : ℝ)..1, 2 * x ^ 2 * (1 - z) / 6 = 2 / 3 * x ^ 2 := by
    have : ∀ z : ℝ, 2 * x ^ 2 * (1 - z) / 6 = x ^ 2 / 3 * (1 - z ^ 1) := fun z => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp) (by simp),
      integral_pow]
    norm_num
    ring
  have i2 : ∫ z in (-1 : ℝ)..1, (2 * x ^ 2 * (1 - z) / 6 - (2 * x ^ 2 * (1 - z)) ^ 2 / 60) =
      2 / 3 * x ^ 2 - 8 / 45 * x ^ 4 := by
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), i1]
    have : ∀ z : ℝ, (2 * x ^ 2 * (1 - z)) ^ 2 / 60 = x ^ 4 / 15 * (1 - 2 * z ^ 1 + z ^ 2) :=
      fun z => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _) (by simp), intervalIntegral.integral_sub
      (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    norm_num
    ring
  constructor
  · rw [← i1]
    exact intervalIntegral.integral_mono_on (by norm_num) hi
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      fun z hz => (exchangeLog_bounds (h0 z hz)).1
  · rw [← i2]
    exact intervalIntegral.integral_mono_on (by norm_num)
      (Continuous.intervalIntegrable (by fun_prop) _ _) hi
      fun z hz => (exchangeLog_bounds (h0 z hz)).2

lemma exchange_nonneg (m k : ℝ) : 0 ≤ exchange m k := by
  refine intervalIntegral.integral_nonneg (by norm_num) fun z hz => ?_
  refine intervalIntegral.integral_nonneg zero_le_one fun x hx => log_nonneg ?_
  have h1 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (by linarith [hx.2])
  have h2 : 0 ≤ 2 * (k / m) ^ 2 * (1 - z) := mul_nonneg (by positivity) (by linarith [hz.2])
  linarith [mul_nonneg h1 h2]

/-- `k cot δ` with the exchanges, to the order of one loop. -/
def oneLoop (m a k : ℝ) : ℝ := repeated m a k + shell m k / π * exchange m k

/-- **The effective range at one loop** is `16/(3π m) - 1/(a m²)`. -/
theorem oneLoop_range (hm : 0 < m) (ha : a ≠ 0) (hk : 0 ≤ k) :
    |oneLoop m a k - (-(1 / a) + (16 / (3 * π * m) - 1 / (a * m ^ 2)) / 2 * k ^ 2)| ≤
      (2 / (3 * π) + 1 / (8 * (|a| * m))) * (k ^ 4 / m ^ 3) := by
  have hπ := pi_pos
  have h1 := repeated_range hm ha hk
  have hE : shell m k = m * √(1 + (k / m) ^ 2) := shell_eq hm k
  obtain ⟨b1, b2⟩ := exchange_bounds m k
  set x := k / m with hx
  have hx0 : 0 ≤ x := by positivity
  have hkx : k = m * x := by rw [hx]; field_simp
  have e1 := sqrt_one_add_le x
  have e0 : 1 ≤ √(1 + x ^ 2) := one_le_sqrt.2 (by nlinarith [sq_nonneg x])
  have h2 : |√(1 + x ^ 2) * exchange m k - 2 / 3 * x ^ 2| ≤ x ^ 4 / 3 := by
    have hx4 : 0 ≤ x ^ 4 := by positivity
    rw [abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right e0 (exchange_nonneg m k)]
    · have h3 : √(1 + x ^ 2) * exchange m k ≤ √(1 + x ^ 2) * (2 / 3 * x ^ 2) :=
        mul_le_mul_of_nonneg_left b1 (sqrt_nonneg _)
      have h4 : √(1 + x ^ 2) * (2 / 3 * x ^ 2) ≤ (1 + x ^ 2 / 2) * (2 / 3 * x ^ 2) :=
        mul_le_mul_of_nonneg_right e1 (by positivity)
      nlinarith
  have e : oneLoop m a k - (-(1 / a) + (16 / (3 * π * m) - 1 / (a * m ^ 2)) / 2 * k ^ 2) =
      (repeated m a k - (-(1 / a) + (4 / (π * m) - 1 / (a * m ^ 2)) / 2 * k ^ 2)) +
      m / π * (√(1 + x ^ 2) * exchange m k - 2 / 3 * x ^ 2) := by
    rw [oneLoop, hE, hkx]
    field_simp
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h3 : |m / π * (√(1 + x ^ 2) * exchange m k - 2 / 3 * x ^ 2)| ≤
      1 / (3 * π) * (k ^ 4 / m ^ 3) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < m / π)]
    calc _ ≤ m / π * (x ^ 4 / 3) := by gcongr
      _ = _ := by rw [hkx]; field_simp
  calc _ ≤ _ := add_le_add h1 h3
    _ = _ := by ring

end

end PhyslibQuantumMechanics.QuantumFields.Relativistic
