/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Uncertainty relations for wave functions on the line

## Overview

For a wave `f` and a real function `F`, the spreads of `F(x)` and of `p = -iħ d/dx` obey
`ΔF Δp ≥ (ħ/2) |⟨F'⟩|`. The proof is the classical one: the integral of
`|λ (F-a) f + (f' - iqf)|²` is never negative, so its discriminant in `λ` is not positive.

## Key results

* `sq_integral_deriv_le` : `(∫ F' |f|²)² ≤ 4 ∫ (F-a)² |f|² ∫ |f' - iqf|²` for all real `a`, `q`.
* `position_momentum` : **`Δx Δp ≥ ħ/2`** for a normalised wave.
* `kinetic_ge` : the kinetic energy is at least `ħ²/(8m (Δx)²)`.
* `x_sq_momentum` : `Δ(x²) Δp ≥ ħ |⟨x⟩|`.
* `ring_wave` : on a periodic ring of length `D` a wave `e^{ikx}/√D` with `kD = 2πn` for integral `n` has `Δp = 0` and `Δx = D/√12`, so
  the relation for the line does not hold there.

## Hypotheses

`f` has derivative `f'` everywhere, and `F² |f|²`, `F |f|²`, `|f|²`, `|f'|²`, `f* f'`,
`F f* f'` and `F' |f|²` are integrable. The boundary terms at `±∞` then vanish by themselves.
-/

namespace PhyslibQuantumMechanics.Uncertainty

open MeasureTheory Complex
open scoped ComplexConjugate

variable {f f' : ℝ → ℂ} {F F' : ℝ → ℝ}

/-- Integrability of everything that enters the relation for `F` and `f`. -/
structure Nice (F F' : ℝ → ℝ) (f f' : ℝ → ℂ) : Prop where
  /-- `|f|²` -/
  norm : Integrable fun x => normSq (f x)
  /-- `|f'|²` -/
  slope : Integrable fun x => normSq (f' x)
  /-- `f* f'` -/
  mixed : Integrable fun x => conj (f x) * f' x
  /-- `F |f|²` -/
  first : Integrable fun x => F x * normSq (f x)
  /-- `F² |f|²` -/
  second : Integrable fun x => F x ^ 2 * normSq (f x)
  /-- `F f* f'` -/
  cross : Integrable fun x => (F x : ℂ) * (conj (f x) * f' x)
  /-- `F' |f|²` -/
  rate : Integrable fun x => F' x * normSq (f x)

lemma hasDerivAt_normSq (df : ∀ x, HasDerivAt f (f' x) x) (x : ℝ) :
    HasDerivAt (fun x => normSq (f x)) (2 * (conj (f x) * f' x).re) x := by
  have hr : HasDerivAt (fun x => (f x).re) (f' x).re x :=
    reCLM.hasFDerivAt.comp_hasDerivAt x (df x)
  have hi : HasDerivAt (fun x => (f x).im) (f' x).im x :=
    imCLM.hasFDerivAt.comp_hasDerivAt x (df x)
  have e : (fun x => normSq (f x)) = fun x => (f x).re * (f x).re + (f x).im * (f x).im := by
    funext x; rw [normSq_apply]
  rw [e]
  exact ((hr.mul hr).add (hi.mul hi)).congr_deriv (by simp; ring)

/-- Integration by parts: `2 ∫ (F-a) Re(f* f') = -∫ F' |f|²`. -/
lemma integral_cross (df : ∀ x, HasDerivAt f (f' x) x) (dF : ∀ x, HasDerivAt F (F' x) x)
    (h : Nice F F' f f') (a : ℝ) :
    2 * ∫ x, (F x - a) * (conj (f x) * f' x).re = -∫ x, F' x * normSq (f x) := by
  have h1 : Integrable fun x => (F x - a) * (conj (f x) * f' x).re := by
    have e : (fun x => (F x - a) * (conj (f x) * f' x).re) = fun x =>
        ((F x : ℂ) * (conj (f x) * f' x)).re - a * (conj (f x) * f' x).re := by
      funext x; rw [re_ofReal_mul]; ring
    rw [e]; exact h.cross.re.sub (h.mixed.re.const_mul a)
  have hd : ∀ x, HasDerivAt (fun x => (F x - a) * normSq (f x))
      (F' x * normSq (f x) + 2 * ((F x - a) * (conj (f x) * f' x).re)) x := fun x =>
    (((dF x).sub_const a).mul (hasDerivAt_normSq df x)).congr_deriv (by ring)
  have h2 : Integrable fun x => (F x - a) * normSq (f x) := by
    have e : (fun x => (F x - a) * normSq (f x)) = fun x =>
        F x * normSq (f x) - a * normSq (f x) := by funext x; ring
    rw [e]; exact h.first.sub (h.norm.const_mul a)
  have h3 := integral_eq_zero_of_hasDerivAt_of_integrable hd (h.rate.add (h1.const_mul 2)) h2
  rw [integral_add h.rate (h1.const_mul 2), integral_const_mul] at h3
  linarith

/-- The spread of the momentum, `∫ |f' - iqf|²`, exists. -/
lemma integrable_slope_sub (h : Nice F F' f f') (q : ℝ) :
    Integrable fun x => normSq (f' x - I * q * f x) := by
  have e : (fun x => normSq (f' x - I * q * f x)) = fun x =>
      normSq (f' x) - 2 * q * (conj (f x) * f' x).im + q ^ 2 * normSq (f x) := by
    funext x; simp [normSq_apply]; ring
  rw [e]
  exact (h.slope.sub (h.mixed.im.const_mul (2 * q))).add (h.norm.const_mul (q ^ 2))

lemma integrable_combination (h : Nice F F' f f') (a q l : ℝ) :
    Integrable fun x => normSq (l * ((F x - a : ℝ) : ℂ) * f x + (f' x - I * q * f x)) := by
  have iA : Integrable fun x => (F x - a) ^ 2 * normSq (f x) := by
    have e : (fun x => (F x - a) ^ 2 * normSq (f x)) = fun x =>
        F x ^ 2 * normSq (f x) - 2 * a * (F x * normSq (f x)) + a ^ 2 * normSq (f x) := by
      funext x; ring
    rw [e]; exact (h.second.sub (h.first.const_mul (2 * a))).add (h.norm.const_mul (a ^ 2))
  have iX : Integrable fun x => (F x - a) * (conj (f x) * f' x).re := by
    have e : (fun x => (F x - a) * (conj (f x) * f' x).re) = fun x =>
        ((F x : ℂ) * (conj (f x) * f' x)).re - a * (conj (f x) * f' x).re := by
      funext x; rw [re_ofReal_mul]; ring
    rw [e]; exact h.cross.re.sub (h.mixed.re.const_mul a)
  have e : (fun x => normSq (l * ((F x - a : ℝ) : ℂ) * f x + (f' x - I * q * f x))) = fun x =>
      l ^ 2 * ((F x - a) ^ 2 * normSq (f x)) + l * (2 * ((F x - a) * (conj (f x) * f' x).re)) +
        normSq (f' x - I * q * f x) := by
    funext x; simp [normSq_apply]; ring
  rw [e]
  exact ((iA.const_mul _).add ((iX.const_mul 2).const_mul l)).add (integrable_slope_sub h q)

/-- The integral behind the relation:
`∫ |l(F-a) f + (f' - iqf)|² = l² ∫ (F-a)²|f|² - l ∫ F'|f|² + ∫ |f' - iqf|²`. -/
lemma integral_combination (df : ∀ x, HasDerivAt f (f' x) x) (dF : ∀ x, HasDerivAt F (F' x) x)
    (h : Nice F F' f f') (a q l : ℝ) :
    ∫ x, normSq (l * ((F x - a : ℝ) : ℂ) * f x + (f' x - I * q * f x)) =
      (∫ x, (F x - a) ^ 2 * normSq (f x)) * (l * l) + -(∫ x, F' x * normSq (f x)) * l +
        ∫ x, normSq (f' x - I * q * f x) := by
  have iA : Integrable fun x => (F x - a) ^ 2 * normSq (f x) := by
    have e : (fun x => (F x - a) ^ 2 * normSq (f x)) = fun x =>
        F x ^ 2 * normSq (f x) - 2 * a * (F x * normSq (f x)) + a ^ 2 * normSq (f x) := by
      funext x; ring
    rw [e]; exact (h.second.sub (h.first.const_mul (2 * a))).add (h.norm.const_mul (a ^ 2))
  have iB := integrable_slope_sub h q
  have iX : Integrable fun x => (F x - a) * (conj (f x) * f' x).re := by
    have e : (fun x => (F x - a) * (conj (f x) * f' x).re) = fun x =>
        ((F x : ℂ) * (conj (f x) * f' x)).re - a * (conj (f x) * f' x).re := by
      funext x; rw [re_ofReal_mul]; ring
    rw [e]; exact h.cross.re.sub (h.mixed.re.const_mul a)
  have e : ∀ x, normSq (l * ((F x - a : ℝ) : ℂ) * f x + (f' x - I * q * f x)) =
      l ^ 2 * ((F x - a) ^ 2 * normSq (f x)) + l * (2 * ((F x - a) * (conj (f x) * f' x).re)) +
        normSq (f' x - I * q * f x) := fun x => by
    simp [normSq_apply]; ring
  simp_rw [e]
  have i1 : Integrable fun x => l ^ 2 * ((F x - a) ^ 2 * normSq (f x)) := iA.const_mul _
  have i2 : Integrable fun x => l * (2 * ((F x - a) * (conj (f x) * f' x).re)) :=
    (iX.const_mul 2).const_mul l
  have i3 : Integrable fun x => l ^ 2 * ((F x - a) ^ 2 * normSq (f x)) +
      l * (2 * ((F x - a) * (conj (f x) * f' x).re)) := i1.add i2
  rw [integral_add i3 iB, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_cross df dF h]
  ring

/-- **The general relation.** `(∫ F' |f|²)² ≤ 4 ∫ (F-a)² |f|² · ∫ |f' - iqf|²`. -/
theorem sq_integral_deriv_le (df : ∀ x, HasDerivAt f (f' x) x) (dF : ∀ x, HasDerivAt F (F' x) x)
    (h : Nice F F' f f') (a q : ℝ) :
    (∫ x, F' x * normSq (f x)) ^ 2 ≤
      4 * (∫ x, (F x - a) ^ 2 * normSq (f x)) * ∫ x, normSq (f' x - I * q * f x) := by
  have key : ∀ l : ℝ, 0 ≤ (∫ x, (F x - a) ^ 2 * normSq (f x)) * (l * l) +
      -(∫ x, F' x * normSq (f x)) * l + ∫ x, normSq (f' x - I * q * f x) := fun l => by
    rw [← integral_combination df dF h a q l]
    exact integral_nonneg fun x => normSq_nonneg _
  have hdisc := discrim_le_zero key
  rw [discrim] at hdisc
  linarith [hdisc, neg_sq (∫ x, F' x * normSq (f x))]

/-- The same with square roots and `ħ`: `(ħ/2) |⟨F'⟩| ≤ ΔF Δp`. -/
theorem spread_mul_spread_ge (df : ∀ x, HasDerivAt f (f' x) x)
    (dF : ∀ x, HasDerivAt F (F' x) x) (h : Nice F F' f f') (a q : ℝ) {ħ : ℝ} (hħ : 0 ≤ ħ) :
    ħ / 2 * |∫ x, F' x * normSq (f x)| ≤
      √(∫ x, (F x - a) ^ 2 * normSq (f x)) * (ħ * √(∫ x, normSq (f' x - I * q * f x))) := by
  have hA : 0 ≤ ∫ x, (F x - a) ^ 2 * normSq (f x) :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (normSq_nonneg _)
  have h1 := sq_integral_deriv_le df dF h a q
  have h2 : |∫ x, F' x * normSq (f x)| ≤ 2 * (√(∫ x, (F x - a) ^ 2 * normSq (f x)) *
      √(∫ x, normSq (f' x - I * q * f x))) := by
    rw [← Real.sqrt_mul hA]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hA (integral_nonneg fun x => normSq_nonneg _))]
    linarith
  calc _ ≤ ħ / 2 * (2 * (√(∫ x, (F x - a) ^ 2 * normSq (f x)) *
      √(∫ x, normSq (f' x - I * q * f x)))) := by gcongr
    _ = _ := by ring

/-- **Heisenberg's relation.** `ħ/2 ≤ Δx Δp` for a normalised wave, with
`(Δx)² = ∫ (x-a)² |f|²` and `(Δp)² = ħ² ∫ |f' - iqf|²`. Take `a = ⟨x⟩` and `ħq = ⟨p⟩`; the relation
holds for every other choice too. -/
theorem position_momentum (df : ∀ x, HasDerivAt f (f' x) x)
    (h : Nice (fun x => x) (fun _ => 1) f f') (hn : ∫ x, normSq (f x) = 1) (a q : ℝ) {ħ : ℝ}
    (hħ : 0 ≤ ħ) :
    ħ / 2 ≤ √(∫ x, (x - a) ^ 2 * normSq (f x)) * (ħ * √(∫ x, normSq (f' x - I * q * f x))) := by
  have := spread_mul_spread_ge df (fun x => hasDerivAt_id' x) h a q hħ
  simpa [hn] using this

/-- **Only Gaussians reach the minimum.** Let a normalised wave with continuous slope have
`Δx Δp = ħ/2`, that is `4 ∫ (x-a)²|f|² ∫ |f' - iqf|² = 1`. Then with `l = 1/(2(Δx)²)`,
`f(x) = f(a) e^{-l(x-a)²/2 + iq(x-a)}`. -/
theorem eq_gaussian_of_minimum (df : ∀ x, HasDerivAt f (f' x) x) (cf : Continuous f')
    (h : Nice (fun x => x) (fun _ => 1) f f') (hn : ∫ x, normSq (f x) = 1) (a q : ℝ)
    (heq : 4 * (∫ x, (x - a) ^ 2 * normSq (f x)) * ∫ x, normSq (f' x - I * q * f x) = 1) :
    ∀ x, f x = f a * exp ((-(1 / (2 * ∫ y, (y - a) ^ 2 * normSq (f y)) * (x - a) ^ 2 / 2) : ℝ) +
      I * q * (x - a)) := by
  set A := ∫ x, (x - a) ^ 2 * normSq (f x) with hA
  have hA0 : A ≠ 0 := by rintro h0; rw [h0] at heq; norm_num at heq
  set l : ℝ := 1 / (2 * A) with hl
  have c0 : Continuous f := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  have c1 : Continuous fun x => normSq (l * ((x - a : ℝ) : ℂ) * f x + (f' x - I * q * f x)) :=
    continuous_normSq.comp (by fun_prop)
  have h0 : ∫ x, normSq (l * ((x - a : ℝ) : ℂ) * f x + (f' x - I * q * f x)) = 0 := by
    rw [integral_combination df (fun x => hasDerivAt_id' x) h a q l, ← hA]
    simp only [one_mul, hn]
    have hB : ∫ x, normSq (f' x - I * q * f x) = 1 / (4 * A) := by
      rw [eq_div_iff (by simpa using hA0)]; linarith
    rw [hB, hl]; field_simp; ring
  have i1 : Integrable fun x => normSq (l * ((x - a : ℝ) : ℂ) * f x + (f' x - I * q * f x)) :=
    integrable_combination h a q l
  have hz : (fun x => normSq (l * ((x - a : ℝ) : ℂ) * f x + (f' x - I * q * f x))) = fun _ => 0 :=
    (c1.ae_eq_iff_eq volume continuous_const).mp
      ((integral_eq_zero_iff_of_nonneg (fun x => normSq_nonneg _) i1).mp h0)
  have slope : ∀ x, f' x = I * q * f x - l * ((x - a : ℝ) : ℂ) * f x := fun x => by
    have h1 := normSq_eq_zero.mp (congrFun hz x)
    linear_combination h1
  -- multiply by the inverse Gaussian: the product is constant
  set w : ℝ → ℂ := fun x => ((l * (x - a) ^ 2 / 2 : ℝ) : ℂ) - I * q * (x - a) with hw
  have dw : ∀ x, HasDerivAt w ((l * (x - a) : ℝ) - I * q) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => l * (x - a) ^ 2 / 2) (l * (x - a)) x := by
      have h2 := ((((hasDerivAt_id' x).sub_const a).pow 2).const_mul l).div_const 2
      exact h2.congr_deriv (by simp; ring)
    have h3 : HasDerivAt (fun x : ℝ => I * q * ((x : ℂ) - a)) (I * q) x := by
      simpa using ((ofRealCLM.hasDerivAt (x := x)).sub_const (a : ℂ)).const_mul (I * (q : ℂ))
    exact h1.ofReal_comp.sub h3
  have dp : ∀ x, HasDerivAt (fun x => f x * exp (w x)) 0 x := fun x => by
    refine ((df x).mul (dw x).cexp).congr_deriv ?_
    rw [slope]; push_cast; ring
  intro x
  have hc := is_const_of_deriv_eq_zero (fun x => (dp x).differentiableAt) (fun x => (dp x).deriv) x a
  have hwa : w a = 0 := by simp [hw]
  rw [hwa, exp_zero, mul_one] at hc
  rw [← hc, mul_assoc, ← exp_add]
  have : w x + (((-(l * (x - a) ^ 2 / 2) : ℝ) : ℂ) + I * q * (x - a)) = 0 := by
    simp only [hw]; push_cast; ring
  rw [this, exp_zero, mul_one]

/-- **Kinetic energy of a confined wave.** `ħ²/(8m (Δx)²) ≤ (ħ²/2m) ∫ |f'|²`. -/
theorem kinetic_ge (df : ∀ x, HasDerivAt f (f' x) x) (h : Nice (fun x => x) (fun _ => 1) f f')
    (hn : ∫ x, normSq (f x) = 1) (a ħ : ℝ) {m : ℝ} (hm : 0 < m)
    (hx : 0 < ∫ x, (x - a) ^ 2 * normSq (f x)) :
    ħ ^ 2 / (8 * m * ∫ x, (x - a) ^ 2 * normSq (f x)) ≤
      ħ ^ 2 / (2 * m) * ∫ x, normSq (f' x) := by
  have h1 := sq_integral_deriv_le df (fun x => hasDerivAt_id' x) h a 0
  simp only [one_mul, hn, ofReal_zero, mul_zero, zero_mul, sub_zero, one_pow] at h1
  rw [div_le_iff₀ (by positivity)]
  have h2 : ħ ^ 2 / (2 * m) * (∫ x, normSq (f' x)) *
      (8 * m * ∫ x, (x - a) ^ 2 * normSq (f x)) =
      ħ ^ 2 * (4 * (∫ x, (x - a) ^ 2 * normSq (f x)) * ∫ x, normSq (f' x)) := by
    field_simp; ring
  rw [h2]
  nlinarith [sq_nonneg ħ]

/-- **`x²` and `p`**: `ħ |⟨x⟩| ≤ Δ(x²) Δp`. For a wave centred at `0` the bound is zero, although
`x²` and `p` do not commute. -/
theorem x_sq_momentum (df : ∀ x, HasDerivAt f (f' x) x)
    (h : Nice (fun x => x ^ 2) (fun x => 2 * x) f f') (a q : ℝ) {ħ : ℝ} (hħ : 0 ≤ ħ) :
    ħ * |∫ x, x * normSq (f x)| ≤
      √(∫ x, (x ^ 2 - a) ^ 2 * normSq (f x)) * (ħ * √(∫ x, normSq (f' x - I * q * f x))) := by
  have := spread_mul_spread_ge df (fun x => by simpa using hasDerivAt_pow 2 x) h a q hħ
  have e : ∫ x, 2 * x * normSq (f x) = 2 * ∫ x, x * normSq (f x) := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  rw [e, abs_mul, abs_two] at this
  linarith

/-- The interval identities hold for every real `k`. For a periodic momentum eigenstate on a ring
one also needs `kD = 2πn` with integer `n`. In particular `k = 0` gives sharp momentum and
position variance `D²/12`, so the line bound fails there. -/
theorem ring_wave {D : ℝ} (hD : 0 < D) (k : ℝ) :
    (∀ x : ℝ, normSq (I * k * exp ((k * x : ℝ) * I) - I * k * exp ((k * x : ℝ) * I)) = 0) ∧
    (∫ x in (0 : ℝ)..D, x * normSq (((1 / √D : ℝ) : ℂ) * exp ((k * x : ℝ) * I))) = D / 2 ∧
    (∫ x in (0 : ℝ)..D, (x - D / 2) ^ 2 *
      normSq (((1 / √D : ℝ) : ℂ) * exp ((k * x : ℝ) * I))) = D ^ 2 / 12 ∧
    √(D ^ 2 / 12) = D / √12 := by
  have hd : ∀ x : ℝ, normSq (((1 / √D : ℝ) : ℂ) * exp ((k * x : ℝ) * I)) = 1 / D := fun x => by
    rw [normSq_mul, normSq_eq_norm_sq (exp _), norm_exp_ofReal_mul_I, normSq_ofReal]
    have := Real.mul_self_sqrt hD.le
    have hs := (Real.sqrt_pos.mpr hD).ne'
    rw [div_mul_div_comm, this]; norm_num
  refine ⟨fun x => by simp, ?_, ?_, ?_⟩
  · simp_rw [hd]
    rw [intervalIntegral.integral_mul_const, integral_id]; field_simp; ring
  · simp_rw [hd]
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_right (fun x => x ^ 2), integral_pow]
    push_cast; field_simp; ring
  · rw [Real.sqrt_div (sq_nonneg D), Real.sqrt_sq hD.le]

end PhyslibQuantumMechanics.Uncertainty
