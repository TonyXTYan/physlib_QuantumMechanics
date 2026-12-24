/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Scattering from a step, a slab and a barrier

## Overview

A wave `e^{ikx} + r e^{-ikx}` arrives from the left. Matching the value and the slope at each edge
gives linear equations for the amplitudes. The wave number in the second region is `qk`, where `q`
is real above the potential and imaginary, `q = iη`, below it.

## Key results

* `step_matching_iff`, `slab_matching_iff` : value and slope are continuous at the edges exactly
  when the amplitudes obey the matching equations.
* `step_iff`, `step_flux` : `r = (1-q)/(1+q)`, `t = 2/(1+q)`, and `|r|² + q|t|² = 1`.
* `step_total_reflection` : below the top of a step `|r| = 1`, and the wave behind it carries no
  current.
* `slab_amplitude` : `1/t = cos θ - (i/2)(q + 1/q) sin θ` with `θ = qkd`, for complex `q`.
* `slab_flux`, `slab_transmission` : `R + T = 1` and `1/T = 1 + (q - 1/q)² sin²θ/4` for real `q`.
* `slab_transparent`, `slab_transmission_ge` : `T = 1` when `θ = nπ`, and never less than
  `1/(1 + (q - 1/q)²/4)`.
* `barrier_below`, `barrier_top`, `barrier_above` : the transmission of a barrier with `y = E/V₀`
  and strength `γ = √(2mV₀) d/ħ`.
* `barrier_continuous_below`, `barrier_continuous_above` : both formulas tend to the value at the
  top.
* `barrier_thick` : `T / (16 y(1-y) e^{-2x}) → 1` for `x = κd → ∞`.

## Hypotheses

Steady waves of one energy, incident from the left. The amplitudes are fixed by the matching
equations, which is where the potential enters.
-/

namespace PhyslibQuantumMechanics.Scattering

open Complex Filter
open scoped ComplexConjugate Topology

/-! ## A. The step -/

/-- The wave `A e^{iKx} + B e^{-iKx}`. -/
noncomputable def wave (A B K : ℂ) (x : ℝ) : ℂ := A * exp (I * K * x) + B * exp (-(I * K) * x)

/-- The slope of `wave`. -/
noncomputable def slope (A B K : ℂ) (x : ℝ) : ℂ :=
  I * K * (A * exp (I * K * x) - B * exp (-(I * K) * x))

lemma hasDerivAt_wave (A B K : ℂ) (x : ℝ) : HasDerivAt (wave A B K) (slope A B K x) x := by
  have h : ∀ c : ℂ, HasDerivAt (fun y : ℝ => exp (c * y)) (c * exp (c * x)) x := fun c => by
    have h1 : HasDerivAt (fun z : ℂ => exp (c * z)) (exp (c * x) * c) (x : ℂ) := by
      simpa using ((hasDerivAt_id (x : ℂ)).const_mul c).cexp
    simpa [mul_comm] using h1.comp_ofReal
  refine (((h (I * K)).const_mul A).add ((h (-(I * K))).const_mul B)).congr_deriv ?_
  rw [slope]; ring

/-- The matching equations at a step. -/
def StepMatching (q r t : ℂ) : Prop := 1 + r = t ∧ 1 - r = q * t

/-- **Matching at a step.** The waves `e^{ikx} + r e^{-ikx}` for `x < 0` and `t e^{iqkx}` for
`x > 0` have the same value and slope at `0` exactly when `StepMatching` holds. -/
theorem step_matching_iff {k : ℂ} (hk : k ≠ 0) (q r t : ℂ) :
    (wave 1 r k 0 = wave t 0 (q * k) 0 ∧ slope 1 r k 0 = slope t 0 (q * k) 0) ↔
      StepMatching q r t := by
  have h : I * k ≠ 0 := mul_ne_zero I_ne_zero hk
  simp only [wave, slope, StepMatching, ofReal_zero, mul_zero, exp_zero, mul_one, sub_zero,
    add_zero]
  refine and_congr Iff.rfl ⟨fun h1 => mul_left_cancel₀ h ?_, fun h1 => ?_⟩
  · linear_combination h1
  · rw [h1]; ring

/-- **The amplitudes of a step**: `r = (1-q)/(1+q)` and `t = 2/(1+q)`. -/
theorem step_iff {q : ℂ} (hq : 1 + q ≠ 0) (r t : ℂ) :
    StepMatching q r t ↔ r = (1 - q) / (1 + q) ∧ t = 2 / (1 + q) := by
  constructor
  · rintro ⟨h1, h2⟩
    have ht : t = 2 / (1 + q) := by rw [eq_div_iff hq]; linear_combination -h1 - h2
    refine ⟨?_, ht⟩
    rw [eq_div_iff hq]; rw [eq_div_iff hq] at ht
    linear_combination (1 + q) * h1 + ht
  · rintro ⟨rfl, rfl⟩
    constructor <;> field_simp <;> ring

/-- **Flux at a step.** For real `q` with `1 + q ≠ 0`, `|r|² + q|t|² = 1`. The factor `q` is the
ratio of the speeds. -/
theorem step_flux {q : ℝ} (hq : 1 + q ≠ 0) {r t : ℂ} (h : StepMatching q r t) :
    normSq r + q * normSq t = 1 := by
  have hq' : (1 : ℂ) + q ≠ 0 := by exact_mod_cast hq
  obtain ⟨hr, ht⟩ := (step_iff hq' r t).mp h
  have er : r = (((1 - q) / (1 + q) : ℝ) : ℂ) := by rw [hr]; push_cast; rfl
  have et : t = ((2 / (1 + q) : ℝ) : ℂ) := by rw [ht]; push_cast; rfl
  rw [er, et, normSq_ofReal, normSq_ofReal]
  field_simp; ring

/-- **Below the top of a step** (`q = iη`) everything is reflected, `|r| = 1`. -/
theorem step_total_reflection {η : ℝ} {r t : ℂ} (h : StepMatching (I * η) r t) : ‖r‖ = 1 := by
  have hne : (1 : ℂ) + I * η ≠ 0 := fun h0 => by simpa using congrArg re h0
  obtain ⟨hr, -⟩ := (step_iff hne r t).mp h
  have h1 : (1 : ℂ) - I * η = conj (1 + I * η) := by simp [sub_eq_add_neg]
  rw [hr, h1, norm_div, RCLike.norm_conj, div_self (norm_ne_zero_iff.mpr hne)]

/-- The wave `t e^{-ηkx}` behind the step carries no current: `Im(ψ* ψ') = 0`. -/
theorem step_no_current (t : ℂ) (η k x : ℝ) :
    (conj (wave t 0 (I * η * k) x) * slope t 0 (I * η * k) x).im = 0 := by
  have h1 : exp (I * (I * η * k) * x) = ((Real.exp (-(η * k * x)) : ℝ) : ℂ) := by
    rw [ofReal_exp]; congr 1; push_cast; linear_combination ((η : ℂ) * k * x) * I_sq
  have h2 : conj (wave t 0 (I * η * k) x) * slope t 0 (I * η * k) x =
      ((-(η * k) * Real.exp (-(η * k * x)) ^ 2 * normSq t : ℝ) : ℂ) := by
    simp only [wave, slope, h1, zero_mul, add_zero, sub_zero, map_mul, conj_ofReal]
    have h3 : conj t * t = (normSq t : ℂ) := by rw [mul_comm, mul_conj]
    generalize Real.exp (-(η * k * x)) = e
    push_cast
    linear_combination ((e : ℂ) ^ 2 * (I * (I * η * k))) * h3 +
      ((η : ℂ) * k * (e : ℂ) ^ 2 * (normSq t : ℂ)) * I_sq
  rw [h2, ofReal_im]

/-! ## B. The slab -/

/-- The matching equations of a slab with inner amplitudes `A`, `B` and phase `θ = qkd`. The wave
behind the slab is `t e^{ik(x-d)}`. -/
def SlabMatching (q θ r A B t : ℂ) : Prop :=
  1 + r = A + B ∧ 1 - r = q * (A - B) ∧ A * exp (I * θ) + B * exp (-(I * θ)) = t ∧
    q * (A * exp (I * θ) - B * exp (-(I * θ))) = t

/-- **Matching at a slab** `0 ≤ x ≤ d`: value and slope are continuous at both edges exactly when
`SlabMatching` holds with `θ = qkd`. -/
theorem slab_matching_iff {k : ℂ} (hk : k ≠ 0) (q r A B t : ℂ) (d : ℝ) :
    ((wave 1 r k 0 = wave A B (q * k) 0 ∧ slope 1 r k 0 = slope A B (q * k) 0) ∧
      (wave A B (q * k) d = wave t 0 k 0 ∧ slope A B (q * k) d = slope t 0 k 0)) ↔
      SlabMatching q (q * k * d) r A B t := by
  have h : I * k ≠ 0 := mul_ne_zero I_ne_zero hk
  have e1 : I * (q * k) * (d : ℂ) = I * (q * k * d) := by ring
  have e2 : -(I * (q * k)) * (d : ℂ) = -(I * (q * k * d)) := by ring
  simp only [wave, slope, SlabMatching, ofReal_zero, mul_zero, exp_zero, mul_one, sub_zero,
    add_zero, e1, e2]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, mul_left_cancel₀ h (by linear_combination h2), h3,
      mul_left_cancel₀ h (by linear_combination h4)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, by linear_combination (I * k) * h2⟩, h3, by linear_combination (I * k) * h4⟩

/-- **Transmission amplitude of a slab.** `t (cos θ - (i/2)(q + 1/q) sin θ) = 1`, for any complex
`q ≠ 0`. -/
theorem slab_amplitude {q : ℂ} (hq : q ≠ 0) {θ r A B t : ℂ} (h : SlabMatching q θ r A B t) :
    t * (cos θ - I / 2 * (q + 1 / q) * sin θ) = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hu : exp (I * θ) * exp (-(I * θ)) = 1 := by rw [← exp_add]; simp
  have hA : 2 * q * A = t * (q + 1) * exp (-(I * θ)) := by
    linear_combination (-2 * q * A) * hu + (q * exp (-(I * θ))) * h3 + exp (-(I * θ)) * h4
  have hB : 2 * q * B = t * (q - 1) * exp (I * θ) := by
    linear_combination (-2 * q * B) * hu + (q * exp (I * θ)) * h3 - exp (I * θ) * h4
  have h5 : 2 * (2 * q) = (1 + q) * (t * (q + 1) * exp (-(I * θ))) +
      (1 - q) * (t * (q - 1) * exp (I * θ)) := by
    linear_combination (2 * q) * h1 + (2 * q) * h2 + (1 + q) * hA + (1 - q) * hB
  have hc : cos θ = (exp (I * θ) + exp (-(I * θ))) / 2 := by
    rw [cos]; congr 2 <;> ring_nf
  have hs : I * sin θ = (exp (I * θ) - exp (-(I * θ))) / 2 := by
    rw [sin, show θ * I = I * θ by ring, show -θ * I = -(I * θ) by ring]
    linear_combination (exp (-(I * θ)) - exp (I * θ)) / 2 * I_sq
  have h6 : t * (cos θ - I / 2 * (q + 1 / q) * sin θ) * (4 * q) = 4 * q := by
    have e : t * (cos θ - I / 2 * (q + 1 / q) * sin θ) * (4 * q) =
        t * (4 * q * cos θ - 2 * (q ^ 2 + 1) * (I * sin θ)) := by field_simp; ring
    rw [e, hc, hs]; linear_combination -h5
  have h7 : (4 : ℂ) * q ≠ 0 := mul_ne_zero (by norm_num) hq
  exact mul_right_cancel₀ h7 (by rw [h6, one_mul])

/-- The size of the slab denominator for real `q`, `θ`. -/
lemma normSq_slab {q : ℝ} (hq : q ≠ 0) (θ : ℝ) :
    normSq (cos θ - I / 2 * (q + 1 / q) * sin θ) =
      1 + (q - 1 / q) ^ 2 * Real.sin θ ^ 2 / 4 := by
  have e : (cos θ - I / 2 * (q + 1 / q) * sin θ : ℂ) =
      (Real.cos θ : ℂ) - ((((q + 1 / q) / 2 * Real.sin θ) : ℝ) : ℂ) * I := by push_cast; ring
  rw [e, normSq_apply]
  simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  have h := Real.cos_sq_add_sin_sq θ
  have h2 : (q + 1 / q) ^ 2 = (q - 1 / q) ^ 2 + 4 := by field_simp; ring
  linear_combination h + Real.sin θ ^ 2 / 4 * h2

/-- **Transmission of a slab**, `1/T = 1 + (q - 1/q)² sin²θ/4`. -/
theorem slab_transmission {q θ : ℝ} (hq : q ≠ 0) {r A B t : ℂ} (h : SlabMatching q θ r A B t) :
    normSq t = 1 / (1 + (q - 1 / q) ^ 2 * Real.sin θ ^ 2 / 4) := by
  have h1 := congrArg normSq (slab_amplitude (by exact_mod_cast hq) h)
  rw [normSq_mul, normSq_slab hq, normSq_one] at h1
  exact eq_one_div_of_mul_eq_one_left h1

/-- **Flux through a slab**: `R + T = 1` for real `q`, `θ`. -/
theorem slab_flux {q θ : ℝ} (hq : q ≠ 0) {r A B t : ℂ} (h : SlabMatching q θ r A B t) :
    normSq r + normSq t = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hn : ∀ s : ℝ, normSq (exp (s * I)) = 1 := fun s => by
    rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
  -- the flux `Re((a+b)* (a-b)) = |a|² - |b|²` is the same at both edges
  have e1 : normSq (1 : ℂ) - normSq r = q * (normSq A - normSq B) := by
    have h5 : ((1 + r) * conj (1 - r)).re = ((A + B) * conj (q * (A - B))).re := by rw [h1, h2]
    simp only [map_sub, map_one, map_mul, conj_ofReal] at h5
    simp only [normSq_apply]
    simp at h5 ⊢
    linear_combination h5
  have a1 : exp (I * θ) = exp ((θ : ℝ) * I) := by rw [mul_comm]
  have a2 : exp (-(I * θ)) = exp ((-θ : ℝ) * I) := by congr 1; push_cast; ring
  have nA : normSq (A * exp (I * θ)) = normSq A := by rw [normSq_mul, a1, hn, mul_one]
  have nB : normSq (B * exp (-(I * θ))) = normSq B := by rw [normSq_mul, a2, hn, mul_one]
  have e2 : normSq t = q * (normSq A - normSq B) := by
    have h5 : (t * conj t).re = ((A * exp (I * θ) + B * exp (-(I * θ))) *
        conj (q * (A * exp (I * θ) - B * exp (-(I * θ))))).re := by rw [h3, h4]
    rw [mul_conj, ofReal_re] at h5
    rw [h5, ← nA, ← nB]
    generalize A * exp (I * θ) = u
    generalize B * exp (-(I * θ)) = v
    simp [normSq_apply]; ring
  rw [e2, ← e1, normSq_one]; ring

/-- **A transparent slab.** `T = 1` when `θ = nπ`, a whole number of half waves inside. -/
theorem slab_transparent {q : ℝ} (hq : q ≠ 0) (n : ℤ) {r A B t : ℂ}
    (h : SlabMatching q ((n * Real.pi : ℝ) : ℂ) r A B t) : normSq t = 1 := by
  rw [slab_transmission hq h, Real.sin_int_mul_pi]; norm_num

/-- **The worst case** is `T = 1/(1 + (q - 1/q)²/4)`. -/
theorem slab_transmission_ge {q θ : ℝ} (hq : q ≠ 0) {r A B t : ℂ}
    (h : SlabMatching q θ r A B t) : 1 / (1 + (q - 1 / q) ^ 2 / 4) ≤ normSq t := by
  rw [slab_transmission hq h]
  have h1 := Real.sin_sq_le_one θ
  have h2 := sq_nonneg (q - 1 / q)
  apply one_div_le_one_div_of_le
  · nlinarith [sq_nonneg (Real.sin θ), mul_nonneg h2 (sq_nonneg (Real.sin θ))]
  · nlinarith

/-- The worst case is reached at an odd number of quarter waves. -/
theorem slab_transmission_quarter {q : ℝ} (hq : q ≠ 0) {r A B t : ℂ}
    (h : SlabMatching q ((Real.pi / 2 : ℝ) : ℂ) r A B t) :
    normSq t = 1 / (1 + (q - 1 / q) ^ 2 / 4) := by
  rw [slab_transmission hq h, Real.sin_pi_div_two]; norm_num

/-! ## C. The barrier -/

/-- **Below the top.** With `q = iη` and `x = κd`, `1/T = 1 + (η + 1/η)² sinh² x/4`. -/
theorem slab_tunnelling {η x : ℝ} (hη : η ≠ 0) {r A B t : ℂ}
    (h : SlabMatching (I * η) (I * x) r A B t) :
    normSq t = 1 / (1 + (η + 1 / η) ^ 2 * Real.sinh x ^ 2 / 4) := by
  have hη' : (η : ℂ) ≠ 0 := by exact_mod_cast hη
  have h1 := congrArg normSq (slab_amplitude (mul_ne_zero I_ne_zero hη') h)
  have e : cos (I * x) - I / 2 * (I * η + 1 / (I * η)) * sin (I * x) =
      (Real.cosh x : ℂ) + (((η - 1 / η) / 2 * Real.sinh x : ℝ) : ℂ) * I := by
    rw [mul_comm I (x : ℂ), cos_mul_I, sin_mul_I]
    push_cast
    have : 1 / (I * (η : ℂ)) = -I / η := by field_simp; rw [I_sq]; ring
    rw [this]
    field_simp
    linear_combination (-(η : ℂ) ^ 2 * sinh x * I + sinh x * I) * I_sq
  have h2 : normSq (cos (I * x) - I / 2 * (I * η + 1 / (I * η)) * sin (I * x)) =
      1 + (η + 1 / η) ^ 2 * Real.sinh x ^ 2 / 4 := by
    rw [e, normSq_apply]
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    have h3 := Real.cosh_sq x
    have h4 : (η + 1 / η) ^ 2 = (η - 1 / η) ^ 2 + 4 := by field_simp; ring
    linear_combination h3 - Real.sinh x ^ 2 / 4 * h4
  rw [normSq_mul, h2, normSq_one] at h1
  exact eq_one_div_of_mul_eq_one_left h1

/-- **A barrier below the top.** With `y = E/V₀` between 0 and 1, `η² = (1-y)/y` and
`κd = γ√(1-y)`: `1/T = 1 + sinh²(γ√(1-y))/(4y(1-y))`. -/
theorem barrier_below {y γ : ℝ} (h0 : 0 < y) (h1 : y < 1) {r A B t : ℂ}
    (h : SlabMatching (I * √((1 - y) / y)) (I * (γ * √(1 - y) : ℝ)) r A B t) :
    normSq t = 1 / (1 + Real.sinh (γ * √(1 - y)) ^ 2 / (4 * y * (1 - y))) := by
  have hy : 0 < (1 - y) / y := div_pos (by linarith) h0
  have hs := Real.sqrt_pos.mpr hy
  have hs2 : √((1 - y) / y) ^ 2 = (1 - y) / y := Real.sq_sqrt hy.le
  have h2 : (√((1 - y) / y) + 1 / √((1 - y) / y)) ^ 2 = 1 / (y * (1 - y)) := by
    have : (√((1 - y) / y) + 1 / √((1 - y) / y)) ^ 2 =
        √((1 - y) / y) ^ 2 + 2 + 1 / √((1 - y) / y) ^ 2 := by field_simp; ring
    rw [this, hs2]
    have : 1 - y ≠ 0 := by linarith
    field_simp; ring
  rw [slab_tunnelling hs.ne' h, h2]
  congr 2
  have : 1 - y ≠ 0 := by linarith
  field_simp

/-- **A barrier above the top.** With `y = E/V₀ > 1`, `q² = (y-1)/y` and `θ = γ√(y-1)`:
`1/T = 1 + sin²(γ√(y-1))/(4y(y-1))`. -/
theorem barrier_above {y γ : ℝ} (h1 : 1 < y) {r A B t : ℂ}
    (h : SlabMatching (√((y - 1) / y) : ℝ) ((γ * √(y - 1) : ℝ) : ℂ) r A B t) :
    normSq t = 1 / (1 + Real.sin (γ * √(y - 1)) ^ 2 / (4 * y * (y - 1))) := by
  have h0 : 0 < y := by linarith
  have hy : 0 < (y - 1) / y := div_pos (by linarith) h0
  have hs := Real.sqrt_pos.mpr hy
  have hs2 : √((y - 1) / y) ^ 2 = (y - 1) / y := Real.sq_sqrt hy.le
  have h2 : (√((y - 1) / y) - 1 / √((y - 1) / y)) ^ 2 = 1 / (y * (y - 1)) := by
    have : (√((y - 1) / y) - 1 / √((y - 1) / y)) ^ 2 =
        √((y - 1) / y) ^ 2 - 2 + 1 / √((y - 1) / y) ^ 2 := by field_simp; ring
    rw [this, hs2]
    have : y - 1 ≠ 0 := by linarith
    field_simp; ring
  rw [slab_transmission hs.ne' h, h2]
  congr 2
  have : y - 1 ≠ 0 := by linarith
  field_simp

/-- **At the top** the wave inside is the straight line `A + Bx`. Matching value and slope at `0`
and `d` gives `1/T = 1 + (kd)²/4`, and `kd = γ` when `E = V₀`. -/
theorem barrier_top {k d : ℝ} (hk : k ≠ 0) {r A B t : ℂ} (h1 : 1 + r = A)
    (h2 : I * k * (1 - r) = B) (h3 : A + B * d = t) (h4 : B = I * k * t) :
    normSq t = 1 / (1 + (k * d) ^ 2 / 4) := by
  have hk' : I * (k : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hk)
  have h5 : 1 - r = t := mul_left_cancel₀ hk' (h2.trans h4)
  have h6 : t * (1 - ((k * d / 2 : ℝ) : ℂ) * I) = 1 := by
    push_cast; linear_combination -h3 / 2 - h1 / 2 - h5 / 2 + (d : ℂ) / 2 * h4
  have h7 := congrArg normSq h6
  rw [normSq_mul, normSq_one] at h7
  have h8 : normSq (1 - ((k * d / 2 : ℝ) : ℂ) * I) = 1 + (k * d) ^ 2 / 4 := by
    rw [normSq_apply]
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, one_re, one_im]
    ring
  rw [h8] at h7
  exact eq_one_div_of_mul_eq_one_left h7

lemma tendsto_div_self_of_hasDerivAt {f : ℝ → ℝ} (h0 : f 0 = 0) (hf : HasDerivAt f 1 0) (γ : ℝ) :
    Tendsto (fun s => f (γ * s) / s) (𝓝[≠] 0) (𝓝 γ) := by
  have h1 : HasDerivAt (fun s => γ * s) γ 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul γ
  have h2 : HasDerivAt (fun s => f (γ * s)) γ 0 := by
    have hf' : HasDerivAt f 1 (γ * 0) := by simpa using hf
    simpa [Function.comp_def] using HasDerivAt.comp (h₂ := f) 0 hf' h1
  have h3 := h2.tendsto_slope_zero
  simpa [h0, div_eq_inv_mul] using h3

lemma tendsto_sqrt_below : Tendsto (fun y : ℝ => √(1 - y)) (𝓝[<] 1) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have : Continuous fun y : ℝ => √(1 - y) := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (Real.sqrt_pos.mpr (sub_pos.mpr hy)).ne'

lemma tendsto_sqrt_above : Tendsto (fun y : ℝ => √(y - 1)) (𝓝[>] 1) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have : Continuous fun y : ℝ => √(y - 1) := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (Real.sqrt_pos.mpr (sub_pos.mpr hy)).ne'

/-- **Continuity at the top, from below**: the tunnelling formula tends to `1 + γ²/4`. -/
theorem barrier_continuous_below (γ : ℝ) :
    Tendsto (fun y : ℝ => 1 + Real.sinh (γ * √(1 - y)) ^ 2 / (4 * y * (1 - y))) (𝓝[<] 1)
      (𝓝 (1 + γ ^ 2 / 4)) := by
  have h1 := (tendsto_div_self_of_hasDerivAt Real.sinh_zero
    (by simpa using Real.hasDerivAt_sinh 0) γ).comp tendsto_sqrt_below
  have h2 : Tendsto (fun y : ℝ => 4 * y) (𝓝[<] 1) (𝓝 4) := by
    have : Continuous fun y : ℝ => 4 * y := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  have h3 := ((h1.pow 2).div h2 (by norm_num)).const_add 1
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : 0 < 1 - y := sub_pos.mpr hy
  simp only [Function.comp_apply, Pi.div_apply]
  rw [div_pow, Real.sq_sqrt hy'.le, div_div]; congr 2; ring

/-- **Continuity at the top, from above.** -/
theorem barrier_continuous_above (γ : ℝ) :
    Tendsto (fun y : ℝ => 1 + Real.sin (γ * √(y - 1)) ^ 2 / (4 * y * (y - 1))) (𝓝[>] 1)
      (𝓝 (1 + γ ^ 2 / 4)) := by
  have h1 := (tendsto_div_self_of_hasDerivAt Real.sin_zero
    (by simpa using Real.hasDerivAt_sin 0) γ).comp tendsto_sqrt_above
  have h2 : Tendsto (fun y : ℝ => 4 * y) (𝓝[>] 1) (𝓝 4) := by
    have : Continuous fun y : ℝ => 4 * y := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  have h3 := ((h1.pow 2).div h2 (by norm_num)).const_add 1
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : 0 < y - 1 := sub_pos.mpr hy
  simp only [Function.comp_apply, Pi.div_apply]
  rw [div_pow, Real.sq_sqrt hy'.le, div_div]; congr 2; ring

/-- **A thick barrier**: `T ≈ 16 y(1-y) e^{-2κd}`. With `x = κd`, the ratio of the exact `T` to this
value tends to one as `x → ∞`. -/
theorem barrier_thick {y : ℝ} (h0 : 0 < y) (h1 : y < 1) :
    Tendsto (fun x : ℝ => 1 / (1 + Real.sinh x ^ 2 / (4 * y * (1 - y))) /
      (16 * y * (1 - y) * Real.exp (-2 * x))) atTop (𝓝 1) := by
  have hy : 0 < 1 - y := by linarith
  have he : Tendsto (fun x : ℝ => Real.exp (-2 * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have h2 : Tendsto (fun x : ℝ => 1 / (16 * y * (1 - y) * Real.exp (-2 * x) +
      (1 - Real.exp (-2 * x)) ^ 2)) atTop (𝓝 1) := by
    have h3 := ((he.const_mul (16 * y * (1 - y))).add ((he.const_sub 1).pow 2))
    simp only [mul_zero, sub_zero, one_pow, zero_add] at h3
    simpa using h3.inv₀ one_ne_zero
  refine h2.congr fun x => ?_
  have hx : Real.sinh x ^ 2 * (4 * Real.exp (-2 * x)) = (1 - Real.exp (-2 * x)) ^ 2 := by
    have a1 : Real.exp (-2 * x) = Real.exp (-x) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    have a2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    rw [Real.sinh_eq, a1]
    linear_combination (Real.exp x * Real.exp (-x) + 1 - 2 * Real.exp (-x) ^ 2) * a2
  have hpos := Real.exp_pos (-2 * x)
  rw [div_div, ← hx]
  congr 1
  field_simp
  ring

end PhyslibQuantumMechanics.Scattering
