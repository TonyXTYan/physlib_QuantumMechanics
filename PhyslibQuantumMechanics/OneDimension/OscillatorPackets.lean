/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Fourier.Inversion
import PhyslibQuantumMechanics.OneDimension.OscillatorLevels
import PhyslibQuantumMechanics.OneDimension.Uncertainty

/-!
# Harmonic oscillator: no other levels, moving packets, sudden changes

## Overview

The oscillator `Q`, its levels `ψₙ` and its length `ξ = √(ħ/mω)` are Physlib's.

## Key results

* `eq_zero_of_orthogonal` : a continuous square-integrable wave orthogonal to every level is zero.
  This uses Physlib's Fourier argument, with Fourier inversion for continuous functions in the last
  step, so no form of Plancherel's theorem is assumed.
* `integral_normSq_lower`, `energy_ge_half` : `∫ |af|² = ⟨H⟩/ħω - 1/2`, so `⟨H⟩ ≥ ħω/2`.
* `energies_are_levels`, `level_unique` : a wave with square-integrable slope that solves the
  stationary equation has `E = Eₙ` for some `n`, and is a multiple of `ψₙ`.
* `energies_with_wall` : an odd solution, the continuation of a wave behind a wall at `x = 0`, has
  `E = (2k + 3/2)ħω`.
* `lower_displaced`, `overlap_displaced` : the ground state moved by `d` is an eigenstate of `a` with
  `α = d/(√2 ξ)`, and its amplitudes are `e^{-α²/2} αⁿ/√n!`.
* `swinging_packet` : it solves the equation of motion as a packet of fixed width at `d cos ωt`.
* `poisson_mean`, `poisson_variance`, `mean_energy_displaced`, `energy_spread_displaced` : mean number `n̄ = α²`, energy
  `(n̄ + 1/2)ħω`, spread `√n̄ ħω`.
* `sudden_overlap` : ground states of widths `a` and `b`, moved by `d`, overlap with probability
  `(2ab/(a²+b²)) e^{-d²/(a²+b²)}`.
* `width_after_jump` : `⟨x²⟩` after a sudden change of frequency.
* `ncard_shell`, `ncard_plane` : `(N+1)(N+2)/2` states with `N` quanta in space, `N+1` in a plane.
-/

namespace PhyslibQuantumMechanics.Oscillator

open MeasureTheory QuantumMechanics.OneDimension Constants Filter Polynomial
open QuantumMechanics.OneDimension.HilbertSpace
open scoped ComplexConjugate Nat Topology FourierTransform

variable (Q : HarmonicOscillator)

/-! ## A. No other levels -/

/-- **Completeness for continuous waves.** A continuous square-integrable wave that is orthogonal to
every level is zero. -/
theorem eq_zero_of_orthogonal {f : ℝ → ℂ} (cf : Continuous f) (hf : MemHS f)
    (ho : ∀ n, ∫ x, Q.eigenfunction n x * f x = 0) : f = 0 := by
  have ho' : ∀ n : ℕ, inner ℂ (QuantumMechanics.OneDimension.HilbertSpace.mk (Q.eigenfunction_memHS n))
      (QuantumMechanics.OneDimension.HilbertSpace.mk hf) =
      0 := fun n => by
    rw [HilbertSpace.inner_mk_mk]
    simpa only [HarmonicOscillator.eigenfunction_conj] using ho n
  have h1 := Q.fourierIntegral_zero_of_mem_orthogonal f hf ho'
  set g : ℝ → ℂ := fun x => f x * (Real.exp (-x ^ 2 / (2 * Q.ξ ^ 2)) : ℝ) with hg
  have cg : Continuous g := by fun_prop
  have hξ := Q.ξ_pos
  have ig : Integrable g := by
    have h2 := HilbertSpace.mul_gaussian_mem_Lp_one f hf (1 / (2 * Q.ξ ^ 2)) 0 (by positivity)
    have h3 : (fun x => f x * (Real.exp (-(1 / (2 * Q.ξ ^ 2)) * (x - 0) ^ 2) : ℝ)) = g := by
      funext x; simp only [hg]; congr 3; ring
    rw [h3] at h2
    exact memLp_one_iff_integrable.mp h2
  have h4 : 𝓕 g = 0 := h1
  have h5 := cg.fourierInv_fourier_eq ig (by rw [h4]; exact integrable_zero _ _ _)
  rw [h4] at h5
  have h6 : g = 0 := by
    rw [← h5]; funext x; simp [Real.fourierInv_eq]
  funext x
  have h7 := congrFun h6 x
  simp only [hg, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero, (Real.exp_pos _).ne',
    or_false] at h7
  simpa using h7

/-- `Eₙ ∫ ψₙ f = E ∫ ψₙ f` for a solution `f` with energy `E`: the levels and any other solution
with square-integrable `f` and `f'` are orthogonal unless the energies agree. -/
lemma orthogonal_of_energy_ne {f f' f'' : ℝ → ℂ} {E : ℝ} (d1 : ∀ x, HasDerivAt f (f' x) x)
    (d2 : ∀ x, HasDerivAt f' (f'' x) x) (hf : MemHS f) (hf' : MemHS f')
    (he : ∀ x : ℝ, -(ℏ : ℂ) ^ 2 / (2 * Q.m) * f'' x + 1 / 2 * Q.m * Q.ω ^ 2 * x ^ 2 * f x =
      E * f x) {n : ℕ} (hE : E ≠ Q.eigenValue n) : ∫ x, Q.eigenfunction n x * f x = 0 := by
  have hm : (Q.m : ℂ) ≠ 0 := by exact_mod_cast Q.m_ne_zero
  have hh : (ℏ : ℂ) ≠ 0 := by exact_mod_cast ℏ_ne_zero
  have e1 : ∀ x, HasDerivAt (Q.eigenfunction n) (deriv (Q.eigenfunction n) x) x := fun x =>
    (Q.eigenfunction_differentiableAt x n).hasDerivAt
  have e2 : ∀ x, HasDerivAt (deriv (Q.eigenfunction n)) (deriv (deriv (Q.eigenfunction n)) x) x := by
    intro x
    have h : deriv (Q.eigenfunction n) = fun x => ((1 / Q.ξ : ℝ) : ℂ) *
        ((√(n / 2) : ℝ) * Q.eigenfunction (n - 1) x -
          (√((n + 1) / 2) : ℝ) * Q.eigenfunction (n + 1) x) :=
      funext fun x => (hasDerivAt_eigenfunction Q n x).deriv
    rw [h]
    exact (((((Q.eigenfunction_differentiableAt x (n - 1)).const_mul _).sub
      ((Q.eigenfunction_differentiableAt x (n + 1)).const_mul _)).const_mul _)).hasDerivAt
  have h1 : ∀ x, HasDerivAt (fun x => deriv (Q.eigenfunction n) x * f x - Q.eigenfunction n x * f' x)
      ((2 * Q.m / ℏ ^ 2 * (E - Q.eigenValue n) : ℝ) * (Q.eigenfunction n x * f x)) x := fun x => by
    refine (((e2 x).mul (d1 x)).sub ((e1 x).mul (d2 x))).congr_deriv ?_
    have h2 := Q.schrodingerOperator_eigenfunction n x
    rw [HarmonicOscillator.schrodingerOperator] at h2
    have h3 := he x
    push_cast
    field_simp at h2 h3 ⊢
    linear_combination (-(f x)) * h2 + Q.eigenfunction n x * h3
  have ia : ∀ k, Integrable fun x => Q.eigenfunction k x * f x := fun k =>
    Q.mul_eigenfunction_integrable f hf
  have ib : Integrable fun x => Q.eigenfunction n x * f' x := Q.mul_eigenfunction_integrable f' hf'
  have ic : Integrable fun x => deriv (Q.eigenfunction n) x * f x - Q.eigenfunction n x * f' x := by
    have h : (fun x => deriv (Q.eigenfunction n) x * f x - Q.eigenfunction n x * f' x) = fun x =>
        (((1 / Q.ξ : ℝ) : ℂ) * (√(n / 2) : ℝ)) * (Q.eigenfunction (n - 1) x * f x) -
          (((1 / Q.ξ : ℝ) : ℂ) * (√((n + 1) / 2) : ℝ)) * (Q.eigenfunction (n + 1) x * f x) -
            Q.eigenfunction n x * f' x := by
      funext x; rw [(hasDerivAt_eigenfunction Q n x).deriv]; ring
    rw [h]
    exact (((ia (n - 1)).const_mul _).sub ((ia (n + 1)).const_mul _)).sub ib
  have h2 := integral_eq_zero_of_hasDerivAt_of_integrable h1 ((ia n).const_mul _) ic
  rw [integral_const_mul] at h2
  refine (mul_eq_zero.mp h2).resolve_left ?_
  have : 2 * Q.m / (ℏ : ℝ) ^ 2 * (E - Q.eigenValue n) ≠ 0 := by
    have h3 := Q.m_pos
    have h4 := ℏ_pos
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr hE)
  exact_mod_cast this

/-- **No other energies.** A nonzero wave with square-integrable `f` and `f'` that solves
`-ħ²/(2m) f'' + mω²x²/2 f = E f` has `E = (n + 1/2)ħω` for some `n`. -/
theorem energies_are_levels {f f' f'' : ℝ → ℂ} {E : ℝ} (d1 : ∀ x, HasDerivAt f (f' x) x)
    (d2 : ∀ x, HasDerivAt f' (f'' x) x) (hf : MemHS f) (hf' : MemHS f') (h0 : f ≠ 0)
    (he : ∀ x : ℝ, -(ℏ : ℂ) ^ 2 / (2 * Q.m) * f'' x + 1 / 2 * Q.m * Q.ω ^ 2 * x ^ 2 * f x =
      E * f x) : ∃ n : ℕ, E = (n + 1 / 2) * ℏ * Q.ω := by
  by_contra hcon
  push Not at hcon
  refine h0 (eq_zero_of_orthogonal Q
    (continuous_iff_continuousAt.mpr fun x => (d1 x).continuousAt) hf fun n => ?_)
  exact orthogonal_of_energy_ne Q d1 d2 hf hf' he (hcon n)

/-- **Each level is single.** Such a wave with `E = Eₙ` is `c ψₙ`, `c = ∫ ψₙ f`. -/
theorem level_unique {f f' f'' : ℝ → ℂ} (d1 : ∀ x, HasDerivAt f (f' x) x)
    (d2 : ∀ x, HasDerivAt f' (f'' x) x) (hf : MemHS f) (hf' : MemHS f') {n : ℕ}
    (he : ∀ x : ℝ, -(ℏ : ℂ) ^ 2 / (2 * Q.m) * f'' x + 1 / 2 * Q.m * Q.ω ^ 2 * x ^ 2 * f x =
      Q.eigenValue n * f x) :
    f = fun x => (∫ y, Q.eigenfunction n y * f y) * Q.eigenfunction n x := by
  set c := ∫ y, Q.eigenfunction n y * f y with hc
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (d1 x).continuousAt
  have hg : MemHS (fun x => f x - c * Q.eigenfunction n x) :=
    MemLp.sub hf (MemLp.const_mul (Q.eigenfunction_memHS n) c)
  have h := eq_zero_of_orthogonal Q (f := fun x => f x - c * Q.eigenfunction n x)
    (cf.sub (continuous_const.mul (Q.eigenfunction_continuous n))) hg fun k => by
      have e : ∀ x, Q.eigenfunction k x * (f x - c * Q.eigenfunction n x) =
          Q.eigenfunction k x * f x - c * (Q.eigenfunction k x * Q.eigenfunction n x) :=
        fun x => by ring
      simp_rw [e]
      rw [integral_sub (Q.mul_eigenfunction_integrable f hf)
        ((integrable_eigenfunction_mul Q k n).const_mul c), integral_const_mul,
        integral_eigenfunction_mul]
      split_ifs with hk
      · rw [hk, ← hc]; ring
      · rw [orthogonal_of_energy_ne Q d1 d2 hf hf' he (n := k) ?_]
        · ring
        · intro hE
          rw [HarmonicOscillator.eigenValue, HarmonicOscillator.eigenValue] at hE
          have h1 := mul_right_cancel₀ Q.ω_ne_zero (hE)
          have h2 := mul_right_cancel₀ ℏ_ne_zero h1
          exact hk (by have : (n : ℝ) = k := by linarith
                       exact_mod_cast this.symm)
  funext x
  have h1 := congrFun h x
  simp only [Pi.zero_apply] at h1
  linear_combination h1

/-- **A spring with a wall at the centre.** A wave behind the wall vanishes at `x = 0` and continues
to an odd solution on the whole line. Odd solutions have `E = (2k + 3/2)ħω`. -/
theorem energies_with_wall {f f' f'' : ℝ → ℂ} {E : ℝ} (d1 : ∀ x, HasDerivAt f (f' x) x)
    (d2 : ∀ x, HasDerivAt f' (f'' x) x) (hf : MemHS f) (hf' : MemHS f') (h0 : f ≠ 0)
    (hodd : ∀ x, f (-x) = -f x)
    (he : ∀ x : ℝ, -(ℏ : ℂ) ^ 2 / (2 * Q.m) * f'' x + 1 / 2 * Q.m * Q.ω ^ 2 * x ^ 2 * f x =
      E * f x) : ∃ k : ℕ, E = (2 * k + 3 / 2) * ℏ * Q.ω := by
  obtain ⟨n, hn⟩ := energies_are_levels Q d1 d2 hf hf' h0 he
  have hE : E = Q.eigenValue n := by rw [hn, HarmonicOscillator.eigenValue]
  rw [hE] at he
  have h1 := level_unique Q d1 d2 hf hf' he
  set c := ∫ y, Q.eigenfunction n y * f y with hc
  rcases Nat.even_or_odd n with hev | ⟨k, hk⟩
  · exfalso
    refine h0 (funext fun x => ?_)
    have h2 := hodd x
    have hp : Q.eigenfunction n (-x) = Q.eigenfunction n x := by
      rw [eigenfunction_eq' Q n, eigenfunction_eq' Q n x, neg_div, physHermite_neg, hev.neg_one_pow,
        HarmonicOscillator.eigenfunction_zero]
      simp
    have h3 : f (-x) = f x := by
      rw [congrFun h1 (-x), congrFun h1 x]; simp only [hp]
    rw [h3] at h2
    have h4 : 2 * f x = 0 := by linear_combination h2
    simpa using h4
  · exact ⟨k, by rw [hn, hk]; push_cast; ring⟩

/-- The odd levels do vanish at the wall. -/
theorem eigenfunction_odd_zero (k : ℕ) : Q.eigenfunction (2 * k + 1) 0 = 0 := by
  have h := physHermite_neg (2 * k + 1) 0
  rw [neg_zero, Odd.neg_one_pow ⟨k, rfl⟩] at h
  have h2 : physHermite (2 * k + 1) (0 : ℝ) = 0 := by linarith
  rw [eigenfunction_eq' Q, zero_div, h2]; simp

/-- **Energy and the lowering operator.** For a normalised wave,
`∫ |a f|² = ⟨H⟩/(ħω) - 1/2` with `⟨H⟩ = (ħ²/2m) ∫ |f'|² + (mω²/2) ∫ x²|f|²`. -/
theorem integral_normSq_lower {f f' : ℝ → ℂ} (df : ∀ x, HasDerivAt f (f' x) x)
    (h : Uncertainty.Nice (fun x => x) (fun _ => 1) f f') (hn : ∫ x, Complex.normSq (f x) = 1) :
    ∫ x, Complex.normSq (lower Q f x) =
      ((ℏ : ℝ) ^ 2 / (2 * Q.m) * (∫ x, Complex.normSq (f' x)) +
        1 / 2 * Q.m * Q.ω ^ 2 * ∫ x, x ^ 2 * Complex.normSq (f x)) / (ℏ * Q.ω) - 1 / 2 := by
  have hξ := Q.ξ_ne_zero
  have hξ' : (Q.ξ : ℂ) ≠ 0 := by exact_mod_cast hξ
  have h1 := Uncertainty.integral_combination df (fun x => hasDerivAt_id' x) h 0 0 (1 / Q.ξ ^ 2)
  simp only [sub_zero, Complex.ofReal_zero, mul_zero, zero_mul, one_mul, hn] at h1
  have e : ∀ x, Complex.normSq (lower Q f x) =
      Q.ξ ^ 2 / 2 * Complex.normSq (((1 / Q.ξ ^ 2 : ℝ) : ℂ) * (x : ℂ) * f x + f' x) := fun x => by
    have e1 : lower Q f x =
        ((1 / √2 * Q.ξ : ℝ) : ℂ) * (((1 / Q.ξ ^ 2 : ℝ) : ℂ) * (x : ℂ) * f x + f' x) := by
      rw [lower, (df x).deriv]; push_cast; field_simp
    rw [e1, Complex.normSq_mul, Complex.normSq_ofReal]
    have h2 : 1 / √2 * (1 / √2) = (1 : ℝ) / 2 := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
    linear_combination (Q.ξ ^ 2 *
      Complex.normSq (((1 / Q.ξ ^ 2 : ℝ) : ℂ) * (x : ℂ) * f x + f' x)) * h2
  simp_rw [e]
  rw [integral_const_mul, h1]
  have hh : (ℏ : ℝ) = Q.m * Q.ω * Q.ξ ^ 2 := by
    rw [Q.ξ_sq]; have := Q.m_ne_zero; have := Q.ω_ne_zero; field_simp
  have hm := Q.m_ne_zero
  have hω := Q.ω_ne_zero
  rw [hh]; field_simp; ring

/-- **The lowest mean energy.** `⟨H⟩ ≥ ħω/2` for every normalised wave. -/
theorem energy_ge_half {f f' : ℝ → ℂ} (df : ∀ x, HasDerivAt f (f' x) x)
    (h : Uncertainty.Nice (fun x => x) (fun _ => 1) f f') (hn : ∫ x, Complex.normSq (f x) = 1) :
    (ℏ : ℝ) * Q.ω / 2 ≤ (ℏ : ℝ) ^ 2 / (2 * Q.m) * (∫ x, Complex.normSq (f' x)) +
      1 / 2 * Q.m * Q.ω ^ 2 * ∫ x, x ^ 2 * Complex.normSq (f x) := by
  have h1 := integral_normSq_lower Q df h hn
  have h2 : 0 ≤ ∫ x, Complex.normSq (lower Q f x) := integral_nonneg fun x => Complex.normSq_nonneg _
  have h3 : 0 < (ℏ : ℝ) * Q.ω := mul_pos ℏ_pos Q.ω_pos
  rw [h1, sub_nonneg, le_div_iff₀ h3] at h2
  linarith

/-! ## B. The displaced ground state -/

/-- `α = d/(√2 ξ)`. -/
noncomputable def alpha (d : ℝ) : ℝ := d / (√2 * Q.ξ)

/-- The ground state moved by `d`. -/
noncomputable def displaced (d x : ℝ) : ℂ := Q.eigenfunction 0 (x - d)

lemma hasDerivAt_displaced (d x : ℝ) :
    HasDerivAt (displaced Q d) (-((x - d) / Q.ξ ^ 2 : ℝ) * displaced Q d x) x := by
  have h := (hasDerivAt_ground Q (x - d)).scomp x ((hasDerivAt_id x).sub_const d)
  exact h.congr_deriv (by simp [displaced])

/-- **The displaced ground state is an eigenstate of `a`**, with eigenvalue `α = d/(√2 ξ)`. -/
theorem lower_displaced (d x : ℝ) : lower Q (displaced Q d) x = alpha Q d * displaced Q d x := by
  have hξ : (Q.ξ : ℂ) ≠ 0 := by exact_mod_cast Q.ξ_ne_zero
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : √2 ≠ (0 : ℝ))
  rw [lower, (hasDerivAt_displaced Q d x).deriv, alpha]
  push_cast; field_simp; ring

lemma memHS_displaced (d : ℝ) : MemHS (displaced Q d) :=
  (Q.eigenfunction_memHS 0).comp_measurePreserving (measurePreserving_sub_right volume d)

/-- `∫ (b ψₙ) f = ∫ ψₙ (a f)` for the displaced ground state `f`. -/
lemma integral_raise_mul (n : ℕ) (d : ℝ) :
    ∫ x, raise Q (Q.eigenfunction n) x * displaced Q d x =
      ∫ x, Q.eigenfunction n x * lower Q (displaced Q d) x := by
  have ia : ∀ k, Integrable fun x => Q.eigenfunction k x * displaced Q d x := fun k =>
    Q.mul_eigenfunction_integrable _ (memHS_displaced Q d)
  have hξ : (Q.ξ : ℂ) ≠ 0 := by exact_mod_cast Q.ξ_ne_zero
  have h1 : ∀ x, HasDerivAt (fun x => Q.eigenfunction n x * displaced Q d x)
      ((√2 / Q.ξ : ℝ) * (Q.eigenfunction n x * lower Q (displaced Q d) x -
        raise Q (Q.eigenfunction n) x * displaced Q d x)) x := fun x => by
    have hn := (Q.eigenfunction_differentiableAt x n).hasDerivAt
    refine (hn.mul (hasDerivAt_displaced Q d x)).congr_deriv ?_
    have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : √2 ≠ (0 : ℝ))
    rw [lower, raise, (hasDerivAt_displaced Q d x).deriv]
    push_cast; field_simp; ring
  have i1 : Integrable fun x => Q.eigenfunction n x * lower Q (displaced Q d) x := by
    simp_rw [lower_displaced]
    have : (fun x => Q.eigenfunction n x * ((alpha Q d : ℂ) * displaced Q d x)) = fun x =>
        (alpha Q d : ℂ) * (Q.eigenfunction n x * displaced Q d x) := by funext x; ring
    rw [this]; exact (ia n).const_mul _
  have i2 : Integrable fun x => raise Q (Q.eigenfunction n) x * displaced Q d x := by
    simp_rw [raise_eigenfunction, mul_assoc]; exact (ia (n + 1)).const_mul _
  have h2 := integral_eq_zero_of_hasDerivAt_of_integrable h1 ((i1.sub i2).const_mul _) (ia n)
  rw [integral_const_mul, integral_sub i1 i2] at h2
  have h3 : ((√2 / Q.ξ : ℝ) : ℂ) ≠ 0 := by
    have := Q.ξ_pos
    exact_mod_cast (by positivity : √2 / Q.ξ ≠ 0)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h3)).symm

lemma eigenfunction_zero_eq (x : ℝ) :
    Q.eigenfunction 0 x =
      ((1 / √(√Real.pi * Q.ξ) * Real.exp (-(1 / (2 * Q.ξ ^ 2)) * x ^ 2) : ℝ) : ℂ) := by
  rw [HarmonicOscillator.eigenfunction_zero]
  push_cast; congr 2; ring

/-- `∫ e^{-x²/2a²} e^{-(x-d)²/2b²} dx = √(2π) ab/√(a²+b²) · e^{-d²/2(a²+b²)}`. -/
lemma integral_gaussian_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d : ℝ) :
    ∫ x : ℝ, Real.exp (-(1 / (2 * a ^ 2)) * x ^ 2) * Real.exp (-(1 / (2 * b ^ 2)) * (x - d) ^ 2) =
      √(2 * Real.pi) * (a * b / √(a ^ 2 + b ^ 2)) * Real.exp (-(d ^ 2 / (2 * (a ^ 2 + b ^ 2)))) := by
  set p := (a ^ 2 + b ^ 2) / (2 * a ^ 2 * b ^ 2) with hp
  have e : ∀ x : ℝ, Real.exp (-(1 / (2 * a ^ 2)) * x ^ 2) *
      Real.exp (-(1 / (2 * b ^ 2)) * (x - d) ^ 2) =
      Real.exp (-(d ^ 2 / (2 * (a ^ 2 + b ^ 2)))) *
        Real.exp (-p * (x - a ^ 2 * d / (a ^ 2 + b ^ 2)) ^ 2) := fun x => by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    have : a ^ 2 + b ^ 2 ≠ 0 := by positivity
    rw [hp]; field_simp; ring
  simp_rw [e]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun x => Real.exp (-p * x ^ 2)) (a ^ 2 * d / (a ^ 2 + b ^ 2)),
    integral_gaussian]
  have h1 : Real.pi / p = 2 * Real.pi * ((a * b) ^ 2 / (a ^ 2 + b ^ 2)) := by
    have : a ^ 2 + b ^ 2 ≠ 0 := by positivity
    rw [hp]; field_simp
  rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  ring

/-- `⟨0|displaced⟩ = e^{-α²/2}`. -/
lemma overlap_displaced_zero (d : ℝ) :
    ∫ x, Q.eigenfunction 0 x * displaced Q d x = ((Real.exp (-(alpha Q d ^ 2 / 2)) : ℝ) : ℂ) := by
  have hξ := Q.ξ_pos
  have hπ := Real.pi_pos
  have e : ∀ x, Q.eigenfunction 0 x * displaced Q d x = (((1 / √(√Real.pi * Q.ξ)) ^ 2 *
      (Real.exp (-(1 / (2 * Q.ξ ^ 2)) * x ^ 2) *
        Real.exp (-(1 / (2 * Q.ξ ^ 2)) * (x - d) ^ 2)) : ℝ) : ℂ) := fun x => by
    rw [displaced, eigenfunction_zero_eq, eigenfunction_zero_eq]; push_cast; ring
  simp_rw [e]
  suffices key : ∫ x : ℝ, (1 / √(√Real.pi * Q.ξ)) ^ 2 * (Real.exp (-(1 / (2 * Q.ξ ^ 2)) * x ^ 2) *
      Real.exp (-(1 / (2 * Q.ξ ^ 2)) * (x - d) ^ 2)) = Real.exp (-(alpha Q d ^ 2 / 2)) by
    rw [← key]; exact integral_ofReal (𝕜 := ℂ)
  rw [integral_const_mul, integral_gaussian_mul hξ hξ]
  have h1 : (1 / √(√Real.pi * Q.ξ)) ^ 2 = 1 / (√Real.pi * Q.ξ) := by
    rw [div_pow, Real.sq_sqrt (by positivity), one_pow]
  have h2 : √(Q.ξ ^ 2 + Q.ξ ^ 2) = √2 * Q.ξ := by
    rw [← two_mul, Real.sqrt_mul (by norm_num), Real.sqrt_sq hξ.le]
  have h3 : d ^ 2 / (2 * (Q.ξ ^ 2 + Q.ξ ^ 2)) = alpha Q d ^ 2 / 2 := by
    rw [alpha, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; field_simp; ring
  rw [h1, h2, h3, Real.sqrt_mul (by norm_num)]
  have h4 : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr hπ).ne'
  field_simp

/-- **Amplitudes of the displaced ground state**: `⟨n|displaced⟩ = e^{-α²/2} αⁿ/√n!`. -/
theorem overlap_displaced (d : ℝ) (n : ℕ) :
    ∫ x, Q.eigenfunction n x * displaced Q d x =
      ((Real.exp (-(alpha Q d ^ 2 / 2)) * alpha Q d ^ n / √(n ! : ℕ) : ℝ) : ℂ) := by
  induction n with
  | zero => rw [overlap_displaced_zero]; simp
  | succ n ih =>
    have h1 := integral_raise_mul Q n d
    simp_rw [raise_eigenfunction, lower_displaced, mul_assoc] at h1
    rw [integral_const_mul] at h1
    have h2 : ∀ x, Q.eigenfunction n x * ((alpha Q d : ℂ) * displaced Q d x) =
        (alpha Q d : ℂ) * (Q.eigenfunction n x * displaced Q d x) := fun x => by ring
    simp_rw [h2] at h1
    rw [integral_const_mul, ih] at h1
    have h3 : √((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h3' : ((√((n : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h3
    refine mul_left_cancel₀ h3' (h1.trans ?_)
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
    have h4 : √(((n + 1) ! : ℕ) : ℝ) = √((n : ℝ) + 1) * √((n ! : ℕ) : ℝ) := by
      rw [← Real.sqrt_mul (by positivity), Nat.factorial_succ]; push_cast; rfl
    have h5 : √((n ! : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [h4]; field_simp; ring

/-- **Poisson weights.** The probability of level `n` is `e^{-n̄} n̄ⁿ/n!` with `n̄ = α²`. -/
theorem probability_displaced (d : ℝ) (n : ℕ) :
    ‖∫ x, Q.eigenfunction n x * displaced Q d x‖ ^ 2 =
      Real.exp (-(alpha Q d ^ 2)) * (alpha Q d ^ 2) ^ n / (n ! : ℕ) := by
  rw [overlap_displaced, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, mul_pow,
    Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  congr 2
  · congr 1; push_cast; ring
  · ring

/-- **The packet swings with fixed width.** With `s² = ħ/(mω) = ξ²`, the wave
`Ψ = e^{-(x - d cos ωt)²/2s²} e^{-iωt/2 - i(xd sin ωt - d² sin ωt cos ωt/2)/s²}` solves
`iħ ∂ₜΨ = -ħ²/(2m) ∂ₓ²Ψ + mω²x²/2 Ψ`, with the two `x` derivatives given explicitly. -/
theorem swinging_packet (d x t : ℝ) :
    let Ψ : ℝ → ℝ → ℂ := fun x t => Complex.exp
      (((-(x - d * Real.cos (Q.ω * t)) ^ 2 / (2 * Q.ξ ^ 2) : ℝ) : ℂ) -
        ((Q.ω * t / 2 + (x * d * Real.sin (Q.ω * t) -
          d ^ 2 * Real.sin (Q.ω * t) * Real.cos (Q.ω * t) / 2) / Q.ξ ^ 2 : ℝ) : ℂ) * Complex.I)
    ∃ Ψ₁ Ψ₂ : ℝ → ℂ, (∀ y, HasDerivAt (fun y => Ψ y t) (Ψ₁ y) y) ∧ (∀ y, HasDerivAt Ψ₁ (Ψ₂ y) y) ∧
      ∃ Ψt : ℂ, HasDerivAt (fun u => Ψ x u) Ψt t ∧
        Complex.I * ℏ * Ψt =
          -(ℏ : ℂ) ^ 2 / (2 * Q.m) * Ψ₂ x + 1 / 2 * Q.m * Q.ω ^ 2 * x ^ 2 * Ψ x t := by
  intro Ψ
  have hξ : Q.ξ ≠ 0 := Q.ξ_ne_zero
  have hξ' : (Q.ξ : ℂ) ≠ 0 := by exact_mod_cast hξ
  set c := Real.cos (Q.ω * t) with hc
  set s := Real.sin (Q.ω * t) with hs
  -- slope of the logarithm
  set g : ℝ → ℂ := fun y => ((-(y - d * c) / Q.ξ ^ 2 : ℝ) : ℂ) - ((d * s / Q.ξ ^ 2 : ℝ) : ℂ) *
    Complex.I with hg
  have dg : ∀ y, HasDerivAt g (((-1 / Q.ξ ^ 2 : ℝ) : ℂ)) y := fun y => by
    have h1 : HasDerivAt (fun y : ℝ => -(y - d * c) / Q.ξ ^ 2) (-1 / Q.ξ ^ 2) y :=
      (((hasDerivAt_id' y).sub_const (d * c)).neg).div_const _
    exact (h1.ofReal_comp).sub_const _
  have d1 : ∀ y, HasDerivAt (fun y => Ψ y t) (g y * Ψ y t) y := fun y => by
    have h1 : HasDerivAt (fun y : ℝ => -(y - d * c) ^ 2 / (2 * Q.ξ ^ 2))
        (-(y - d * c) / Q.ξ ^ 2) y :=
      ((((((hasDerivAt_id' y).sub_const (d * c)).pow 2).neg).div_const (2 * Q.ξ ^ 2))).congr_deriv
        (by simp; field_simp; ring)
    have h2 : HasDerivAt (fun y : ℝ => Q.ω * t / 2 + (y * d * s - d ^ 2 * s * c / 2) / Q.ξ ^ 2)
        (d * s / Q.ξ ^ 2) y := by
      have h3 : HasDerivAt (fun y : ℝ => y * d * s) (d * s) y := by
        simpa using ((hasDerivAt_id' y).mul_const d).mul_const s
      exact ((h3.sub_const _).div_const _).const_add _
    have h4 := (h1.ofReal_comp.sub (h2.ofReal_comp.mul_const Complex.I)).cexp
    exact h4.congr_deriv (by simp only [Ψ, hg, Pi.sub_apply]; rw [mul_comm])
  refine ⟨fun y => g y * Ψ y t, fun y => ((-1 / Q.ξ ^ 2 : ℝ) + g y ^ 2) * Ψ y t, d1,
    fun y => ((dg y).mul (d1 y)).congr_deriv (by ring), ?_⟩
  have dl : HasDerivAt (fun u : ℝ => Q.ω * u) Q.ω t := by
    simpa using (hasDerivAt_id t).const_mul Q.ω
  have dc : HasDerivAt (fun u => Real.cos (Q.ω * u)) (-s * Q.ω) t := dl.cos
  have ds : HasDerivAt (fun u => Real.sin (Q.ω * u)) (c * Q.ω) t := dl.sin
  have h1 : HasDerivAt (fun u : ℝ => -(x - d * Real.cos (Q.ω * u)) ^ 2 / (2 * Q.ξ ^ 2))
      (-(x - d * c) * (d * s * Q.ω) / Q.ξ ^ 2) t :=
    ((((((dc.const_mul d).const_sub x).pow 2).neg).div_const (2 * Q.ξ ^ 2))).congr_deriv
      (by simp; field_simp; ring)
  have h2 : HasDerivAt (fun u : ℝ => Q.ω * u / 2 + (x * d * Real.sin (Q.ω * u) -
      d ^ 2 * Real.sin (Q.ω * u) * Real.cos (Q.ω * u) / 2) / Q.ξ ^ 2)
      (Q.ω / 2 + (x * d * (c * Q.ω) - d ^ 2 * (c ^ 2 - s ^ 2) * Q.ω / 2) / Q.ξ ^ 2) t := by
    have h3 := ((ds.const_mul (d ^ 2)).mul dc).div_const 2
    exact ((dl.div_const 2).add (((ds.const_mul (x * d)).sub h3).div_const _)).congr_deriv (by ring)
  have h4 := (h1.ofReal_comp.sub (h2.ofReal_comp.mul_const Complex.I)).cexp
  refine ⟨_, h4, ?_⟩
  have hx : (ℏ : ℂ) = Q.m * Q.ω * Q.ξ ^ 2 := by
    have h5 : (ℏ : ℝ) = Q.m * Q.ω * Q.ξ ^ 2 := by
      rw [Q.ξ_sq]; have := Q.m_ne_zero; have := Q.ω_ne_zero; field_simp
    exact_mod_cast h5
  have hm : (Q.m : ℂ) ≠ 0 := by exact_mod_cast Q.m_ne_zero
  have hcs : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq (Q.ω * t)
  simp only [Pi.sub_apply]
  change Complex.I * ℏ * (Ψ x t * _) = _
  generalize Ψ x t = P
  simp only [hg]
  rw [hx]
  push_cast
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

/-! ## C. Poisson statistics -/

/-- The weights `e^{-λ} λⁿ/n!` add up to one. -/
theorem poisson_total (l : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-l) * l ^ n / (n ! : ℕ)) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp l).mul_left (Real.exp (-l))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h.congr_fun fun n => by ring

/-- **Mean number** `n̄ = λ`. -/
theorem poisson_mean (l : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * (Real.exp (-l) * l ^ n / (n ! : ℕ))) l := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  have h := (poisson_total l).mul_left l
  rw [mul_one] at h
  refine h.congr_fun fun n => ?_
  rw [Nat.factorial_succ]; push_cast
  have : ((n ! : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- `⟨n²⟩ = n̄² + n̄`. -/
theorem poisson_mean_sq (l : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) ^ 2 * (Real.exp (-l) * l ^ n / (n ! : ℕ))) (l ^ 2 + l) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_mul, sub_zero]
  have h := ((poisson_mean l).add (poisson_total l)).mul_left l
  rw [show l * (l + 1) = l ^ 2 + l by ring] at h
  refine h.congr_fun fun n => ?_
  rw [Nat.factorial_succ]; push_cast
  have : ((n ! : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- **Variance of the number** equals the mean: `∑ (n - n̄)² pₙ = n̄`. -/
theorem poisson_variance (l : ℝ) :
    HasSum (fun n : ℕ => ((n : ℝ) - l) ^ 2 * (Real.exp (-l) * l ^ n / (n ! : ℕ))) l := by
  have h := ((poisson_mean_sq l).sub ((poisson_mean l).mul_left (2 * l))).add
    ((poisson_total l).mul_left (l ^ 2))
  rw [show l ^ 2 + l - 2 * l * l + l ^ 2 * 1 = l by ring] at h
  exact h.congr_fun fun n => by ring

/-- **Mean energy of the packet**, `(n̄ + 1/2)ħω`, `n̄ = α²`. -/
theorem mean_energy_displaced (d : ℝ) :
    HasSum (fun n => Q.eigenValue n * ‖∫ x, Q.eigenfunction n x * displaced Q d x‖ ^ 2)
      ((alpha Q d ^ 2 + 1 / 2) * ℏ * Q.ω) := by
  simp_rw [probability_displaced, HarmonicOscillator.eigenValue]
  have h := ((poisson_mean (alpha Q d ^ 2)).add
    ((poisson_total (alpha Q d ^ 2)).mul_left (1 / 2))).mul_left ((ℏ : ℝ) * Q.ω)
  rw [show (ℏ : ℝ) * Q.ω * (alpha Q d ^ 2 + 1 / 2 * 1) = (alpha Q d ^ 2 + 1 / 2) * ℏ * Q.ω by
    ring] at h
  exact h.congr_fun fun n => by ring

/-- **Spread of its energy**, `(ΔE)² = n̄ (ħω)²`, so `ΔE = √n̄ ħω`. -/
theorem energy_spread_displaced (d : ℝ) :
    HasSum (fun n => (Q.eigenValue n - (alpha Q d ^ 2 + 1 / 2) * ℏ * Q.ω) ^ 2 *
      ‖∫ x, Q.eigenfunction n x * displaced Q d x‖ ^ 2) (alpha Q d ^ 2 * (ℏ * Q.ω) ^ 2) := by
  simp_rw [probability_displaced, HarmonicOscillator.eigenValue]
  have h := (poisson_variance (alpha Q d ^ 2)).mul_left (((ℏ : ℝ) * Q.ω) ^ 2)
  rw [show ((ℏ : ℝ) * Q.ω) ^ 2 * alpha Q d ^ 2 = alpha Q d ^ 2 * (ℏ * Q.ω) ^ 2 by ring] at h
  exact h.congr_fun fun n => by ring

/-! ## D. A sudden change -/

/-- **Ground state to ground state.** Ground states of widths `a` and `b`, the second moved by `d`,
overlap with probability `(2ab/(a²+b²)) e^{-d²/(a²+b²)}`. -/
theorem sudden_overlap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d : ℝ) :
    (∫ x : ℝ, (1 / √(√Real.pi * a) * Real.exp (-(1 / (2 * a ^ 2)) * x ^ 2)) *
      (1 / √(√Real.pi * b) * Real.exp (-(1 / (2 * b ^ 2)) * (x - d) ^ 2))) ^ 2 =
        2 * a * b / (a ^ 2 + b ^ 2) * Real.exp (-(d ^ 2 / (a ^ 2 + b ^ 2))) := by
  have hπ := Real.pi_pos
  have e : ∀ x : ℝ, (1 / √(√Real.pi * a) * Real.exp (-(1 / (2 * a ^ 2)) * x ^ 2)) *
      (1 / √(√Real.pi * b) * Real.exp (-(1 / (2 * b ^ 2)) * (x - d) ^ 2)) =
      (1 / √(√Real.pi * a) * (1 / √(√Real.pi * b))) *
        (Real.exp (-(1 / (2 * a ^ 2)) * x ^ 2) * Real.exp (-(1 / (2 * b ^ 2)) * (x - d) ^ 2)) :=
    fun x => by ring
  simp_rw [e]
  rw [integral_const_mul, integral_gaussian_mul ha hb]
  have h1 : Real.exp (-(d ^ 2 / (2 * (a ^ 2 + b ^ 2)))) ^ 2 =
      Real.exp (-(d ^ 2 / (a ^ 2 + b ^ 2))) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  have h2 : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt hπ.le
  have h3 : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr hπ).ne'
  simp only [mul_pow, div_pow, one_pow, h1]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  field_simp
  rw [h2]

/-- With `r = ω'/ω` the widths obey `a² = r b²` and the factor is `2√r/(1+r)`; if `d` is measured in
units of `b`, the exponent is `-d²/(1+r)`. -/
theorem sudden_overlap_ratio {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (d : ℝ) :
    2 * (√r * b) * b / ((√r * b) ^ 2 + b ^ 2) *
      Real.exp (-((d * b) ^ 2 / ((√r * b) ^ 2 + b ^ 2))) =
        2 * √r / (1 + r) * Real.exp (-(d ^ 2 / (1 + r))) := by
  have h : (√r * b) ^ 2 + b ^ 2 = (1 + r) * b ^ 2 := by rw [mul_pow, Real.sq_sqrt hr.le]; ring
  have hr' : 1 + r ≠ 0 := by positivity
  rw [h]
  congr 1
  · field_simp
  · congr 2; field_simp

/-- **Energy just after the jump** from `ω` to `ω' = rω` in the old ground state, where
`⟨p²⟩/2m = ħω/4` and `mω²⟨x²⟩/2 = ħω/4`: `⟨H'⟩ = (ħω/4)(1 + r²)`. -/
theorem energy_after_jump {ħ m ω r x2 p2 : ℝ} (hp : p2 / (2 * m) = ħ * ω / 4)
    (hx : m * ω ^ 2 * x2 / 2 = ħ * ω / 4) :
    p2 / (2 * m) + m * (r * ω) ^ 2 * x2 / 2 = ħ * ω / 4 * (1 + r ^ 2) := by
  linear_combination hp + r ^ 2 * hx

/-- **The width after the jump.** The second moments `w = ⟨x²⟩`, `p = ⟨p²⟩` and
`c = ⟨xp + px⟩/2` of any state in a spring of frequency `ω` obey `w' = 2c/m`, `c' = p/m - mω²w`,
`p' = -2mω²c`. If `c(0) = 0`, then `w(t) = w(0) cos² ωt + (p(0)/m²ω²) sin² ωt`. -/
theorem width_after_jump {m ω : ℝ} (hm : m ≠ 0) (hω : ω ≠ 0) {w p c : ℝ → ℝ}
    (dw : ∀ t, HasDerivAt w (2 * c t / m) t)
    (dc : ∀ t, HasDerivAt c (p t / m - m * ω ^ 2 * w t) t)
    (dp : ∀ t, HasDerivAt p (-(2 * m * ω ^ 2 * c t)) t) (h0 : c 0 = 0) (t : ℝ) :
    w t = w 0 * Real.cos (ω * t) ^ 2 + p 0 / (m * ω) ^ 2 * Real.sin (ω * t) ^ 2 := by
  have dl : ∀ t, HasDerivAt (fun u : ℝ => ω * u) ω t := fun t => by
    simpa using (hasDerivAt_id t).const_mul ω
  have dC : ∀ t, HasDerivAt (fun u => Real.cos (ω * u)) (-Real.sin (ω * t) * ω) t :=
    fun t => (dl t).cos
  have dS : ∀ t, HasDerivAt (fun u => Real.sin (ω * u)) (Real.cos (ω * t) * ω) t :=
    fun t => (dl t).sin
  -- three combinations that stay constant: the moments traced back to time zero
  have k1 : ∀ t, HasDerivAt (fun u => w u * Real.cos (ω * u) ^ 2 +
      p u / (m * ω) ^ 2 * Real.sin (ω * u) ^ 2 -
        2 * c u / (m * ω) * (Real.sin (ω * u) * Real.cos (ω * u))) 0 t := fun t => by
    refine ((((dw t).mul ((dC t).pow 2)).add (((dp t).div_const _).mul ((dS t).pow 2))).sub
      ((((dc t).const_mul 2).div_const (m * ω)).mul ((dS t).mul (dC t)))).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.mul_apply]
    push_cast; field_simp; ring
  have k2 : ∀ t, HasDerivAt (fun u => w u * Real.sin (ω * u) ^ 2 +
      p u / (m * ω) ^ 2 * Real.cos (ω * u) ^ 2 +
        2 * c u / (m * ω) * (Real.sin (ω * u) * Real.cos (ω * u))) 0 t := fun t => by
    refine ((((dw t).mul ((dS t).pow 2)).add (((dp t).div_const _).mul ((dC t).pow 2))).add
      ((((dc t).const_mul 2).div_const (m * ω)).mul ((dS t).mul (dC t)))).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.mul_apply]
    push_cast; field_simp; ring
  have k3 : ∀ t, HasDerivAt (fun u => c u / (m * ω) * (Real.cos (ω * u) ^ 2 - Real.sin (ω * u) ^ 2) +
      (w u - p u / (m * ω) ^ 2) * (Real.sin (ω * u) * Real.cos (ω * u))) 0 t := fun t => by
    refine ((((dc t).div_const (m * ω)).mul (((dC t).pow 2).sub ((dS t).pow 2))).add
      (((dw t).sub ((dp t).div_const _)).mul ((dS t).mul (dC t)))).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
    push_cast; field_simp; ring
  have c1 := is_const_of_deriv_eq_zero (fun x => (k1 x).differentiableAt) (fun x => (k1 x).deriv) t 0
  have c2 := is_const_of_deriv_eq_zero (fun x => (k2 x).differentiableAt) (fun x => (k2 x).deriv) t 0
  have c3 := is_const_of_deriv_eq_zero (fun x => (k3 x).differentiableAt) (fun x => (k3 x).deriv) t 0
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, h0] at c1 c2 c3
  have h := Real.cos_sq_add_sin_sq (ω * t)
  generalize Real.cos (ω * t) = C at *
  generalize Real.sin (ω * t) = S at *
  generalize p t / (m * ω) ^ 2 = P at *
  generalize p 0 / (m * ω) ^ 2 = P₀ at *
  rw [mul_div_assoc] at c1 c2
  generalize c t / (m * ω) = K at *
  linear_combination C ^ 2 * c1 + S ^ 2 * c2 + 2 * S * C * c3 -
    w t * (C ^ 2 + S ^ 2 + 1) * h

/-! ## E. Counting in two and three dimensions -/

/-- **A plane trap**: `N + 1` states `(a, b)` with `a + b = N`. -/
theorem ncard_plane (N : ℕ) : {p : ℕ × ℕ | p.1 + p.2 = N}.ncard = N + 1 := by
  have h : {p : ℕ × ℕ | p.1 + p.2 = N} = (Finset.antidiagonal N : Set (ℕ × ℕ)) := by
    ext p; simp
  rw [h, Set.ncard_coe_finset, Finset.Nat.card_antidiagonal]

/-- **A round trap**: `(N+1)(N+2)/2` states `(a, b, c)` with `a + b + c = N`. -/
theorem ncard_shell (N : ℕ) :
    {p : ℕ × ℕ × ℕ | p.1 + p.2.1 + p.2.2 = N}.ncard = (N + 1) * (N + 2) / 2 := by
  have h : {p : ℕ × ℕ × ℕ | p.1 + p.2.1 + p.2.2 = N} =
      ((Finset.antidiagonal N).biUnion fun q =>
        (Finset.antidiagonal q.2).image fun r => (q.1, r.1, r.2) : Set (ℕ × ℕ × ℕ)) := by
    ext ⟨a, b, c⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_biUnion, Finset.mem_coe, Finset.mem_antidiagonal,
      Finset.coe_image, Set.mem_iUnion, Set.mem_image, Prod.mk.injEq, exists_prop, Prod.exists]
    constructor
    · intro h; exact ⟨a, b + c, by omega, b, c, rfl, rfl, rfl, rfl⟩
    · rintro ⟨a', n, h1, b', c', h2, rfl, rfl, rfl⟩; omega
  rw [h, Set.ncard_coe_finset, Finset.card_biUnion]
  · have h2 : ∀ q ∈ Finset.antidiagonal N,
        ((Finset.antidiagonal q.2).image fun r => (q.1, r.1, r.2)).card = q.2 + 1 := fun q _ => by
      rw [Finset.card_image_of_injective _ fun x y hxy => by
        simp only [Prod.mk.injEq] at hxy; exact Prod.ext hxy.2.1 hxy.2.2,
        Finset.Nat.card_antidiagonal]
    rw [Finset.sum_congr rfl h2, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have h3 : ∑ k ∈ Finset.range N.succ, (N - k + 1) = ∑ k ∈ Finset.range (N + 1), (k + 1) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk => ?_
      have := Finset.mem_range.mp hk
      omega
    rw [h3]
    have h4 := Finset.sum_range_id_mul_two (N + 2)
    rw [Finset.sum_range_succ'] at h4
    simp only [add_zero] at h4
    rw [show N + 2 - 1 = N + 1 by omega] at h4
    symm; apply Nat.div_eq_of_eq_mul_left two_pos
    rw [h4]; ring
  · intro x hx y hy hxy
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨a, b, c⟩ h1 h2
    simp only [Finset.mem_image, Finset.mem_antidiagonal, Prod.mk.injEq, Prod.exists] at h1 h2
    obtain ⟨_, _, h3, h4, _, _⟩ := h1
    obtain ⟨_, _, h5, h6, _, _⟩ := h2
    have e1 := Finset.mem_antidiagonal.mp hx
    have e2 := Finset.mem_antidiagonal.mp hy
    exact hxy (Prod.ext (by omega) (by omega))

/-- **An uneven trap splits a shell.** With frequency `ω` in the plane and `ω' ≠ ω` along the axis,
two states of the same shell have the same energy exactly when they have the same number of axial
quanta. -/
theorem uneven_trap {ħ ω ω' : ℝ} (hħ : ħ ≠ 0) (h : ω' ≠ ω) {a b c a' b' c' : ℕ}
    (hN : a + b + c = a' + b' + c') :
    ħ * ω * (a + 1 / 2) + ħ * ω * (b + 1 / 2) + ħ * ω' * (c + 1 / 2) =
      ħ * ω * (a' + 1 / 2) + ħ * ω * (b' + 1 / 2) + ħ * ω' * (c' + 1 / 2) ↔ c = c' := by
  have hN' : (a : ℝ) + b + c = a' + b' + c' := by exact_mod_cast hN
  constructor
  · intro he
    have h1 : ħ * (ω' - ω) * ((c : ℝ) - c') = 0 := by linear_combination he - ħ * ω * hN'
    have h2 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hħ (sub_ne_zero.mpr h))
    exact_mod_cast sub_eq_zero.mp h2
  · rintro rfl
    linear_combination ħ * ω * hN'

end PhyslibQuantumMechanics.Oscillator
