/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Plane waves

## Overview

The differential expressions `p = -iħ d/dx` and `T = -(ħ²/2m) d²/dx²` acting on plane waves and
standing waves. Everything is pointwise, so no normalisation is needed.

## Key results

* `momentum_planeWave` : `p e^{ikx} = ħk e^{ikx}`.
* `kinetic_planeWave`, `kinetic_sin` : `e^{ikx}` and `sin(kx)` have kinetic energy `ħ²k²/2m`.
* `sin_not_momentum_eigenfunction` : for `k ≠ 0` and `ħ ≠ 0`, `sin(kx)` is not an eigenfunction of
  `p` for any complex eigenvalue.
* `free_schrodinger` : `e^{i(kx - ωt)}` solves the free equation when `ħω = ħ²k²/2m`, and
  `free_schrodinger_iff` says that it does so for no other `ω`.
* `groupVelocity_eq_two_mul_phaseVelocity` : for `ω(k) = ħk²/2m`, `dω/dk = 2 ω/k = ħk/m`.
-/

namespace PhyslibQuantumMechanics.PlaneWaves

open Complex

/-- `e^{ikx}`. -/
noncomputable def planeWave (k x : ℝ) : ℂ := exp (I * k * x)

/-- The momentum expression `-iħ dψ/dx`. -/
noncomputable def momentum (ħ : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ := -(I * ħ) * deriv ψ x

/-- The kinetic energy expression `-(ħ²/2m) d²ψ/dx²`. -/
noncomputable def kinetic (ħ m : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((ħ : ℂ) ^ 2 / (2 * m)) * deriv (deriv ψ) x

lemma hasDerivAt_exp_mul (a : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => exp (a * y)) (a * exp (a * x)) x := by
  have h1 : HasDerivAt (fun z : ℂ => exp (a * z)) (exp (a * x) * a) (x : ℂ) := by
    simpa using ((hasDerivAt_id (x : ℂ)).const_mul a).cexp
  simpa [mul_comm] using h1.comp_ofReal

lemma deriv_planeWave (k : ℝ) : deriv (planeWave k) = fun x => I * k * planeWave k x := by
  funext x; exact (hasDerivAt_exp_mul (I * k) x).deriv

/-- **A plane wave has a definite momentum**, `-iħ d/dx e^{ikx} = ħk e^{ikx}`. -/
theorem momentum_planeWave (ħ k x : ℝ) :
    momentum ħ (planeWave k) x = ((ħ * k : ℝ) : ℂ) * planeWave k x := by
  rw [momentum, deriv_planeWave]
  push_cast
  linear_combination (-(ħ : ℂ) * k * planeWave k x) * I_sq

/-- A plane wave has kinetic energy `ħ²k²/2m`. -/
theorem kinetic_planeWave (ħ m k x : ℝ) :
    kinetic ħ m (planeWave k) x = ((ħ ^ 2 * k ^ 2 / (2 * m) : ℝ) : ℂ) * planeWave k x := by
  have h : deriv (deriv (planeWave k)) x = I * k * (I * k * planeWave k x) := by
    rw [deriv_planeWave, deriv_const_mul_field, deriv_planeWave]
  rw [kinetic, h]
  push_cast
  linear_combination (-((ħ : ℂ) ^ 2 / (2 * m)) * k ^ 2 * planeWave k x) * I_sq

lemma hasDerivAt_sin (k x : ℝ) :
    HasDerivAt (fun y : ℝ => ((Real.sin (k * y) : ℝ) : ℂ)) ((k * Real.cos (k * x) : ℝ) : ℂ) x := by
  have h1 : HasDerivAt (fun y : ℝ => k * y) k x := by simpa using (hasDerivAt_id x).const_mul k
  simpa [mul_comm] using h1.sin.ofReal_comp

lemma hasDerivAt_cos (k x : ℝ) :
    HasDerivAt (fun y : ℝ => ((k * Real.cos (k * y) : ℝ) : ℂ))
      ((-(k ^ 2) * Real.sin (k * x) : ℝ) : ℂ) x := by
  have h1 : HasDerivAt (fun y : ℝ => k * y) k x := by simpa using (hasDerivAt_id x).const_mul k
  convert (h1.cos.const_mul k).ofReal_comp using 1
  push_cast; ring

/-- A standing wave `sin(kx)` has kinetic energy `ħ²k²/2m`. -/
theorem kinetic_sin (ħ m k x : ℝ) :
    kinetic ħ m (fun y => ((Real.sin (k * y) : ℝ) : ℂ)) x =
      ((ħ ^ 2 * k ^ 2 / (2 * m) : ℝ) : ℂ) * ((Real.sin (k * x) : ℝ) : ℂ) := by
  have h : deriv (fun y : ℝ => ((Real.sin (k * y) : ℝ) : ℂ)) =
      fun y => ((k * Real.cos (k * y) : ℝ) : ℂ) := funext fun y => (hasDerivAt_sin k y).deriv
  rw [kinetic, h, (hasDerivAt_cos k x).deriv]
  push_cast; ring

/-- **A standing wave has no definite momentum.** For `ħ, k ≠ 0` there is no number `p₀` with
`-iħ d/dx sin(kx) = p₀ sin(kx)` for all `x`. -/
theorem sin_not_momentum_eigenfunction {ħ k : ℝ} (hħ : ħ ≠ 0) (hk : k ≠ 0) :
    ¬ ∃ p₀ : ℂ, ∀ x, momentum ħ (fun y => ((Real.sin (k * y) : ℝ) : ℂ)) x =
      p₀ * ((Real.sin (k * x) : ℝ) : ℂ) := by
  rintro ⟨p₀, h⟩
  have h0 := h 0
  rw [momentum, (hasDerivAt_sin k 0).deriv] at h0
  simp [hħ, hk] at h0

/-! ## Time dependence -/

/-- `e^{i(kx - ωt)}`. -/
noncomputable def travelling (k ω : ℝ) (x t : ℝ) : ℂ := exp (I * k * x) * exp (-(I * ω) * t)

lemma time_deriv (k ω x t : ℝ) :
    deriv (fun s => travelling k ω x s) t = -(I * ω) * travelling k ω x t := by
  have := ((hasDerivAt_exp_mul (-(I * ω)) t).const_mul (exp (I * k * x))).deriv
  unfold travelling
  rw [this]; ring

lemma kinetic_travelling (ħ m k ω x t : ℝ) :
    kinetic ħ m (fun y => travelling k ω y t) x =
      ((ħ ^ 2 * k ^ 2 / (2 * m) : ℝ) : ℂ) * travelling k ω x t := by
  have h : (fun y => travelling k ω y t) = fun y => exp (-(I * ω) * t) * planeWave k y := by
    funext y; simp [travelling, planeWave, mul_comm]
  have h2 : deriv (fun y => travelling k ω y t) =
      fun y => exp (-(I * ω) * t) * deriv (planeWave k) y := by
    rw [h]; funext y; exact deriv_const_mul_field _
  have h3 := kinetic_planeWave ħ m k x
  rw [kinetic] at h3 ⊢
  rw [h2, deriv_const_mul_field, travelling]
  change _ = _ * (planeWave k x * _)
  linear_combination exp (-(I * ω) * t) * h3

/-- The travelling wave solves `iħ ∂ψ/∂t = -(ħ²/2m) ∂²ψ/∂x²` exactly when `ħω = ħ²k²/2m`. -/
theorem free_schrodinger_iff (ħ m k ω : ℝ) :
    (∀ x t, I * ħ * deriv (fun s => travelling k ω x s) t =
      kinetic ħ m (fun y => travelling k ω y t) x) ↔ ħ * ω = ħ ^ 2 * k ^ 2 / (2 * m) := by
  have hl : ∀ x t, I * ħ * deriv (fun s => travelling k ω x s) t =
      ((ħ * ω : ℝ) : ℂ) * travelling k ω x t := fun x t => by
    rw [time_deriv]; push_cast
    linear_combination (-(ħ : ℂ) * ω * travelling k ω x t) * I_sq
  simp_rw [hl, kinetic_travelling]
  constructor
  · intro h
    have hne : travelling k ω 0 0 ≠ 0 := by simp [travelling]
    exact_mod_cast mul_right_cancel₀ hne (h 0 0)
  · intro h x t; rw [h]

/-- With `ω = ħk²/2m` the travelling wave solves the free equation. -/
theorem free_schrodinger (ħ m k x t : ℝ) :
    I * ħ * deriv (fun s => travelling k (ħ * k ^ 2 / (2 * m)) x s) t =
      kinetic ħ m (fun y => travelling k (ħ * k ^ 2 / (2 * m)) y t) x :=
  (free_schrodinger_iff ħ m k _).mpr (by ring) x t

/-- For `ω(k) = ħk²/2m` the group velocity is `ħk/m`. -/
theorem hasDerivAt_dispersion (ħ m k : ℝ) :
    HasDerivAt (fun q : ℝ => ħ * q ^ 2 / (2 * m)) (ħ * k / m) k := by
  convert ((hasDerivAt_pow 2 k).const_mul ħ).div_const (2 * m) using 1
  push_cast
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · field_simp

/-- **The group velocity is twice the phase velocity** for a free particle. -/
theorem groupVelocity_eq_two_mul_phaseVelocity (ħ m : ℝ) {k : ℝ} (hk : k ≠ 0) :
    deriv (fun q : ℝ => ħ * q ^ 2 / (2 * m)) k = 2 * ((ħ * k ^ 2 / (2 * m)) / k) := by
  rw [(hasDerivAt_dispersion ħ m k).deriv]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · field_simp

end PhyslibQuantumMechanics.PlaneWaves
