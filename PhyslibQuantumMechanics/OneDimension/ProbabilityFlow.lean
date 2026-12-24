/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Flow of probability, and Ehrenfest's theorem for wave functions

## Overview

`Ψ(x,t)` solves `iħ ∂Ψ/∂t = -(ħ²/2m) ∂²Ψ/∂x² + V Ψ` with a real potential `V(x)`. The density is
`ρ = |Ψ|²` and the current is `j = (ħ/m) Im(Ψ* ∂Ψ/∂x)`.

## Key results

* `current_real`, `current_planeWave` : a real wave carries no current, and `A e^{ikx}` carries
  `|A|² ħk/m`.
* `continuity` : `∂ρ/∂t = -∂j/∂x`.
* `hasDerivAt_bin`, `bin_const_of_walls` : the probability in `[a, b]` changes by `j(a) - j(b)`, and
  is constant between walls.
* `hasDerivAt_moment` : `d/dt ∫ f ρ = ∫ f' j` on the whole line.
* `total_probability_const` : the norm is constant for decaying waves.
* `ehrenfest_position`, `ehrenfest_momentum` : `m d⟨x⟩/dt = ⟨p⟩` and `d⟨p⟩/dt = -⟨V'⟩`.
* `hasDerivAt_spread_sq` : `d(Δx)²/dt = 2 ∫ (x - ⟨x⟩) j`, and `re_inner_deviation` identifies the
  right side with `(2/m) Re⟨(x-⟨x⟩)Ψ, (p-⟨p⟩)Ψ⟩`.
* `spring_motion`, `uniform_force_motion` : the solutions of the two equations of motion.
* `separation`, `separated_time` : a product `ψ(x) f(t)` solves the equation only with one constant
  `E`, and then `f(t) = f(0) e^{-iEt/ħ}`.

## Hypotheses

The derivatives of `Ψ` are given functions with `HasDerivAt` statements. On the whole line the
decay of the wave enters through integrability: `Moment` lists what is needed for one weight `f`.
For `⟨p⟩` the rate of change of `∂Ψ/∂x` is a hypothesis as well (it is the `x` derivative of the
equation).
-/

namespace PhyslibQuantumMechanics.Flow

open Set MeasureTheory Filter Complex
open scoped ComplexConjugate Topology

variable {ħ m : ℝ} {V V' : ℝ → ℝ} {Ψ Ψ₁ Ψ₂ Ψ₃ : ℝ → ℝ → ℂ}

/-- `-(i/ħ) (-(ħ²/2m) y₂ + v y)`, the rate of change of the wave. -/
noncomputable def rate (ħ m v : ℝ) (y y₂ : ℂ) : ℂ :=
  -(I / ħ) * (-((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * y₂ + v * y)

/-- The wave equation: `Ψ₁`, `Ψ₂` are the first two `x` derivatives of `Ψ`, and the `t` derivative
is `-(i/ħ) (-(ħ²/2m) Ψ₂ + V Ψ)`. -/
structure IsWave (ħ m : ℝ) (V : ℝ → ℝ) (Ψ Ψ₁ Ψ₂ : ℝ → ℝ → ℂ) : Prop where
  /-- first derivative in `x` -/
  dx : ∀ x t, HasDerivAt (fun y => Ψ y t) (Ψ₁ x t) x
  /-- second derivative in `x` -/
  dxx : ∀ x t, HasDerivAt (fun y => Ψ₁ y t) (Ψ₂ x t) x
  /-- the Schrödinger equation -/
  dt : ∀ x t, HasDerivAt (fun s => Ψ x s) (rate ħ m (V x) (Ψ x t) (Ψ₂ x t)) t

/-- The rate is the Schrödinger equation: `iħ · rate = -(ħ²/2m) y₂ + v y`. -/
lemma ihbar_mul_rate (hħ : ħ ≠ 0) (v : ℝ) (y y₂ : ℂ) :
    I * ħ * rate ħ m v y y₂ = -((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * y₂ + v * y := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have h : I * (ħ : ℂ) * -(I / ħ) = 1 := by field_simp; rw [I_sq]; ring
  rw [rate, ← mul_assoc, h, one_mul]

/-- The density `|Ψ|²`. -/
noncomputable def density (Ψ : ℝ → ℝ → ℂ) (x t : ℝ) : ℝ := normSq (Ψ x t)

/-- The current `(ħ/m) Im(Ψ* Ψ₁)`. -/
noncomputable def current (ħ m : ℝ) (Ψ Ψ₁ : ℝ → ℝ → ℂ) (x t : ℝ) : ℝ :=
  ħ / m * (conj (Ψ x t) * Ψ₁ x t).im

/-- The divergence of the current, `(ħ/m) Im(Ψ* Ψ₂)`. -/
noncomputable def divergence (ħ m : ℝ) (Ψ Ψ₂ : ℝ → ℝ → ℂ) (x t : ℝ) : ℝ :=
  ħ / m * (conj (Ψ x t) * Ψ₂ x t).im

/-! ## A. Current and continuity -/

/-- **A real wave carries no current.** -/
theorem current_real {u u' : ℝ → ℝ} (ħ m x : ℝ) :
    ħ / m * (conj (u x : ℂ) * (u' x : ℂ)).im = 0 := by
  rw [conj_ofReal, ← ofReal_mul, ofReal_im, mul_zero]

/-- The plane wave `A e^{ikx}` carries the current `|A|² ħk/m`. -/
theorem current_planeWave (ħ m k x : ℝ) (A : ℂ) :
    ħ / m * (conj (A * exp (((k * x : ℝ) : ℂ) * I)) *
      (I * k * (A * exp (((k * x : ℝ) : ℂ) * I)))).im = normSq A * (ħ * k / m) := by
  have h : conj (A * exp (((k * x : ℝ) : ℂ) * I)) * (I * k * (A * exp (((k * x : ℝ) : ℂ) * I))) =
      ((normSq A * k : ℝ) : ℂ) * I := by
    have h1 : conj (A * exp (((k * x : ℝ) : ℂ) * I)) * (A * exp (((k * x : ℝ) : ℂ) * I)) =
        (normSq A : ℂ) := by
      rw [mul_comm, mul_conj, normSq_mul, normSq_eq_norm_sq (exp _), norm_exp_ofReal_mul_I]; simp
    push_cast at h1 ⊢; linear_combination (I * k) * h1
  rw [h]; simp; ring

lemma hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun x => (f x).re) f'.re x := reCLM.hasFDerivAt.comp_hasDerivAt x h

lemma hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun x => (f x).im) f'.im x := imCLM.hasFDerivAt.comp_hasDerivAt x h

/-- `Im(f* g)` has derivative `Im(f'* g + f* g')`. -/
lemma hasDerivAt_im_conj_mul {f g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun x => (conj (f x) * g x).im) (conj f' * g x + conj (f x) * g').im x := by
  have e : (fun x => (conj (f x) * g x).im) = fun x =>
      (f x).re * (g x).im - (f x).im * (g x).re := by funext x; simp; ring
  rw [e]
  exact (((hasDerivAt_re hf).mul (hasDerivAt_im hg)).sub
    ((hasDerivAt_im hf).mul (hasDerivAt_re hg))).congr_deriv (by simp; ring)

/-- `Re(f* g)` has derivative `Re(f'* g + f* g')`. -/
lemma hasDerivAt_re_conj_mul {f g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun x => (conj (f x) * g x).re) (conj f' * g x + conj (f x) * g').re x := by
  have e : (fun x => (conj (f x) * g x).re) = fun x =>
      (f x).re * (g x).re + (f x).im * (g x).im := by funext x; simp
  rw [e]
  exact (((hasDerivAt_re hf).mul (hasDerivAt_re hg)).add
    ((hasDerivAt_im hf).mul (hasDerivAt_im hg))).congr_deriv (by simp; ring)

/-- The density changes at the rate `-∂j/∂x`. -/
theorem hasDerivAt_density (hħ : ħ ≠ 0) (h : IsWave ħ m V Ψ Ψ₁ Ψ₂) (x t : ℝ) :
    HasDerivAt (fun s => density Ψ x s) (-divergence ħ m Ψ Ψ₂ x t) t := by
  have e : (fun s => density Ψ x s) = fun s => (conj (Ψ x s) * Ψ x s).re := by
    funext s; simp [density, normSq_apply]
  rw [e]
  refine (hasDerivAt_re_conj_mul (h.dt x t) (h.dt x t)).congr_deriv ?_
  have hr : rate ħ m (V x) (Ψ x t) (Ψ₂ x t) =
      ((ħ / (2 * m) : ℝ) : ℂ) * I * Ψ₂ x t - ((V x / ħ : ℝ) : ℂ) * I * Ψ x t := by
    have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
    rw [rate]; push_cast
    rcases eq_or_ne m 0 with rfl | hm
    · simp; field_simp
    · have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      field_simp; ring
  rw [hr, divergence]
  simp only [map_sub, map_mul, conj_ofReal, conj_I, add_re, sub_re, mul_re, neg_re, neg_im, I_re,
    I_im, ofReal_re, ofReal_im, conj_re, conj_im, sub_im, mul_im]
  ring

/-- The current has the `x` derivative `(ħ/m) Im(Ψ* Ψ₂)`. -/
theorem hasDerivAt_current (h : IsWave ħ m V Ψ Ψ₁ Ψ₂) (x t : ℝ) :
    HasDerivAt (fun y => current ħ m Ψ Ψ₁ y t) (divergence ħ m Ψ Ψ₂ x t) x := by
  refine ((hasDerivAt_im_conj_mul (h.dx x t) (h.dxx x t)).const_mul (ħ / m)).congr_deriv ?_
  rw [divergence, add_im]
  have : (conj (Ψ₁ x t) * Ψ₁ x t).im = 0 := by rw [mul_comm, mul_conj, ofReal_im]
  rw [this, zero_add]

/-- **Continuity equation**, `∂ρ/∂t = -∂j/∂x`. -/
theorem continuity (hħ : ħ ≠ 0) (h : IsWave ħ m V Ψ Ψ₁ Ψ₂) (x t : ℝ) :
    deriv (fun s => density Ψ x s) t = -deriv (fun y => current ħ m Ψ Ψ₁ y t) x := by
  rw [(hasDerivAt_density hħ h x t).deriv, (hasDerivAt_current h x t).deriv]

/-! ## B. Probability in a bin -/

/-- **Probability in a bin.** For a wave that is smooth in `x` and `t` together,
`d/dt ∫ₐᵇ |Ψ|² = j(a) - j(b)`. -/
theorem hasDerivAt_bin (hħ : ħ ≠ 0) (h : IsWave ħ m V Ψ Ψ₁ Ψ₂)
    (hc : Continuous fun p : ℝ × ℝ => Ψ p.1 p.2) (hc₂ : Continuous fun p : ℝ × ℝ => Ψ₂ p.1 p.2)
    (a b t : ℝ) :
    HasDerivAt (fun s => ∫ x in a..b, density Ψ x s)
      (current ħ m Ψ Ψ₁ a t - current ħ m Ψ Ψ₁ b t) t := by
  have cJ : Continuous fun p : ℝ × ℝ => divergence ħ m Ψ Ψ₂ p.1 p.2 :=
    continuous_const.mul (continuous_im.comp ((continuous_conj.comp hc).mul hc₂))
  have cρ : ∀ s, Continuous fun x => density Ψ x s := fun s =>
    continuous_normSq.comp (hc.comp (continuous_id.prodMk continuous_const))
  have cJt : ∀ s, Continuous fun x => divergence ħ m Ψ Ψ₂ x s := fun s =>
    cJ.comp (continuous_id.prodMk continuous_const)
  obtain ⟨C, hC⟩ := ((isCompact_uIcc (a := a) (b := b)).prod
    (isCompact_Icc (a := t - 1) (b := t + 1))).exists_bound_of_continuousOn cJ.continuousOn
  have key := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := a) (b := b) (F := fun s x => density Ψ x s)
    (F' := fun s x => -divergence ħ m Ψ Ψ₂ x s) (x₀ := t) (s := Icc (t - 1) (t + 1))
    (bound := fun _ => C) (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun s => (cρ s).aestronglyMeasurable)
    ((cρ t).intervalIntegrable _ _) (cJt t).neg.aestronglyMeasurable
    (Eventually.of_forall fun x hx s hs => by
      rw [norm_neg]; exact hC (x, s) ⟨uIoc_subset_uIcc hx, hs⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun x _ s _ => hasDerivAt_density hħ h x s)).2
  refine key.congr_deriv ?_
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_current h x t) ((cJt t).intervalIntegrable _ _)]
  ring

/-- **Between walls the total probability is constant.** -/
theorem bin_const_of_walls (hħ : ħ ≠ 0) (h : IsWave ħ m V Ψ Ψ₁ Ψ₂)
    (hc : Continuous fun p : ℝ × ℝ => Ψ p.1 p.2) (hc₂ : Continuous fun p : ℝ × ℝ => Ψ₂ p.1 p.2)
    {a b : ℝ} (ha : ∀ t, Ψ a t = 0) (hb : ∀ t, Ψ b t = 0) (t : ℝ) :
    ∫ x in a..b, density Ψ x t = ∫ x in a..b, density Ψ x 0 := by
  have hd : ∀ t, HasDerivAt (fun s => ∫ x in a..b, density Ψ x s) 0 t := fun t => by
    have := hasDerivAt_bin hħ h hc hc₂ a b t
    simpa [current, ha, hb] using this
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-! ## C. Averages on the whole line -/

/-- What is needed at time `t` to follow the average `∫ f |Ψ|²` of a weight `f` with derivative
`f'`: the averages exist, and the rate of change is dominated near `t` by one integrable
function. -/
structure Moment (ħ m : ℝ) (Ψ Ψ₁ Ψ₂ : ℝ → ℝ → ℂ) (f f' : ℝ → ℝ) (t : ℝ) : Prop where
  /-- the average exists -/
  average : Integrable fun x => f x * density Ψ x t
  /-- measurability for nearby times -/
  meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x => f x * density Ψ x s) volume
  /-- domination for nearby times -/
  dominated : ∃ g : ℝ → ℝ, Integrable g ∧
    ∃ s ∈ 𝓝 t, ∀ x, ∀ τ ∈ s, ‖f x * divergence ħ m Ψ Ψ₂ x τ‖ ≤ g x
  /-- measurability of the rate -/
  meas' : AEStronglyMeasurable (fun x => f x * divergence ħ m Ψ Ψ₂ x t) volume
  /-- the average of the flow exists -/
  flow : Integrable fun x => f' x * current ħ m Ψ Ψ₁ x t
  /-- the edge term dies out -/
  edge : Integrable fun x => f x * current ħ m Ψ Ψ₁ x t

/-- **Averages follow the current.** `d/dt ∫ f |Ψ|² = ∫ f' j`. -/
theorem hasDerivAt_moment (hħ : ħ ≠ 0) (h : IsWave ħ m V Ψ Ψ₁ Ψ₂) {f f' : ℝ → ℝ}
    (df : ∀ x, HasDerivAt f (f' x) x) {t : ℝ} (hM : Moment ħ m Ψ Ψ₁ Ψ₂ f f' t) :
    HasDerivAt (fun s => ∫ x, f x * density Ψ x s) (∫ x, f' x * current ħ m Ψ Ψ₁ x t) t := by
  obtain ⟨g, hg, s, hs, hb⟩ := hM.dominated
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s x => f x * density Ψ x s) (F' := fun s x => -(f x * divergence ħ m Ψ Ψ₂ x s))
    (x₀ := t) (bound := g) hs hM.meas hM.average hM.meas'.neg
    (Eventually.of_forall fun x τ hτ => by rw [norm_neg]; exact hb x τ hτ) hg
    (Eventually.of_forall fun x τ _ =>
      ((hasDerivAt_density hħ h x τ).const_mul (f x)).congr_deriv (by ring))
  refine key.2.congr_deriv ?_
  have hi : Integrable fun x => f x * divergence ħ m Ψ Ψ₂ x t := by simpa using key.1.neg
  have hp := integral_mul_deriv_eq_deriv_mul_of_integrable (u := f) (u' := f')
    (v := fun x => current ħ m Ψ Ψ₁ x t) (v' := fun x => divergence ħ m Ψ Ψ₂ x t)
    (fun x _ => df x) (fun x _ => hasDerivAt_current h x t) hi hM.flow hM.edge
  rw [integral_neg, hp, neg_neg]

/-- **Total probability is constant** for a wave that decays as `Moment` asks with `f = 1`. -/
theorem total_probability_const (hħ : ħ ≠ 0) (h : IsWave ħ m V Ψ Ψ₁ Ψ₂)
    (hM : ∀ t, Moment ħ m Ψ Ψ₁ Ψ₂ (fun _ => 1) (fun _ => 0) t) (t : ℝ) :
    ∫ x, density Ψ x t = ∫ x, density Ψ x 0 := by
  have hd : ∀ t, HasDerivAt (fun s => ∫ x, density Ψ x s) 0 t := fun t => by
    simpa using hasDerivAt_moment hħ h (fun x => hasDerivAt_const x (1 : ℝ)) (hM t)
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-! ## D. Ehrenfest's theorem -/

/-- The mean position `∫ x |Ψ|²`. -/
noncomputable def meanX (Ψ : ℝ → ℝ → ℂ) (t : ℝ) : ℝ := ∫ x, x * density Ψ x t

/-- The mean momentum `∫ ħ Im(Ψ* Ψ₁)`; see `integral_momentum_eq`. -/
noncomputable def meanP (ħ : ℝ) (Ψ Ψ₁ : ℝ → ℝ → ℂ) (t : ℝ) : ℝ :=
  ∫ x, ħ * (conj (Ψ x t) * Ψ₁ x t).im

lemma m_mul_current (hm : m ≠ 0) (x t : ℝ) :
    m * current ħ m Ψ Ψ₁ x t = ħ * (conj (Ψ x t) * Ψ₁ x t).im := by
  rw [current]; field_simp

/-- `⟨p⟩ = ∫ Ψ* (-iħ ∂Ψ/∂x)` is real for a decaying wave and equals `meanP`. -/
theorem integral_momentum_eq (h : IsWave ħ m V Ψ Ψ₁ Ψ₂) (t : ℝ)
    (h1 : Integrable fun x => conj (Ψ x t) * Ψ₁ x t) (h2 : Integrable fun x => density Ψ x t) :
    ∫ x, conj (Ψ x t) * (-(I * ħ) * Ψ₁ x t) = (meanP ħ Ψ Ψ₁ t : ℂ) := by
  have hre : ∫ x, (conj (Ψ x t) * Ψ₁ x t).re = 0 := by
    have hd : ∀ x, HasDerivAt (fun x => density Ψ x t / 2) (conj (Ψ x t) * Ψ₁ x t).re x :=
      fun x => by
        have e : (fun x => density Ψ x t / 2) = fun x => (conj (Ψ x t) * Ψ x t).re / 2 := by
          funext x; simp [density, normSq_apply]
        rw [e]
        refine ((hasDerivAt_re_conj_mul (h.dx x t) (h.dx x t)).div_const 2).congr_deriv ?_
        simp; ring
    exact integral_eq_zero_of_hasDerivAt_of_integrable hd h1.re (h2.div_const 2)
  have h3 : ∫ x, conj (Ψ x t) * Ψ₁ x t = ((∫ x, (conj (Ψ x t) * Ψ₁ x t).im : ℝ) : ℂ) * I := by
    have := integral_re_add_im (𝕜 := ℂ) h1
    rw [← this]
    change ((∫ x, (conj (Ψ x t) * Ψ₁ x t).re : ℝ) : ℂ) + _ = _
    rw [hre, ofReal_zero, zero_add]; rfl
  have h4 : ∀ x, conj (Ψ x t) * (-(I * ħ) * Ψ₁ x t) = -(I * ħ) * (conj (Ψ x t) * Ψ₁ x t) :=
    fun x => by ring
  simp_rw [h4]
  rw [integral_const_mul, h3, meanP, integral_const_mul]
  push_cast
  linear_combination (-(ħ : ℂ) * ((∫ x, (conj (Ψ x t) * Ψ₁ x t).im : ℝ) : ℂ)) * I_sq

/-- **Ehrenfest, position.** `m d⟨x⟩/dt = ⟨p⟩`. -/
theorem ehrenfest_position (hħ : ħ ≠ 0) (hm : m ≠ 0) (h : IsWave ħ m V Ψ Ψ₁ Ψ₂) {t : ℝ}
    (hM : Moment ħ m Ψ Ψ₁ Ψ₂ (fun x => x) (fun _ => 1) t) :
    HasDerivAt (meanX Ψ) (meanP ħ Ψ Ψ₁ t / m) t := by
  refine (hasDerivAt_moment hħ h (fun x => hasDerivAt_id' x) hM).congr_deriv ?_
  simp only [one_mul]
  rw [eq_div_iff hm, mul_comm, ← integral_const_mul, meanP]
  congr 1; funext x; exact m_mul_current hm x t

/-- The momentum flow `(ħ²/2m) (Re(Ψ* Ψ₂) - |Ψ₁|²)`. -/
noncomputable def momentumFlow (ħ m : ℝ) (Ψ Ψ₁ Ψ₂ : ℝ → ℝ → ℂ) (x t : ℝ) : ℝ :=
  ħ ^ 2 / (2 * m) * ((conj (Ψ x t) * Ψ₂ x t).re - normSq (Ψ₁ x t))

/-- The derivative `(ħ²/2m) Re(Ψ* Ψ₃ - Ψ₂* Ψ₁)` of the momentum flow. -/
noncomputable def momentumFlow' (ħ m : ℝ) (Ψ Ψ₁ Ψ₂ Ψ₃ : ℝ → ℝ → ℂ) (x t : ℝ) : ℝ :=
  ħ ^ 2 / (2 * m) * ((conj (Ψ x t) * Ψ₃ x t).re - (conj (Ψ₂ x t) * Ψ₁ x t).re)

lemma hasDerivAt_momentumFlow (h : IsWave ħ m V Ψ Ψ₁ Ψ₂)
    (d₃ : ∀ x t, HasDerivAt (fun y => Ψ₂ y t) (Ψ₃ x t) x) (x t : ℝ) :
    HasDerivAt (fun y => momentumFlow ħ m Ψ Ψ₁ Ψ₂ y t) (momentumFlow' ħ m Ψ Ψ₁ Ψ₂ Ψ₃ x t) x := by
  have e : (fun y => normSq (Ψ₁ y t)) = fun y => (conj (Ψ₁ y t) * Ψ₁ y t).re := by
    funext y; simp [normSq_apply]
  have h1 := hasDerivAt_re_conj_mul (h.dx x t) (d₃ x t)
  have h2 := hasDerivAt_re_conj_mul (h.dxx x t) (h.dxx x t)
  rw [← e] at h2
  refine ((h1.sub h2).const_mul (ħ ^ 2 / (2 * m))).congr_deriv ?_
  rw [momentumFlow']; congr 1; simp; ring

/-- **The momentum density** changes at the rate `-V' |Ψ|²` plus the derivative of the momentum
flow. -/
theorem hasDerivAt_momentum_density (hħ : ħ ≠ 0) (h : IsWave ħ m V Ψ Ψ₁ Ψ₂)
    (dt₁ : ∀ x t, HasDerivAt (fun s => Ψ₁ x s)
      (rate ħ m (V x) (Ψ₁ x t) (Ψ₃ x t) - I / ħ * (V' x * Ψ x t)) t) (x t : ℝ) :
    HasDerivAt (fun s => ħ * (conj (Ψ x s) * Ψ₁ x s).im)
      (-(V' x * density Ψ x t) + momentumFlow' ħ m Ψ Ψ₁ Ψ₂ Ψ₃ x t) t := by
  refine ((hasDerivAt_im_conj_mul (h.dt x t) (dt₁ x t)).const_mul ħ).congr_deriv ?_
  have hr : ∀ y y₂ : ℂ, rate ħ m (V x) y y₂ =
      ((ħ / (2 * m) : ℝ) : ℂ) * I * y₂ - ((V x / ħ : ℝ) : ℂ) * I * y := fun y y₂ => by
    have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
    rw [rate]; push_cast
    rcases eq_or_ne m 0 with rfl | hm
    · simp; field_simp
    · have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      field_simp; ring
  have hv : I / (ħ : ℂ) * (V' x * Ψ x t) = ((V' x / ħ : ℝ) : ℂ) * I * Ψ x t := by
    push_cast; ring
  rw [hr, hr, hv, density, momentumFlow', normSq_apply]
  simp only [map_sub, map_mul, conj_ofReal, conj_I, add_im, sub_re, mul_re, neg_re, neg_im, I_re,
    I_im, ofReal_re, ofReal_im, conj_re, conj_im, sub_im, mul_im]
  field_simp
  ring

/-- **Ehrenfest, momentum.** `d⟨p⟩/dt = -⟨V'⟩`. The wave has a third `x` derivative `Ψ₃`, its slope
obeys the `x` derivative of the equation, the momentum flow dies out at both ends, and the rate is
dominated near `t`. -/
theorem ehrenfest_momentum (hħ : ħ ≠ 0) (h : IsWave ħ m V Ψ Ψ₁ Ψ₂)
    (d₃ : ∀ x t, HasDerivAt (fun y => Ψ₂ y t) (Ψ₃ x t) x)
    (dt₁ : ∀ x t, HasDerivAt (fun s => Ψ₁ x s)
      (rate ħ m (V x) (Ψ₁ x t) (Ψ₃ x t) - I / ħ * (V' x * Ψ x t)) t) {t : ℝ}
    (hp : Integrable fun x => ħ * (conj (Ψ x t) * Ψ₁ x t).im)
    (hmeas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun x => ħ * (conj (Ψ x s) * Ψ₁ x s).im) volume)
    (hf : Integrable fun x => V' x * density Ψ x t)
    (hS : Integrable fun x => momentumFlow ħ m Ψ Ψ₁ Ψ₂ x t)
    (hS' : Integrable fun x => momentumFlow' ħ m Ψ Ψ₁ Ψ₂ Ψ₃ x t)
    (hdom : ∃ g : ℝ → ℝ, Integrable g ∧ ∃ s ∈ 𝓝 t, ∀ x, ∀ τ ∈ s,
      ‖-(V' x * density Ψ x τ) + momentumFlow' ħ m Ψ Ψ₁ Ψ₂ Ψ₃ x τ‖ ≤ g x) :
    HasDerivAt (meanP ħ Ψ Ψ₁) (-∫ x, V' x * density Ψ x t) t := by
  obtain ⟨g, hg, s, hs, hb⟩ := hdom
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s x => ħ * (conj (Ψ x s) * Ψ₁ x s).im)
    (F' := fun s x => -(V' x * density Ψ x s) + momentumFlow' ħ m Ψ Ψ₁ Ψ₂ Ψ₃ x s)
    (x₀ := t) (bound := g) hs hmeas hp (hf.neg.add hS').aestronglyMeasurable
    (Eventually.of_forall fun x τ hτ => hb x τ hτ) hg
    (Eventually.of_forall fun x τ _ => hasDerivAt_momentum_density hħ h dt₁ x τ)
  refine key.2.congr_deriv ?_
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x => hasDerivAt_momentumFlow (Ψ₃ := Ψ₃) h d₃ x t) hS' hS
  have e1 := integral_add hf.neg hS'
  simp only [Pi.neg_apply] at e1
  rw [e1, h0, add_zero, integral_neg]

/-! ## E. The width of a wave -/

/-- **Rate of change of the width.** With `X = ⟨x⟩`, `d(⟨x²⟩ - ⟨x⟩²)/dt = 2 ∫ (x - X) j`. For a real
wave this is zero, since `j = 0`. -/
theorem hasDerivAt_spread_sq (hħ : ħ ≠ 0) (h : IsWave ħ m V Ψ Ψ₁ Ψ₂) {t : ℝ}
    (hM : Moment ħ m Ψ Ψ₁ Ψ₂ (fun x => x) (fun _ => 1) t)
    (hM2 : Moment ħ m Ψ Ψ₁ Ψ₂ (fun x => x ^ 2) (fun x => 2 * x) t) :
    HasDerivAt (fun s => (∫ x, x ^ 2 * density Ψ x s) - meanX Ψ s ^ 2)
      (2 * ∫ x, (x - meanX Ψ t) * current ħ m Ψ Ψ₁ x t) t := by
  have h1 := hasDerivAt_moment hħ h (fun x => hasDerivAt_id' x) hM
  have h2 := hasDerivAt_moment hħ h (fun x => by simpa using hasDerivAt_pow 2 x) hM2
  refine (h2.sub (h1.pow 2)).congr_deriv ?_
  have e1 : Integrable fun x => x * current ħ m Ψ Ψ₁ x t := hM.edge
  have e2 : Integrable fun x => current ħ m Ψ Ψ₁ x t := by simpa using hM.flow
  simp only [one_mul, sub_mul, mul_assoc]
  rw [integral_sub e1 (e2.const_mul _), integral_const_mul, integral_const_mul]
  simp only [meanX]
  push_cast; ring

/-- **The overlap of the two deviations.** `Re⟨(x-X)Ψ, (p-P)Ψ⟩ = m ∫ (x - X) j` when `X = ⟨x⟩` and
`Ψ` is normalised. With `hasDerivAt_spread_sq` it is `(m/2) d(Δx)²/dt`. -/
theorem re_inner_deviation (hm : m ≠ 0) (P : ℝ) {t : ℝ}
    (hn : ∫ x, density Ψ x t = 1) (hρ : Integrable fun x => density Ψ x t)
    (hx : Integrable fun x => x * density Ψ x t)
    (hj : Integrable fun x => (x - meanX Ψ t) * current ħ m Ψ Ψ₁ x t) :
    ∫ x, (conj (((x - meanX Ψ t : ℝ) : ℂ) * Ψ x t) *
      (-(I * ħ) * Ψ₁ x t - P * Ψ x t)).re =
      m * ∫ x, (x - meanX Ψ t) * current ħ m Ψ Ψ₁ x t := by
  have h : ∀ x, (conj (((x - meanX Ψ t : ℝ) : ℂ) * Ψ x t) *
      (-(I * ħ) * Ψ₁ x t - P * Ψ x t)).re =
      m * ((x - meanX Ψ t) * current ħ m Ψ Ψ₁ x t) -
        P * (x * density Ψ x t - meanX Ψ t * density Ψ x t) := fun x => by
    have h1 := m_mul_current (ħ := ħ) (Ψ := Ψ) (Ψ₁ := Ψ₁) hm x t
    rw [show m * ((x - meanX Ψ t) * current ħ m Ψ Ψ₁ x t) =
      (x - meanX Ψ t) * (m * current ħ m Ψ Ψ₁ x t) by ring, h1, density, normSq_apply]
    simp only [map_mul, conj_ofReal, mul_re, mul_im, sub_re, sub_im, neg_re, neg_im, I_re, I_im,
      ofReal_re, ofReal_im, conj_re, conj_im]
    ring
  simp_rw [h]
  have i1 : Integrable fun x => meanX Ψ t * density Ψ x t := hρ.const_mul _
  have i2 : Integrable fun x => x * density Ψ x t - meanX Ψ t * density Ψ x t := hx.sub i1
  rw [integral_sub (hj.const_mul m) (i2.const_mul P), integral_const_mul,
    integral_const_mul, integral_sub hx i1, integral_const_mul, hn]
  simp [meanX]

/-! ## F. Two equations of motion -/

/-- **A spring.** If `X' = P/m` and `P' = -mω² X`, the centre moves as the classical ball:
`X(t) = X(0) cos ωt + (P(0)/mω) sin ωt`. For `V = mω²x²/2` the mean force `-⟨V'⟩` is
`-mω²⟨x⟩`. -/
theorem spring_motion {ω : ℝ} (hm : m ≠ 0) (hω : ω ≠ 0) {X P : ℝ → ℝ}
    (hX : ∀ t, HasDerivAt X (P t / m) t) (hP : ∀ t, HasDerivAt P (-(m * ω ^ 2 * X t)) t) (t : ℝ) :
    X t = X 0 * Real.cos (ω * t) + P 0 / (m * ω) * Real.sin (ω * t) := by
  have hw : ∀ t, HasDerivAt (fun y => ω * y) ω t := fun t => by
    simpa using (hasDerivAt_id t).const_mul ω
  have ha : ∀ t, HasDerivAt (fun t => X t * Real.cos (ω * t) - P t / (m * ω) * Real.sin (ω * t))
      0 t := fun t => by
    refine (((hX t).mul (hw t).cos).sub (((hP t).div_const (m * ω)).mul (hw t).sin)).congr_deriv ?_
    field_simp; ring
  have hb : ∀ t, HasDerivAt (fun t => X t * Real.sin (ω * t) + P t / (m * ω) * Real.cos (ω * t))
      0 t := fun t => by
    refine (((hX t).mul (hw t).sin).add (((hP t).div_const (m * ω)).mul (hw t).cos)).congr_deriv ?_
    field_simp; ring
  have ea := is_const_of_deriv_eq_zero (fun s => (ha s).differentiableAt) (fun s => (ha s).deriv) t 0
  have eb := is_const_of_deriv_eq_zero (fun s => (hb s).differentiableAt) (fun s => (hb s).deriv) t 0
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, sub_zero, zero_add] at ea eb
  rw [← ea, ← eb]
  linear_combination -X t * Real.cos_sq_add_sin_sq (ω * t)

/-- **A uniform force.** If `X' = P/m` and `P' = F`, then `P(t) = P(0) + Ft` and
`X(t) = X(0) + P(0)t/m + Ft²/2m`, whatever the shape of the wave. -/
theorem uniform_force_motion (hm : m ≠ 0) {F : ℝ} {X P : ℝ → ℝ}
    (hX : ∀ t, HasDerivAt X (P t / m) t) (hP : ∀ t, HasDerivAt P F t) (t : ℝ) :
    P t = P 0 + F * t ∧ X t = X 0 + P 0 * t / m + F * t ^ 2 / (2 * m) := by
  have h1 : ∀ t, P t = P 0 + F * t := fun t => by
    have hd : ∀ t, HasDerivAt (fun t => P t - F * t) 0 t := fun t =>
      ((hP t).sub ((hasDerivAt_id t).const_mul F)).congr_deriv (by ring)
    have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
    simp only [mul_zero, sub_zero] at this; linarith
  refine ⟨h1 t, ?_⟩
  have hd : ∀ t, HasDerivAt (fun t => X t - (P 0 * t / m + F * t ^ 2 / (2 * m))) 0 t := fun t => by
    refine ((hX t).sub ((((hasDerivAt_id t).const_mul (P 0)).div_const m).add
      (((hasDerivAt_pow 2 t).const_mul F).div_const (2 * m)))).congr_deriv ?_
    rw [h1 t]; push_cast; field_simp; ring
  have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simp only [mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    sub_zero] at this
  linarith

/-- **A uniform force on every shape.** For `V' = -F` and a normalised wave, the mean force is `F`,
so the hypotheses of `uniform_force_motion` follow from the two Ehrenfest theorems. -/
theorem mean_uniform_force (F : ℝ) {t : ℝ} (hn : ∫ x, density Ψ x t = 1) :
    -∫ x, (-F) * density Ψ x t = F := by
  rw [integral_const_mul, hn]; ring

/-! ## G. Separation of variables -/

/-- **One constant.** Let `h` be the function `Hψ`. If `iħ ψ(x) f'(t) = h(x) f(t)` for all `x`, `t`
and the product is not identically zero, there is one number `E` with `iħ f' = E f` and
`h = E ψ`. -/
theorem separation {ψ h f f' : ℝ → ℂ} (hs : ∀ x t, I * ħ * (ψ x * f' t) = h x * f t)
    {x₀ t₀ : ℝ} (hx : ψ x₀ ≠ 0) (ht : f t₀ ≠ 0) :
    ∃ E : ℂ, (∀ t, I * ħ * f' t = E * f t) ∧ ∀ x, h x = E * ψ x := by
  refine ⟨h x₀ / ψ x₀, fun t => ?_, fun x => ?_⟩
  · have := hs x₀ t
    field_simp
    linear_combination this
  · have h1 : ∀ t, I * ħ * f' t = h x₀ / ψ x₀ * f t := fun t => by
      have := hs x₀ t
      field_simp
      linear_combination this
    have h2 := hs x t₀
    refine mul_right_cancel₀ ht ?_
    linear_combination -h2 + ψ x * h1 t₀

/-- The factor in time is `f(t) = f(0) e^{-iEt/ħ}`. -/
theorem separated_time (hħ : ħ ≠ 0) {E : ℂ} {f f' : ℝ → ℂ} (df : ∀ t, HasDerivAt f (f' t) t)
    (h : ∀ t, I * ħ * f' t = E * f t) (t : ℝ) : f t = f 0 * exp (-(I * E / ħ) * t) := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have h1 : ∀ t, f' t = -(I * E / ħ) * f t := fun t => by
    have e : I * (ħ : ℂ) * f' t * (-(I / ħ)) = f' t := by
      field_simp; linear_combination (-f' t) * I_sq
    rw [← e, h t]; ring
  have he : ∀ (a : ℂ) (t : ℝ), HasDerivAt (fun t : ℝ => exp (a * t)) (a * exp (a * t)) t :=
    fun a t => by
      have h2 : HasDerivAt (fun z : ℂ => exp (a * z)) (exp (a * t) * a) (t : ℂ) := by
        simpa using ((hasDerivAt_id (t : ℂ)).const_mul a).cexp
      simpa [mul_comm] using h2.comp_ofReal
  have hd : ∀ t, HasDerivAt (fun t : ℝ => f t * exp ((I * E / ħ) * t)) 0 t := fun t =>
    ((df t).mul (he (I * E / ħ) t)).congr_deriv (by rw [h1 t]; ring)
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simp only [ofReal_zero, mul_zero, exp_zero, mul_one] at hc
  rw [← hc, mul_assoc, ← exp_add]
  simp

end PhyslibQuantumMechanics.Flow
