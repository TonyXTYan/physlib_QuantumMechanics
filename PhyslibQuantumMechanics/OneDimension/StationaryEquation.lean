/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The time-independent Schrödinger equation on a line

## Overview

The equation `-(ħ²/2m) ψ'' + V ψ = E ψ` is written as `ψ'' = κ (V - E) ψ` with `κ = 2m/ħ²`, for
complex `ψ` and real `V`, `E`.

## Key results

* `IsSolution.reflect`, `IsSolution.conj` : the reflected wave solves the reflected potential, and
  the complex conjugate of a solution is a solution.
* `solution_above`, `solution_level`, `solution_below` : for a constant potential every solution is
  a sum of a sine and a cosine (`E > V`), a straight line (`E = V`), or a sum of two exponentials
  (`E < V`).
* `eq_zero_of_initial`, `wronskian_const`, `proportional_of_wronskian_eq_zero` : for continuous `V`
  a solution is fixed by its value and slope at one point, the Wronskian of two solutions with the
  same energy is constant, and if it is zero the two are multiples of each other. Thus a common vanishing wall
  fixes the wave up to scale at a given energy.
* `parity_of_level` : in an even potential, a level whose wave vanishes at `±a` is even or odd.
* `energy_diff_mul_integral`, `orthogonal_of_walls` : `(E_v - E_u) ∫ u* v` equals the end terms
  `-(1/κ)[u* v' - u*' v]`, so waves of different energies are orthogonal when both vanish at both walls.
* `integral_kinetic_eq`, `integral_energy_eq` : `∫ ψ* (-ψ'') = ∫ |ψ'|²` between walls.
* `kinetic_end_terms`, `momentum_end_terms` : the end terms that decide if `p` and `p²` are
  symmetric on an interval.
* `virial` : `2 ∫ |ψ'|² - κ ∫ x V' |ψ|²` equals an end term, and `virial_line` : it is zero when the
  end term dies out, so `2⟨T⟩ = ⟨x V'⟩`.

## Hypotheses

Solutions are twice differentiable functions on the whole line. `V` is continuous where uniqueness
is used, and continuously differentiable in the virial theorem.
-/

namespace PhyslibQuantumMechanics.Stationary

open Set MeasureTheory Filter
open scoped ComplexConjugate Topology NNReal

/-- `ψ` with derivative `ψ'` solves `ψ'' = κ (V - E) ψ`. With `κ = 2m/ħ²` this is
`-(ħ²/2m) ψ'' + V ψ = E ψ`. -/
structure IsSolution (κ : ℝ) (V : ℝ → ℝ) (E : ℝ) (ψ ψ' : ℝ → ℂ) : Prop where
  /-- `ψ'` is the derivative of `ψ`. -/
  deriv₁ : ∀ x, HasDerivAt ψ (ψ' x) x
  /-- The equation for the second derivative. -/
  deriv₂ : ∀ x, HasDerivAt ψ' (((κ * (V x - E) : ℝ) : ℂ) * ψ x) x

variable {κ : ℝ} {V : ℝ → ℝ} {E : ℝ} {ψ ψ' φ φ' : ℝ → ℂ}

/-- With `κ = 2m/ħ²`, `ψ'' = κ(V - E)ψ` is the Schrödinger equation. -/
theorem schrodinger_iff {ħ m : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (v e : ℝ) (y y₂ : ℂ) :
    y₂ = ((2 * m / ħ ^ 2 * (v - e) : ℝ) : ℂ) * y ↔
      -((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * y₂ + v * y = e * y := by
  have h1 : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have h2 : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  push_cast
  constructor
  · intro h; rw [h]; field_simp; ring
  · intro h
    have h3 : (ħ : ℂ) ^ 2 / (2 * m) * y₂ = (v - e) * y := by linear_combination -h
    calc y₂ = 2 * m / (ħ : ℂ) ^ 2 * ((ħ : ℂ) ^ 2 / (2 * m) * y₂) := by field_simp
      _ = _ := by rw [h3]; ring

/-! ## A. New solutions from old -/

/-- **Reflection.** `ψ(-x)` solves the equation with potential `V(-x)`. -/
theorem IsSolution.reflect (h : IsSolution κ V E ψ ψ') :
    IsSolution κ (fun x => V (-x)) E (fun x => ψ (-x)) (fun x => -ψ' (-x)) where
  deriv₁ x := by
    simpa [Function.comp_def] using (h.deriv₁ (-x)).scomp x (hasDerivAt_neg x)
  deriv₂ x :=
    ((h.deriv₂ (-x)).scomp x (hasDerivAt_neg x)).fun_neg.congr_deriv (by simp)

/-- In an even potential `ψ(-x)` solves the same equation. -/
theorem IsSolution.reflect_of_even (h : IsSolution κ V E ψ ψ') (hV : ∀ x, V (-x) = V x) :
    IsSolution κ V E (fun x => ψ (-x)) (fun x => -ψ' (-x)) := by
  have := h.reflect
  rwa [show (fun x => V (-x)) = V from funext hV] at this

lemma hasDerivAt_conj {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun x => conj (f x)) (conj f') x :=
  (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x h)

/-- **Conjugation.** For real `V` and `E` the complex conjugate of a solution is a solution. -/
theorem IsSolution.conj (h : IsSolution κ V E ψ ψ') :
    IsSolution κ V E (fun x => conj (ψ x)) (fun x => conj (ψ' x)) where
  deriv₁ x := hasDerivAt_conj (h.deriv₁ x)
  deriv₂ x := by
    have := hasDerivAt_conj (h.deriv₂ x)
    rwa [map_mul, Complex.conj_ofReal] at this

/-- Sums and multiples of solutions are solutions. -/
theorem IsSolution.linear (h : IsSolution κ V E ψ ψ') (h' : IsSolution κ V E φ φ') (a b : ℂ) :
    IsSolution κ V E (fun x => a * ψ x + b * φ x) (fun x => a * ψ' x + b * φ' x) where
  deriv₁ x := ((h.deriv₁ x).const_mul a).add ((h'.deriv₁ x).const_mul b)
  deriv₂ x := (((h.deriv₂ x).const_mul a).add ((h'.deriv₂ x).const_mul b)).congr_deriv (by ring)

lemma IsSolution.continuous (h : IsSolution κ V E ψ ψ') : Continuous ψ :=
  continuous_iff_continuousAt.mpr fun x => (h.deriv₁ x).continuousAt

lemma IsSolution.continuous' (h : IsSolution κ V E ψ ψ') : Continuous ψ' :=
  continuous_iff_continuousAt.mpr fun x => (h.deriv₂ x).continuousAt

/-! ## B. A constant potential -/

lemma eq_const {f : ℝ → ℂ} (h : ∀ x, HasDerivAt f 0 x) (x : ℝ) : f x = f 0 :=
  is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) x 0

/-- **Energy above the potential.** If `κ(V - E) = -k²` with `k ≠ 0`, every solution is
`ψ(0) cos kx + (ψ'(0)/k) sin kx`. -/
theorem solution_above {V₀ k : ℝ} (hk : k ≠ 0) (hE : κ * (V₀ - E) = -k ^ 2)
    (h : IsSolution κ (fun _ => V₀) E ψ ψ') (x : ℝ) :
    ψ x = ψ 0 * (Real.cos (k * x) : ℂ) + ψ' 0 / k * (Real.sin (k * x) : ℂ) := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hc : ∀ x, HasDerivAt (fun x : ℝ => (Real.cos (k * x) : ℂ))
      ((-(k * Real.sin (k * x)) : ℝ) : ℂ) x := fun x => by
    have h1 : HasDerivAt (fun y => k * y) k x := by simpa using (hasDerivAt_id x).const_mul k
    simpa [mul_comm] using h1.cos.ofReal_comp
  have hs : ∀ x, HasDerivAt (fun x : ℝ => (Real.sin (k * x) : ℂ))
      ((k * Real.cos (k * x) : ℝ) : ℂ) x := fun x => by
    have h1 : HasDerivAt (fun y => k * y) k x := by simpa using (hasDerivAt_id x).const_mul k
    simpa [mul_comm] using h1.sin.ofReal_comp
  have h2 : ∀ x, HasDerivAt ψ' (((-k ^ 2 : ℝ) : ℂ) * ψ x) x := fun x => by
    have := h.deriv₂ x; rwa [hE] at this
  have ha : ∀ x, HasDerivAt (fun x => ψ x * (Real.cos (k * x) : ℂ) -
      ψ' x / k * (Real.sin (k * x) : ℂ)) 0 x := fun x => by
    refine (((h.deriv₁ x).mul (hc x)).sub (((h2 x).div_const (k : ℂ)).mul (hs x))).congr_deriv ?_
    push_cast; field_simp; ring
  have hb : ∀ x, HasDerivAt (fun x => ψ x * (Real.sin (k * x) : ℂ) +
      ψ' x / k * (Real.cos (k * x) : ℂ)) 0 x := fun x => by
    refine (((h.deriv₁ x).mul (hs x)).add (((h2 x).div_const (k : ℂ)).mul (hc x))).congr_deriv ?_
    push_cast; field_simp; ring
  have ea := eq_const ha x
  have eb := eq_const hb x
  have h1 : (Real.cos (k * x) : ℂ) ^ 2 + (Real.sin (k * x) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (k * x)
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero,
    mul_one, sub_zero, zero_add] at ea eb
  rw [← ea, ← eb]
  linear_combination -ψ x * h1

/-- **Energy equal to the potential.** Every solution is the straight line `ψ(0) + ψ'(0) x`. -/
theorem solution_level (h : IsSolution κ (fun _ => E) E ψ ψ') (x : ℝ) :
    ψ x = ψ 0 + ψ' 0 * x := by
  have h2 : ∀ x, HasDerivAt ψ' 0 x := fun x => by simpa using h.deriv₂ x
  have e2 := eq_const h2
  have h1 : ∀ x, HasDerivAt (fun x : ℝ => ψ x - ψ' 0 * x) 0 x := fun x => by
    refine ((h.deriv₁ x).sub ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (ψ' 0))).congr_deriv
      ?_
    simp [e2 x]
  have e1 := eq_const h1 x
  simp only [Complex.ofReal_zero, mul_zero, sub_zero] at e1
  linear_combination e1

/-- **Energy below the potential.** If `κ(V - E) = q²` with `q ≠ 0`, every solution is
`A e^{qx} + B e^{-qx}` with `A, B = (ψ(0) ± ψ'(0)/q)/2`. -/
theorem solution_below {V₀ q : ℝ} (hq : q ≠ 0) (hE : κ * (V₀ - E) = q ^ 2)
    (h : IsSolution κ (fun _ => V₀) E ψ ψ') (x : ℝ) :
    ψ x = (ψ 0 + ψ' 0 / q) / 2 * (Real.exp (q * x) : ℂ) +
      (ψ 0 - ψ' 0 / q) / 2 * (Real.exp (-q * x) : ℂ) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have he : ∀ (a x : ℝ), HasDerivAt (fun x : ℝ => (Real.exp (a * x) : ℂ))
      ((a * Real.exp (a * x) : ℝ) : ℂ) x := fun a x => by
    have h1 : HasDerivAt (fun y => a * y) a x := by simpa using (hasDerivAt_id x).const_mul a
    simpa [mul_comm] using h1.exp.ofReal_comp
  have h2 : ∀ x, HasDerivAt ψ' (((q ^ 2 : ℝ) : ℂ) * ψ x) x := fun x => by
    have := h.deriv₂ x; rwa [hE] at this
  have ha : ∀ x, HasDerivAt (fun x => (ψ x + ψ' x / q) * (Real.exp (-q * x) : ℂ)) 0 x := fun x => by
    refine (((h.deriv₁ x).add ((h2 x).div_const (q : ℂ))).mul (he (-q) x)).congr_deriv ?_
    simp only [Pi.add_apply]; push_cast; field_simp; ring
  have hb : ∀ x, HasDerivAt (fun x => (ψ x - ψ' x / q) * (Real.exp (q * x) : ℂ)) 0 x := fun x => by
    refine (((h.deriv₁ x).sub ((h2 x).div_const (q : ℂ))).mul (he q x)).congr_deriv ?_
    simp only [Pi.sub_apply]; push_cast; field_simp; ring
  have ea := eq_const ha x
  have eb := eq_const hb x
  have h1 : (Real.exp (q * x) : ℂ) * (Real.exp (-q * x) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  simp only [mul_zero, Real.exp_zero, Complex.ofReal_one, mul_one] at ea eb
  rw [← ea, ← eb]
  linear_combination -ψ x * h1

/-! ## C. Uniqueness and the Wronskian -/

/-- **A solution is fixed by its value and slope at one point.** For continuous `V`, a solution with
`ψ(x₀) = ψ'(x₀) = 0` is zero everywhere. -/
theorem eq_zero_of_initial (hV : Continuous V) (h : IsSolution κ V E ψ ψ') {x₀ : ℝ}
    (h0 : ψ x₀ = 0) (h0' : ψ' x₀ = 0) (x : ℝ) : ψ x = 0 := by
  set v : ℝ → ℂ × ℂ → ℂ × ℂ := fun t p => (p.2, ((κ * (V t - E) : ℝ) : ℂ) * p.1) with hv
  set R := |x - x₀| + 1 with hR
  have hRpos : 0 < R := by positivity
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := x₀ - R) (b := x₀ + R)).exists_bound_of_continuousOn
    (f := fun t => κ * (V t - E)) (by fun_prop)
  set K : ℝ≥0 := Real.toNNReal (max C 0 + 1)
  have hK : (K : ℝ) = max C 0 + 1 := Real.coe_toNNReal _ (by positivity)
  have hlip : ∀ t ∈ Ioo (x₀ - R) (x₀ + R), LipschitzOnWith K (v t) univ := fun t ht => by
    refine LipschitzOnWith.of_dist_le_mul fun p _ q _ => ?_
    have h1 : dist (v t p).1 (v t q).1 ≤ K * dist p q := by
      rw [hK]
      have : dist p.2 q.2 ≤ dist p q := le_max_right _ _
      have h2 : 0 ≤ max C 0 := le_max_right _ _
      have h3 : 0 ≤ dist p q := dist_nonneg
      change dist p.2 q.2 ≤ _
      nlinarith
    have h2 : dist (v t p).2 (v t q).2 ≤ K * dist p q := by
      change dist (((κ * (V t - E) : ℝ) : ℂ) * p.1) (((κ * (V t - E) : ℝ) : ℂ) * q.1) ≤ _
      rw [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real, ← dist_eq_norm, hK]
      have h3 : dist p.1 q.1 ≤ dist p q := le_max_left _ _
      have h4 := hC t (Ioo_subset_Icc_self ht)
      have h5 : ‖κ * (V t - E)‖ ≤ max C 0 + 1 := h4.trans ((le_max_left _ _).trans (by linarith))
      exact mul_le_mul h5 h3 dist_nonneg (by positivity)
    exact max_le h1 h2
  have hs : ∀ t, HasDerivAt (fun t => (ψ t, ψ' t)) (v t (ψ t, ψ' t)) t := fun t =>
    (h.deriv₁ t).prodMk (h.deriv₂ t)
  have hz : ∀ t, HasDerivAt (fun _ : ℝ => ((0 : ℂ), (0 : ℂ))) (v t (0, 0)) t := fun t =>
    (hasDerivAt_const t ((0 : ℂ), (0 : ℂ))).congr_deriv (by simp [hv]; rfl)
  have hu := ODE_solution_unique_of_mem_Ioo hlip (t₀ := x₀) ⟨by linarith, by linarith⟩
    (fun t _ => ⟨hs t, mem_univ _⟩) (fun t _ => ⟨hz t, mem_univ _⟩) (by simp [h0, h0'])
  have hx : x ∈ Ioo (x₀ - R) (x₀ + R) := by
    have := abs_le.mp (le_refl |x - x₀|)
    constructor <;> linarith [this.1, this.2]
  exact congrArg Prod.fst (hu hx)

/-- The Wronskian `ψ' φ - ψ φ'`. -/
def wronskian (ψ ψ' φ φ' : ℝ → ℂ) (x : ℝ) : ℂ := ψ' x * φ x - ψ x * φ' x

/-- **The Wronskian of two solutions with the same energy is constant.** -/
theorem wronskian_const (h : IsSolution κ V E ψ ψ') (h' : IsSolution κ V E φ φ') (x : ℝ) :
    wronskian ψ ψ' φ φ' x = wronskian ψ ψ' φ φ' 0 :=
  eq_const (fun x => (((h.deriv₂ x).mul (h'.deriv₁ x)).sub
    ((h.deriv₁ x).mul (h'.deriv₂ x))).congr_deriv (by ring)) x

/-- **One wave per level.** Two solutions with the same energy and zero Wronskian at one point are
multiples of each other: if `φ` is not identically zero, `ψ = c φ`. -/
theorem proportional_of_wronskian_eq_zero (hV : Continuous V) (h : IsSolution κ V E ψ ψ')
    (h' : IsSolution κ V E φ φ') {x₀ : ℝ} (hW : wronskian ψ ψ' φ φ' x₀ = 0)
    (hφ : ∃ x, φ x ≠ 0) : ∃ c : ℂ, ∀ x, ψ x = c * φ x := by
  have hW' : ψ' x₀ * φ x₀ = ψ x₀ * φ' x₀ := sub_eq_zero.mp hW
  have hne : φ x₀ ≠ 0 ∨ φ' x₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx⟩ := hφ
    exact hx (eq_zero_of_initial hV h' hcon.1 hcon.2 x)
  have key : ∃ c : ℂ, ψ x₀ = c * φ x₀ ∧ ψ' x₀ = c * φ' x₀ := by
    rcases hne with h1 | h1
    · exact ⟨ψ x₀ / φ x₀, by field_simp, by field_simp; exact hW'⟩
    · exact ⟨ψ' x₀ / φ' x₀, by field_simp; exact hW'.symm, by field_simp⟩
  obtain ⟨c, hc, hc'⟩ := key
  refine ⟨c, fun x => ?_⟩
  have := eq_zero_of_initial hV (h.linear h' 1 (-c)) (x₀ := x₀) (by rw [hc]; ring)
    (by rw [hc']; ring) x
  linear_combination this

/-- Two solutions that vanish at a common point are multiples of each other. -/
theorem proportional_of_common_zero (hV : Continuous V) (h : IsSolution κ V E ψ ψ')
    (h' : IsSolution κ V E φ φ') {a : ℝ} (hψ : ψ a = 0) (hφ0 : φ a = 0) (hφ : ∃ x, φ x ≠ 0) :
    ∃ c : ℂ, ∀ x, ψ x = c * φ x :=
  proportional_of_wronskian_eq_zero hV h h' (x₀ := a) (by simp [wronskian, hψ, hφ0]) hφ

/-- Two solutions that die out at `+∞` with bounded slopes are multiples of each other. -/
theorem proportional_of_tendsto_zero (hV : Continuous V) (h : IsSolution κ V E ψ ψ')
    (h' : IsSolution κ V E φ φ') (hψ : Tendsto ψ atTop (𝓝 0)) (hφ0 : Tendsto φ atTop (𝓝 0))
    {C : ℝ} (bψ : ∀ x, ‖ψ' x‖ ≤ C) (bφ : ∀ x, ‖φ' x‖ ≤ C) (hφ : ∃ x, φ x ≠ 0) :
    ∃ c : ℂ, ∀ x, ψ x = c * φ x := by
  refine proportional_of_wronskian_eq_zero hV h h' (x₀ := 0) ?_ hφ
  have h1 : Tendsto (fun x => ψ' x * φ x) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun x => C * ‖φ x‖) (fun x => ?_)
      (by simpa using (hφ0.norm.const_mul C))
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (bψ x) (norm_nonneg _)
  have h2 : Tendsto (fun x => ψ x * φ' x) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun x => ‖ψ x‖ * C) (fun x => ?_)
      (by simpa using (hψ.norm.mul_const C))
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (bφ x) (norm_nonneg _)
  have h3 : Tendsto (wronskian ψ ψ' φ φ') atTop (𝓝 0) := by
    have := h1.sub h2
    rw [sub_zero] at this; exact this
  have h4 : wronskian ψ ψ' φ φ' = fun _ => wronskian ψ ψ' φ φ' 0 :=
    funext (wronskian_const h h')
  rw [h4] at h3
  exact tendsto_const_nhds_iff.mp h3

/-- A wave that is a multiple of its own reflection is even or odd. -/
theorem even_or_odd_of_proportional {c : ℂ} (h : ∀ x, ψ (-x) = c * ψ x) (hψ : ∃ x, ψ x ≠ 0) :
    (∀ x, ψ (-x) = ψ x) ∨ ∀ x, ψ (-x) = -ψ x := by
  obtain ⟨x, hx⟩ := hψ
  have h1 : c * c * ψ x = 1 * ψ x := by
    have := h (-x); rw [neg_neg, h x] at this; rw [one_mul, mul_assoc]; exact this.symm
  rcases mul_self_eq_one_iff.mp (mul_right_cancel₀ hx h1) with hc | hc
  · left; intro y; rw [h y, hc, one_mul]
  · right; intro y; rw [h y, hc, neg_one_mul]

/-- **Levels of an even potential are even or odd.** Here the wave vanishes at `a` and `-a`. -/
theorem parity_of_level (hV : Continuous V) (hVe : ∀ x, V (-x) = V x)
    (h : IsSolution κ V E ψ ψ') {a : ℝ} (ha : ψ a = 0) (ha' : ψ (-a) = 0) (hψ : ∃ x, ψ x ≠ 0) :
    (∀ x, ψ (-x) = ψ x) ∨ ∀ x, ψ (-x) = -ψ x := by
  obtain ⟨c, hc⟩ := proportional_of_common_zero hV (h.reflect_of_even hVe) h (a := a) ha' ha hψ
  exact even_or_odd_of_proportional hc hψ

/-! ## D. Orthogonality, energy and end terms -/

variable {a b : ℝ}

/-- **Different energies.** `(E_v - E_u) κ ∫ u* v = -[u* v' - u*' v]`, for `u`, `v` with energies
`E`, `E'` in the same potential. -/
theorem energy_diff_mul_integral {E' : ℝ} (hu : IsSolution κ V E φ φ')
    (hv : IsSolution κ V E' ψ ψ') :
    ((κ * (E' - E) : ℝ) : ℂ) * ∫ x in a..b, conj (φ x) * ψ x =
      -((conj (φ b) * ψ' b - conj (φ' b) * ψ b) - (conj (φ a) * ψ' a - conj (φ' a) * ψ a)) := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun x => conj (φ x) * ψ' x - conj (φ' x) * ψ x)
      (-(((κ * (E' - E) : ℝ) : ℂ) * (conj (φ x) * ψ x))) x := fun x _ => by
    refine (((hu.conj.deriv₁ x).mul (hv.deriv₂ x)).sub
      ((hu.conj.deriv₂ x).mul (hv.deriv₁ x))).congr_deriv ?_
    push_cast; ring
  have hc : Continuous fun x => -(((κ * (E' - E) : ℝ) : ℂ) * (conj (φ x) * ψ x)) :=
    (continuous_const.mul ((Complex.continuous_conj.comp hu.continuous).mul hv.continuous)).neg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at h
  linear_combination -h

/-- **Orthogonality.** Waves with different energies that vanish at both walls are orthogonal. -/
theorem orthogonal_of_walls {E' : ℝ} (hκ : κ ≠ 0) (hE : E ≠ E') (hu : IsSolution κ V E φ φ')
    (hv : IsSolution κ V E' ψ ψ') (hua : φ a = 0) (hub : φ b = 0) (hva : ψ a = 0) (hvb : ψ b = 0) :
    ∫ x in a..b, conj (φ x) * ψ x = 0 := by
  have h := energy_diff_mul_integral (a := a) (b := b) hu hv
  rw [hua, hub, hva, hvb] at h
  simp only [map_zero, zero_mul, mul_zero, sub_self, neg_zero] at h
  refine (mul_eq_zero.mp h).resolve_left ?_
  exact_mod_cast mul_ne_zero hκ (sub_ne_zero.mpr hE.symm)

/-- `∫ f* (-g'') = ∫ f*' g' - [f* g']` for any smooth waves. -/
lemma integral_by_parts {f f' g' g'' : ℝ → ℂ} (df : ∀ x, HasDerivAt f (f' x) x)
    (dg' : ∀ x, HasDerivAt g' (g'' x) x) (cf' : Continuous f') (cg'' : Continuous g'') :
    ∫ x in a..b, conj (f x) * (-g'' x) =
      (∫ x in a..b, conj (f' x) * g' x) - (conj (f b) * g' b - conj (f a) * g' a) := by
  have cg' : Continuous g' := continuous_iff_continuousAt.mpr fun x => (dg' x).continuousAt
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  have c1 : Continuous fun x => conj (f' x) * g' x := (Complex.continuous_conj.comp cf').mul cg'
  have c2 : Continuous fun x => conj (f x) * g'' x := (Complex.continuous_conj.comp cf).mul cg''
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f := fun x => conj (f x) * g' x) (fun x _ => (hasDerivAt_conj (df x)).mul (dg' x))
    ((c1.add c2).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)] at h
  simp only [mul_neg, intervalIntegral.integral_neg]
  linear_combination -h

/-- **Kinetic energy between walls.** If `ψ(a) = ψ(b) = 0`, then `∫ ψ* (-ψ'') = ∫ |ψ'|²`. -/
theorem integral_kinetic_eq {f f' f'' : ℝ → ℂ} (df : ∀ x, HasDerivAt f (f' x) x)
    (df' : ∀ x, HasDerivAt f' (f'' x) x) (cf'' : Continuous f'') (ha : f a = 0) (hb : f b = 0) :
    ∫ x in a..b, conj (f x) * (-f'' x) = ((∫ x in a..b, ‖f' x‖ ^ 2 : ℝ) : ℂ) := by
  have cf' : Continuous f' := continuous_iff_continuousAt.mpr fun x => (df' x).continuousAt
  rw [integral_by_parts df df' cf' cf'', ha, hb, ← intervalIntegral.integral_ofReal]
  simp only [map_zero, zero_mul, sub_self, sub_zero]
  congr 1; funext x
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Mean energy between walls**, `⟨E⟩ = (ħ²/2m) ∫ |ψ'|² + ∫ V |ψ|²`. -/
theorem integral_energy_eq (ħ m : ℝ) (cV : Continuous V) {f f' f'' : ℝ → ℂ}
    (df : ∀ x, HasDerivAt f (f' x) x) (df' : ∀ x, HasDerivAt f' (f'' x) x)
    (cf'' : Continuous f'') (ha : f a = 0) (hb : f b = 0) :
    ∫ x in a..b, conj (f x) * (-((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * f'' x + V x * f x) =
      ((ħ ^ 2 / (2 * m) * (∫ x in a..b, ‖f' x‖ ^ 2) + ∫ x in a..b, V x * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  have h : ∀ x, conj (f x) * (-((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * f'' x + V x * f x) =
      ((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * (conj (f x) * (-f'' x)) + ((V x * ‖f x‖ ^ 2 : ℝ) : ℂ) :=
    fun x => by
      have : ((‖f x‖ ^ 2 : ℝ) : ℂ) = conj (f x) * f x := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_mul (V x), this]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    integral_kinetic_eq df df' cf'' ha hb, intervalIntegral.integral_ofReal]
  · push_cast; ring
  · exact (continuous_const.mul ((Complex.continuous_conj.comp cf).mul
      cf''.neg)).intervalIntegrable _ _
  · exact (Complex.continuous_ofReal.comp (cV.mul (cf.norm.pow 2))).intervalIntegrable _ _

/-- **End terms of the momentum.** `∫ f* (-iħ g') - ∫ (-iħ f')* g = -iħ [f* g]`. -/
theorem momentum_end_terms (ħ : ℝ) {f f' g g' : ℝ → ℂ} (df : ∀ x, HasDerivAt f (f' x) x)
    (dg : ∀ x, HasDerivAt g (g' x) x) (cf' : Continuous f') (cg' : Continuous g') :
    (∫ x in a..b, conj (f x) * (-(Complex.I * ħ) * g' x)) -
        ∫ x in a..b, conj (-(Complex.I * ħ) * f' x) * g x =
      -(Complex.I * ħ) * (conj (f b) * g b - conj (f a) * g a) := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun x => (dg x).continuousAt
  have c1 : Continuous fun x => conj (f x) * g' x := (Complex.continuous_conj.comp cf).mul cg'
  have c2 : Continuous fun x => conj (f' x) * g x := (Complex.continuous_conj.comp cf').mul cg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f := fun x => conj (f x) * g x) (fun x _ => (hasDerivAt_conj (df x)).mul (dg x))
    ((c2.add c1).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (c2.intervalIntegrable _ _) (c1.intervalIntegrable _ _)] at h
  have e1 : ∀ x, conj (f x) * (-(Complex.I * ħ) * g' x) =
      -(Complex.I * ħ) * (conj (f x) * g' x) := fun x => by ring
  have e2 : ∀ x, conj (-(Complex.I * ħ) * f' x) * g x =
      (Complex.I * ħ) * (conj (f' x) * g x) := fun x => by
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring
  simp_rw [e1, e2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linear_combination (-(Complex.I * ħ)) * h

/-- **End terms of the kinetic energy.**
`∫ f* T g - ∫ (T f)* g = -(ħ²/2M) [f* g' - f*' g]` with `T = -(ħ²/2M) d²/dx²`. -/
theorem kinetic_end_terms (ħ M : ℝ) {f f' f'' g g' g'' : ℝ → ℂ}
    (df : ∀ x, HasDerivAt f (f' x) x) (df' : ∀ x, HasDerivAt f' (f'' x) x)
    (dg : ∀ x, HasDerivAt g (g' x) x) (dg' : ∀ x, HasDerivAt g' (g'' x) x)
    (cf'' : Continuous f'') (cg'' : Continuous g'') :
    (∫ x in a..b, conj (f x) * (-((ħ ^ 2 / (2 * M) : ℝ) : ℂ) * g'' x)) -
        ∫ x in a..b, conj (-((ħ ^ 2 / (2 * M) : ℝ) : ℂ) * f'' x) * g x =
      -((ħ ^ 2 / (2 * M) : ℝ) : ℂ) *
        ((conj (f b) * g' b - conj (f' b) * g b) - (conj (f a) * g' a - conj (f' a) * g a)) := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun x => (dg x).continuousAt
  have c1 : Continuous fun x => conj (f x) * g'' x := (Complex.continuous_conj.comp cf).mul cg''
  have c2 : Continuous fun x => conj (f'' x) * g x := (Complex.continuous_conj.comp cf'').mul cg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f := fun x => conj (f x) * g' x - conj (f' x) * g x)
    (f' := fun x => conj (f x) * g'' x - conj (f'' x) * g x)
    (fun x _ => (((hasDerivAt_conj (df x)).mul (dg' x)).sub
      ((hasDerivAt_conj (df' x)).mul (dg x))).congr_deriv (by ring))
    ((c1.sub c2).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)] at h
  have e1 : ∀ x, conj (f x) * (-((ħ ^ 2 / (2 * M) : ℝ) : ℂ) * g'' x) =
      -((ħ ^ 2 / (2 * M) : ℝ) : ℂ) * (conj (f x) * g'' x) := fun x => by ring
  have e2 : ∀ x, conj (-((ħ ^ 2 / (2 * M) : ℝ) : ℂ) * f'' x) * g x =
      -((ħ ^ 2 / (2 * M) : ℝ) : ℂ) * (conj (f'' x) * g x) := fun x => by
    simp only [map_mul, map_neg, Complex.conj_ofReal]; ring
  simp_rw [e1, e2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linear_combination (-((ħ ^ 2 / (2 * M) : ℝ) : ℂ)) * h

/-! ## E. The virial theorem -/

/-- The end term `x |ψ'|² - κ x (V - E) |ψ|² + Re(ψ* ψ')` of the virial theorem. -/
noncomputable def virialTerm (κ : ℝ) (V : ℝ → ℝ) (E : ℝ) (ψ ψ' : ℝ → ℂ) (x : ℝ) : ℝ :=
  x * Complex.normSq (ψ' x) - x * (κ * (V x - E)) * Complex.normSq (ψ x) +
    (conj (ψ x) * ψ' x).re

lemma hasDerivAt_virialTerm {V' : ℝ → ℝ} (dV : ∀ x, HasDerivAt V (V' x) x)
    (h : IsSolution κ V E ψ ψ') (x : ℝ) :
    HasDerivAt (virialTerm κ V E ψ ψ')
      (2 * Complex.normSq (ψ' x) - κ * (x * V' x * Complex.normSq (ψ x))) x := by
  have r0 : HasDerivAt (fun t => (ψ t).re) _ x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (h.deriv₁ x)
  have i0 : HasDerivAt (fun t => (ψ t).im) _ x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (h.deriv₁ x)
  have r1 : HasDerivAt (fun t => (ψ' t).re) _ x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (h.deriv₂ x)
  have i1 : HasDerivAt (fun t => (ψ' t).im) _ x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (h.deriv₂ x)
  have e : virialTerm κ V E ψ ψ' = fun x =>
      x * ((ψ' x).re * (ψ' x).re + (ψ' x).im * (ψ' x).im) -
        x * (κ * (V x - E)) * ((ψ x).re * (ψ x).re + (ψ x).im * (ψ x).im) +
        ((ψ x).re * (ψ' x).re + (ψ x).im * (ψ' x).im) := by
    funext x; simp [virialTerm, Complex.normSq_apply]
  have hx := hasDerivAt_id x
  have hV := ((dV x).sub_const E).const_mul κ
  rw [e]
  refine (((hx.mul ((r1.mul r1).add (i1.mul i1))).sub
    ((hx.mul hV).mul ((r0.mul r0).add (i0.mul i0)))).add
      ((r0.mul r1).add (i0.mul i1))).congr_deriv ?_
  simp [Complex.normSq_apply]; ring

/-- **Virial theorem on an interval.** `2 ∫ |ψ'|² - κ ∫ x V' |ψ|²` is the change of the end
term. -/
theorem virial {V' : ℝ → ℝ} (dV : ∀ x, HasDerivAt V (V' x) x) (cV' : Continuous V')
    (h : IsSolution κ V E ψ ψ') :
    2 * (∫ x in a..b, Complex.normSq (ψ' x)) - κ * ∫ x in a..b, x * V' x * Complex.normSq (ψ x) =
      virialTerm κ V E ψ ψ' b - virialTerm κ V E ψ ψ' a := by
  have c1 : Continuous fun x => Complex.normSq (ψ' x) := Complex.continuous_normSq.comp h.continuous'
  have c2 : Continuous fun x => x * V' x * Complex.normSq (ψ x) :=
    (continuous_id.mul cV').mul (Complex.continuous_normSq.comp h.continuous)
  have c3 : Continuous fun x => 2 * Complex.normSq (ψ' x) := continuous_const.mul c1
  have c4 : Continuous fun x => κ * (x * V' x * Complex.normSq (ψ x)) := continuous_const.mul c2
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_virialTerm dV h x)
    ((c3.sub c4).intervalIntegrable _ _),
    intervalIntegral.integral_sub (c3.intervalIntegrable _ _) (c4.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- **Virial theorem on the line.** If the end term dies out at both ends, then
`2 ∫ |ψ'|² = κ ∫ x V' |ψ|²`. With `κ = 2m/ħ²` and `⟨T⟩ = (ħ²/2m) ∫ |ψ'|²` this is
`2⟨T⟩ = ⟨x V'⟩`. -/
theorem virial_line {V' : ℝ → ℝ} (dV : ∀ x, HasDerivAt V (V' x) x) (cV' : Continuous V')
    (h : IsSolution κ V E ψ ψ') (hT : Integrable fun x => Complex.normSq (ψ' x))
    (hU : Integrable fun x => x * V' x * Complex.normSq (ψ x))
    (h1 : Tendsto (virialTerm κ V E ψ ψ') atTop (𝓝 0))
    (h2 : Tendsto (virialTerm κ V E ψ ψ') atBot (𝓝 0)) :
    2 * ∫ x, Complex.normSq (ψ' x) = κ * ∫ x, x * V' x * Complex.normSq (ψ x) := by
  have hn : Tendsto (fun n : ℝ => -n) atTop atBot := tendsto_neg_atTop_atBot
  have l1 := (intervalIntegral_tendsto_integral hT hn tendsto_id).const_mul 2
  have l2 := (intervalIntegral_tendsto_integral hU hn tendsto_id).const_mul κ
  have l3 := h1.sub (h2.comp hn)
  have l4 := l1.sub l2
  simp only [id] at l4
  have : (fun n : ℝ => 2 * (∫ x in (-n)..n, Complex.normSq (ψ' x)) -
      κ * ∫ x in (-n)..n, x * V' x * Complex.normSq (ψ x)) =
      fun n => virialTerm κ V E ψ ψ' n - (virialTerm κ V E ψ ψ' ∘ fun n => -n) n :=
    funext fun n => virial dV cV' h
  rw [this] at l4
  have := tendsto_nhds_unique l4 l3
  linarith

end PhyslibQuantumMechanics.Stationary
