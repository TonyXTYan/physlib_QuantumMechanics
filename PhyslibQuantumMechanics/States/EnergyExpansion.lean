/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import PhyslibQuantumMechanics.Dynamics.TimeEvolution

/-!
# Superpositions of energy eigenstates

## Overview

Let `e i` be orthonormal vectors with `H (e i) = ε i • e i` and take the state `ψ = ∑ cᵢ eᵢ`.
The probabilities of the energies are `|cᵢ|²`, and every energy average is a sum weighted by them.
The operator `H` is only a linear map here, so it may be an unbounded operator restricted to an
invariant space of nice states.

## Key results

* `coeff_eq_inner`, `norm_sq_superposition` : `cⱼ = ⟨eⱼ, ψ⟩` and `‖ψ‖² = ∑ |cᵢ|²`.
* `inner_energy`, `norm_sq_energy_sub` : `⟨H⟩ = ∑ |cᵢ|² εᵢ` and `‖(H - μ)ψ‖² = ∑ |cᵢ|² (εᵢ - μ)²`.
* `energy_variance` : `(ΔE)² = ∑ |cᵢ|² εᵢ² - ⟨E⟩²` for a normalised state.
* `hasSum_energy`, `hasSum_energy_sq` : the same for infinitely many levels.
* `hasDerivAt_evolve`, `evolve_eq_evol` : `ψ(t) = ∑ cᵢ e^{-iεᵢt/ħ} eᵢ` solves `iħ ψ' = H ψ`, and for
  a bounded `H` it is `exp(-itH/ħ) ψ(0)`.
* `evol_eq_sum` : `exp(-itH/ħ) = ∑ |eᵢ⟩ e^{-iεᵢt/ħ} ⟨eᵢ|` for an orthonormal basis of eigenvectors.
* `twoLevel_mean`, `twoLevel_variance`, `twoLevel_spread` : for weights `p` and `1 - p` on two
  values the spread is `√(p(1-p))` times the gap, which is half the gap for equal weights.
* `sum_norm_sq_inner_eq_of_subspace` : the probability of a degenerate value is `‖P ψ‖²`, whatever
  orthonormal basis of the eigenspace is used.
* `norm_inner_phase_smul`, `inner_phase_smul` : a common phase changes no probability and no average.
* `isSelfAdjoint_of_norm_evol` : if `exp(-itH/ħ)` keeps every norm, then `H` is self-adjoint.
-/

namespace PhyslibQuantumMechanics.States

open Complex Finset
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*}

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-! ## A. Finite superpositions -/

/-- The superposition `∑_{i ∈ s} cᵢ eᵢ`. -/
noncomputable def superposition (e : ι → E) (s : Finset ι) (c : ι → ℂ) : E := ∑ i ∈ s, c i • e i

variable {e : ι → E} {s : Finset ι}

/-- Each coefficient is an overlap: `⟨eⱼ, ψ⟩ = cⱼ`. -/
theorem coeff_eq_inner (he : Orthonormal ℂ e) (c : ι → ℂ) {j : ι} (hj : j ∈ s) :
    ⟪e j, superposition e s c⟫ = c j :=
  he.inner_right_sum c hj

/-- The overlap of two superpositions is `∑ conj(cᵢ) dᵢ`. -/
theorem inner_superposition (he : Orthonormal ℂ e) (c d : ι → ℂ) :
    ⟪superposition e s c, superposition e s d⟫ = ∑ i ∈ s, conj (c i) * d i :=
  he.inner_sum c d s

/-- `‖ψ‖² = ∑ |cᵢ|²`. -/
theorem norm_sq_superposition (he : Orthonormal ℂ e) (c : ι → ℂ) :
    ‖superposition e s c‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
  have h := inner_superposition (s := s) he c c
  rw [inner_self_eq_norm_sq_to_K] at h
  have h2 : ∀ i, conj (c i) * c i = ((‖c i‖ ^ 2 : ℝ) : ℂ) := fun i => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [h2] at h
  apply Complex.ofReal_injective
  push_cast at h ⊢
  exact h

/-- A linear map acts level by level. -/
lemma map_superposition {H : E →ₗ[ℂ] E} {ε : ι → ℝ} (hH : ∀ i ∈ s, H (e i) = (ε i : ℂ) • e i)
    (c : ι → ℂ) : H (superposition e s c) = superposition e s fun i => ε i * c i := by
  simp only [superposition, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hH i hi, smul_smul, mul_comm]

/-- **Mean energy.** `⟨ψ, H ψ⟩ = ∑ |cᵢ|² εᵢ`. -/
theorem inner_energy (he : Orthonormal ℂ e) {H : E →ₗ[ℂ] E} {ε : ι → ℝ}
    (hH : ∀ i ∈ s, H (e i) = (ε i : ℂ) • e i) (c : ι → ℂ) :
    ⟪superposition e s c, H (superposition e s c)⟫ = ((∑ i ∈ s, ‖c i‖ ^ 2 * ε i : ℝ) : ℂ) := by
  rw [map_superposition hH, inner_superposition he]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have : conj (c i) * c i = ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc conj (c i) * (ε i * c i) = (conj (c i) * c i) * ε i := by ring
    _ = _ := by rw [this]; push_cast; ring

/-- **Spread about any number.** `‖(H - μ) ψ‖² = ∑ |cᵢ|² (εᵢ - μ)²`. -/
theorem norm_sq_energy_sub (he : Orthonormal ℂ e) {H : E →ₗ[ℂ] E} {ε : ι → ℝ}
    (hH : ∀ i ∈ s, H (e i) = (ε i : ℂ) • e i) (c : ι → ℂ) (μ : ℝ) :
    ‖H (superposition e s c) - (μ : ℂ) • superposition e s c‖ ^ 2 =
      ∑ i ∈ s, ‖c i‖ ^ 2 * (ε i - μ) ^ 2 := by
  have h : H (superposition e s c) - (μ : ℂ) • superposition e s c =
      superposition e s fun i => ((ε i - μ : ℝ) : ℂ) * c i := by
    rw [map_superposition hH]
    simp only [superposition, Finset.smul_sum, ← Finset.sum_sub_distrib, smul_smul, ← sub_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; push_cast; ring
  rw [h, norm_sq_superposition he]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm]

/-- Expanding the square: for weights that add up to one the spread about the mean is
`∑ wᵢ εᵢ² - (∑ wᵢ εᵢ)²`. -/
lemma sum_weight_sub_mean_sq (w ε : ι → ℝ) (hw : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * (ε i - ∑ j ∈ s, w j * ε j) ^ 2 =
      ∑ i ∈ s, w i * ε i ^ 2 - (∑ i ∈ s, w i * ε i) ^ 2 := by
  set μ := ∑ j ∈ s, w j * ε j with hμ
  have h : ∀ i, w i * (ε i - μ) ^ 2 = w i * ε i ^ 2 - 2 * μ * (w i * ε i) + μ ^ 2 * w i :=
    fun i => by ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw, ← hμ]
  ring

/-- **Energy spread.** For a normalised superposition with mean energy `μ = ∑ |cᵢ|² εᵢ`,
`(ΔE)² = ‖(H - μ)ψ‖² = ∑ |cᵢ|² εᵢ² - μ²`. -/
theorem energy_variance (he : Orthonormal ℂ e) {H : E →ₗ[ℂ] E} {ε : ι → ℝ}
    (hH : ∀ i ∈ s, H (e i) = (ε i : ℂ) • e i) (c : ι → ℂ)
    (hc : ∑ i ∈ s, ‖c i‖ ^ 2 = 1) :
    ‖H (superposition e s c) -
        ((∑ i ∈ s, ‖c i‖ ^ 2 * ε i : ℝ) : ℂ) • superposition e s c‖ ^ 2 =
      ∑ i ∈ s, ‖c i‖ ^ 2 * ε i ^ 2 - (∑ i ∈ s, ‖c i‖ ^ 2 * ε i) ^ 2 := by
  rw [norm_sq_energy_sub he hH, sum_weight_sub_mean_sq _ _ hc]

/-! ## B. Infinitely many levels -/

/-- **Mean energy with infinitely many levels.** Let `b` be an orthonormal (Hilbert) basis and let
`φ` play the role of `H ψ`, so that `⟨bᵢ, φ⟩ = εᵢ ⟨bᵢ, ψ⟩`. Then `⟨ψ, H ψ⟩ = ∑ |⟨bᵢ, ψ⟩|² εᵢ`, and
the series converges. -/
theorem hasSum_energy (b : HilbertBasis ι ℂ E) {ε : ι → ℝ} {ψ φ : E}
    (h : ∀ i, ⟪b i, φ⟫ = ε i * ⟪b i, ψ⟫) :
    HasSum (fun i => ((‖⟪b i, ψ⟫‖ ^ 2 * ε i : ℝ) : ℂ)) ⟪ψ, φ⟫ := by
  convert b.hasSum_inner_mul_inner ψ φ using 2 with i
  rw [h i, ← inner_conj_symm ψ (b i)]
  have : conj ⟪b i, ψ⟫ * ⟪b i, ψ⟫ = ((‖⟪b i, ψ⟫‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc ((‖⟪b i, ψ⟫‖ ^ 2 * ε i : ℝ) : ℂ) = ((‖⟪b i, ψ⟫‖ ^ 2 : ℝ) : ℂ) * ε i := by push_cast; ring
    _ = _ := by rw [← this]; ring

/-- The probabilities add up to `‖ψ‖²`. -/
theorem hasSum_probability (b : HilbertBasis ι ℂ E) (ψ : E) :
    HasSum (fun i => ‖⟪b i, ψ⟫‖ ^ 2) (‖ψ‖ ^ 2) := by
  have h := hasSum_energy b (ε := fun _ => 1) (ψ := ψ) (φ := ψ) (by simp)
  rw [inner_self_eq_norm_sq_to_K] at h
  simp only [mul_one] at h
  refine Complex.hasSum_ofReal.mp ?_
  push_cast at h ⊢
  exact h

/-- `‖H ψ‖² = ∑ |⟨bᵢ, ψ⟩|² εᵢ²`. -/
theorem hasSum_energy_sq (b : HilbertBasis ι ℂ E) {ε : ι → ℝ} {ψ φ : E}
    (h : ∀ i, ⟪b i, φ⟫ = ε i * ⟪b i, ψ⟫) :
    HasSum (fun i => ‖⟪b i, ψ⟫‖ ^ 2 * ε i ^ 2) (‖φ‖ ^ 2) := by
  convert hasSum_probability b φ using 2 with i
  rw [h i, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm]

/-! ## C. Evolution in time -/

/-- The state `∑ cᵢ e^{-iεᵢt/ħ} eᵢ`. -/
noncomputable def evolve (ħ : ℝ) (ε : ι → ℝ) (e : ι → E) (s : Finset ι) (c : ι → ℂ) (t : ℝ) : E :=
  superposition e s fun i => exp (-(I * ε i / ħ) * t) * c i

lemma norm_phase (ħ x t : ℝ) : ‖exp (-(I * x / ħ) * t)‖ = 1 := by
  have : -(I * x / ħ) * t = ((-(x / ħ * t) : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, norm_exp_ofReal_mul_I]

@[simp] lemma evolve_zero (ħ : ℝ) (ε : ι → ℝ) (c : ι → ℂ) :
    evolve ħ ε e s c 0 = superposition e s c := by
  simp [evolve]

/-- The probability of each level stays fixed. -/
theorem norm_coeff_evolve (he : Orthonormal ℂ e) (ħ : ℝ) (ε : ι → ℝ) (c : ι → ℂ) (t : ℝ) {j : ι}
    (hj : j ∈ s) : ‖⟪e j, evolve ħ ε e s c t⟫‖ = ‖c j‖ := by
  rw [evolve, coeff_eq_inner he _ hj, norm_mul, norm_phase, one_mul]

/-- The mean energy stays fixed. -/
theorem inner_energy_evolve (he : Orthonormal ℂ e) {H : E →ₗ[ℂ] E} {ε : ι → ℝ}
    (hH : ∀ i ∈ s, H (e i) = (ε i : ℂ) • e i) (ħ : ℝ) (c : ι → ℂ) (t : ℝ) :
    ⟪evolve ħ ε e s c t, H (evolve ħ ε e s c t)⟫ = ((∑ i ∈ s, ‖c i‖ ^ 2 * ε i : ℝ) : ℂ) := by
  rw [evolve, inner_energy he hH]
  simp only [norm_mul, norm_phase, one_mul]

/-- **Every superposition of levels solves the evolution equation**, `iħ ψ'(t) = H ψ(t)`. -/
theorem hasDerivAt_evolve {H : E →ₗ[ℂ] E} {ε : ι → ℝ}
    (hH : ∀ i ∈ s, H (e i) = (ε i : ℂ) • e i) {ħ : ℝ} (hħ : ħ ≠ 0) (c : ι → ℂ) (t : ℝ) :
    ∃ ψ' : E, HasDerivAt (evolve ħ ε e s c) ψ' t ∧ (I * ħ) • ψ' = H (evolve ħ ε e s c t) := by
  refine ⟨∑ i ∈ s, (exp (-(I * ε i / ħ) * t) * (-(I * ε i / ħ)) * c i) • e i, ?_, ?_⟩
  · unfold evolve superposition
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h1 : HasDerivAt (fun z : ℂ => exp (-(I * ε i / ħ) * z))
        (exp (-(I * ε i / ħ) * t) * (-(I * ε i / ħ))) (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).const_mul (-(I * ε i / ħ))).cexp
    exact ((h1.comp_ofReal).mul_const (c i)).smul_const (e i)
  · rw [evolve, map_superposition hH, superposition, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
    congr 1
    have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
    field_simp
    ring_nf
    rw [I_sq]; ring

section Bounded

variable [CompleteSpace E]

/-- For a bounded `H` the sum over levels is `exp(-itH/ħ)` applied to the initial state. -/
theorem evolve_eq_evol {H : E →L[ℂ] E} {ε : ι → ℝ} (hH : ∀ i ∈ s, H (e i) = (ε i : ℂ) • e i)
    (ħ : ℝ) (c : ι → ℂ) (t : ℝ) :
    evolve ħ ε e s c t = Dynamics.evol ħ H t (superposition e s c) := by
  simp only [evolve, superposition, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Dynamics.evol_apply_eigenvector ħ H (hH i hi), smul_smul, mul_comm]

/-- **Spectral form of the evolution operator.** If the vectors of an orthonormal basis are
eigenvectors, then `exp(-itH/ħ) ψ = ∑ e^{-iεᵢt/ħ} ⟨eᵢ, ψ⟩ eᵢ`. -/
theorem evol_eq_sum [Fintype ι] (b : OrthonormalBasis ι ℂ E) {H : E →L[ℂ] E} {ε : ι → ℝ}
    (hH : ∀ i, H (b i) = (ε i : ℂ) • b i) (ħ t : ℝ) (ψ : E) :
    Dynamics.evol ħ H t ψ = ∑ i, (exp (-(I * ε i / ħ) * t) * ⟪b i, ψ⟫) • b i := by
  conv_lhs => rw [← b.sum_repr ψ]
  simp only [b.repr_apply_apply]
  exact (evolve_eq_evol (e := b) (s := Finset.univ) (fun i _ => hH i) ħ
    (fun i => ⟪b i, ψ⟫) t).symm

/-- **Converse of the conservation of probability.** If `exp(-itH/ħ)` keeps the norm of every
state, then the bounded operator `H` is self-adjoint. -/
theorem isSelfAdjoint_of_norm_evol {ħ : ℝ} (hħ : ħ ≠ 0) {H : E →L[ℂ] E}
    (h : ∀ (t : ℝ) (ψ : E), ‖Dynamics.evol ħ H t ψ‖ = ‖ψ‖) : IsSelfAdjoint H := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric,
    LinearMap.isSymmetric_iff_inner_map_self_real]
  intro ψ
  have hd := Dynamics.hasDerivAt_evol_apply ħ H ψ 0
  have hz : Dynamics.evol ħ H 0 ψ = ψ := by simp [Dynamics.evol_zero]
  rw [hz] at hd
  have h1 := hd.inner ℂ hd
  have hconst : (fun t => ⟪Dynamics.evol ħ H t ψ, Dynamics.evol ħ H t ψ⟫) =
      fun _ => ⟪ψ, ψ⟫ := by
    funext t
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, h t ψ]
  rw [hconst, hz] at h1
  have h0 := h1.unique (hasDerivAt_const (0 : ℝ) ⟪ψ, ψ⟫)
  have hg : Dynamics.gen ħ H ψ = (-(I / ħ)) • H ψ := rfl
  rw [hg, inner_smul_right, inner_smul_left] at h0
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have h2 : (-(I / (ħ : ℂ))) * (⟪ψ, H ψ⟫ - ⟪H ψ, ψ⟫) = 0 := by
    simp only [map_neg, map_div₀, conj_I, conj_ofReal] at h0
    linear_combination h0
  have h3 : ⟪ψ, H ψ⟫ = ⟪H ψ, ψ⟫ := by
    rcases mul_eq_zero.mp h2 with h4 | h4
    · exact absurd h4 (neg_ne_zero.mpr (div_ne_zero I_ne_zero hħ'))
    · exact sub_eq_zero.mp h4
  change conj ⟪H ψ, ψ⟫ = ⟪H ψ, ψ⟫
  rw [inner_conj_symm, h3]

end Bounded

/-! ## D. Two values -/

/-- The mean of the values `x`, `y` with weights `p`, `1 - p`. -/
theorem twoLevel_mean (p x y : ℝ) : p * x + (1 - p) * y = y - p * (y - x) := by ring

/-- The variance of two values is `p (1 - p)` times the squared gap. -/
theorem twoLevel_variance (p x y : ℝ) :
    p * x ^ 2 + (1 - p) * y ^ 2 - (p * x + (1 - p) * y) ^ 2 = p * (1 - p) * (y - x) ^ 2 := by
  ring

/-- **The spread of two values** is `√(p (1 - p))` times the gap. -/
theorem twoLevel_spread (p x y : ℝ) :
    √(p * x ^ 2 + (1 - p) * y ^ 2 - (p * x + (1 - p) * y) ^ 2) = √(p * (1 - p)) * |y - x| := by
  rw [twoLevel_variance]
  rcases le_or_gt 0 (p * (1 - p)) with h | h
  · rw [Real.sqrt_mul h, Real.sqrt_sq_eq_abs]
  · rw [Real.sqrt_eq_zero_of_nonpos h.le, zero_mul,
      Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h.le (sq_nonneg _))]

/-- With equal weights the spread is half the gap. -/
theorem twoLevel_spread_half (x y : ℝ) :
    √((1 / 2) * x ^ 2 + (1 / 2) * y ^ 2 - ((1 / 2) * x + (1 / 2) * y) ^ 2) = |y - x| / 2 := by
  have h := twoLevel_spread (1 / 2) x y
  have h4 : √((1 : ℝ) / 2 * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 : ℝ) / 2 * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4] at h
  norm_num at h ⊢
  linarith

/-- No weights on two values give a spread larger than half the gap. -/
theorem twoLevel_spread_le (p x y : ℝ) :
    √(p * x ^ 2 + (1 - p) * y ^ 2 - (p * x + (1 - p) * y) ^ 2) ≤ |y - x| / 2 := by
  rw [twoLevel_spread]
  have h : √(p * (1 - p)) ≤ 1 / 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg (p - 1 / 2)]⟩
  nlinarith [abs_nonneg (y - x)]

/-- Weights `1/4` and `3/4` on the hydrogen states `(n, l, m) = (2, 1, 1)` and `(3, 2, -1)`: the mean
energy is `-(7/48)` in units of the ground-state energy, `⟨L²⟩ = 5ħ²` and `⟨Lz⟩ = -ħ/2`. -/
example : (1 / 4 : ℝ) * (-1 / 2 ^ 2) + 3 / 4 * (-1 / 3 ^ 2) = -7 / 48 ∧
    (1 / 4 : ℝ) * (1 * (1 + 1)) + 3 / 4 * (2 * (2 + 1)) = 5 ∧
    (1 / 4 : ℝ) * 1 + 3 / 4 * (-1) = -1 / 2 := by norm_num

/-- Weights `1/3` and `2/3` on the values 1 and 4 have mean 3 and variance 2. -/
example : (1 / 3 : ℝ) * 1 + (2 / 3) * 4 = 3 ∧ (1 / 3 : ℝ) * 1 ^ 2 + (2 / 3) * 4 ^ 2 - 3 ^ 2 = 2 := by
  norm_num

/-! ## E. Degenerate values and phases -/

/-- **A degenerate value.** For any orthonormal basis `b` of a subspace `K` (for instance the
eigenspace of one value) the squared amplitudes add up to `‖P_K ψ‖²`. -/
theorem sum_norm_sq_inner_eq_of_subspace [Fintype ι] {K : Submodule ℂ E}
    [K.HasOrthogonalProjection] (b : OrthonormalBasis ι ℂ K) (ψ : E) :
    ∑ i, ‖⟪(b i : E), ψ⟫‖ ^ 2 = ‖K.orthogonalProjectionOnto ψ‖ ^ 2 := by
  rw [← b.sum_sq_norm_inner_right (K.orthogonalProjectionOnto ψ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (K := K) (b i) ψ]

/-- The probability of a degenerate value does not depend on how its eigenspace is split. -/
theorem sum_norm_sq_inner_congr {κ : Type*} [Fintype ι] [Fintype κ] {K : Submodule ℂ E}
    [K.HasOrthogonalProjection] (b : OrthonormalBasis ι ℂ K) (b' : OrthonormalBasis κ ℂ K)
    (ψ : E) : ∑ i, ‖⟪(b i : E), ψ⟫‖ ^ 2 = ∑ j, ‖⟪(b' j : E), ψ⟫‖ ^ 2 := by
  rw [sum_norm_sq_inner_eq_of_subspace, sum_norm_sq_inner_eq_of_subspace]

/-- A common phase changes no probability. -/
theorem norm_inner_phase_smul (φ ψ : E) (α : ℝ) : ‖⟪φ, exp (α * I) • ψ⟫‖ = ‖⟪φ, ψ⟫‖ := by
  rw [inner_smul_right, norm_mul, norm_exp_ofReal_mul_I, one_mul]

/-- A common phase changes no average. -/
theorem inner_phase_smul (A : E →ₗ[ℂ] E) (ψ : E) (α : ℝ) :
    ⟪exp (α * I) • ψ, A (exp (α * I) • ψ)⟫ = ⟪ψ, A ψ⟫ := by
  rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, mul_comm (conj _),
    Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_exp_ofReal_mul_I]
  simp

/-- **Two indistinguishable ways.** `|a + b|² = |a|² + |b|² + 2 Re(conj a · b)`. -/
theorem norm_sq_add_amplitudes (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (conj a * b).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp; ring

/-- Two ways of equal size with relative phase `θ`: `|a + a e^{iθ}|² = 2|a|²(1 + cos θ)`. -/
theorem norm_sq_add_phase (a : ℂ) (θ : ℝ) :
    ‖a + a * exp (θ * I)‖ ^ 2 = 2 * ‖a‖ ^ 2 * (1 + Real.cos θ) := by
  rw [norm_sq_add_amplitudes, norm_mul, norm_exp_ofReal_mul_I, mul_one, ← mul_assoc,
    mul_comm (conj a), Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul,
    exp_ofReal_mul_I_re]
  ring

end PhyslibQuantumMechanics.States
