/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.WeakCoupling
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A discrete state coupled to a band of constant spectral weight

## Overview

On the interval `[-1,1]` the free Hamiltonian multiplies by energy. On the
orthogonal complement it vanishes. The initial state is a unit vector supported
on `[2,3]`. A rank-two perturbation couples this state to the constant function
on the energy band. Only this one direction in the zero-energy subspace couples
to the band.

## Key results

* `selfAdjoint_H₀` and `selfAdjoint_V` establish self-adjointness of both operators.
* `norm_x`, `H₀_x` and `inner_x_V_x` give the initial conditions.
* `correlation` derives the spectral representation with unit weight on the band.
* `goldenRule` gives the coefficient 2π for the exact probability of leaving x.
* `inverse_square` exhibits the limit with coupling 1/t².

## Hypotheses

The Hilbert space is complex L² of the real line with Lebesgue measure. Both
operators are bounded and the units are chosen so that ħ = 1.
-/

namespace PhyslibQuantumMechanics.Dynamics.FlatBand

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
open Complex (I)
noncomputable section

/-- Energy representation, including an auxiliary region for the initial state. -/
abbrev Space := Lp ℂ 2 (volume : Measure ℝ)

/-- Unit spectral weight on the closed energy interval and zero elsewhere. -/
def W : ℝ → ℝ := (Icc (-1) 1).indicator fun _ => 1

/-- The density is measurable. -/
theorem measurable_W : Measurable W := measurable_const.indicator measurableSet_Icc

/-- The band has finite width, so the density is integrable. -/
theorem integrable_W : Integrable W :=
  (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const measure_Icc_lt_top.ne)

/-- The spectral density is bounded by one at every energy. -/
theorem abs_W_le_one (e : ℝ) : |W e| ≤ 1 := by
  by_cases h : e ∈ Icc (-1 : ℝ) 1 <;> simp [W, h]

/-- The density is continuous at the initial energy. -/
theorem continuousAt_W : ContinuousAt W 0 := by
  refine (continuousAt_const (y := (1 : ℝ))).congr ?_
  filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one] with e he
  simp [W, he]

/-- There is nonzero spectral weight at resonance. -/
@[simp] theorem W_zero : W 0 = 1 := by norm_num [W]

/-- The normalised incoming state, supported away from the band. -/
def x : Space := indicatorConstLp 2 (measurableSet_Icc (a := (2 : ℝ)) (b := 3))
  measure_Icc_lt_top.ne 1

/-- The constant vector on the band, with squared norm two. -/
def band : Space := indicatorConstLp 2 (measurableSet_Icc (a := (-1 : ℝ)) (b := 1))
  measure_Icc_lt_top.ne 1

/-- The incoming interval has length one. -/
theorem norm_x : ‖x‖ = 1 := by
  rw [x, norm_indicatorConstLp (by norm_num) (by norm_num), Real.volume_real_Icc]
  norm_num

private lemma inner_band_x : ⟪band, x⟫_ℂ = 0 := by
  have hd : Icc (-1 : ℝ) 1 ∩ Icc 2 3 = ∅ := by
    ext e
    simp only [mem_inter_iff, mem_Icc, notMem_empty, iff_false]
    rintro ⟨⟨_, h⟩, h', _⟩
    linarith
  rw [band, x, L2.inner_indicatorConstLp_one_indicatorConstLp_one
    measurableSet_Icc measurableSet_Icc measure_Icc_lt_top.ne measure_Icc_lt_top.ne, hd]
  simp

/-- The two-way coupling between the incoming state and the constant band vector. -/
def V : Space →L[ℂ] Space :=
  InnerProductSpace.rankOne ℂ band x + InnerProductSpace.rankOne ℂ x band

/-- The two terms in the coupling are adjoints of each other. -/
theorem selfAdjoint_V : IsSelfAdjoint V := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', V, map_add,
    InnerProductSpace.adjoint_rankOne, InnerProductSpace.adjoint_rankOne, add_comm]

/-- Acting on the incoming state gives the constant band vector. -/
theorem V_x : V x = band := by
  simp [V, inner_self_eq_norm_sq_to_K, norm_x, inner_band_x]

/-- The perturbation has no diagonal amplitude on the initial state. -/
theorem inner_x_V_x : ⟪x, V x⟫_ℂ = 0 := by
  rw [V_x, ← inner_conj_symm, inner_band_x, map_zero]

private def energy : ℝ → ℝ := (Icc (-1) 1).indicator id

private lemma mul_bound (φ : Space) (e : ℝ) : ‖(energy e : ℂ) * φ e‖ ≤ ‖φ e‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  by_cases he : e ∈ Icc (-1 : ℝ) 1
  · rw [energy, indicator_of_mem he, id_eq]
    exact abs_le.mpr he
  · simp [energy, he]

private lemma mul_mem (φ : Space) : MemLp (fun e => (energy e : ℂ) * φ e) 2 volume := by
  have hm : Measurable energy := measurable_id.indicator measurableSet_Icc
  exact (Lp.memLp φ).of_le (hm.complex_ofReal.aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable φ)) (Eventually.of_forall (mul_bound φ))

private def mulEnergy (φ : Space) : Space := (mul_mem φ).toLp _

private lemma mulEnergy_ae (φ : Space) : ⇑(mulEnergy φ) =ᵐ[volume] fun e => (energy e : ℂ) * φ e :=
  (mul_mem φ).coeFn_toLp

private def energyMap : Space →ₗ[ℂ] Space where
  toFun := mulEnergy
  map_add' φ ψ := by
    apply Lp.ext
    filter_upwards [mulEnergy_ae (φ + ψ), Lp.coeFn_add φ ψ,
      Lp.coeFn_add (mulEnergy φ) (mulEnergy ψ), mulEnergy_ae φ, mulEnergy_ae ψ]
      with e h h' h'' hφ hψ
    simp only [h, h', h'', Pi.add_apply, hφ, hψ, mul_add]
  map_smul' c φ := by
    apply Lp.ext
    filter_upwards [mulEnergy_ae (c • φ), Lp.coeFn_smul c φ,
      Lp.coeFn_smul c (mulEnergy φ), mulEnergy_ae φ] with e h h' h'' hφ
    simp only [RingHom.id_apply, h, h', h'', Pi.smul_apply, hφ, smul_eq_mul, mul_left_comm]

/-- Multiplication by the energy on the band, extended by zero off the band. -/
def H₀ : Space →L[ℂ] Space := energyMap.mkContinuous 1 (by
  intro φ
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [mulEnergy_ae φ] with e he
  exact he ▸ mul_bound φ e)

/-- The free Hamiltonian multiplies by a real function. -/
theorem selfAdjoint_H₀ : IsSelfAdjoint H₀ := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro φ ψ
  change ⟪mulEnergy φ, ψ⟫_ℂ = ⟪φ, mulEnergy ψ⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mulEnergy_ae φ, mulEnergy_ae ψ] with e hφ hψ
  simp only [hφ, hψ, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- The initial state is an eigenvector at energy zero. -/
theorem H₀_x : H₀ x = 0 := by
  have hx : ⇑x =ᵐ[volume] (Icc 2 3).indicator fun _ => (1 : ℂ) := indicatorConstLp_coeFn
  change mulEnergy x = 0
  refine Lp.ext ?_
  filter_upwards [hx, mulEnergy_ae x] with e he hm
  by_cases h : e ∈ Icc (2 : ℝ) 3
  · have h' : e ∉ Icc (-1 : ℝ) 1 := fun h' => by linarith [h.1, h'.2]
    simp [hm, energy, h']
  · simp [hm, he, h]

-- Absolute convergence in L² allows termwise evaluation of the exponential
-- series almost everywhere, even though point evaluation is unbounded on L².
private lemma exp_apply_ae {A : Space →L[ℂ] Space} {m : ℝ → ℂ}
    (hm : ∀ φ, ⇑(A φ) =ᵐ[volume] fun e => m e * φ e) (φ : Space) :
    ⇑(NormedSpace.exp A φ) =ᵐ[volume] fun e => Complex.exp (m e) * φ e := by
  have hp (n : ℕ) : ⇑((A ^ n) φ) =ᵐ[volume] fun e => m e ^ n * φ e := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', clm_mul_apply]
      filter_upwards [ih, hm ((A ^ n) φ)] with e hi he
      rw [he, hi, pow_succ', mul_assoc]
  let c (n : ℕ) := ((n.factorial : ℂ)⁻¹)
  let f (n : ℕ) := c n • ((A ^ n) φ)
  have hs : Summable fun n => ‖f n‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) A).mul_right ‖φ‖)
    exact (c n • A ^ n).le_opNorm φ
  have he : (∑' n, f n) = NormedSpace.exp A φ :=
    ((ContinuousLinearMap.apply ℂ Space φ).hasSum
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A)).tsum_eq
  have ht : ∀ᵐ e ∂volume, ∀ n, f n e = (c n * m e ^ n) * φ e := by
    rw [ae_all_iff]
    intro n
    filter_upwards [hp n, Lp.coeFn_smul (c n) ((A ^ n) φ)] with e hp' he'
    simp only [f, he', Pi.smul_apply, hp', smul_eq_mul, mul_assoc]
  rw [← he]
  filter_upwards [ht, Lp.coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr hs)] with e ht' he'
  simp only [he', ht', tsum_mul_right, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ,
    smul_eq_mul, c]

/-- **The free correlation is the Fourier integral of the band density.**
The initial energy is zero and ħ = 1. -/
theorem correlation (s : ℝ) :
    ⟪V x, evol 1 H₀ (-s) (V x)⟫_ℂ =
      ∫ e : ℝ, (W e : ℂ) * Complex.exp (I * ((e / 1 : ℝ) : ℂ) * (s : ℂ)) := by
  let A := ((-s : ℝ) : ℂ) • gen 1 H₀
  have hm (φ : Space) : ⇑(A φ) =ᵐ[volume] fun e => I * energy e * s * φ e := by
    have h : ⇑(H₀ φ) =ᵐ[volume] fun e => (energy e : ℂ) * φ e := mulEnergy_ae φ
    filter_upwards [Lp.coeFn_smul ((-s : ℝ) : ℂ) (gen 1 H₀ φ),
      Lp.coeFn_smul (-(I / ((1 : ℝ) : ℂ))) (H₀ φ), h] with e h1 h2 h3
    change (((-s : ℝ) : ℂ) • (gen 1 H₀ φ)) e = _
    rw [h1, Pi.smul_apply, gen, smul_apply, h2, Pi.smul_apply, h3]
    simp only [smul_eq_mul, Complex.ofReal_one, div_one, Complex.ofReal_neg]
    ring
  have hb : ⇑band =ᵐ[volume] (Icc (-1) 1).indicator fun _ => (1 : ℂ) :=
    indicatorConstLp_coeFn
  rw [V_x, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hb, exp_apply_ae hm band] with e he h
  change ⟪band e, (NormedSpace.exp A band) e⟫_ℂ = _
  by_cases h' : e ∈ Icc (-1 : ℝ) 1 <;>
    simp [h, he, h', W, energy, RCLike.inner_apply]

/-- **A nonzero golden-rule coefficient.** Fix the coupling during each run.
As the duration increases and the product of coupling and duration tends to
zero, the scaled departure probability tends to 2π. -/
theorem goldenRule {g : ℝ → ℝ} (hg : ∀ᶠ t in atTop, 0 < g t)
    (hs : Tendsto (fun t => g t * t) atTop (𝓝 0)) :
    Tendsto (fun t => Transitions.departure 1 H₀ V x (g t) t / (g t ^ 2 * t))
      atTop (𝓝 (2 * Real.pi)) := by
  have hx : H₀ x = ((0 : ℝ) : ℂ) • x := by simp [H₀_x]
  have hW : Transitions.HasDensity 1 H₀ (V x) W := correlation
  simpa only [div_one, W_zero, mul_one] using Transitions.goldenRule_exact
    zero_lt_one selfAdjoint_H₀ selfAdjoint_V hx norm_x inner_x_V_x hW
    integrable_W measurable_W abs_W_le_one continuousAt_W (by simp) hg hs

/-- A family of experiments with coupling 1/t² and duration t. The departure
probability times t³ tends to 2π, with no remaining spectral hypotheses. -/
theorem inverse_square :
    Tendsto (fun t => Transitions.departure 1 H₀ V x (1 / t ^ 2) t * t ^ 3)
      atTop (𝓝 (2 * Real.pi)) := by
  have h : Tendsto (fun t : ℝ => 1 / t ^ 2 * t) atTop (𝓝 0) := by
    refine (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop tendsto_id).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    change 1 / t = 1 / t ^ 2 * t
    field_simp
  have hp : ∀ᶠ t : ℝ in atTop, 0 < 1 / t ^ 2 :=
    (eventually_gt_atTop 0).mono fun _ ht => by positivity
  refine (goldenRule (g := fun t => 1 / t ^ 2) hp h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  field_simp

end
end PhyslibQuantumMechanics.Dynamics.FlatBand
