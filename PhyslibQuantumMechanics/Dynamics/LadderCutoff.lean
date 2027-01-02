/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.BraggLadder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cutting off the Bragg ladder

## Overview

For a constant nearest-neighbour drive, how much error is made by keeping only the
momentum states from `l` to `u`? Extend the finite solution by zero and put it into
the full ladder equation. Only two equations can fail, at `l - 1` and `u + 1`. Their
residuals depend on the two retained edge amplitudes, both available from the
finite calculation.

## Key results

* `IsLadderSolution.norm_sub_eq` and `IsLadderSolution.unique` give stability and
  uniqueness on the full ladder for arbitrary real diagonal frequencies.
* `isCutoffSolution_evol` gives the finite solution by a matrix exponential.
* `cutoff_eq` and `norm_cutoffResidual` give the residual and its exact norm.
* `norm_sub_cutoff_le_add` bounds the state error at `t ≥ 0` by the initial error plus
  `|Ω|/2` times the integral of `√(|a_l|² + |a_u|²)` from `0` to `t`. No gap
  assumption is needed. For matching initial states, `norm_sub_cutoff_le` gives the
  integral bound and `norm_sub_cutoff_le_of_edge_le` uses a uniform edge bound.
* `cutoff_leakage_le` bounds the total population outside the retained interval.
* `norm_sub_cutoff_le_of_deriv` also allows a smooth approximate trajectory. It adds
  the integral of the error in the finite equations to the truncation bound.

## Hypotheses

The diagonal frequencies are real, and the frequencies and drive are constant in time.
The interval of retained rungs is nonempty. A numerical calculation still needs to control
the residual between steps, rounding and the evaluation of the integrals.
-/

namespace PhyslibQuantumMechanics.Bragg

open Complex PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Rabi
open scoped ComplexConjugate

variable {ω : ℤ → ℝ} {Ω φ : ℝ} {ψ χ : ℝ → Ladder}

/-! ## Stability for the full ladder -/

/-- The real inner product that drives the change of squared distance depends only on the residual. -/
lemma re_inner_error {x y dx dy ρ : Ladder}
    (hx : ∀ n : ℤ, I * dx n = (ω n : ℂ) * x n +
      ((Ω / 2 : ℝ) : ℂ) * ph φ * x (n - 1) + ((Ω / 2 : ℝ) : ℂ) * ph (-φ) * x (n + 1))
    (hy : ∀ n : ℤ, I * dy n = (ω n : ℂ) * y n +
      ((Ω / 2 : ℝ) : ℂ) * ph φ * y (n - 1) + ((Ω / 2 : ℝ) : ℂ) * ph (-φ) * y (n + 1) + ρ n) :
    (inner ℂ (x - y) (dx - dy)).re = -(inner ℂ (x - y) ρ).im := by
  have h : (inner ℂ (x - y) (I • (dx - dy) + ρ)).im = 0 := by
    apply im_inner_ladder (ω := ω) (w := ((Ω / 2 : ℝ) : ℂ) * ph φ)
    intro n
    simp only [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_sub, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, conj_ph]
    linear_combination hx n - hy n
  rw [inner_add_right, inner_smul_right] at h
  simpa [Complex.mul_im, eq_neg_iff_add_eq_zero] using h

/-- Derivative of the squared ladder norm, with no division by the norm at zero. -/
lemma error_sq_deriv {e : ℝ → Ladder} {z : Ladder} {s : ℝ}
    (h : HasDerivAt e z s) :
    HasDerivAt (fun t => ‖e t‖ ^ 2) (2 * (inner ℂ (e s) z).re) s := by
  let := InnerProductSpace.rclikeToReal ℂ Ladder
  exact h.norm_sq

/-- Two solutions of the same full ladder equations stay the same distance apart. -/
theorem IsLadderSolution.norm_sub_eq (hψ : IsLadderSolution ω Ω φ ψ)
    (hχ : IsLadderSolution ω Ω φ χ) (t : ℝ) :
    ‖ψ t - χ t‖ = ‖ψ 0 - χ 0‖ := by
  obtain ⟨η, hη⟩ := hψ
  obtain ⟨ξ, hξ⟩ := hχ
  have hd : ∀ s, HasDerivAt (fun r => ‖ψ r - χ r‖ ^ 2) 0 s := by
    intro s
    have h := re_inner_error (ρ := 0) (dy := ξ s) (y := χ s) (hη s).2
      (fun n => by simpa using (hξ s).2 n)
    exact (error_sq_deriv ((hη s).1.sub (hξ s).1)).congr_deriv (by simp [h])
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0)

/-- A differentiable solution of the infinite ladder is determined by its initial state. -/
theorem IsLadderSolution.unique (hψ : IsLadderSolution ω Ω φ ψ)
    (hχ : IsLadderSolution ω Ω φ χ) (hi : ψ 0 = χ 0) : ψ = χ := by
  funext t
  exact sub_eq_zero.mp (norm_eq_zero.mp (by rw [hψ.norm_sub_eq hχ, hi, sub_self, norm_zero]))

/-! ## Finite interval and zero extension -/

/-- Amplitudes on the retained momentum states `l, …, u`. -/
abbrev CutoffState (l u : ℤ) := Set.Icc l u → ℂ

variable {l u : ℤ}

/-- Extend the retained amplitudes to `ℓ²(ℤ)` by zero. -/
noncomputable def cutoffEmbed : CutoffState l u →L[ℂ] Ladder :=
  ∑ i : Set.Icc l u, (lp.singleContinuousLinearMap ℂ (fun _ : ℤ => ℂ) 2 i.val).comp
    (ContinuousLinearMap.proj i)

/-- At each retained rung the extension agrees with the finite state. All other amplitudes vanish. -/
lemma cutoffEmbed_apply (a : CutoffState l u) (n : ℤ) :
    cutoffEmbed a n = if h : n ∈ Set.Icc l u then a ⟨n, h⟩ else 0 := by
  simp only [cutoffEmbed, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, lp.singleContinuousLinearMap_apply, lp.coeFn_sum,
    Finset.sum_apply, single_apply']
  split_ifs with hn
  · rw [Finset.sum_eq_single_of_mem (⟨n, hn⟩ : Set.Icc l u) (Finset.mem_univ _)]
    · simp
    · intro i _ hi
      exact ite_eq_right fun he => hi (Subtype.ext he.symm)
  · apply Finset.sum_eq_zero
    intro i _
    have hne : n ≠ i.val := fun he => hn (he.symm ▸ i.property)
    exact ite_eq_right hne

/-- The tridiagonal Hamiltonian on the retained interval, with zero exterior amplitudes. -/
noncomputable def cutoffHamiltonian (ω : ℤ → ℝ) (Ω φ : ℝ) :
    CutoffState l u →L[ℂ] CutoffState l u :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a i => (ω i.val : ℂ) * a i +
        ((Ω / 2 : ℝ) : ℂ) * ph φ * cutoffEmbed a (i.val - 1) +
        ((Ω / 2 : ℝ) : ℂ) * ph (-φ) * cutoffEmbed a (i.val + 1)
      map_add' := by
        intro a b
        funext i
        simp only [map_add, lp.coeFn_add, Pi.add_apply]
        ring
      map_smul' := by
        intro c a
        funext i
        simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

/-- The finite ladder Schrödinger equation, in frequency units. -/
def IsCutoffSolution (ω : ℤ → ℝ) (Ω φ : ℝ) (a : ℝ → CutoffState l u) : Prop :=
  ∀ t, HasDerivAt a (gen 1 (cutoffHamiltonian ω Ω φ) (a t)) t

/-- Every finite initial vector gives a solution by exponentiating the finite Hamiltonian. -/
theorem isCutoffSolution_evol (ω : ℤ → ℝ) (Ω φ : ℝ) (a : CutoffState l u) :
    IsCutoffSolution ω Ω φ (fun t => evol 1 (cutoffHamiltonian ω Ω φ) t a) :=
  hasDerivAt_evol_apply 1 (cutoffHamiltonian ω Ω φ) a

/-! ## The residual lives at the first omitted sites -/

/-- The two exterior terms of `i ∂ₜ a - H a` for the zero extension. -/
noncomputable def cutoffResidual (Ω φ : ℝ) (a : CutoffState l u) : Ladder :=
  lp.single 2 (l - 1) (-(((Ω / 2 : ℝ) : ℂ) * ph (-φ) * cutoffEmbed a l)) +
    lp.single 2 (u + 1) (-(((Ω / 2 : ℝ) : ℂ) * ph φ * cutoffEmbed a u))

/-- Only the equations one rung beyond either edge receive a residual. -/
lemma cutoffResidual_apply (Ω φ : ℝ) (a : CutoffState l u) (n : ℤ) :
    cutoffResidual Ω φ a n =
      (if n = l - 1 then -(((Ω / 2 : ℝ) : ℂ) * ph (-φ) * cutoffEmbed a l) else 0) +
      (if n = u + 1 then -(((Ω / 2 : ℝ) : ℂ) * ph φ * cutoffEmbed a u) else 0) := by
  simp only [cutoffResidual, lp.coeFn_add, Pi.add_apply, single_apply']

/-- The embedded finite generator satisfies the full ladder equation with the two
exterior residuals. -/
theorem cutoff_eq (ω : ℤ → ℝ) (Ω φ : ℝ) (a : CutoffState l u) (n : ℤ) :
    I * cutoffEmbed (gen 1 (cutoffHamiltonian ω Ω φ) a) n =
      (ω n : ℂ) * cutoffEmbed a n + ((Ω / 2 : ℝ) : ℂ) * ph φ * cutoffEmbed a (n - 1) +
      ((Ω / 2 : ℝ) : ℂ) * ph (-φ) * cutoffEmbed a (n + 1) + cutoffResidual Ω φ a n := by
  rw [cutoffResidual_apply]
  by_cases hn : n ∈ Set.Icc l u
  · have hn' := Set.mem_Icc.mp hn
    have hgen : I • gen 1 (cutoffHamiltonian ω Ω φ) a = cutoffHamiltonian ω Ω φ a := by
      rw [← smul_apply]
      simpa using congrArg (fun f : CutoffState l u →L[ℂ] CutoffState l u => f a)
        (ihbar_smul_gen 1 (cutoffHamiltonian ω Ω φ) one_ne_zero)
    rw [cutoffEmbed_apply, dite_eq_left hn, cutoffEmbed_apply a n, dite_eq_left hn,
      ite_eq_right (show n ≠ l - 1 by omega), ite_eq_right (show n ≠ u + 1 by omega), add_zero, add_zero]
    exact congrFun hgen ⟨n, hn⟩
  · rw [Set.mem_Icc] at hn
    have hz (b : CutoffState l u) (k : ℤ) (hk : ¬ (l ≤ k ∧ k ≤ u)) :
        cutoffEmbed b k = 0 := by rw [cutoffEmbed_apply, dite_eq_right (show k ∉ Set.Icc l u from hk)]
    have hl : cutoffEmbed a (n + 1) = if n = l - 1 then cutoffEmbed a l else 0 := by
      split_ifs with h
      · rw [show n + 1 = l by omega]
      · exact hz _ _ (by omega)
    have hu : cutoffEmbed a (n - 1) = if n = u + 1 then cutoffEmbed a u else 0 := by
      split_ifs with h
      · rw [show n - 1 = u by omega]
      · exact hz _ _ (by omega)
    rw [hz _ _ hn, hz _ _ hn, hl, hu]
    split_ifs <;> ring

/-- Euclidean norm of the two retained edge amplitudes. For a one-site interval
the same site feeds two different exterior sites, so it contributes twice. -/
noncomputable def edgeNorm (a : CutoffState l u) : ℝ :=
  Real.sqrt (‖cutoffEmbed a l‖ ^ 2 + ‖cutoffEmbed a u‖ ^ 2)

/-- Exact size of the defect. It is independent of the phase and the diagonal energies. -/
theorem norm_cutoffResidual (hlu : l ≤ u) (Ω φ : ℝ) (a : CutoffState l u) :
    ‖cutoffResidual Ω φ a‖ = |Ω| / 2 * edgeNorm a := by
  have hne : l - 1 ≠ u + 1 := by omega
  unfold edgeNorm
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), norm_sq_of_support {l - 1, u + 1}]
  · rw [Finset.sum_pair hne]
    simp only [cutoffResidual_apply, ite_true, ite_eq_right hne, ite_eq_right (Ne.symm hne),
      add_zero, zero_add, norm_neg, norm_mul, norm_ph, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_two, mul_pow, mul_add]
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [cutoffResidual_apply, hn.1, hn.2]

variable {a : ℝ → CutoffState l u}

/-- The Euclidean norm of the two edge amplitudes varies continuously with the finite state. -/
lemma continuous_edgeNorm (hc : Continuous a) : Continuous (fun t => edgeNorm (a t)) := by
  have h (n : ℤ) : Continuous (fun t => cutoffEmbed (a t) n) := by
    simp only [cutoffEmbed_apply]
    by_cases hn : n ∈ Set.Icc l u
    · simp only [dite_eq_left hn]
      exact (continuous_apply _).comp hc
    · simp only [dite_eq_right hn]
      exact continuous_const
  exact (((h l).norm.pow 2).add ((h u).norm.pow 2)).sqrt

/-- The edge norm of a finite solution is continuous throughout the pulse. -/
lemma IsCutoffSolution.continuous_edgeNorm (ha : IsCutoffSolution ω Ω φ a) :
    Continuous (fun t => edgeNorm (a t)) :=
  Bragg.continuous_edgeNorm (continuous_iff_continuousAt.mpr fun s => (ha s).continuousAt)

/-! ## Integrating the error estimate -/

/-- Smooth the norm at zero and subtract the accumulated residual. The resulting
function is nonincreasing, even where the error vanishes. -/
lemma norm_le_integral {e e' : ℝ → Ladder} {ε : ℝ → ℝ} (hε : Continuous ε)
    (hn : ∀ s, 0 ≤ ε s) (he : ∀ s, HasDerivAt e (e' s) s)
    (hb : ∀ s, (inner ℂ (e s) (e' s)).re ≤ ε s * ‖e s‖) {t : ℝ} (ht : 0 ≤ t) :
    ‖e t‖ ≤ ‖e 0‖ + ∫ s in (0 : ℝ)..t, ε s := by
  refine le_of_forall_pos_le_add fun b hb₀ => ?_
  let f := fun s => Real.sqrt (‖e s‖ ^ 2 + b ^ 2) - ∫ r in (0 : ℝ)..s, ε r
  have hpos : ∀ s, 0 < ‖e s‖ ^ 2 + b ^ 2 := fun s => by positivity
  have hle : ∀ s, ‖e s‖ ≤ Real.sqrt (‖e s‖ ^ 2 + b ^ 2) := fun s =>
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hd : ∀ s, HasDerivAt f
      (2 * (inner ℂ (e s) (e' s)).re / (2 * Real.sqrt (‖e s‖ ^ 2 + b ^ 2)) - ε s) s :=
    fun s => (((error_sq_deriv (he s)).add_const _).sqrt (hpos s).ne').sub
      (intervalIntegral.integral_hasDerivAt_right (hε.intervalIntegrable _ _)
        hε.aestronglyMeasurable.stronglyMeasurableAtFilter hε.continuousAt)
  have bound : ∀ s, deriv f s ≤ 0 := by
    intro s
    have hs := Real.sqrt_pos.mpr (hpos s)
    rw [(hd s).deriv, sub_nonpos, div_le_iff₀ (by positivity)]
    linarith [hb s, mul_le_mul_of_nonneg_left (hle s) (hn s)]
  have hdiff := image_sub_le_mul_sub_of_deriv_le (fun s => (hd s).differentiableAt) bound ht
  have h0 : Real.sqrt (‖e 0‖ ^ 2 + b ^ 2) ≤ ‖e 0‖ + b := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [norm_nonneg (e 0)]
  simp only [f, intervalIntegral.integral_same, sub_zero, zero_mul] at hdiff
  linarith [hle t]

/-- For a differentiable finite trajectory with continuous derivative, the error is at most
the initial mismatch plus two integrated terms. The edge amplitudes measure truncation, while
the deviation of `da` from the finite generator measures error within the retained rungs.
The latter uses the Euclidean norm via zero extension. -/
theorem norm_sub_cutoff_le_of_deriv (hlu : l ≤ u) (hψ : IsLadderSolution ω Ω φ ψ)
    {da : ℝ → CutoffState l u} (ha : ∀ s, HasDerivAt a (da s) s)
    (hc : Continuous da) {t : ℝ} (ht : 0 ≤ t) :
    ‖ψ t - cutoffEmbed (a t)‖ ≤ ‖ψ 0 - cutoffEmbed (a 0)‖ +
      ∫ s in (0 : ℝ)..t, (|Ω| / 2 * edgeNorm (a s) +
        ‖cutoffEmbed (da s - gen 1 (cutoffHamiltonian ω Ω φ) (a s))‖) := by
  obtain ⟨η, hη⟩ := hψ
  let G := gen 1 (cutoffHamiltonian (l := l) (u := u) ω Ω φ)
  let d (s : ℝ) := cutoffEmbed (da s - G (a s))
  have ca : Continuous a := continuous_iff_continuousAt.mpr fun s => (ha s).continuousAt
  have cd : Continuous d := cutoffEmbed.continuous.comp (hc.sub (G.continuous.comp ca))
  have hd : ∀ s, HasDerivAt (fun r => ψ r - cutoffEmbed (a r))
      (η s - cutoffEmbed (da s)) s := fun s => (hη s).1.sub
    ((cutoffEmbed.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s (ha s))
  refine norm_le_integral (ε := fun s => |Ω| / 2 * edgeNorm (a s) + ‖d s‖)
    ((continuous_const.mul (continuous_edgeNorm ca)).add cd.norm)
    (fun s => by unfold edgeNorm; positivity) hd (fun s => ?_) ht
  let ρ := cutoffResidual Ω φ (a s) + I • d s
  have heq (n : ℤ) : I * cutoffEmbed (da s) n =
      (ω n : ℂ) * cutoffEmbed (a s) n + ((Ω / 2 : ℝ) : ℂ) * ph φ * cutoffEmbed (a s) (n - 1) +
      ((Ω / 2 : ℝ) : ℂ) * ph (-φ) * cutoffEmbed (a s) (n + 1) + ρ n := by
    simp only [ρ, d, G, map_sub, lp.coeFn_smul, lp.coeFn_add, lp.coeFn_sub,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination cutoff_eq ω Ω φ (a s) n
  have hρ : ‖ρ‖ ≤ |Ω| / 2 * edgeNorm (a s) + ‖d s‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_cutoffResidual hlu, norm_smul, norm_I, one_mul]
  rw [re_inner_error (hη s).2 heq, mul_comm]
  exact (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hρ (norm_nonneg _))))

/-- **Truncation error for the Bragg ladder.** The distance between the full state
and the zero-extended finite state grows by at most `|Ω|/2` times the integrated edge norm.
The two initial states may differ. -/
theorem norm_sub_cutoff_le_add (hlu : l ≤ u) (hψ : IsLadderSolution ω Ω φ ψ)
    (ha : IsCutoffSolution ω Ω φ a) {t : ℝ} (ht : 0 ≤ t) :
    ‖ψ t - cutoffEmbed (a t)‖ ≤ ‖ψ 0 - cutoffEmbed (a 0)‖ +
      |Ω| / 2 * ∫ s in (0 : ℝ)..t, edgeNorm (a s) := by
  have ca : Continuous a := continuous_iff_continuousAt.mpr fun s => (ha s).continuousAt
  have hc := (gen 1 (cutoffHamiltonian (l := l) (u := u) ω Ω φ)).continuous.comp ca
  rw [← intervalIntegral.integral_const_mul]
  simpa only [sub_self, map_zero, norm_zero, add_zero] using
    norm_sub_cutoff_le_of_deriv hlu hψ ha hc ht

/-- For identical initial states the entire error is bounded by the integrated
amplitudes at the two retained edges. -/
theorem norm_sub_cutoff_le (hlu : l ≤ u) (hψ : IsLadderSolution ω Ω φ ψ)
    (ha : IsCutoffSolution ω Ω φ a) (hi : ψ 0 = cutoffEmbed (a 0)) {t : ℝ} (ht : 0 ≤ t) :
    ‖ψ t - cutoffEmbed (a t)‖ ≤ |Ω| / 2 * ∫ s in (0 : ℝ)..t, edgeNorm (a s) := by
  simpa only [hi, sub_self, norm_zero, zero_add] using norm_sub_cutoff_le_add hlu hψ ha ht

/-- If the edge norm stays below `B` during the pulse, the error is at most
`|Ω| t B / 2` for identical initial states. -/
theorem norm_sub_cutoff_le_of_edge_le (hlu : l ≤ u) (hψ : IsLadderSolution ω Ω φ ψ)
    (ha : IsCutoffSolution ω Ω φ a) (hi : ψ 0 = cutoffEmbed (a 0)) {t B : ℝ} (ht : 0 ≤ t)
    (hB : ∀ s ∈ Set.Icc 0 t, edgeNorm (a s) ≤ B) :
    ‖ψ t - cutoffEmbed (a t)‖ ≤ |Ω| / 2 * (t * B) := by
  refine (norm_sub_cutoff_le hlu hψ ha hi ht).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (g := fun _ => B) ht
    (ha.continuous_edgeNorm.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) hB
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using h

/-- The population outside the retained interval is at most the square of the
state error bound when the initial state is supported in the interval. -/
theorem cutoff_leakage_le (hlu : l ≤ u) (hψ : IsLadderSolution ω Ω φ ψ)
    (ha : IsCutoffSolution ω Ω φ a) (hi : ψ 0 = cutoffEmbed (a 0)) {t : ℝ} (ht : 0 ≤ t) :
    ∑' n : ℤ, (if n ∈ Set.Icc l u then 0 else ‖ψ t n‖ ^ 2) ≤
      (|Ω| / 2 * ∫ s in (0 : ℝ)..t, edgeNorm (a s)) ^ 2 := by
  let e := ψ t - cutoffEmbed (a t)
  have hle : ∀ n : ℤ, (if n ∈ Set.Icc l u then 0 else ‖ψ t n‖ ^ 2) ≤ ‖e n‖ ^ 2 := by
    intro n
    split_ifs with hn
    · positivity
    · simp [e, cutoffEmbed_apply, hn]
  have hs := Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
    hle (summable_norm_sq e)
  exact (hs.tsum_le_tsum hle (summable_norm_sq e)).trans
    ((hasSum_norm_sq e).tsum_eq.le.trans
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_cutoff_le hlu hψ ha hi ht) 2))

end PhyslibQuantumMechanics.Bragg
