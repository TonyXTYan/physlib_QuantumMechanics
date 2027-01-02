/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.PairAmplitudes

/-!
# A Bell test with unresolved modes

## Overview

A pair of detectors can register many distinguishable modes without recording
which one fired. Add their coincidence counts in each output, then form the
correlation. The resulting CHSH value is a mean over modes weighted by the
number of detected coincidences. Averaging the correlations with equal weights
can give a different answer.

## Key results

* `total_pos`, `sum_counts` give a positive, setting-independent total as soon
  as one populated mode is accepted.
* `observed_average`, `bellS_average` derive the mean from the four output
  counts. Dark modes have zero weight.
* `observed_scale` shows that a common change of efficiency cancels.
* `abs_bellS_le_of_modes` transfers a uniform bound to the measured value.
* `local_bound` proves the local bound under fair sampling for a finite
  mixture of local intensities.
* `bellS_coherence`, `exists_phase` give the value at standard settings and
  the effect of matching a common phase to the sum of the coherences.
* `opposite_cancel`, `unweighted_cancel`, `unequal_violation` compare two
  modes of opposite phase. Their unweighted mean is zero when both are
  bright. When the first mode gives nine times as many counts as the second,
  the standard settings give S > 2.

## Hypotheses

The two splitters are balanced. Each unresolved mode has four input pair
amplitudes, in the sense of `Bell.pairAmp`. The finite set of modes adds
incoherently. The response η is nonnegative, may vary with the mode and
is the same for all settings and output ports. A physical correlation needs
a positive total. The four settings are common to all modes.

This is a coincidence-conditioned test. A local bound of two requires fair
sampling. In the local intensity model of `Bell.abs_chsh_intensity_le_two`,
each side's detected total must be independent of its setting for each hidden
variable. A constant mean coincidence total alone does not establish this.
-/

namespace PhyslibQuantumMechanics.Bell.Unresolved

open Finset PhyslibQuantumMechanics.Bragg
open scoped InnerProductSpace Real

noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (η : ι → ℝ) (Φ : ι → Fin 2 → Fin 2 → E)

/-- Detected coincidence counts in the output ports `i` and `j`. -/
def counts (a b : ℝ) (i j : Fin 2) : ℝ :=
  ∑ k, η k * pairRate (splitter a) (splitter b) (Φ k) i j

/-- Total accepted intensity, expressed in terms of the incoming modes. -/
def total : ℝ := ∑ k, η k * pairTotal (Φ k)

/-- Correlation of the four accumulated counts. -/
def observed (a b : ℝ) : ℝ :=
  corr (counts η Φ a b) / ∑ i, ∑ j, counts η Φ a b i j

/-- Fraction of all detected coincidences due to a particular mode. -/
def weight (k : ι) : ℝ := η k * pairTotal (Φ k) / total η Φ

/-- Both splitters conserve total intensity, so the denominator is independent
of the two phases. -/
theorem sum_counts (a b : ℝ) : ∑ i, ∑ j, counts η Φ a b i j = total η Φ := by
  unfold counts total
  simp_rw [← sum_pairRate_splitter (Φ _) a b, mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

variable {η Φ}

omit [InnerProductSpace ℂ E] in
/-- Nonnegative mode responses give a nonnegative total count. -/
theorem total_nonneg (hη : ∀ k, 0 ≤ η k) (Φ : ι → Fin 2 → Fin 2 → E) : 0 ≤ total η Φ :=
  sum_nonneg fun k _ => mul_nonneg (hη k) (pairTotal_nonneg _)

omit [InnerProductSpace ℂ E] in
/-- A single accepted mode of positive intensity suffices for a positive
normalisation. The other modes may have zero intensity. -/
theorem total_pos (hη : ∀ k, 0 ≤ η k) {k : ι} (hk : 0 < η k) (hΦ : 0 < pairTotal (Φ k)) :
    0 < total η Φ :=
  sum_pos' (fun i _ => mul_nonneg (hη i) (pairTotal_nonneg _))
    ⟨k, mem_univ k, mul_pos hk hΦ⟩

omit [InnerProductSpace ℂ E] in
/-- Each mode contributes a nonnegative fraction of the coincidences. -/
theorem weight_nonneg (hη : ∀ k, 0 ≤ η k) (Φ : ι → Fin 2 → Fin 2 → E) (k : ι) :
    0 ≤ weight η Φ k :=
  div_nonneg (mul_nonneg (hη k) (pairTotal_nonneg _)) (total_nonneg hη Φ)

omit [InnerProductSpace ℂ E] in
/-- The mode weights sum to one in a populated sample. -/
theorem sum_weight (hT : 0 < total η Φ) : ∑ k, weight η Φ k = 1 := by
  simp only [weight, ← sum_div]
  exact div_self hT.ne'

/-- The signed count is the total times the correlation. This also holds
at zero intensity because then all four nonnegative counts vanish. -/
private theorem signed_count (v : Fin 2 → Fin 2 → E) (a b : ℝ) :
    corr (pairRate (splitter a) (splitter b) v) = pairTotal v * pairCorr v a b := by
  rw [pairCorr, sum_pairRate_splitter]
  by_cases hv : pairTotal v = 0
  · let N := pairRate (splitter a) (splitter b) v
    have hn (i j) : 0 ≤ N i j := sq_nonneg _
    have h : ∑ i, ∑ j, N i j = 0 := (sum_pairRate_splitter v a b).trans hv
    rw [hv, zero_mul]
    change N 0 0 + N 1 1 - N 0 1 - N 1 0 = 0
    simp only [Fin.sum_univ_two] at h
    linarith only [h, hn 0 0, hn 0 1, hn 1 0, hn 1 1]
  · exact (mul_div_cancel₀ _ hv).symm

variable (η Φ)

/-- The observed correlation is the mean with coincidence weights, including
when some modes are dark. -/
theorem observed_average (a b : ℝ) :
    observed η Φ a b = ∑ k, weight η Φ k * pairCorr (Φ k) a b := by
  rw [observed, sum_counts]
  have hc : corr (counts η Φ a b) =
      ∑ k, η k * corr (pairRate (splitter a) (splitter b) (Φ k)) := by
    simp only [counts, corr, mul_sub, mul_add, sum_add_distrib, sum_sub_distrib]
  simp only [hc, signed_count, weight, div_mul_eq_mul_div, sum_div, mul_assoc]

/-- The weights do not change with the settings, so the same average applies
to the whole CHSH combination for any four phases. -/
theorem bellS_average (a₀ a₁ b₀ b₁ : ℝ) :
    bellS (observed η Φ) a₀ a₁ b₀ b₁ =
      ∑ k, weight η Φ k * bellS (pairCorr (Φ k)) a₀ a₁ b₀ b₁ := by
  simp only [bellS, observed_average, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]

/-- Scaling every acceptance by one positive factor leaves the correlation
unchanged. Independent uniform efficiencies enter through their product. -/
theorem observed_scale {r : ℝ} (hr : 0 < r) :
    observed (fun k => r * η k) Φ = observed η Φ := by
  funext a b
  simp only [observed_average, weight, total, mul_assoc, ← mul_sum, mul_div_mul_left _ _ hr.ne']

variable {η Φ}

/-- In particular, modes with `|S| ≤ 2` at the chosen settings cannot yield a
violation by pooling their counts with a fixed nonnegative response. -/
theorem abs_bellS_le_of_modes (hη : ∀ k, 0 ≤ η k) (hT : 0 < total η Φ)
    {a₀ a₁ b₀ b₁ c : ℝ}
    (h : ∀ k, 0 < weight η Φ k → |bellS (pairCorr (Φ k)) a₀ a₁ b₀ b₁| ≤ c) :
    |bellS (observed η Φ) a₀ a₁ b₀ b₁| ≤ c := by
  rw [bellS_average]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k, weight η Φ k * c := by
      refine sum_le_sum fun k _ => ?_
      rcases (weight_nonneg hη Φ k).eq_or_lt with hk | hk
      · simp [← hk]
      · rw [abs_mul, abs_of_pos hk]
        exact mul_le_mul_of_nonneg_left (h k hk) hk.le
    _ = c := by rw [← sum_mul, sum_weight hT, one_mul]

/-! ## Fair sampling -/

/-- **Local bound for a finite mixture.** Suppose that the four observed
tables arise from local nonnegative intensities with fixed weights. A label
can specify both a hidden variable and an unresolved mode. For each label,
the sum of the two outputs on each side is assumed to be independent of
the local setting. No normalisation of the mixture weights is needed. -/
theorem local_bound (hT : 0 < total η Φ) (a b : Fin 2 → ℝ)
    {Λ : Type*} [Fintype Λ] (w : Λ → ℝ) (A B : Λ → Fin 2 → Fin 2 → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hA : ∀ k s i, 0 ≤ A k s i) (hB : ∀ k s i, 0 ≤ B k s i)
    {P Q : Λ → ℝ} (hp : ∀ k s, A k s 0 + A k s 1 = P k)
    (hq : ∀ k s, B k s 0 + B k s 1 = Q k)
    (hmodel : ∀ s t i j, counts η Φ (a s) (b t) i j = ∑ k, w k * (A k s i * B k t j)) :
    |bellS (observed η Φ) (a 0) (a 1) (b 0) (b 1)| ≤ 2 := by
  let X k s := A k s 0 - A k s 1
  let Y k s := B k s 0 - B k s 1
  have hx (k s) : |X k s| ≤ P k := by
    rw [← hp k s, abs_le]
    unfold X
    constructor <;> linarith [hA k s 0, hA k s 1]
  have hy (k s) : |Y k s| ≤ Q k := by
    rw [← hq k s, abs_le]
    unfold Y
    constructor <;> linarith [hB k s 0, hB k s 1]
  have hn : total η Φ = ∑ k, w k * (P k * Q k) := by
    rw [← sum_counts η Φ (a 0) (b 0)]
    simp only [Fin.sum_univ_two, hmodel, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← hp k 0, ← hq k 0]
    ring
  have hc (s t) : observed η Φ (a s) (b t) =
      (∑ k, w k * (X k s * Y k t)) / total η Φ := by
    rw [observed, sum_counts]
    simp only [corr, hmodel, ← sum_add_distrib, ← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun k _ => by unfold X Y; ring
  simp only [bellS, hc, ← add_div, ← sub_div, ← sum_add_distrib, ← sum_sub_distrib]
  rw [abs_div, abs_of_pos hT, div_le_iff₀ hT, hn, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [← mul_add, ← mul_add, ← mul_sub, abs_mul, abs_of_nonneg (hw k), mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (abs_chsh_le_two_mul (hx k 0) (hx k 1) (hy k 0) (hy k 1))
    (hw k)

/-! ## The same experiment in a direct sum -/

variable (η Φ)

/-- Keep the unresolved label as an orthogonal component of the wave.
Multiplication by √η gives each component the correct count weight. -/
def ensemble (i j : Fin 2) : PiLp 2 (fun _ : ι => E) :=
  WithLp.toLp 2 fun k => ((√(η k) : ℝ) : ℂ) • Φ k i j

/-- Mixing commutes with retaining the label as an orthogonal component. -/
theorem mix_ensemble (a b : ℝ) (i j : Fin 2) (k : ι) :
    (mix (splitter a) (splitter b) (ensemble η Φ) i j) k =
      ((√(η k) : ℝ) : ℂ) • mix (splitter a) (splitter b) (Φ k) i j := by
  simp only [mix, Fin.sum_univ_two, ensemble, PiLp.add_apply, PiLp.smul_apply,
    smul_add, smul_comm _ ((√(η k) : ℝ) : ℂ)]

variable {η}

/-- Incoherent addition of the measured counts equals the squared norm
of the vector with its orthogonal labels. -/
theorem ensemble_rate (hη : ∀ k, 0 ≤ η k) (a b : ℝ) (i j : Fin 2) :
    pairRate (splitter a) (splitter b) (ensemble η Φ) i j = counts η Φ a b i j := by
  rw [pairRate, PiLp.norm_sq_eq_of_L2]
  simp only [mix_ensemble, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt (hη _), counts, pairRate]

/-- The squared norm summed over the four incoming channels gives the total
accepted intensity. -/
theorem ensemble_total (hη : ∀ k, 0 ≤ η k) : pairTotal (ensemble η Φ) = total η Φ := by
  rw [← sum_pairRate_splitter _ 0 0, ← sum_counts η Φ 0 0]
  simp only [ensemble_rate Φ hη]

/-- The correlation can therefore be evaluated with the ordinary pair
amplitude formula, even if several modes contribute to one output count. -/
theorem observed_eq_pairCorr (hη : ∀ k, 0 ≤ η k) :
    observed η Φ = pairCorr (ensemble η Φ) := by
  funext a b
  simp only [observed, pairCorr, corr, ensemble_rate Φ hη]

/-- Overlap of the two direct channels, summed over all accepted labels. -/
def coherence (η : ι → ℝ) (Φ : ι → Fin 2 → Fin 2 → E) : ℂ :=
  ∑ k, (η k : ℂ) * ⟪Φ k 0 0, Φ k 1 1⟫_ℂ

/-- Only contributions with the same unresolved label enter the overlap. -/
theorem ensemble_inner (hη : ∀ k, 0 ≤ η k) :
    ⟪ensemble η Φ 0 0, ensemble η Φ 1 1⟫_ℂ = coherence η Φ := by
  rw [PiLp.inner_apply, coherence]
  refine sum_congr rfl fun k _ => ?_
  simp only [ensemble, WithLp.ofLp_toLp, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (hη k)]

/-- At the standard settings the real part of the total coherence controls
the signal. Crossed channels contribute to the denominator. -/
theorem bellS_coherence (hη : ∀ k, 0 ≤ η k) (α : ℝ) :
    bellS (observed η Φ) α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) =
      2 * √2 * (2 * (ph (-α) * coherence η Φ).re / total η Φ) := by
  rw [observed_eq_pairCorr Φ hη, bellS_pairCorr, ensemble_inner Φ hη, ensemble_total Φ hη]

/-- One phase choice aligns the analyser with the combined coherence.
Coherences of different phases can cancel even for bright individual modes. -/
theorem exists_phase (hη : ∀ k, 0 ≤ η k) :
    ∃ α, bellS (observed η Φ) α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) =
      2 * √2 * (2 * ‖coherence η Φ‖ / total η Φ) := by
  simpa only [observed_eq_pairCorr Φ hη, ensemble_inner Φ hη, ensemble_total Φ hη]
    using exists_bellS_eq (ensemble η Φ)

/-! ## Two Bell pairs with opposite phases -/

/-- Two modes with direct amplitudes `(u,u)` and `(v,−v)`. Their incoming
coincidence rates are proportional to `u²` and `v²`. -/
def opposite (u v : ℝ) (k : Bool) (i j : Fin 2) : ℂ :=
  if i = j then (if k then u else if i = 0 then v else -v) else 0

/-- Each mode contributes twice the square of its amplitude to the counts. -/
theorem opposite_rates (u v : ℝ) :
    pairTotal (opposite u v true) = 2 * u ^ 2 ∧ pairTotal (opposite u v false) = 2 * v ^ 2 := by
  simp [pairTotal, Fin.sum_univ_two, opposite, Complex.norm_real, two_mul]

/-- The total rate of two opposite phases is the sum of their intensities. -/
theorem opposite_total (u v : ℝ) :
    total (fun _ => 1) (opposite u v) = 2 * (u ^ 2 + v ^ 2) := by
  simp [total, (opposite_rates u v).1, (opposite_rates u v).2, mul_add]

/-- The same two intensities enter the coherence with opposite signs. -/
theorem opposite_coherence (u v : ℝ) :
    coherence (fun _ => 1) (opposite u v) = ((u ^ 2 - v ^ 2 : ℝ) : ℂ) := by
  simp [coherence, opposite, RCLike.inner_apply]
  ring

/-- With equal intensities the entire fringe disappears, for every pair
of phase settings. -/
theorem opposite_cancel (u a b : ℝ) :
    observed (fun _ => 1) (opposite u u) a b = 0 := by
  have hη : ∀ _ : Bool, 0 ≤ (1 : ℝ) := fun _ => zero_le_one
  rw [observed_eq_pairCorr _ hη, pairCorr_splitter, ensemble_inner _ hη, opposite_coherence]
  have h : ensemble (fun _ => 1) (opposite u u) 0 1 = 0 := by
    ext k
    simp [ensemble, opposite]
  simp [h]

/-- Taking the arithmetic mean of the two normalised correlations would
give zero for every pair of settings, regardless of the count ratio. -/
theorem unweighted_cancel {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (a b : ℝ) :
    (pairCorr (opposite u v true) a b + pairCorr (opposite u v false) a b) / 2 = 0 := by
  rw [pairCorr_splitter, pairCorr_splitter, (opposite_rates u v).1, (opposite_rates u v).2]
  simp [opposite, RCLike.inner_apply, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow]
  field_simp
  ring

/-- With a nine-to-one ratio of intensities and identical efficiencies,
both modes are counted and the normalised CHSH value exceeds two. -/
theorem unequal_violation :
    0 < total (fun _ => 1) (opposite 3 1) ∧
    2 < bellS (observed (fun _ => 1) (opposite 3 1))
      0 (Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  have hη : ∀ _ : Bool, 0 ≤ (1 : ℝ) := fun _ => zero_le_one
  constructor
  · rw [opposite_total]
    norm_num
  · have h := bellS_coherence (opposite 3 1) hη 0
    rw [zero_add, neg_zero, ph_zero, one_mul, opposite_coherence, Complex.ofReal_re,
      opposite_total] at h
    rw [h]
    norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

end

end PhyslibQuantumMechanics.Bell.Unresolved
