/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.MultimodeBell

/-!
# Stability of coincidence correlations under amplitude errors

## Overview

Suppose approximate pair amplitudes predict a coincidence count R. Sum the
squared errors in the four amplitudes over the unresolved modes with the
same response weights as the counts. Write ε for an upper bound on the
square root of this sum.

The splitter preserves the error norm. Group the outputs into equal and
unequal ports. Their square roots of counts form a two-component vector
whose displacement is at most ε. The normalised correlation depends only
on the direction of this vector. This gives a bound using the reference
count, which can be known when the actual count is still uncertain.

## Key results

* `total_pos_of_error` ensures a positive actual count when ε² < R.
* `observed_error_le` bounds the error in each correlation by 2ε/√R.
* `bellS_error_le` bounds the CHSH error by 8ε/√R for any four settings.
* `robust_violation` gives a sufficient margin for the measured value to
  remain outside the local interval.
* `unequal_robust` certifies the two-mode example for a relative error of 3%.

## Hypotheses

Each mode has a fixed nonnegative response, common to all settings and
output ports. Both sets of amplitudes use the same balanced splitters and
the same responses. The estimates require positive reference and actual
counts. The margin test deduces positivity from the error budget. To infer
a violation from normalised coincidences one also needs fair sampling, as
in `Unresolved.local_bound`.
-/

namespace PhyslibQuantumMechanics.Bell.Unresolved

open PhyslibQuantumMechanics.Bragg
open scoped InnerProductSpace Real

noncomputable section

/-! ## Normalised contrast for two groups of outputs -/

/-- The change of a normalised difference of two intensities is controlled
by the distance between the square roots of those intensities. -/
private theorem contrast_le {a b c d ε : ℝ}
    (hp : 0 < a ^ 2 + b ^ 2) (hr : 0 < c ^ 2 + d ^ 2) (he : 0 ≤ ε)
    (hd : (a - c) ^ 2 + (b - d) ^ 2 ≤ ε ^ 2) :
    |(a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2) - (c ^ 2 - d ^ 2) / (c ^ 2 + d ^ 2)| ≤
      2 * ε / √(c ^ 2 + d ^ 2) := by
  have h₁ : (a * d + b * c) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    linarith only [sq_nonneg (a * c - b * d)]
  have h₂ : (a * d - b * c) ^ 2 ≤ (a ^ 2 + b ^ 2) * ε ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd hp.le)
    linarith only [sq_nonneg (a * (a - c) + b * (b - d))]
  have h :
      (a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2) - (c ^ 2 - d ^ 2) / (c ^ 2 + d ^ 2) =
        2 * (a * d + b * c) * (a * d - b * c) / ((a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2)) := by
    rw [div_sub_div _ _ hp.ne' hr.ne']
    ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, h, div_pow, div_pow, Real.sq_sqrt hr.le, div_le_div_iff₀ (by positivity) hr,
    mul_pow, mul_pow]
  calc
    _ ≤ 2 ^ 2 * ((a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2)) *
        ((a ^ 2 + b ^ 2) * ε ^ 2) * (c ^ 2 + d ^ 2) := by gcongr
    _ = _ := by ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {u v : Fin 2 → Fin 2 → E} {ε : ℝ}

/-- Group output `(0,i)` with output `(1,j)`, keeping the two alternatives
orthogonal. Use `(i,j) = (0,1)` for the equal ports and `(1,0)` for unequal. -/
private def ports (a b : ℝ) (u : Fin 2 → Fin 2 → E) (i j : Fin 2) : WithLp 2 (E × E) :=
  WithLp.toLp 2 (mix (splitter a) (splitter b) u 0 i, mix (splitter a) (splitter b) u 1 j)

/-- Each group has intensity equal to the sum of its two coincidence rates. -/
private theorem ports_sq (a b : ℝ) (u : Fin 2 → Fin 2 → E) (i j : Fin 2) :
    ‖ports a b u i j‖ ^ 2 =
      pairRate (splitter a) (splitter b) u 0 i + pairRate (splitter a) (splitter b) u 1 j :=
  WithLp.prod_norm_sq_eq_of_L2 _

/-- The splitting and grouping operations act linearly on the error vector. -/
private theorem ports_sub (a b : ℝ) (u v : Fin 2 → Fin 2 → E) (i j : Fin 2) :
    ports a b (u - v) i j = ports a b u i j - ports a b v i j := by
  have hm (k l) : mix (splitter a) (splitter b) (u - v) k l =
      mix (splitter a) (splitter b) u k l - mix (splitter a) (splitter b) v k l := by
    simp only [mix, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
  unfold ports
  rw [hm, hm]
  rfl

/-- The two groups together account for all incoming intensity. -/
private theorem ports_total (a b : ℝ) (u : Fin 2 → Fin 2 → E) :
    ‖ports a b u 0 1‖ ^ 2 + ‖ports a b u 1 0‖ ^ 2 = pairTotal u := by
  rw [ports_sq, ports_sq, ← sum_pairRate_splitter u a b]
  simp only [Fin.sum_univ_two]
  ring

/-- Equal ports count positively and unequal ports negatively. -/
private theorem pairCorr_ports (a b : ℝ) (u : Fin 2 → Fin 2 → E) :
    pairCorr u a b = (‖ports a b u 0 1‖ ^ 2 - ‖ports a b u 1 0‖ ^ 2) /
      (‖ports a b u 0 1‖ ^ 2 + ‖ports a b u 1 0‖ ^ 2) := by
  rw [pairCorr, sum_pairRate_splitter, ports_total, ports_sq, ports_sq, corr, sub_sub]

omit [InnerProductSpace ℂ E] in
/-- A sufficiently close perturbation cannot make every channel dark. -/
theorem pairTotal_pos_of_error (h : pairTotal (u - v) < pairTotal v) : 0 < pairTotal u := by
  by_contra! hu
  have hz : u = 0 := by
    funext i j
    have hn : ‖u i j‖ ^ 2 ≤ pairTotal u :=
      (Finset.single_le_sum (f := fun l => ‖u i l‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun k => ∑ l, ‖u k l‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
          (Finset.mem_univ i))
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hn.trans hu) (sq_nonneg _)))
  simp [hz, pairTotal] at h

/-- Correlations of two sets of pair amplitudes at arbitrary phases.
Here `v` is the reference and `ε` bounds the norm of the amplitude errors. -/
theorem pairCorr_error_le (hu : 0 < pairTotal u) (hv : 0 < pairTotal v)
    (he : 0 ≤ ε) (h : pairTotal (u - v) ≤ ε ^ 2) (a b : ℝ) :
    |pairCorr u a b - pairCorr v a b| ≤ 2 * ε / √(pairTotal v) := by
  have hgap (i j) : (‖ports a b u i j‖ - ‖ports a b v i j‖) ^ 2 ≤
      ‖ports a b (u - v) i j‖ ^ 2 := by
    rw [ports_sub, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2
  have hd := (add_le_add (hgap 0 1) (hgap 1 0)).trans ((ports_total a b (u - v)).le.trans h)
  rw [pairCorr_ports, pairCorr_ports, ← ports_total a b v]
  exact contrast_le (by rwa [ports_total]) (by rwa [ports_total]) he hd

/-! ## Several unresolved modes -/

variable {ι : Type*} [Fintype ι] {η : ι → ℝ} {Φ Ψ : ι → Fin 2 → Fin 2 → E}

/-- The squared error in the direct sum is exactly the sum of squared errors
in the input channels, with the same detector response as the counts. -/
theorem ensemble_error (hη : ∀ k, 0 ≤ η k) (Φ Ψ : ι → Fin 2 → Fin 2 → E) :
    pairTotal (ensemble η Φ - ensemble η Ψ) = total η (Φ - Ψ) := by
  rw [← ensemble_total _ hη]
  congr 1
  ext i j k
  simp [ensemble, smul_sub]

/-- The actual count is positive whenever the sum of squared amplitude
errors is smaller than the reference count. -/
theorem total_pos_of_error (hη : ∀ k, 0 ≤ η k)
    (h : total η (Φ - Ψ) < total η Ψ) : 0 < total η Φ := by
  rw [← ensemble_total Φ hη]
  apply pairTotal_pos_of_error
  rwa [ensemble_error hη, ensemble_total Ψ hη]

/-- The measured correlation changes by at most twice the relative error
in the amplitudes, with the reference intensity in the denominator. -/
theorem observed_error_le (hη : ∀ k, 0 ≤ η k)
    (hp : 0 < total η Φ) (hr : 0 < total η Ψ)
    (he : 0 ≤ ε) (h : total η (Φ - Ψ) ≤ ε ^ 2) (a b : ℝ) :
    |observed η Φ a b - observed η Ψ a b| ≤ 2 * ε / √(total η Ψ) := by
  rw [observed_eq_pairCorr Φ hη, observed_eq_pairCorr Ψ hη, ← ensemble_total Ψ hη]
  refine pairCorr_error_le ?_ ?_ he ?_ a b
  · rwa [ensemble_total Φ hη]
  · rwa [ensemble_total Ψ hη]
  · rwa [ensemble_error hη]

/-- At any four common settings, the errors in the four correlations
contribute at most eight times the relative amplitude error to CHSH. -/
theorem bellS_error_le (hη : ∀ k, 0 ≤ η k)
    (hp : 0 < total η Φ) (hr : 0 < total η Ψ)
    (he : 0 ≤ ε) (h : total η (Φ - Ψ) ≤ ε ^ 2) (a₀ a₁ b₀ b₁ : ℝ) :
    |bellS (observed η Φ) a₀ a₁ b₀ b₁ - bellS (observed η Ψ) a₀ a₁ b₀ b₁| ≤
      8 * ε / √(total η Ψ) := by
  have bound (a b) := abs_le.mp (observed_error_le hη hp hr he h a b)
  unfold bellS
  rw [abs_le, show 8 * ε / √(total η Ψ) = 4 * (2 * ε / √(total η Ψ)) by ring]
  constructor <;> linarith only [bound a₀ b₀, bound a₀ b₁, bound a₁ b₀, bound a₁ b₁]

/-- **A margin for a violation.** Given a reference prediction Ψ and an
error budget, one can guarantee both a positive mean count and a CHSH value
outside the local interval without knowing the actual total count. -/
theorem robust_violation (hη : ∀ k, 0 ≤ η k)
    (he : 0 ≤ ε) (h : total η (Φ - Ψ) ≤ ε ^ 2) (hs : ε ^ 2 < total η Ψ)
    {a₀ a₁ b₀ b₁ : ℝ}
    (hmargin : 2 + 8 * ε / √(total η Ψ) < |bellS (observed η Ψ) a₀ a₁ b₀ b₁|) :
    0 < total η Φ ∧ 2 < |bellS (observed η Φ) a₀ a₁ b₀ b₁| := by
  have hp := total_pos_of_error hη (h.trans_lt hs)
  have hr := (sq_nonneg ε).trans_lt hs
  have e := bellS_error_le hη hp hr he h a₀ a₁ b₀ b₁
  rw [abs_sub_comm] at e
  have hd := (abs_sub_abs_le_abs_sub _ _).trans e
  exact ⟨hp, by linarith⟩

/-- The opposite-phase example still exceeds the local bound if the norm
of the combined amplitude error is at most three per cent of the norm of
the reference amplitudes. The error includes changes in magnitude and phase. -/
theorem unequal_robust {Φ : Bool → Fin 2 → Fin 2 → ℂ}
    (h : total (fun _ => 1) (Φ - opposite 3 1) ≤
      (3 / 100 : ℝ) ^ 2 * total (fun _ => 1) (opposite 3 1)) :
    0 < total (fun _ => 1) Φ ∧
    2 < |bellS (observed (fun _ => 1) Φ) 0 (Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4)| := by
  let R := total (fun _ => 1) (opposite 3 1)
  have hr : 0 < R := unequal_violation.1
  have hη : ∀ _ : Bool, 0 ≤ (1 : ℝ) := fun _ => zero_le_one
  have hsq : (3 / 100 * √R) ^ 2 = (3 / 100 : ℝ) ^ 2 * R := by
    rw [mul_pow, Real.sq_sqrt hr.le]
  refine robust_violation (Ψ := opposite 3 1) hη (show 0 ≤ 3 / 100 * √R by positivity)
    (hsq.symm ▸ h) ?_ ?_
  · rw [hsq]
    exact mul_lt_of_lt_one_left hr (by norm_num)
  · have hh : 8 * (3 / 100 * √R) / √R = 8 * (3 / 100 : ℝ) := by
      rw [← mul_assoc, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hr).ne']
    rw [hh]
    apply lt_of_lt_of_le _ (le_abs_self _)
    have hc := bellS_coherence (opposite 3 1) hη 0
    rw [zero_add, neg_zero, ph_zero, one_mul, opposite_coherence, Complex.ofReal_re,
      opposite_total] at hc
    rw [hc]
    norm_num
    have hl : 7 / 5 < √2 := by
      exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith

end

end PhyslibQuantumMechanics.Bell.Unresolved
