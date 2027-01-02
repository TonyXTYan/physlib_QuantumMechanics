/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.MultipartiteQuantum

/-!
# Which GHZ experiments rule out which local models?

Use orthogonal equatorial settings at each station, an offset φ for
Charlie, and visibility V in [0,1]. The complement of the pure signal
is uniform white noise.

* At zero offset, the Mermin expression reaches four. The data exclude
  fully local models exactly above visibility 1/2. Even at unit visibility
  the complete table still admits a hybrid model.
* At offset −π/4, the Svetlichny expression reaches 4√2. Both classes of
  models are excluded exactly above visibility √2/2.
* `experiment_local_iff` and `experiment_hybrid_iff` give the complete
  phase dependence. The converses reproduce all 64 output probabilities.

The two ceilings in `MultipartiteQuantum` hold for arbitrary Hilbert
spaces with opposite-site commuting binary observables. The examples
below saturate them using just three qubits.
-/

namespace PhyslibQuantumMechanics.Multipartite

noncomputable section

/-- Both Mermin scores and their signed sum as a function of Charlie's offset. -/
theorem scores (V φ : ℝ) :
    mermin (corr (experiment V φ)) = 4 * V * Real.cos φ ∧
    odd (corr (experiment V φ)) = -4 * V * Real.sin φ ∧
    svetlichny (corr (experiment V φ)) = 4 * V * (Real.cos φ - Real.sin φ) := by
  rw [experiment_corr]
  obtain ⟨hm, ho, hs⟩ := fringe_scores (V * Real.cos φ) (-V * Real.sin φ)
  rw [hm, ho, hs]
  constructor
  · ring
  · constructor <;> ring

/-- The two Mermin scores together determine the squared visibility
even with an unknown phase offset. -/
theorem visibility_sq (V φ : ℝ) :
    mermin (corr (experiment V φ)) ^ 2 + odd (corr (experiment V φ)) ^ 2 = 16 * V ^ 2 := by
  rw [(scores V φ).1, (scores V φ).2.1]
  linear_combination 16 * V ^ 2 * Real.sin_sq_add_cos_sq φ

/-- Exact fully local region for the noisy GHZ table. -/
theorem experiment_local_iff {V : ℝ} (hV : 0 ≤ V) (φ : ℝ) :
    LocalLaw (experiment V φ) ↔ V * max |Real.cos φ| |Real.sin φ| ≤ 1 / 2 := by
  rw [experiment_eq, fringe_local_iff, abs_mul, abs_mul, abs_neg, abs_of_nonneg hV,
    mul_max_of_nonneg _ _ hV, max_le_iff]

/-- Exact hybrid region for the noisy GHZ table. -/
theorem experiment_hybrid_iff {V : ℝ} (hV : 0 ≤ V) (φ : ℝ) :
    HybridLaw (experiment V φ) ↔ V * (|Real.cos φ| + |Real.sin φ|) ≤ 1 := by
  rw [experiment_eq, fringe_hybrid_iff, abs_mul, abs_mul, abs_neg, abs_of_nonneg hV, mul_add]

/-- Above √2/2 visibility at least one Mermin test excludes full locality,
whatever the common offset. -/
theorem phase_independent {V : ℝ} (hV : Real.sqrt 2 / 2 < V) (φ : ℝ) :
    ¬ LocalLaw (experiment V φ) := by
  intro h
  obtain ⟨hm, ho⟩ := mermin_local h.local_corr
  have hsq {a : ℝ} (ha : |a| ≤ 2) : a ^ 2 ≤ 4 := by
    rw [abs_le] at ha
    nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr ha.1)]
  have hp : 1 / 2 < V ^ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
      Real.sqrt_nonneg 2, mul_pos (sub_pos.mpr hV)
        (show 0 < V + Real.sqrt 2 / 2 by linarith [Real.sqrt_nonneg 2])]
  linarith [hsq hm, hsq ho, visibility_sq V φ]

/-- With the X/Y choices full locality holds exactly up to visibility
one half. The hybrid model is possible at every visibility. -/
theorem xy_threshold {V : ℝ} (hV : V ∈ Set.Icc (0 : ℝ) 1) :
    (LocalLaw (experiment V 0) ↔ V ≤ 1 / 2) ∧ HybridLaw (experiment V 0) := by
  rw [experiment_local_iff hV.1, experiment_hybrid_iff hV.1]
  simpa using hV.2

/-- Charlie rotates both settings by −π/4. -/
def tilted : ℝ := -(Real.pi / 4)

/-- At the tilted settings the local and hybrid thresholds coincide. -/
theorem tilted_threshold {V : ℝ} (hV : 0 ≤ V) :
    (LocalLaw (experiment V tilted) ↔ V ≤ Real.sqrt 2 / 2) ∧
    (HybridLaw (experiment V tilted) ↔ V ≤ Real.sqrt 2 / 2) := by
  have hr : 0 < Real.sqrt 2 := by positivity
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [experiment_local_iff hV, experiment_hybrid_iff hV]
  simp only [tilted, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four,
    abs_neg, abs_of_pos (show 0 < Real.sqrt 2 / 2 by positivity), max_self]
  have hh : V * Real.sqrt 2 ≤ 1 ↔ V ≤ Real.sqrt 2 / 2 := by
    constructor
    · intro h
      have he := mul_le_mul_of_nonneg_right h hr.le
      rw [mul_assoc, hs] at he
      linarith
    · intro h
      linarith [mul_le_mul_of_nonneg_right h hr.le]
  constructor <;> rw [← hh] <;> constructor <;> intro h <;> linarith

/-- Simultaneous realisation and violation of the local Mermin ceiling
in the X/Y experiment. A hybrid explanation of the full table survives. -/
theorem mermin_attained :
    Realises (corr (experiment 1 0)) alice bob (charlie 0) vector ∧
    mermin (corr (experiment 1 0)) = 4 ∧
    ¬ LocalLaw (experiment 1 0) ∧ HybridLaw (experiment 1 0) := by
  have h := xy_threshold (V := 1) (by simp)
  refine ⟨ghz_realises 0, ?_, ?_, h.2⟩
  · norm_num [(scores 1 0).1]
  · rw [h.1]
    norm_num

/-- The tilted experiment reaches 4√2, excluding even mixtures over
all cuts with unrestricted within-pair communication. -/
theorem svetlichny_attained :
    Realises (corr (experiment 1 tilted)) alice bob (charlie tilted) vector ∧
    svetlichny (corr (experiment 1 tilted)) = 4 * Real.sqrt 2 ∧
    ¬ HybridLaw (experiment 1 tilted) := by
  refine ⟨ghz_realises tilted, ?_, ?_⟩
  · rw [(scores 1 tilted).2.2]
    simp only [tilted, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring
  · rw [(tilted_threshold (V := 1) (by norm_num)).2]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

end
end PhyslibQuantumMechanics.Multipartite
