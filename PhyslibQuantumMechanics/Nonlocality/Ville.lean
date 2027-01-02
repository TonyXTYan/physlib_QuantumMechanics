/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Probability.Martingale.OptionalStopping

/-!
# Watching a test throughout an experiment

A nonnegative supermartingale starting at one ever reaches a positive
threshold c with probability at most 1/c. First stop on the first crossing
or at a deterministic horizon, whichever comes first. Apply the bounded
optional stopping theorem to the negative process. Finally take the union
over horizons. A finite family of tests can share a prescribed error
budget even when the observer reports the most favourable crossing.
-/

namespace PhyslibQuantumMechanics

open MeasureTheory Filter

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℕ m} {M : ℕ → Ω → ℝ} {c : ℝ}

/-- A uniform bound on the probability of any crossing by a fixed horizon. -/
theorem ville_finite (h : Supermartingale M F μ) (h₀ : ∀ ω, M 0 ω = 1)
    (hn : ∀ n ω, 0 ≤ M n ω) (hc : 0 < c) (N : ℕ) :
    μ.real {ω | ∃ n ≤ N, c ≤ M n ω} ≤ 1 / c := by
  let τ : Ω → WithTop ℕ := fun ω => ↑(hittingBtwn M (Set.Ici c) 0 N ω)
  have hs : IsStoppingTime F τ :=
    h.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hb (ω) : τ ω ≤ (N : WithTop ℕ) := WithTop.coe_le_coe.mpr (hittingBtwn_le ω)
  have hstart : (fun _ : Ω => ((0 : ℕ) : WithTop ℕ)) ≤ τ := fun _ => bot_le
  have hi := h.neg.expected_stoppedValue_mono (isStoppingTime_const F 0) hs hstart hb
  change (∫ ω, -M 0 ω ∂μ) ≤ ∫ ω, -stoppedValue M τ ω ∂μ at hi
  have hu : (∫ ω, stoppedValue M τ ω ∂μ) ≤ 1 := by
    simpa only [h₀, integral_neg, integral_const, probReal_univ, one_smul, neg_le_neg_iff] using hi
  have ht : Integrable (stoppedValue M τ) μ := by
    have hneg : Integrable (-(stoppedValue M τ)) μ := h.neg.integrable_stoppedValue hs hb
    exact integrable_neg_iff.mp hneg
  have he : {ω | ∃ n ≤ N, c ≤ M n ω} ⊆ {ω | c ≤ stoppedValue M τ ω} := by
    rintro ω ⟨n, hN, hw⟩
    exact stoppedValue_hittingBtwn_mem (u := M) (s := Set.Ici c) (n := 0) (m := N)
      ⟨n, ⟨Nat.zero_le _, hN⟩, hw⟩
  refine (measureReal_mono he).trans ?_
  rw [le_div_iff₀ hc, mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun ω => hn _ ω) ht c).trans hu

/-- Ville's inequality for all discrete times, with no terminal horizon.
Inspecting the evidence after every trial needs no correction for the number
of inspections. -/
theorem ville (h : Supermartingale M F μ) (h₀ : ∀ ω, M 0 ω = 1)
    (hn : ∀ n ω, 0 ≤ M n ω) (hc : 0 < c) :
    μ.real {ω | ∃ n, c ≤ M n ω} ≤ 1 / c := by
  let E (N : ℕ) := {ω | ∃ n ≤ N, c ≤ M n ω}
  have hm : Monotone E := by
    intro N K hNK ω
    rintro ⟨n, hn, hh⟩
    exact ⟨n, hn.trans hNK, hh⟩
  have he : {ω | ∃ n, c ≤ M n ω} = ⋃ N, E N := by
    ext ω
    simp [E]
    exact ⟨fun ⟨n, h⟩ => ⟨n, n, le_rfl, h⟩, fun ⟨_, n, _, h⟩ => ⟨n, h⟩⟩
  rw [he, measureReal_def, hm.measure_iUnion]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  refine iSup_le fun N => ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E N))]
  exact ENNReal.ofReal_le_ofReal (ville_finite h h₀ hn hc N)

/-- Preallocate error levels to a finite family. Reporting any crossing,
even one selected from the data, costs at most their sum. No independence
between tests is used. -/
theorem ville_family {ι : Type*} [Fintype ι] (M : ι → ℕ → Ω → ℝ)
    (h : ∀ i, Supermartingale (M i) F μ) (h₀ : ∀ i ω, M i 0 ω = 1)
    (hn : ∀ i n ω, 0 ≤ M i n ω) {α : ι → ℝ} (ha : ∀ i, 0 < α i) :
    μ.real {ω | ∃ i n, 1 / α i ≤ M i n ω} ≤ ∑ i, α i := by
  let E (i : ι) := {ω | ∃ n, 1 / α i ≤ M i n ω}
  have he : {ω | ∃ i n, 1 / α i ≤ M i n ω} = ⋃ i ∈ Finset.univ, E i := by
    ext
    simp [E]
  rw [he]
  refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  simpa only [E, one_div, inv_inv] using
    ville (h i) (h₀ i) (hn i) (one_div_pos.mpr (ha i))

end PhyslibQuantumMechanics
