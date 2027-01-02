/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.CHSHFactor
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Process.Filtration

/-!
# Independent inputs to a Bell experiment with memory

The past at step n contains exactly the inputs with index less than n.
With independent uniform setting pairs, both stations can remember every
earlier pair. As an example, each reports the first bit of the last pair
and ignores its current setting. Both responses change with the shared
past. Fresh settings still give a win probability of three quarters.

Independence is used to construct the example. The conditional bound in
`CHSHConditional` also applies to sources with biased or dependent settings
when they satisfy the conditional floor.
-/

namespace PhyslibQuantumMechanics.CHSH

open MeasureTheory ProbabilityTheory Filter
noncomputable section

/-- Information strictly before trial n, numbering trials from zero. -/
def past (α : Type*) [m : MeasurableSpace α] :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → α)) where
  seq n := ⨆ k < n, MeasurableSpace.comap (fun u : ℕ → α => u k) m
  mono' _ _ h := iSup₂_le fun k hk => le_iSup₂_of_le k (lt_of_lt_of_le hk h) le_rfl
  le' _ := iSup₂_le fun k _ => (measurable_pi_apply k).comap_le

variable {α : Type*} [m : MeasurableSpace α]

/-- Earlier inputs are available to the devices and the observer. -/
theorem past_measurable {i n : ℕ} (hi : i < n) :
    Measurable[past α n] (fun u : ℕ → α => u i) := by
  exact (comap_measurable _).mono (le_iSup₂_of_le i hi le_rfl) le_rfl

/-- For an independent stream the conditional mean of any integrable
real function of the next input is its one-trial mean. -/
theorem fresh_mean (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ)
    {f : α → ℝ} (hf : Measurable f) :
    (Measure.infinitePi (fun _ : ℕ => ν))[fun u => f (u n) | past α n] =ᵐ[
      Measure.infinitePi (fun _ : ℕ => ν)] fun _ => ∫ a, f a ∂ν := by
  let P := Measure.infinitePi (fun _ : ℕ => ν)
  let X (k : ℕ) (u : ℕ → α) := u k
  let G (k) := MeasurableSpace.comap (X k) m
  have hm (k) : G k ≤ (inferInstance : MeasurableSpace (ℕ → α)) := (measurable_pi_apply k).comap_le
  have hi : iIndep G P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ => id) (fun _ => measurable_id)
  have hd : Indep (G n) (past α n) P := by
    have h := indep_iSup_of_disjoint hm hi (S := {n}) (T := Set.Iio n) (by simp)
    rwa [iSup_singleton] at h
  have hh : StronglyMeasurable[G n] (fun u => f (u n)) :=
    (hf.comp (comap_measurable (X n))).stronglyMeasurable
  refine (condExp_indep_eq (hm n) ((past α).le n) hh hd).trans ?_
  have he : (∫ u, f (u n) ∂P) = ∫ a, f a ∂ν := by
    rw [← integral_map (measurable_pi_apply n).aemeasurable hf.aestronglyMeasurable]
    rw [Measure.infinitePi_map_eval]
  exact ae_of_all P fun _ => he

/-- The uniform law on all four pairs. -/
def fairPair : Measure (Bool × Bool) := Measure.uniformOfFinset Finset.univ

/-- The four equally likely pairs have total mass one. -/
instance fairPair_probability : IsProbabilityMeasure fairPair where
  measure_univ := by
    norm_num [fairPair, Measure.uniformOfFinset_apply, Fintype.card_prod]
    exact ENNReal.div_self (by norm_num) (by norm_num)

/-- A device can remember the last setting pair. Its output at trial zero
is false, then it repeats the first setting bit of the previous trial. -/
def memoryBit : ℕ → (ℕ → Bool × Bool) → Bool
  | 0, _ => false
  | n+1, u => (u n).1

/-- Both stations use the shared past, so their reported bits agree. -/
def memoryTrial (n : ℕ) (u : ℕ → Bool × Bool) : Record :=
  (u n, memoryBit n u, memoryBit n u)

/-- Both stations can determine the shared bit before the next input. -/
theorem memoryBit_known (n : ℕ) : Measurable[past (Bool × Bool) n] (memoryBit n) := by
  cases n with
  | zero => exact measurable_const
  | succ n => exact (past_measurable (α := Bool × Bool) (Nat.lt_succ_self n)).fst

/-- Once the settings arrive the observer knows the full record. -/
theorem memoryTrial_known (n : ℕ) :
    Measurable[past (Bool × Bool) (n+1)] (memoryTrial n) := by
  have hb := (memoryBit_known n).mono ((past _).mono (Nat.le_succ n)) le_rfl
  exact (past_measurable (Nat.lt_succ_self n)).prodMk (hb.prodMk hb)

/-- The example satisfies the full conditional floor at every trial index. -/
theorem memoryTrial_local (n : ℕ) :
    LocalAt (Measure.infinitePi (fun _ : ℕ => fairPair))
      (past (Bool × Bool) n) (1/4) (memoryTrial n) := by
  refine ⟨_, fun _ => memoryBit n, fun _ => memoryBit n, le_rfl, (past _).le n,
    fun _ => memoryBit_known n, fun _ => memoryBit_known n, ae_of_all _ fun _ => rfl, ?_⟩
  intro s
  let f (a : Bool × Bool) : ℝ := if a = s then 1 else 0
  have h : (∫ a, f a ∂fairPair) = 1/4 := by
    rw [integral_fintype Integrable.of_finite]
    norm_num [f, fairPair, Measure.real, Fintype.card_prod]
  filter_upwards [fresh_mean fairPair n (measurable_of_finite f)] with u hu
  exact (hu.trans h).ge

/-- Shared memory can attain the conditional bound, even as the two bits
change from trial to trial. -/
theorem memoryTrial_sharp (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => fairPair))[score ∘ memoryTrial n |
      past (Bool × Bool) n] =ᵐ[Measure.infinitePi (fun _ : ℕ => fairPair)]
        fun _ => 3 / 4 := by
  let f (s : Bool × Bool) : ℝ := if s.1 && s.2 then 0 else 1
  have he : score ∘ memoryTrial n = fun u => f (u n) := by
    funext u
    simp [score, win, memoryTrial, f]
    cases h₁ : (u n).1 <;> cases h₂ : (u n).2 <;> simp
  have hi : (∫ a, f a ∂fairPair) = 3/4 := by
    rw [integral_fintype Integrable.of_finite]
    norm_num [Fintype.sum_prod_type, f, fairPair, Measure.real, Fintype.card_prod]
  rw [he]
  refine (fresh_mean fairPair n (measurable_of_finite f)).trans ?_
  exact ae_of_all _ fun _ => hi

/-- If the hidden state reveals the pair of settings in advance, locally
preassigned responses can win every trial despite uniform observed settings.
Here the hidden state is the pair itself. -/
theorem leaked_settings :
    let z : Bool × Bool → Record := fun s => (s, false, s.1 && s.2)
    LocalAt fairPair ⊥ 0 z ∧
    (∀ s, (∫ u, selected s (z u) ∂fairPair) = 1 / 4) ∧
    (∀ s, score (z s) = 1) := by
  intro z
  refine ⟨⟨inferInstance, fun _ _ => false, fun _ s => s.1 && s.2, bot_le, le_rfl,
    fun _ => measurable_const, fun _ => measurable_of_finite _, ae_of_all _ fun _ => rfl, ?_⟩,
    ?_, ?_⟩
  · intro s
    apply condExp_nonneg
    exact ae_of_all _ fun u => by simp [selected]; split <;> simp
  · intro s
    rw [integral_fintype Integrable.of_finite]
    norm_num [selected, z, fairPair, Measure.real, Fintype.card_prod]
  · intro s
    simp [score, z, win]

end
end PhyslibQuantumMechanics.CHSH
