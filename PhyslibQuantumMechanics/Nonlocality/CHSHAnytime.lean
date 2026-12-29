/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.CHSHChange
import PhyslibQuantumMechanics.Nonlocality.CHSHStream
import PhyslibQuantumMechanics.Nonlocality.EvidenceProcess

/-!
# Sequential CHSH tests with memory

Before trial i the observer knows F i and fixes a stake in [0,1]. By
time i + 1 the complete record is available. The local null allows new
hidden information and new response tables at every step, subject to the
conditional floor on the settings. Neither the win rate nor the device
state needs to be stationary.

Use the win advantage for a general floor or, under uniform settings,
the gain over two constant answers. The crossing bound covers all times
for one prespecified strategy. To choose between strategies after seeing
the data, allocate error levels in advance as in `ville_family`.
-/

namespace PhyslibQuantumMechanics.CHSH
open MeasureTheory Filter
noncomputable section

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℕ m}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Complete records, available at the end of each trial. -/
structure Run (F : Filtration ℕ m) where
  /-- Both settings and both scored outputs. -/
  read : ℕ → Ω → Record
  /-- At time i + 1 the observer knows record i. -/
  known : ∀ i, Measurable[F (i+1)] (read i)

/-- A predictable sequence of fractions, which can change after each record. -/
abbrev Strategy (F : Filtration ℕ m) := (i : ℕ) → Stake (F i)

/-- A fixed fraction for all trials. -/
def constantStake (F : Filtration ℕ m) (b : ℝ) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    Strategy F := fun _ => Stake.fixed _ b hb

namespace Run

variable (R : Run F) (b : Strategy F) {X : Record → ℝ} {c ℓ : ℝ}

/-- Locality and the conditional setting floor at each stage of the experiment. -/
def Local (μ : Measure Ω) (ℓ : ℝ) : Prop := ∀ n, LocalAt μ (F n) ℓ (R.read n)

/-- One multiplier per trial, including trials where neither station clicks. -/
def factors (X : Record → ℝ) (i : ℕ) : Ω → ℝ := (b i).factor (X ∘ R.read i)

/-- Cumulative evidence after n recorded trials. -/
def evidence (X : Record → ℝ) : ℕ → Ω → ℝ := capital (R.factors b X)

/-- A record is measurable on the full sample space. -/
theorem measurable (i : ℕ) : Measurable (R.read i) := (R.known i).mono (F.le _) le_rfl

/-- The factors are observed in time and remain between zero and two. -/
theorem bounded (hx : ∀ z, |X z| ≤ 1) : Factors F (R.factors b X) where
  known i := measurable_const.add (((b i).known.mono (F.mono (Nat.le_succ i)) le_rfl).mul
    ((measurable_of_finite X).comp (R.known i)))
  nonneg i ω := ((b i).factor_mem (X := X ∘ R.read i) (fun _ => hx _) ω).1
  bound := ⟨2, fun i ω => ((b i).factor_mem (X := X ∘ R.read i) (fun _ => hx _) ω).2⟩

/-- The product for any bounded score with nonpositive conditional drift
is a test supermartingale. -/
theorem test (hx : ∀ z, |X z| ≤ 1)
    (h : ∀ i, μ[X ∘ R.read i | F i] ≤ᵐ[μ] 0) :
    Supermartingale (R.evidence b X) F μ := by
  refine (R.bounded b hx).supermartingale fun i =>
    (b i).cond_factor_le (F.le i) ?_ (h i)
  refine Integrable.of_bound ((measurable_of_finite X).comp
    (R.measurable i)).aestronglyMeasurable 1 ?_
  exact ae_of_all μ fun ω => by rw [Real.norm_eq_abs]; exact hx _

/-- Conditional locality makes the win-advantage product a nonnegative
supermartingale with initial value one. -/
theorem advantage_test (hℓ : ℓ ∈ Set.Icc (0 : ℝ) (1/4)) (h : R.Local μ ℓ) :
    Supermartingale (R.evidence b (advantage ℓ)) F μ :=
  R.test b (advantage_abs hℓ) (fun i => (h i).cond_advantage_le (R.measurable i))

/-- False-alarm probability for all inspections and any stopping policy,
including for an imperfect source of settings. -/
theorem anytime (hℓ : ℓ ∈ Set.Icc (0 : ℝ) (1/4)) (h : R.Local μ ℓ) (hc : 0 < c) :
    μ.real {ω | ∃ n, c ≤ R.evidence b (advantage ℓ) n ω} ≤ 1 / c :=
  ville (R.advantage_test b hℓ h) (capital_zero _)
    (R.bounded b (advantage_abs hℓ)).capital_nonneg hc

/-- When each pair has conditional probability one quarter, subtract
the constant-answer win on the very same settings. The result retains
the crossing guarantee while double misses have factor one. -/
theorem anytime_change (h : R.Local μ (1/4)) (hc : 0 < c) :
    μ.real {ω | ∃ n, c ≤ R.evidence b change n ω} ≤ 1 / c :=
  ville (R.test b change_abs (fun i => (h i).fair_change (R.measurable i))) (capital_zero _)
    (R.bounded b change_abs).capital_nonneg hc

end Run

/-- An explicit local experiment with shared memory and a five per cent
false-alarm bound even when evidence is monitored indefinitely. -/
theorem memory_anytime (b : Strategy (past (Bool × Bool))) :
    let R : Run (past (Bool × Bool)) := ⟨memoryTrial, memoryTrial_known⟩
    (Measure.infinitePi (fun _ : ℕ => fairPair)).real
      {ω | ∃ n, 20 ≤ R.evidence b (advantage (1/4)) n ω} ≤ 1/20 := by
  intro R
  exact R.anytime b (by constructor <;> norm_num) memoryTrial_local (by norm_num)

end
end PhyslibQuantumMechanics.CHSH
