/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.CHSH
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Three stations and two notions of locality

A full correlation is the mean product of the three signs. For a fully
local model the three conditional mean responses multiply. For a hybrid
model only one station is isolated. The other two can have any joint
response to their two settings, even allowing communication. The isolated
station can vary with the hidden variable.

* `mermin_local` bounds both Mermin expressions by two in absolute value.
* `svetlichny_hybrid` bounds the sum of their absolute values by four
  for every hybrid model. This includes both signs of the Svetlichny test.
* `local_saturates` gives a single local strategy attaining the first
  Mermin and Svetlichny bounds together.

These are constraints on the eight full correlations. The hidden-state
measure is the same at all setting triples and can be continuous. All
trials have an output sign at each station.
-/

namespace PhyslibQuantumMechanics.Multipartite

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- Mean product of the three outputs as a function of the three settings. -/
abbrev Corr := Bool → Bool → Bool → ℝ

/-- Three stochastic local responses that factor conditionally. -/
def Product (E : Corr) : Prop :=
  ∃ a b c : Bool → ℝ, (∀ x, |a x| ≤ 1) ∧ (∀ y, |b y| ≤ 1) ∧
    (∀ z, |c z| ≤ 1) ∧ ∀ x y z, E x y z = a x * b y * c z

/-- A choice of which single station is isolated from the other two. -/
inductive Cut where
  | alice
  | bob
  | charlie

/-- A single response at one station times a joint product expectation at
the other two. The latter can depend on both settings without restriction
apart from its range. -/
def Cut.response (k : Cut) (a : Bool → ℝ) (d : Bool → Bool → ℝ) : Corr :=
  match k with
  | .alice => fun x y z => a x * d y z
  | .bob => fun x y z => a y * d x z
  | .charlie => fun x y z => a z * d x y

/-- A single hidden state respecting any one of the three cuts. -/
def Split (E : Corr) : Prop :=
  ∃ (k : Cut) (a : Bool → ℝ) (d : Bool → Bool → ℝ),
    (∀ x, |a x| ≤ 1) ∧ (∀ y z, |d y z| ≤ 1) ∧ E = k.response a d

/-- A common probability measure over admissible response tables.
Only the resulting conditional tables need to be measurable.
They are averaged before applying the test. -/
def Mixture {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (allowed : X → Prop) (E : X) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (T : Ω → X), Integrable T μ ∧ (∀ ω, allowed (T ω)) ∧ E = ∫ ω, T ω ∂μ

/-- Fully local full correlations, with shared randomness. -/
def Local (E : Corr) : Prop := Mixture Product E

/-- Svetlichny's hybrid model. Both the cut and the two response tables
may vary with the hidden state. -/
def Hybrid (E : Corr) : Prop := Mixture Split E

/-- A uniform finite mixture is a particular hidden-state model. -/
theorem Mixture.uniform {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {ι : Type} [Fintype ι] [Nonempty ι] {allowed : X → Prop}
    (T : ι → X) (h : ∀ i, allowed (T i)) :
    Mixture allowed ((Fintype.card ι : ℝ)⁻¹ • ∑ i, T i) := by
  let : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  let μ : Measure ι := (Fintype.card ι : ℝ≥0∞)⁻¹ • Measure.count
  have hμ : IsProbabilityMeasure μ := by
    constructor
    simp [μ, Measure.count_apply_finite _ Set.finite_univ,
      ENNReal.inv_mul_cancel, Fintype.card_ne_zero]
  refine ⟨ι, inferInstance, μ, hμ, T, Integrable.of_finite, h, ?_⟩
  simp [μ, integral_smul_measure, integral_count]

/-- A linear statistic takes a mixture to a mixture. -/
theorem Mixture.map {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {allowed : X → Prop} {accepted : Y → Prop} {E : X} (h : Mixture allowed E)
    (L : X →L[ℝ] Y) (hl : ∀ T, allowed T → accepted (L T)) : Mixture accepted (L E) := by
  obtain ⟨Ω, m, μ, hμ, T, hi, ht, rfl⟩ := h
  exact ⟨Ω, m, μ, hμ, fun ω => L (T ω), L.integrable_comp hi,
    fun ω => hl _ (ht ω), (L.integral_comp_comm hi).symm⟩

/-- A fully local model obeys the hybrid restrictions with a fixed cut. -/
theorem Local.hybrid {E : Corr} (h : Local E) : Hybrid E := by
  obtain ⟨Ω, m, μ, hμ, T, hi, ht, he⟩ := h
  refine ⟨Ω, m, μ, hμ, T, hi, fun ω => ?_, he⟩
  obtain ⟨a, b, c, ha, hb, hc, h⟩ := ht ω
  refine ⟨.alice, a, fun y z => b y * c z, ha, fun y z => ?_, ?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hc z)).trans (hb y)
  · funext x y z
    exact (h x y z).trans (mul_assoc ..)

/-- Reading a fixed entry of a correlation table is linear. -/
def entry (x y z : Bool) : Corr →L[ℝ] ℝ :=
  { toFun := fun E => E x y z
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := by fun_prop }

/-- Mermin expression on the settings with an even number of second choices. -/
def mermin : Corr →L[ℝ] ℝ :=
  entry false false false - entry false true true -
    entry true false true - entry true true false

/-- Mermin expression on the complementary four settings. -/
def odd : Corr →L[ℝ] ℝ :=
  entry false false true + entry false true false +
    entry true false false - entry true true true

/-- The eight-term Svetlichny expression, positive at zero or one
second choices and negative at two or three. -/
def svetlichny : Corr →L[ℝ] ℝ := mermin + odd

/-- Explicit sign convention for the even settings. -/
theorem mermin_eq (E : Corr) : mermin E =
    E false false false - E false true true - E true false true - E true true false := rfl

/-- Explicit sign convention for the odd settings. -/
theorem odd_eq (E : Corr) : odd E =
    E false false true + E false true false + E true false false - E true true true := rfl

/-- Two signed bounds are equivalent to a bound on total absolute size. -/
theorem abs_pair {u v r : ℝ} : |u| + |v| ≤ r ↔ |u + v| ≤ r ∧ |u - v| ≤ r := by
  constructor
  · exact fun h => ⟨(abs_add_le ..).trans h, (abs_sub ..).trans h⟩
  · rintro ⟨h₁, h₂⟩
    rw [abs_le] at h₁ h₂
    rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv <;>
      simp only [abs_of_nonneg, abs_of_nonpos, hu, hv] <;> linarith

/-- A fixed linear bound on every admissible response table holds for
their mixture with the same probability law at all settings. -/
theorem Mixture.bound {allowed : Corr → Prop} {E : Corr} (h : Mixture allowed E)
    (L : Corr →L[ℝ] ℝ) {r : ℝ} (hL : ∀ T, allowed T → |L T| ≤ r) : |L E| ≤ r := by
  obtain ⟨Ω, m, μ, hμ, T, hi, ht, he⟩ := h
  rw [he, ← L.integral_comp_comm hi, ← Real.norm_eq_abs]
  have hb : ∀ᵐ ω ∂μ, ‖L (T ω)‖ ≤ r :=
    ae_of_all μ fun ω => by simpa only [Real.norm_eq_abs] using hL _ (ht ω)
  simpa using norm_integral_le_of_norm_le_const hb

private theorem mermin_point {a a' b b' c c' : ℝ}
    (ha : |a| ≤ 1) (ha' : |a'| ≤ 1) (hb : |b| ≤ 1) (hb' : |b'| ≤ 1)
    (hc : |c| ≤ 1) (hc' : |c'| ≤ 1) :
    |a * b * c - a * b' * c' - a' * b * c' - a' * b' * c| ≤ 2 := by
  let u := b * c - b' * c'
  let v := b * c' + b' * c
  have h : |u| + |v| ≤ 2 := by
    rw [abs_pair]
    have hp := CHSH.abs_chsh_le_two hb hb' hc hc'
    have hm := CHSH.abs_chsh_le_two hb (show |-b'| ≤ 1 by rwa [abs_neg]) hc
      (show |-c'| ≤ 1 by rwa [abs_neg])
    constructor
    · rwa [show u + v = CHSH.chsh b b' c c' by unfold CHSH.chsh u v; ring]
    · rwa [show u - v = CHSH.chsh b (-b') c (-c') by unfold CHSH.chsh u v; ring]
  calc
    _ = |a * u - a' * v| := by unfold u v; ring_nf
    _ ≤ |a * u| + |a' * v| := abs_sub ..
    _ ≤ |u| + |v| := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha)
        (mul_le_of_le_one_left (abs_nonneg _) ha')
    _ ≤ 2 := h

private theorem product_bound (E : Corr) (h : Product E) :
    |mermin E| ≤ 2 ∧ |odd E| ≤ 2 := by
  obtain ⟨a, b, c, ha, hb, hc, he⟩ := h
  rw [mermin_eq, odd_eq]
  simp only [he]
  refine ⟨mermin_point (ha _) (ha _) (hb _) (hb _) (hc _) (hc _), ?_⟩
  have ho := mermin_point (ha false) (ha true) (hb false) (hb true) (hc true)
    (show |-c false| ≤ 1 by rw [abs_neg]; exact hc false)
  simpa using ho

/-- A fully local stochastic model has both Mermin scores between −2 and 2. -/
theorem mermin_local {E : Corr} (h : Local E) : |mermin E| ≤ 2 ∧ |odd E| ≤ 2 :=
  ⟨Mixture.bound h mermin fun T ht => (product_bound T ht).1,
   Mixture.bound h odd fun T ht => (product_bound T ht).2⟩

private theorem split_terms (k : Cut) (a : Bool → ℝ) (d : Bool → Bool → ℝ) :
    mermin (k.response a d) =
      a false * d false false - a false * d true true -
      a true * d false true - a true * d true false ∧
    odd (k.response a d) =
      a false * d false true + a false * d true false +
      a true * d false false - a true * d true true := by
  rw [mermin_eq, odd_eq]
  cases k <;> constructor <;> unfold Cut.response <;> ring

private theorem split_bound (E : Corr) (h : Split E) : |mermin E| + |odd E| ≤ 4 := by
  obtain ⟨k, a, d, ha, hd, rfl⟩ := h
  rw [abs_pair, (split_terms k a d).1, (split_terms k a d).2]
  have ha' : |-a true| ≤ 1 := by rw [abs_neg]; exact ha _
  have hd' (y z : Bool) : |-d y z| ≤ 1 := by rw [abs_neg]; exact hd _ _
  have join {u v : ℝ} (hu : |u| ≤ 2) (hv : |v| ≤ 2) : |u + v| ≤ 4 :=
    (abs_add_le u v).trans (by linarith)
  constructor
  · have h := join (CHSH.abs_chsh_le_two (ha false) (ha true) (hd false false) (hd false true))
      (CHSH.abs_chsh_le_two (ha false) ha' (hd true false) (hd' true true))
    unfold CHSH.chsh at h
    convert h using 2
    ring
  · have h := join (CHSH.abs_chsh_le_two (ha false) ha' (hd false false) (hd' false true))
      (CHSH.abs_chsh_le_two (ha false) (ha true) (hd' true false) (hd' true true))
    unfold CHSH.chsh at h
    convert h using 2
    ring

/-- Hybrid models obey both signed Svetlichny inequalities, even if
the joint pair can signal internally and the cut varies from trial to trial. -/
theorem svetlichny_hybrid {E : Corr} (h : Hybrid E) : |mermin E| + |odd E| ≤ 4 := by
  rw [abs_pair]
  exact ⟨Mixture.bound h svetlichny fun T ht => (abs_pair.mp (split_bound T ht)).1,
    Mixture.bound h (mermin - odd) fun T ht => (abs_pair.mp (split_bound T ht)).2⟩

/-- The usual Svetlichny bound for a mixture over the three bipartitions. -/
theorem svetlichny_le {E : Corr} (h : Hybrid E) : |svetlichny E| ≤ 4 :=
  (abs_pair.mp (svetlichny_hybrid h)).1

/-- A local table attaining both bounds. Only Alice changes her sign. -/
theorem local_saturates :
    ∃ E : Corr, Local E ∧ mermin E = 2 ∧ svetlichny E = 4 := by
  let E : Corr := fun x _ _ => if x then -1 else 1
  have hp : Product E := by
    refine ⟨fun x => if x then -1 else 1, fun _ => 1, fun _ => 1,
      fun x => ?_, by simp, by simp, ?_⟩
    · cases x <;> norm_num
    · simp [E]
  have hl := Mixture.uniform (fun _ : Unit => E) (fun _ => hp)
  refine ⟨E, ?_, ?_, ?_⟩
  · simpa [Local] using hl
  · norm_num [mermin_eq, E]
  · rw [show svetlichny E = mermin E + odd E by rfl]
    norm_num [mermin_eq, odd_eq, E]

end
end PhyslibQuantumMechanics.Multipartite
