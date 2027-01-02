/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.SpinBell

/-!
# Local fluorescence decisions for Bell pairs

A fluorescent atom is assigned port 0 on a positive decision, port 1
otherwise. The two probabilities of a positive decision are calibrated
separately on a bright atom and a shelved atom. The model assumes local
channels that are independent conditional on the true pair of ports.
Every trial returns a pair of answers.

* `Readout.impaired` includes losses and state-dependent leakage into
  non-fluorescing levels. The default for both is port 1.
* `observed_eq` and `corr_eq` give the joint table and correlation of
  the actual decisions for any ideal table with two fair marginals.
* `recorded_valid` and `recorded_noSignalling` check the recorded law.
* `singlet_record` applies this readout to the two-spin experiment.
-/

namespace PhyslibQuantumMechanics.AtomicBell

open Set
noncomputable section

/-- Conditional probabilities of a positive fluorescence decision given
port 0 (bright) and port 1 (shelved). -/
structure Readout where
  bright : ℝ
  dark : ℝ
  bright_mem : bright ∈ Icc 0 1
  dark_mem : dark ∈ Icc 0 1

namespace Readout

/-- The mean output sign on an equal mixture. -/
def offset (R : Readout) : ℝ := R.bright + R.dark - 1

/-- The sign response per unit of input polarisation. -/
def gain (R : Readout) : ℝ := R.bright - R.dark

/-- Ideal state discrimination. -/
def ideal : Readout := ⟨1, 0, by constructor <;> norm_num, by constructor <;> norm_num⟩

private theorem survives {p : ℝ} (hp : p ∈ Icc 0 1) (η l : Icc (0 : ℝ) 1) :
    η.val * (1 - l.val) * p ∈ Icc (0 : ℝ) 1 := by
  have h := sub_nonneg.mpr l.property.2
  refine ⟨mul_nonneg (mul_nonneg η.property.1 h) hp.1, ?_⟩
  calc
    _ ≤ 1 * (1 - l.val) * 1 := mul_le_mul
      (mul_le_mul_of_nonneg_right η.property.2 h) hp.2 hp.1 (by simpa using l.property.2)
    _ ≤ 1 := by linarith [l.property.1]

/-- The atom survives with probability η. Conditional on survival and
input r it leaks with probability lᵣ. Only the retained component is
tested. Leakage and loss are both kept as negative decisions. -/
def impaired (R : Readout) (η l₀ l₁ : Icc (0 : ℝ) 1) : Readout where
  bright := η.val * (1 - l₀.val) * R.bright
  dark := η.val * (1 - l₁.val) * R.dark
  bright_mem := survives R.bright_mem η l₀
  dark_mem := survives R.dark_mem η l₁

/-- Probability to record i given that state r entered the readout. -/
def channel (R : Readout) (r i : Fin 2) : ℝ :=
  let p := if r = 0 then R.bright else R.dark
  if i = 0 then p else 1 - p

theorem channel_nonneg (R : Readout) (r i : Fin 2) : 0 ≤ R.channel r i := by
  have h : (if r = 0 then R.bright else R.dark) ∈ Icc (0 : ℝ) 1 := by
    split
    · exact R.bright_mem
    · exact R.dark_mem
  simp only [channel]
  split
  · exact h.1
  · exact sub_nonneg.mpr h.2

theorem channel_sum (R : Readout) (r : Fin 2) : ∑ i, R.channel r i = 1 := by
  norm_num [channel, Fin.sum_univ_two]

end Readout

/-- Two local readouts, conditionally independent given the latent ports.
The sum includes all four ports even for two simultaneous misses. -/
def observed (A B : Readout) (P : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  ∑ r, ∑ s, P r s * A.channel r i * B.channel s j

theorem observed_nonneg (A B : Readout) {P : Fin 2 → Fin 2 → ℝ}
    (hp : ∀ r s, 0 ≤ P r s) (i j : Fin 2) : 0 ≤ observed A B P i j :=
  Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ =>
    mul_nonneg (mul_nonneg (hp r s) (A.channel_nonneg _ _)) (B.channel_nonneg _ _)

theorem observed_total (A B : Readout) (P : Fin 2 → Fin 2 → ℝ) :
    (∑ i, ∑ j, observed A B P i j) = ∑ r, ∑ s, P r s := by
  have inner (i : Fin 2) :
      (∑ j, observed A B P i j) = ∑ r, ∑ s, P r s * A.channel r i := by
    unfold observed
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Readout.channel_sum, mul_one]
  simp only [inner]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, Readout.channel_sum, mul_one]

/-- Ideal table with zero mean on both arms. -/
def fair (e : ℝ) (i j : Fin 2) : ℝ :=
  (1 + (if i = j then 1 else -1) * e) / 4


/-- The bias survives averaging over the ideal ports. The response
to the ideal correlation is attenuated by the product of gains. -/
theorem observed_eq (A B : Readout) (e : ℝ) (i j : Fin 2) :
    observed A B (fair e) i j =
      ((1 + (if i = 0 then 1 else -1) * A.offset) *
       (1 + (if j = 0 then 1 else -1) * B.offset) +
       (if i = j then 1 else -1) * A.gain * B.gain * e) / 4 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [observed, fair, Fin.sum_univ_two, Readout.channel, Readout.offset, Readout.gain] <;>
    ring

theorem corr_eq (A B : Readout) (e : ℝ) :
    Bell.corr (observed A B (fair e)) = A.offset * B.offset + A.gain * B.gain * e := by
  norm_num [Bell.corr, observed_eq]; ring

/-- Recorded conditional table, with the bit false assigned to port 0. -/
def recorded (A B : Readout) (e : Bool → Bool → ℝ) : Fine.Table := fun x y a b =>
  observed A B (fair (e x y)) (if a then 1 else 0) (if b then 1 else 0)

theorem recorded_valid (A B : Readout) {e : Bool → Bool → ℝ} (he : ∀ x y, |e x y| ≤ 1) :
    Fine.Valid (recorded A B e) := by
  constructor
  · intro x y a b
    apply observed_nonneg
    intro i j
    obtain ⟨hl,hu⟩ := abs_le.mp (he x y)
    unfold fair
    split <;> linarith
  · intro x y
    norm_num [recorded, Fintype.sum_bool, observed_eq]; ring

theorem recorded_noSignalling (A B : Readout) (e : Bool → Bool → ℝ) :
    Fine.NoSignalling (recorded A B e) := by
  constructor
  · intro x y z a
    cases a <;> norm_num [recorded, Fintype.sum_bool, observed_eq] <;> ring
  · intro x z y b
    cases b <;> norm_num [recorded, Fintype.sum_bool, observed_eq] <;> ring

theorem score (A B : Readout) (e : Bool → Bool → ℝ) :
    Fine.score (recorded A B e) false false =
      2 * A.offset * B.offset + A.gain * B.gain *
      (e false false + e false true + e true false - e true true) := by
  have h (x y : Bool) : Fine.corr (recorded A B e) x y =
      A.offset * B.offset + A.gain * B.gain * e x y := corr_eq A B (e x y)
  simp [Fine.score, h]
  ring

/-- Reverse the spin label on Bob's side before imperfect discrimination,
e.g. by interchanging his levels. This puts the singlet at positive score. -/
theorem singlet_record (A B : Readout) (x y a b : Bool) :
    (∑ r, ∑ s, SpinBell.singletTable x y r (!s) *
      A.channel (if r then 1 else 0) (if a then 1 else 0) *
      B.channel (if s then 1 else 0) (if b then 1 else 0)) =
    recorded A B (fun u v => if u && v then -(Real.sqrt 2 / 2) else Real.sqrt 2 / 2)
      x y a b := by
  simp only [SpinBell.relabel, Fintype.sum_bool, recorded, observed, Fin.sum_univ_two]
  cases x <;> cases y <;>
    norm_num [Fine.isotropic, CHSH.win, fair] <;> ring

/-- The criterion at the four positive-score settings, for general
asymmetric fluorescence calibration. -/
theorem exceeds_iff (A B : Readout) :
    2 < Fine.score (recorded A B
      (fun x y => if x && y then -(Real.sqrt 2 / 2) else Real.sqrt 2 / 2)) false false ↔
    1 < A.offset * B.offset + Real.sqrt 2 * A.gain * B.gain := by
  simp only [score, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  constructor <;> intro h <;> linarith

/-- A 98% bright and 1% dark trigger rate before loss. -/
def calibrated : Readout :=
  ⟨98 / 100, 1 / 100, by constructor <;> norm_num, by constructor <;> norm_num⟩

/-- 95% survival with 2% leakage from port 0 and 3% from port 1. -/
def retained : Readout :=
  calibrated.impaired ⟨95 / 100, by constructor <;> norm_num⟩
    ⟨2 / 100, by constructor <;> norm_num⟩ ⟨3 / 100, by constructor <;> norm_num⟩

/-- Identical independent readouts at the two stations still violate. -/
theorem retained_violation :
    2 < Fine.score (recorded retained retained
      (fun x y => if x && y then -(Real.sqrt 2 / 2) else Real.sqrt 2 / 2)) false false := by
  rw [exceeds_iff]
  have h : (7 : ℝ) / 5 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  norm_num [Readout.offset, Readout.gain, retained, calibrated, Readout.impaired]
  linarith

/-- An uninformative partner gives zero response to the correlation
and cannot violate CHSH, regardless of the second instrument. -/
theorem blind (A B : Readout) (h : A.bright = A.dark) (e : Bool → Bool → ℝ) :
    |Fine.score (recorded A B e) false false| ≤ 2 := by
  have bound (R : Readout) : |R.offset| ≤ 1 := by
    unfold Readout.offset
    rw [abs_le]
    constructor <;> linarith [R.bright_mem.1, R.bright_mem.2, R.dark_mem.1, R.dark_mem.2]
  have hz : A.gain = 0 := sub_eq_zero.mpr h
  rw [score, hz, zero_mul, zero_mul, add_zero, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ (2:ℝ) * 1 * 1 := by gcongr <;> exact bound _
    _ = 2 := by ring

end
end PhyslibQuantumMechanics.AtomicBell
