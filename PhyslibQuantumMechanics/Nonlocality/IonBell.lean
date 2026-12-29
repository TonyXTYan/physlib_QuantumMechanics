/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.IonMotion
import PhyslibQuantumMechanics.Nonlocality.AtomicBell

/-!
# Trapped-ion CHSH with state-selective fluorescence

Use equatorial carrier rotations with azimuths 0 and π/2 for Alice and
−π/4 and π/4 for Bob. The two readouts act independently conditional
on the true spin bits. Fluorescence above a fixed threshold gives false
(+1), every other result gives true (−1), including missing ions.

* `from_pulses` derives all sixteen recorded probabilities from both
  motional sidebands, the four carrier phases and the readout channels.
* `local_iff` is exact for this table including biased readouts.
* `optimal` proves optimality among equatorial analysers for nonnegative
  contrast, gain product and offset product.

An isolated common mode is assumed during preparation. Independent
analysis pulses, separate readouts and causal separation are distinct
experimental requirements. None follows from a score.
-/

namespace PhyslibQuantumMechanics.IonBell

open AtomicBell Real

noncomputable section

/-- Equatorial correlation before fluorescence at carrier phases p and q. -/
def fringe (θ φ p q : ℝ) : ℝ := contrast θ φ * cos (p + q)

/-- Conditional probability after a fixed pair of carrier rotations. -/
theorem fair_eq (θ φ p q : ℝ) (a b : Bool) :
    fair (fringe θ φ p q) (Circuit.index a) (Circuit.index b) =
      prob θ φ (π / 2) p (π / 2) q a b := by
  rw [equator]
  cases a <;> cases b <;> norm_num [fair, Circuit.index, Circuit.sign, fringe]

/-- Alice uses the X and Y axes. Bob bisects the corresponding axes
after the Y reflection of the Bell pair. -/
def table (A B : Readout) (θ φ : ℝ) : Fine.Table :=
  recorded A B (fun x y => fringe θ φ (Circuit.alice x) (-Circuit.bob y))

/-- The operational table comes from local discrimination of the spin
outcomes, including both phonon numbers and both negative decisions. -/
theorem from_pulses (A B : Readout) (ΩA tA ΩB tB : ℝ) (x y a b : Bool) :
    table A B (ΩA * tA / 2) (ΩB * tB / 2) x y a b =
      ∑ r : Bool, ∑ s : Bool,
        traceMode (Circuit.analyser (π / 2) (Circuit.alice x))
          (Circuit.analyser (π / 2) (-Circuit.bob y)) (sequence ΩA tA ΩB tB) r s *
        A.channel (Circuit.index r) (Circuit.index a) *
        B.channel (Circuit.index s) (Circuit.index b) := by
  have h := fair_eq (ΩA * tA / 2) (ΩB * tB / 2) (Circuit.alice x) (-Circuit.bob y)
  unfold prob at h
  simp only [prepare, ← h, Fintype.sum_bool, Circuit.index,
    Bool.false_eq_true, ↓reduceIte, table, recorded, observed, Fin.sum_univ_two]
  ring

theorem valid (A B : Readout) (θ φ : ℝ) : Fine.Valid (table A B θ φ) := by
  apply recorded_valid
  intro x y
  rw [fringe, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (contrast_bound _ _)).trans (abs_cos_le_one _)

theorem no_signal (A B : Readout) (θ φ : ℝ) : Fine.NoSignalling (table A B θ φ) :=
  recorded_noSignalling _ _ _

private theorem phase (x y : Bool) :
    cos (Circuit.alice x + -Circuit.bob y) = if x && y then -(√2 / 2) else √2 / 2 := by
  cases x <;> cases y <;>
    norm_num [Circuit.alice, Circuit.bob, cos_add, cos_pi_div_four, sin_pi_div_four]

/-- Closing the bus and using ideal discrimination recovers the circuit
bitstring law without any conditioning on detection or on the mode. -/
theorem ideal : table .ideal .ideal (π / 4) (π / 2) = Circuit.ideal := by
  rw [Circuit.ideal_eq]
  funext x y a b
  simp only [table, recorded, observed_eq, fringe, phase, contrast,
    show 2 * (π / 4) = π / 2 by ring, sin_pi_div_two]
  cases x <;> cases y <;> cases a <;> cases b <;>
    norm_num [Readout.ideal, Readout.gain, Readout.offset, Fine.isotropic, CHSH.win] <;> ring

/-- All four signed facets. Only the intended facet contains a coherent
contribution. All receive the same bias from the two instruments. -/
theorem facet (A B : Readout) (θ φ : ℝ) (x y : Bool) :
    Fine.score (table A B θ φ) x y =
      2 * A.offset * B.offset +
      (if x || y then 0 else 2 * √2 * A.gain * B.gain * contrast θ φ) := by
  have h (u v : Bool) : Fine.corr (table A B θ φ) u v =
      A.offset * B.offset + A.gain * B.gain *
        fringe θ φ (Circuit.alice u) (-Circuit.bob v) := corr_eq _ _ _
  cases x <;> cases y <;> simp [Fine.score, h, fringe, phase] <;> ring

/-- Exact signed score at the chosen phases. -/
theorem score (A B : Readout) (θ φ : ℝ) :
    Fine.score (table A B θ φ) false false =
      2 * A.offset * B.offset + 2 * √2 * A.gain * B.gain * contrast θ φ := by
  simp [facet]

private theorem bias_bound (A B : Readout) : |2 * A.offset * B.offset| ≤ 2 := by
  have h (R : Readout) : |R.offset| ≤ 1 := by
    rw [Readout.offset, abs_le]
    constructor <;> linarith [R.bright_mem.1, R.bright_mem.2, R.dark_mem.1, R.dark_mem.2]
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_of_le_one_right (by positivity) (h B)).trans
    (mul_le_of_le_one_right (by norm_num) (h A))

/-- Characterisation by all eight CHSH inequalities for the four settings. -/
theorem local_iff (A B : Readout) (θ φ : ℝ) :
    table A B θ φ ∈ Fine.localPolytope ↔
      |A.offset * B.offset + √2 * A.gain * B.gain * contrast θ φ| ≤ 1 := by
  rw [Fine.mem_localPolytope_iff, and_iff_right (valid _ _ _ _),
    and_iff_right (no_signal _ _ _ _)]
  constructor
  · intro h
    have k := h false false
    rw [score, abs_le] at k
    rw [abs_le]
    constructor <;> linarith
  · intro h x y
    cases x <;> cases y
    · rw [score, abs_le]
      rw [abs_le] at h
      constructor <;> linarith
    all_goals simpa [facet] using bias_bound A B

/-- Omitting the red pulse leaves a perfectly distinguishable motional
record and gives a local model, even with biased instruments. -/
theorem no_transfer (A B : Readout) (θ : ℝ) :
    table A B θ 0 ∈ Fine.localPolytope := by
  rw [local_iff, contrast, sin_zero, mul_zero, mul_zero, add_zero]
  have h := bias_bound A B
  rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  linarith

/-- Expected product at arbitrary equatorial phases after both readouts. -/
def observedCorr (A B : Readout) (θ φ p q : ℝ) : ℝ :=
  Bell.corr (observed A B (fair (fringe θ φ p q)))

/-- For nonnegative contrast and gains of like sign, and with biases
of like sign, the four phases maximise the absolute equatorial score. -/
theorem optimal (A B : Readout) (θ φ : ℝ) (hv : 0 ≤ contrast θ φ)
    (hg : 0 ≤ A.gain * B.gain) (hb : 0 ≤ A.offset * B.offset)
    (p p' q q' : ℝ) :
    |Bell.bellS (observedCorr A B θ φ) p p' q q'| ≤
      Fine.score (table A B θ φ) false false := by
  let g := A.gain * B.gain * contrast θ φ
  let c := A.offset * B.offset
  have eq : observedCorr A B θ φ = fun u v => -g * -cos (u + v - 0) + c := by
    funext u v
    rw [observedCorr, corr_eq, fringe, sub_zero]
    dsimp [c, g]
    ring
  rw [eq, Bell.bellS_affine, score]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ g from mul_nonneg hg hv),
    abs_of_nonneg (show 0 ≤ 2 * c from mul_nonneg (by norm_num) hb)]
  apply (add_le_add_left (mul_le_mul_of_nonneg_left (Bell.abs_bellS_cos_le 0 p p' q q')
    (show 0 ≤ g from mul_nonneg hg hv)) _).trans
  dsimp [g, c]
  exact le_of_eq (by ring)

/-- Survival probability 99%, followed by a threshold decision with
bright trigger probability 98% and dark trigger probability 1%. Any
positive decision is recorded once, irrespective of the photon count. -/
def readout : Readout :=
  calibrated.impaired ⟨99 / 100, by constructor <;> norm_num⟩
    ⟨0, by constructor <;> norm_num⟩ ⟨0, by constructor <;> norm_num⟩

/-- Blue and red half-area errors ε and δ relative to π/4 and π/2. -/
theorem shifted (ε δ : ℝ) :
    contrast (π / 4 + ε) (π / 2 + δ) = cos (2 * ε) * cos δ := by
  rw [contrast, show 2 * (π / 4 + ε) = π / 2 + 2 * ε by ring]
  simp [sin_add]

private theorem accurate {e : ℝ} (he : |e| ≤ 1 / 10) : 199 / 200 ≤ cos e := by
  have h := pow_le_pow_left₀ (abs_nonneg e) he 2
  rw [sq_abs] at h
  exact (show 199 / 200 ≤ 1 - e ^ 2 / 2 by linarith).trans one_sub_sq_div_two_le_cos

/-- Uniform guarantee at the stated fluorescence calibration. The two
half-area tolerances need no distribution or independence assumption. -/
theorem robust {ε δ : ℝ} (he : |ε| ≤ 1 / 20) (hd : |δ| ≤ 1 / 10) :
    82 / 100 ≤ CHSH.Settings.uniform.game
      (table readout readout (π / 4 + ε) (π / 2 + δ)) := by
  rw [CHSH.Settings.uniform_game (valid _ _ _ _), score, shifted]
  have h₁ : 199 / 200 ≤ cos (2 * ε) := accurate (by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith)
  have h₂ := accurate hd
  have h₃ : 141 / 100 ≤ √2 := (le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have h₄ := mul_le_mul h₁ h₂ (by norm_num) (by linarith)
  have h₅ := mul_le_mul h₃ h₄ (by norm_num) (by positivity)
  norm_num [Readout.offset, Readout.gain, readout, Readout.impaired, calibrated]
  linarith only [h₅]

/-- Both errors at their positive limits, every trial kept. -/
def design : Fine.Table := table readout readout (π / 4 + 1 / 20) (π / 2 + 1 / 10)

theorem design_valid : Fine.Valid design := valid _ _ _ _

/-- This particular all-trial design can use the same win floor as the
photon monitor. -/
theorem design_win : 81 / 100 ≤ CHSH.Settings.uniform.game design :=
  le_trans (by norm_num : (81 : ℝ) / 100 ≤ 82 / 100)
    (robust (by norm_num : |(1:ℝ) / 20| ≤ 1 / 20)
      (by norm_num : |(1:ℝ) / 10| ≤ 1 / 10))

end
end PhyslibQuantumMechanics.IonBell
