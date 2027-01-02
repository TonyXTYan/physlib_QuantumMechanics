/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.CircuitNoise

/-!
# CHSH scores of noisy circuits

Apply separate local channels to the two wires. The joint probability
includes all Kraus branches and the classical readout assignment. Each
shot contributes exactly one bitstring.

* `probability` gives all probabilities at arbitrary measurement angles.
* `score_eq` evaluates the original CHSH circuit under the local noise.
* `contrast_iff`, `dephasing_iff` and `decay_iff` specialise the score
  to symmetric bit confusion with depolarisation, random Z flips and
  spontaneous decay. The thresholds concern these settings.
-/

namespace PhyslibQuantumMechanics.Circuit.Noise

open Bragg Real
noncomputable section

variable (A B : Noise)

/-- Joint recorded probability under independent local operations. -/
def prob (θ φ η ψ : ℝ) (a b : Bool) : ℝ :=
  pair (A.measured (analyser θ φ) a) (B.measured (analyser η ψ) b)

/-- Correlation of the recorded bits as a function of the two axes. -/
def fringe (θ φ η ψ : ℝ) : ℝ :=
  A.offset θ * B.offset η + A.longitudinal θ * B.longitudinal η +
    A.transverse θ * B.transverse η * cos (φ + ψ)

/-- The singles depend on the two offsets. The product of the offsets
also contributes to the two-wire correlation. -/
theorem probability (θ φ η ψ : ℝ) (a b : Bool) :
    prob A B θ φ η ψ a b = (1 + sign a * A.offset θ + sign b * B.offset η +
      sign a * sign b * fringe A B θ φ η ψ) / 4 := by
  rw [prob, measured_eq, measured_eq]
  unfold pair fringe
  dsimp only
  rw [mul_mul_mul_comm _ (ph φ), ← ph_add, ← Complex.ofReal_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, ph_re]
  ring

/-- Actual output distribution in the four circuits. -/
def table : Fine.Table := fun x y a b => prob A B (alice x) 0 (bob y) 0 a b

/-- Every output is counted. -/
theorem valid : Fine.Valid (table A B) := by
  constructor
  · exact fun _ _ _ _ => pair_nonneg (A.built ..) (B.built ..)
  · intro x y
    simp only [Fintype.sum_bool, table, probability, sign, Bool.false_eq_true, ↓reduceIte]
    ring

/-- The readout at either wire remains independent of the remote setting. -/
theorem noSignalling : Fine.NoSignalling (table A B) := by
  constructor <;> intros <;>
    simp only [Fintype.sum_bool, table, probability, sign, Bool.false_eq_true, ↓reduceIte] <;>
    ring

/-- Compute each recorded product mean from the full table. -/
theorem corr_eq (x y : Bool) :
    Fine.corr (table A B) x y = fringe A B (alice x) 0 (bob y) 0 := by
  simp [Fine.corr, table, probability, sign]
  ring

/-- Fixed CHSH settings, with complete decay, phase and readout errors.
Even asymmetric readout can be used directly without correcting the bits. -/
theorem score_eq :
    Fine.score (table A B) false false =
      2 * (A.offset 0 * B.offset (π / 4) +
        A.longitudinal 0 * B.longitudinal (π / 4) +
        A.transverse (π / 2) * B.transverse (π / 4)) := by
  simp [Fine.score, corr_eq, fringe, alice, bob, offset, longitudinal, transverse]
  ring

/-- Perfect wire without noise. -/
def clean : Noise := ⟨0, 0, 1, 0, 0, by norm_num⟩

/-- The noise-free circuit is recovered cell by cell. -/
theorem clean_table : table clean clean = ideal := by
  funext x y a b
  rw [table, probability, ideal, Circuit.probability]
  simp [fringe, offset, longitudinal, transverse, gain, clean]

/-- No decay or Z flip, with the same readout error for both input bits
on each wire. The two wires can have different error rates. -/
theorem contrast_table (ha : A.decay = 0) (hb : B.decay = 0)
    (hp : A.phase = 0) (hq : B.phase = 0)
    (hu : A.up = A.down) (hv : B.up = B.down) :
    table A B = Fine.isotropic (A.gain * B.gain * (√2 / 2)) := by
  funext x y a b
  rw [table, probability]
  cases x <;> cases y <;> cases a <;> cases b <;>
    simp [fringe, offset, longitudinal, transverse, ha, hb, hp, hq, hu, hv, sign,
      alice, bob, Fine.isotropic, CHSH.win, cos_pi_div_four, sin_pi_div_four] <;> ring

/-- Exact locality boundary with depolarisation and symmetric readout,
including accidental reversal of the output convention. -/
theorem contrast_iff (ha : A.decay = 0) (hb : B.decay = 0)
    (hp : A.phase = 0) (hq : B.phase = 0)
    (hu : A.up = A.down) (hv : B.up = B.down) :
    table A B ∈ Fine.localPolytope ↔ |A.gain * B.gain| ≤ √2 / 2 := by
  rw [contrast_table A B ha hb hp hq hu hv, Fine.isotropic_local_iff, abs_mul,
    abs_of_nonneg (show 0 ≤ √2 / 2 by positivity)]
  conv_rhs => rw [← mul_le_mul_iff_left₀ (show 0 < √2 / 2 by positivity), Bell.half_sq]

/-- A random Z flip of probability p on each wire only damps the
transverse part of the score. -/
def dephasing (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : Noise :=
  ⟨0, p, 1, 0, 0, by simp [hp]⟩

/-- At a phase-flip rate of 1/2 there is no violation. For larger rates
a second violating interval appears as both flips become deterministic. -/
theorem dephasing_iff (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    2 < Fine.score (table (dephasing p hp) (dephasing p hp)) false false ↔
      √2 - 1 < (1 - 2*p)^2 := by
  rw [score_eq]
  simp [offset, longitudinal, transverse, gain, dephasing, cos_pi_div_four, sin_pi_div_four]
  conv_rhs => rw [← mul_lt_mul_iff_right₀ (show 0 < √2 by positivity)]
  constructor <;> intro h <;> linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Pure amplitude damping with probability γ on the excited state. -/
def damping (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) : Noise :=
  ⟨γ, 0, 1, 0, 0, by simp [hγ]⟩

/-- Equal amplitude damping on the two wires gives the quadratic
threshold 2γ² − 3γ + 2 > √2 for this CHSH orientation. -/
theorem decay_iff (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    2 < Fine.score (table (damping γ hγ) (damping γ hγ)) false false ↔
      √2 < 2 * γ^2 - 3 * γ + 2 := by
  rw [score_eq]
  simp [offset, longitudinal, transverse, gain, damping, cos_pi_div_four, sin_pi_div_four]
  conv_rhs => rw [← mul_lt_mul_iff_right₀ (show 0 < √2 by positivity)]
  constructor <;> intro h <;>
    linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      congrArg (fun x : ℝ => x * √2) (Real.sq_sqrt (sub_nonneg.mpr hγ.2))]

end
end PhyslibQuantumMechanics.Circuit.Noise
