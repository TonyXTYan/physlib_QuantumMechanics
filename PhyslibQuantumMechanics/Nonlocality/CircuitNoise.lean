/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.Circuit

/-!
# Noisy local operations and asymmetric computational readout

Each circuit wire undergoes amplitude damping and a random Pauli Z
before analysis. Next, a depolarising channel can replace the qubit by
the maximally mixed state. The final classical readout can confuse zero
with one and vice versa at different rates.

* `kraus_complete` checks trace preservation for both phase branches.
* `damped_eq` gives the effective measurement after the Kraus sums.
* `measured_eq` reduces each recorded effect to an offset, longitudinal
  response and transverse response. `pair_nonneg` follows directly from
  the Born weights for pairs of branches.

All channel parameters describe local operations independent between
wires. A correlated gate error need not admit this description.
-/

namespace PhyslibQuantumMechanics.Circuit

open Matrix Real
open scoped ComplexConjugate

noncomputable section

/-- Sum two effects with real weights. -/
def blend (r s : ℝ) (A B : Effect) : Effect :=
  ⟨r * A.d₀ + s * B.d₀, r * A.d₁ + s * B.d₁, r * A.cross + s * B.cross⟩

/-- Effects formed from output rows by summing nonnegative branch weights. -/
inductive Built : Effect → Prop
  | gate (U : Gate) (a : Bool) : Built (row U a)
  | mix {A B : Effect} {r s : ℝ} (hA : Built A) (hB : Built B)
      (hr : 0 ≤ r) (hs : 0 ≤ s) : Built (blend r s A B)

/-- Local branches add as probabilities on Alice's wire. -/
theorem blend_left (r s : ℝ) (A B C : Effect) :
    pair (blend r s A B) C = r * pair A C + s * pair B C := by
  simp only [pair, blend, add_mul, mul_assoc, Complex.add_re, Complex.re_ofReal_mul]
  ring

/-- Local branches add as probabilities on Bob's wire. -/
theorem blend_right (r s : ℝ) (A B C : Effect) :
    pair C (blend r s A B) = r * pair C A + s * pair C B := by
  simp only [pair, blend, mul_add, Complex.add_re, mul_left_comm C.cross,
    Complex.re_ofReal_mul]
  ring

/-- No extra positivity hypothesis on the joint probability is needed. -/
theorem pair_nonneg {A B : Effect} (hA : Built A) (hB : Built B) : 0 ≤ pair A B := by
  induction hA with
  | gate U a =>
    induction hB with
    | gate V b =>
      rw [← born]
      exact Complex.normSq_nonneg _
    | mix _ _ hr hs i j =>
      rw [blend_right]
      exact add_nonneg (mul_nonneg hr i) (mul_nonneg hs j)
  | mix _ _ hr hs i j =>
    rw [blend_left]
    exact add_nonneg (mul_nonneg hr i) (mul_nonneg hs j)

/-- Local channel parameters, common to both settings. -/
structure Noise where
  /-- Decay probability from one to zero. -/
  decay : ℝ
  /-- Phase-flip probability. At 1/2 the coherence vanishes. -/
  phase : ℝ
  /-- Probability of retaining the qubit instead of replacing by I/2. -/
  keep : ℝ
  /-- Conditional probability of recording one on input zero. -/
  up : ℝ
  /-- Conditional probability of recording zero on input one. -/
  down : ℝ
  /-- All five rates are probabilities. -/
  rates : decay ∈ Set.Icc (0 : ℝ) 1 ∧ phase ∈ Set.Icc (0 : ℝ) 1 ∧
    keep ∈ Set.Icc (0 : ℝ) 1 ∧ up ∈ Set.Icc (0 : ℝ) 1 ∧ down ∈ Set.Icc (0 : ℝ) 1

namespace Noise

variable (N : Noise)

/-- The no-jump Kraus matrix followed by a possible Z flip. -/
def stay (z : Bool) : Gate :=
  !![1, 0; 0, ((sign z * √(1 - N.decay) : ℝ) : ℂ)]

/-- Decay takes the excited state to the ground state. A subsequent Z
does not change this branch. -/
def jump : Gate := !![0, (√N.decay : ℂ); 0, 0]

/-- Each of the two phase choices gives a complete instrument. -/
theorem kraus_complete (z : Bool) :
    (N.stay z)ᴴ * N.stay z + N.jumpᴴ * N.jump = 1 := by
  have hs : ((√(1 - N.decay) : ℝ) : ℂ) ^ 2 = 1 - (N.decay : ℂ) := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr N.rates.1.2)
  have hj : ((√N.decay : ℝ) : ℂ) ^ 2 = N.decay := by
    exact_mod_cast Real.sq_sqrt N.rates.1.1
  ext i j
  fin_cases i <;> fin_cases j <;> cases z <;>
    simp [stay, jump, sign, Matrix.mul_apply, Fin.sum_univ_two, ← pow_two, hs, hj]

/-- Both decay outcomes contribute to the measurement. -/
def branch (U : Gate) (a z : Bool) : Effect :=
  blend 1 1 (row (U * N.stay z) a) (row (U * N.jump) a)

/-- The relative phase is reversed with the prescribed probability. -/
def damped (U : Gate) (a : Bool) : Effect :=
  blend (1 - N.phase) N.phase (N.branch U a false) (N.branch U a true)

private theorem branch_eq (U : Gate) (a z : Bool) :
    N.branch U a z = ⟨(row U a).d₀,
      (1 - N.decay) * (row U a).d₁ + N.decay * (row U a).d₀,
      ((sign z * √(1 - N.decay) : ℝ) : ℂ) * (row U a).cross⟩ := by
  have hp := Real.mul_self_sqrt (sub_nonneg.mpr N.rates.1.2)
  have hq := Real.mul_self_sqrt N.rates.1.1
  cases z <;>
    simp [branch, blend, row, stay, jump, sign, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.normSq_mul, Complex.normSq_ofReal, hp, hq] <;>
    constructor <;> ring

/-- The two decay branches add incoherently and the random phase
multiplies the remaining coherence by 1 − 2p. -/
theorem damped_eq (U : Gate) (a : Bool) :
    N.damped U a = ⟨(row U a).d₀,
      (1 - N.decay) * (row U a).d₁ + N.decay * (row U a).d₀,
      (((1 - 2 * N.phase) * √(1 - N.decay) : ℝ) : ℂ) * (row U a).cross⟩ := by
  simp [damped, blend, branch_eq, sign]
  exact ⟨by ring, by ring, by ring⟩

/-- Complete local depolarisation gives a fair bit on any projective readout. -/
def fair : Effect := blend (1 / 2) (1 / 2) (row 1 false) (row 1 true)

private theorem fair_eq : fair = ⟨1/2, 1/2, 0⟩ := by
  norm_num [fair, blend, row, index, Matrix.one_apply]

/-- With probability 1 − keep, replace by a maximally mixed qubit. -/
def physical (U : Gate) (a : Bool) : Effect :=
  blend N.keep (1 - N.keep) (N.damped U a) fair

/-- The measured output is one bit on every trial. -/
def measured (U : Gate) (a : Bool) : Effect :=
  blend (if a then N.up else 1 - N.up) (if a then 1 - N.down else N.down)
    (N.physical U false) (N.physical U true)

/-- All coefficients used in the sum of local branches are nonnegative. -/
theorem built (U : Gate) (a : Bool) : Built (N.measured U a) := by
  obtain ⟨_, hp, hk, hu, hd⟩ := N.rates
  have hb (b z) : Built (N.branch U b z) :=
    .mix (.gate ..) (.gate ..) zero_le_one zero_le_one
  have hf : Built fair := .mix (.gate ..) (.gate ..) (by norm_num) (by norm_num)
  have he (b) : Built (N.physical U b) := .mix
    (.mix (hb ..) (hb ..) (sub_nonneg.mpr hp.2) hp.1) hf hk.1 (sub_nonneg.mpr hk.2)
  exact .mix (he _) (he _) (by split; exact hu.1; exact sub_nonneg.mpr hu.2)
    (by split; exact sub_nonneg.mpr hd.2; exact hd.1)

/-- Net multiplier for a centred bit before classical readout bias. -/
def gain : ℝ := N.keep * (1 - N.up - N.down)

/-- Signed mean on a maximally mixed input at polar angle θ. -/
def offset (θ : ℝ) : ℝ := N.down - N.up + N.gain * N.decay * cos θ

/-- Longitudinal response to Z at polar angle θ. -/
def longitudinal (θ : ℝ) : ℝ := N.gain * (1 - N.decay) * cos θ

/-- Transverse response at polar angle θ. -/
def transverse (θ : ℝ) : ℝ := N.gain * (1 - 2 * N.phase) * √(1 - N.decay) * sin θ

/-- Effective measurement coefficients including the offset from decay
and readout asymmetry. -/
theorem measured_eq (θ φ : ℝ) (a : Bool) :
    N.measured (analyser θ φ) a =
      ⟨(1 + sign a * (N.offset θ + N.longitudinal θ)) / 2,
       (1 + sign a * (N.offset θ - N.longitudinal θ)) / 2,
       ((sign a * N.transverse θ / 2 : ℝ) : ℂ) * Bragg.ph φ⟩ := by
  cases a <;>
    simp [measured, physical, damped_eq, fair_eq, row_analyser, blend, gain, offset,
      longitudinal, transverse, sign] <;>
    exact ⟨by ring, by ring, by ring⟩

end Noise
end
end PhyslibQuantumMechanics.Circuit
