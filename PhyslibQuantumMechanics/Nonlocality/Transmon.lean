/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.CircuitReadout

/-!
# Relaxation and loss of phase coherence during a superconducting qubit idle

Use the computational subspace of a transmon, with zero-temperature
relaxation and exponential dephasing in a rotating frame. The integrated
rates are u = t/T₁ and v = t/T₂. The phase-flip channel accounts for
only v − u/2, since relaxation already attenuates the off-diagonal
element. The two-level approximation, rates and readout are inputs.

* `feasible_iff` characterises the attainable transverse responses.
* `damped` derives both exponentials from the Kraus representation.
* `cell` gives all output probabilities for two independent idles,
  including the nonzero singles and symmetric readout confusion.
-/

namespace PhyslibQuantumMechanics.Transmon

open Real Circuit

noncomputable section

/-- Two dimensionless exposures, with a binary misclassification
probability e for each computational basis input. -/
structure Idle where
  u : ℝ
  v : ℝ
  e : ℝ
  relaxation : 0 ≤ u
  physical : u ≤ 2 * v
  error : e ∈ Set.Icc (0 : ℝ) (1/2)

/-- Positive relaxation and coherence times admit a nonnegative
pure dephasing rate exactly in the range T₂ ≤ 2T₁. -/
theorem times_iff {t T₁ T₂ : ℝ} (ht : 0 < t) (h₁ : 0 < T₁) (h₂ : 0 < T₂) :
    t / T₁ ≤ 2 * (t / T₂) ↔ T₂ ≤ 2 * T₁ := by
  rw [← mul_div_assoc, div_le_div_iff₀ h₁ h₂, mul_assoc, mul_left_comm]
  constructor <;> intro h
  · apply (mul_le_mul_iff_right₀ ht).mp
    linarith
  · nlinarith [mul_le_mul_of_nonneg_left h ht.le]

/-- A phase flip can only reduce the coherence surviving amplitude
damping. The construction works at the boundary with flip rate zero. -/
theorem feasible_iff (u v : ℝ) :
    (∃ p ∈ Set.Icc (0 : ℝ) (1/2), (1 - 2*p) * √(exp (-u)) = exp (-v)) ↔
      u ≤ 2*v := by
  rw [← exp_half]
  constructor
  · rintro ⟨p,hp,he⟩
    have h : exp (-v) ≤ exp (-u/2) := by
      rw [← he]
      nlinarith [mul_nonneg hp.1 (exp_pos (-u/2)).le]
    linarith [exp_le_exp.mp h]
  · intro h
    refine ⟨(1 - exp (u/2 - v))/2, ⟨?_, ?_⟩, ?_⟩
    · linarith [exp_le_one_iff.mpr (show u/2 - v ≤ 0 by linarith)]
    · linarith [exp_pos (u/2 - v)]
    · rw [show 1 - 2 * ((1 - exp (u/2 - v))/2) = exp (u/2 - v) by ring,
        ← exp_add, show u/2 - v + -u/2 = -v by ring]

namespace Idle

variable (A B : Idle)

/-- Excited-state survival. -/
def q : ℝ := exp (-A.u)

/-- Coherence relative to the prepared value. -/
def c : ℝ := exp (-A.v)

/-- Reduction of each recorded mean by symmetric bit confusion. -/
def g : ℝ := 1 - 2*A.e

theorem q_le : A.q ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr A.relaxation)

theorem g_nonneg : 0 ≤ A.g := by unfold g; linarith [A.error.2]

theorem coherence_bound : A.c^2 ≤ A.q := by
  rw [c, q, sq, ← exp_add, exp_le_exp]
  linarith [A.physical]

/-- Assign every readout to one of the two bins. Any ambiguous outcomes
must already be included in the two symmetric error probabilities. -/
def wire : Noise where
  decay := 1 - A.q
  phase := (1 - exp (A.u/2 - A.v))/2
  keep := 1
  up := A.e
  down := A.e
  rates := by
    have hp := exp_le_one_iff.mpr (show A.u/2 - A.v ≤ 0 by linarith [A.physical])
    have he : A.e ∈ Set.Icc (0 : ℝ) 1 := ⟨A.error.1, by linarith [A.error.2]⟩
    exact ⟨⟨sub_nonneg.mpr A.q_le, sub_le_self _ (exp_pos _).le⟩,
      ⟨by linarith, by linarith [exp_pos (A.u/2 - A.v)]⟩, ⟨zero_le_one, le_rfl⟩, he, he⟩

theorem response : (1 - 2*A.wire.phase) * √(1 - A.wire.decay) = A.c := by
  simp only [wire, sub_sub_cancel, q, c, ← exp_half]
  rw [show 1 - 2 * ((1 - exp (A.u/2 - A.v))/2) = exp (A.u/2 - A.v) by ring,
    ← exp_add, show A.u/2 - A.v + -A.u/2 = -A.v by ring]

/-- The effective measurement before classical assignment. Both the
jump and no-jump branches contribute on the excited input. -/
theorem damped (U : Gate) (a : Bool) :
    A.wire.damped U a = ⟨(row U a).d₀, A.q * (row U a).d₁ + (1 - A.q) * (row U a).d₀,
      (A.c : ℂ) * (row U a).cross⟩ := by
  rw [Noise.damped_eq, response]
  simp only [wire, sub_sub_cancel]

/-- Signed contribution to the singles from relaxation. -/
def bias : ℝ := A.g * (1 - A.q)

/-- Z correlation. Decay of both excitations gives an additional
positive contribution on the Φ⁺ input. -/
def zz : ℝ := A.g * B.g * ((1-A.q)*(1-B.q) + A.q * B.q)

/-- X correlation. The Y correlation has the opposite sign. -/
def xx : ℝ := A.g * B.g * (A.c * B.c)

theorem zz_nonneg : 0 ≤ A.zz B :=
  mul_nonneg (mul_nonneg A.g_nonneg B.g_nonneg) (add_nonneg
    (mul_nonneg (sub_nonneg.mpr A.q_le) (sub_nonneg.mpr B.q_le))
    (mul_nonneg (exp_pos _).le (exp_pos _).le))

theorem xx_nonneg : 0 ≤ A.xx B :=
  mul_nonneg (mul_nonneg A.g_nonneg B.g_nonneg) (mul_nonneg (exp_pos _).le (exp_pos _).le)

theorem offset (θ : ℝ) : A.wire.offset θ = A.bias * cos θ := by
  simp only [Noise.offset, Noise.gain, wire, bias, g]
  ring

theorem fringe (θ φ η ψ : ℝ) :
    A.wire.fringe B.wire θ φ η ψ =
      A.zz B * cos θ * cos η + A.xx B * sin θ * sin η * cos (φ + ψ) := by
  have transverse (D : Idle) (θ : ℝ) : D.wire.transverse θ = D.g * D.c * sin θ := by
    rw [Noise.transverse, mul_assoc _ (1 - _), response]
    simp only [Noise.gain, wire, g]
    ring
  rw [Noise.fringe, offset, offset, transverse, transverse]
  simp only [Noise.longitudinal, Noise.gain, zz, xx, bias, wire, g]
  ring

/-- Each of the four probabilities, including the two biased marginals. -/
theorem cell (θ φ η ψ : ℝ) (a b : Bool) :
    A.wire.prob B.wire θ φ η ψ a b =
      (1 + sign a * (A.bias * cos θ) + sign b * (B.bias * cos η) +
        sign a * sign b *
        (A.zz B * cos θ * cos η + A.xx B * sin θ * sin η * cos (φ + ψ))) / 4 := by
  rw [Noise.probability, offset, offset, fringe]

end Idle
end
end PhyslibQuantumMechanics.Transmon
