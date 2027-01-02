/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.SpinPrecession
import PhyslibQuantumMechanics.Nonlocality.Circuit

/-!
# Entangling two ions through one shared vibrational mode

Start in |00,0⟩ with the last index denoting the phonon number. Alice's
blue sideband couples |00,0⟩ to |10,1⟩. Bob's red sideband couples |10,1⟩
to |11,0⟩ and leaves |00,0⟩ dark. The preparation uses just these three
amplitudes. The resonant square pulses have phase chosen to give the
Hamiltonian ΩY/2 on each ordered doublet in units with ℏ = 1.

These are effective resolved sidebands in a rotating frame. The model
assumes ground-state cooling, perfect addressing and an isolated mode
with no heating or additional off-resonant couplings. It allows either
pulse to miss its target area. Tracing over the mode keeps the entire
residual population in the spin measurement.
-/

namespace PhyslibQuantumMechanics.IonBell

open Dynamics SpinPrecession Real Matrix

noncomputable section

/-- Evolution on the addressed spin and motion doublet, in order of transfer. -/
def drive (Ω t : ℝ) : SpinHalf.State →L[ℂ] SpinHalf.State :=
  evol 1 (fieldHam 1 Ω 0 1 0) t

/-- The first component couples into the second with a real, positive
amplitude for a pulse area strictly between zero and 2π. -/
theorem transfer (Ω t : ℝ) (z : ℂ) :
    drive Ω t ![z,0] = ![(cos (Ω * t / 2) : ℂ) * z, (sin (Ω * t / 2) : ℂ) * z] := by
  rw [drive, evol_fieldHam one_ne_zero _ (by norm_num), SpinHalf.axisMatrix_mulVec]
  funext i
  fin_cases i <;> simp [-Complex.ofReal_sin, -Complex.ofReal_cos]
  linear_combination (-((sin (Ω * t / 2) : ℂ) * z)) * Complex.I_sq

/-- Spin amplitudes conditional on a basis index of the mode, without
normalising the two components separately. -/
abbrev Packet := Fin 2 → Bell.PairState

/-- Amplitudes in the order |00,0⟩, |11,0⟩ and |10,1⟩. -/
def packet (u v w : ℂ) : Packet :=
  ![fun ij => if ij = (0,0) then u else if ij = (1,1) then v else 0,
    fun ij => if ij = (1,0) then w else 0]

/-- First excite the mode on Alice, then transfer its excitation to Bob.
The zero-phonon ground component bypasses the second pulse. -/
def sequence (ΩA tA ΩB tB : ℝ) : Packet :=
  let blue := drive ΩA tA ![1,0]
  let red := drive ΩB tB ![blue 1,0]
  packet (blue 0) (red 1) (red 0)

/-- Half-areas θ and φ for the blue and red sidebands respectively. -/
def state (θ φ : ℝ) : Packet :=
  packet (cos θ) (sin θ * sin φ : ℝ) (sin θ * cos φ : ℝ)

/-- Solve both coherent transfer steps, retaining any residual phonon. -/
theorem prepare (ΩA tA ΩB tB : ℝ) :
    sequence ΩA tA ΩB tB = state (ΩA * tA / 2) (ΩB * tB / 2) := by
  simp [sequence, transfer, state, mul_comm]

/-- At perfect transfer the mode is empty and the ions have the same
state as the Hadamard and CNOT preparation. -/
theorem closed :
    state (π / 4) (π / 2) = ![Circuit.prepared, 0] := by
  rw [Circuit.prepare]
  funext n ij
  fin_cases n <;>
    simp [state, packet, Bell.momentumPair, -Complex.ofReal_cos, -Complex.ofReal_sin,
      cos_pi_div_four, sin_pi_div_four, sin_pi_div_two, cos_pi_div_two, mul_ite]

/-- Probability of the untransferred motional excitation. -/
theorem residual (θ φ : ℝ) :
    (∑ ij, Complex.normSq (state θ φ 1 ij)) = (sin θ * cos φ) ^ 2 := by
  simp [state, packet, Fintype.sum_prod_type, Fin.sum_univ_two,
    -Complex.ofReal_mul, -Complex.ofReal_sin, -Complex.ofReal_cos, Complex.normSq_ofReal, sq]

theorem weights (θ φ : ℝ) :
    cos θ ^ 2 + (sin θ * sin φ) ^ 2 + (sin θ * cos φ) ^ 2 = 1 := by
  linear_combination cos_sq_add_sin_sq θ + sin θ ^ 2 * sin_sq_add_cos_sq φ

/-- Total mass including the excited motional branch. -/
theorem normalised (θ φ : ℝ) :
    (∑ n, ∑ ij, Complex.normSq (state θ φ n ij)) = 1 := by
  rw [Fin.sum_univ_two, residual]
  simpa [state, packet, Fintype.sum_prod_type, Fin.sum_univ_two,
    -Complex.ofReal_mul, -Complex.ofReal_sin, -Complex.ofReal_cos, Complex.normSq_ofReal, sq]
    using weights θ φ

end
end PhyslibQuantumMechanics.IonBell
