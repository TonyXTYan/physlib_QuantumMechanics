/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.NumberLocal
import PhyslibQuantumMechanics.Nonlocality.SpinTensor
import PhyslibQuantumMechanics.Nonlocality.Gisin

/-!
# A delocalised particle and the NOON family

Use |0⟩ and |N⟩ as a two-state local occupation basis. The singlet
coefficient matrix now describes (|0,N⟩ − |N,0⟩)/√2, a superposition
with N particles in total. The minus sign is a relative phase between
mode configurations. The two tensor factors denote the stations.

For N = 1 the state describes a single shared particle. More generally
N can be any positive occupation supported by the mode. Without a phase
reference every number-conserving binary POVM sees the incoherent
mixture. The unrestricted qubit measurement giving |S| = 2√2 uses an
effect that fails the commutation test.
-/

namespace PhyslibQuantumMechanics.NumberSSR.NOON

open Matrix TwoQubit

noncomputable section

/-- Occupation labels of the vacuum and the N-particle level. -/
def occupation (N : ℕ) (i : Fin 2) : ℕ := N * i.val

theorem injective {N : ℕ} (hN : 0 < N) : Function.Injective (occupation N) :=
  fun _ _ h => Fin.ext (Nat.eq_of_mul_eq_mul_left hN h)

/-- Every nonzero amplitude has exactly N particles in total. -/
theorem fixed_total (N : ℕ) (i j : Fin 2) (h : singlet.C i j ≠ 0) :
    occupation N i + occupation N j = N := by
  fin_cases i <;> fin_cases j <;> simp_all [singlet, occupation]

/-- This is entanglement across the mode partition. -/
theorem entangled : ¬singlet.Product := by
  rw [Ket.product_iff, det_fin_two]
  norm_num [singlet, Real.sqrt_ne_zero']

/-- Equal classical weights on |0,N⟩ and |N,0⟩. -/
def mixture : PairOp :=
  diagonal (fun i => if i.1 = i.2 then 0 else 1 / 2)

theorem dephased {N : ℕ} (hN : 0 < N) :
    dephase (occupation N) (occupation N) singlet.state.ρ = mixture := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases h : (i,j) = (k,l)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    fin_cases i <;> fin_cases j <;>
      simp [dephase, mixture, Ket.state, vecMulVec_apply, Ket.amp, singlet,
        -Complex.ofReal_div, ← Complex.ofReal_mul, Bell.half_sq]
  · have he : ¬(occupation N i = occupation N k ∧ occupation N j = occupation N l) :=
      fun e => h (Prod.ext (injective hN e.1) (injective hN e.2))
    simp only [dephase, of_apply, ite_eq_right he, mixture, diagonal_apply_ne _ h]

/-- All joint probabilities, including biased readouts, coincide with
those of a classical mixture. -/
theorem indistinguishable {N : ℕ} (hN : 0 < N) (A B : Test (occupation N)) :
    NumberSSR.table singlet.state.ρ A B = NumberSSR.table mixture A B := by
  rw [← table_dephase, dephased hN]

theorem local_table {N : ℕ} (hN : 0 < N) (A B : Test (occupation N)) :
    NumberSSR.table singlet.state.ρ A B ∈ Fine.localPolytope :=
  local_of_injective singlet.state.positive singlet.state.normalised A B (injective hN)

/-- Without the number restriction, these unit qubit axes have signed
score −2√2 on the very same amplitudes. -/
theorem unrestricted :
    Fine.score (TwoQubit.table singlet.state SpinBell.leftAxis SpinBell.rightAxis)
      false false = -(2 * Real.sqrt 2) := by
  rw [SpinBell.table_eq, SpinBell.singlet_score]

/-- The X readout used in the unrestricted experiment mixes vacuum and
nonzero occupation, so cannot act on the isolated mode under the rule. -/
theorem forbidden {N : ℕ} (hN : 0 < N) :
    ¬Commute (number (occupation N)) (projector (SpinBell.leftAxis true) false) := by
  intro h
  have e := commute_iff.mp h 0 1 (mt (@injective N hN _ _) (by decide))
  norm_num [projector, sign, pauli_apply, SpinHalf.axisMatrix, SpinBell.leftAxis,
    SpinBell.axis, Complex.real_smul] at e

end
end PhyslibQuantumMechanics.NumberSSR.NOON
