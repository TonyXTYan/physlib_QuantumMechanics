/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.AtomicBell
import PhyslibQuantumMechanics.Dynamics.SpinPrecession

/-!
# Ramsey analysis of two entangled internal states

Two selected sublevels per atom define a qubit. Before separation a
common interaction proportional to X ⊗ Y prepares the pair. During the
dark interval each atom accumulates a local relative phase. Independent
resonant microwave π/2 pulses turn the phases into populations. The
Hamiltonian during each pulse is the effective two-level Hamiltonian
of `Bragg.ham` with the port indices now labelling internal states.

* `prepare` and `delay_evol` derive the state and free evolution with ℏ = 1.
* `microwave` gives the resonant analysis pulse as a matrix exponential.
* `sequence` proves equality of all joint probabilities with the
  momentum experiment after adding the two local phases.
* `score` gives the signed score at the four ideal settings.

The interaction and the restriction to two isolated levels are assumptions.
The calculation uses a rotating frame. The drive is constant during each
pulse and the atoms evolve independently after preparation.
-/

namespace PhyslibQuantumMechanics.Ramsey

open SpinHalf Matrix Complex Dynamics Bragg
open scoped Kronecker

noncomputable section

/-- Generator of the entangling interaction, before multiplication
by the coupling strength. -/
def coupling : Bell.PairState →L[ℂ] Bell.PairState :=
  LinearMap.toContinuousLinearMap (Matrix.toLin'
    (axisMatrix 1 0 0 ⊗ₖ axisMatrix 0 1 0))

theorem coupling_square : coupling * coupling = 1 := by
  apply ContinuousLinearMap.ext
  intro u
  rw [Dynamics.clm_mul_apply]
  let xy := axisMatrix 1 0 0 ⊗ₖ axisMatrix 0 1 0
  change xy *ᵥ (xy *ᵥ u) = u
  rw [mulVec_mulVec, show xy * xy = 1 by
    unfold xy
    rw [← mul_kronecker_mul, axisMatrix_mul_self, axisMatrix_mul_self]
    simp]
  simp

/-- Entangling area π/4 sends |00⟩ to (|00⟩ + |11⟩)/√2. -/
theorem prepare {g t : ℝ} (h : g * t = Real.pi / 4) :
    evol 1 ((g : ℂ) • coupling) t (SpinBell.aligned 0) = SpinBell.pair .phiPlus := by
  have e := SpinPrecession.evol_of_mul_self_eq_one one_ne_zero g coupling_square t
    (SpinBell.aligned 0)
  rw [one_mul, h, Real.cos_pi_div_four, Real.sin_pi_div_four] at e
  rw [e]
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [SpinBell.aligned, SpinBell.pair, SpinBell.coeff, coupling, axisMatrix,
      Matrix.mulVec, dotProduct, kroneckerMap_apply]
  linear_combination (-(Real.sqrt 2 : ℂ) / 2) * I_sq

/-- Angular frequencies relative to level 0 are 0 and −δ. -/
def free (δ : ℝ) : State →L[ℂ] State :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (diagonal ![(0 : ℂ), -δ]))

/-- Delay in the rotating frame. -/
def delay (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, ph α]

/-- The relative phase grows at the signed detuning δ. -/
theorem delay_evol (δ t : ℝ) (v : State) :
    evol 1 (free δ) t v = delay (δ * t) *ᵥ v := by
  have h₀ : free δ ![v 0,0] = ((0:ℝ):ℂ) • ![v 0,0] := by
    ext i
    fin_cases i <;> simp [free, mulVec_diagonal]
  have h₁ : free δ ![0,v 1] = ((-δ:ℝ):ℂ) • ![0,v 1] := by
    ext i
    fin_cases i <;> simp [free, mulVec_diagonal]
  have hv : v = ![v 0,0] + ![0,v 1] := by
    funext i
    fin_cases i <;> simp
  conv_lhs => rw [hv]
  rw [map_add, evol_apply_eigenvector 1 _ h₀, evol_apply_eigenvector 1 _ h₁]
  have e : -(I * ((-δ:ℝ):ℂ) / ((1:ℝ):ℂ)) * t = ((δ * t:ℝ):ℂ) * I := by push_cast; ring
  rw [e]
  funext i
  fin_cases i <;> simp [delay, ph, mulVec_diagonal]

/-- A square effective microwave drive at phase a, resonant during
the pulse, with Rabi frequency Ω and duration t. -/
theorem microwave {Ω t : ℝ} (h : 0 < Ω) (ht : Ω * t = Real.pi / 2) (a : ℝ) (v : State) :
    evol 1 (ham 1 Ω 0 a) t v = splitter a *ᵥ v := by
  rw [evol_apply_eq_pulse a one_ne_zero (by positivity), pulse_half a h ht]

/-- Independent dark intervals add their phases on the |11⟩ component. -/
theorem dark_pair (α β : ℝ) :
    (delay α ⊗ₖ delay β) *ᵥ SpinBell.pair .phiPlus = Bell.momentumPair (α + β) := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [delay, SpinBell.pair, SpinBell.coeff, Bell.momentumPair, Matrix.mulVec,
      dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
      diagonal_apply, ph_add]
  ring

/-- Joint populations after two analysis pulses with total free phase α. -/
def prob (a b α : ℝ) : Fin 2 → Fin 2 → ℝ :=
  Bell.outProb (splitter a) (splitter b)
    ((delay α ⊗ₖ delay 0) *ᵥ SpinBell.pair .phiPlus)

theorem prob_eq (a b α : ℝ) (i j : Fin 2) :
    prob a b α i j = Bell.outProb (splitter a) (splitter b) (Bell.momentumPair α) i j := by
  rw [prob, dark_pair, add_zero]

/-- Full pulse sequence from the prepared pair. Both local delays may
be nonzero. Each station measures its own output level. -/
theorem sequence {g t ΩA ΩB tA tB : ℝ} (h : g * t = Real.pi / 4)
    (hA : 0 < ΩA) (hB : 0 < ΩB) (ha : ΩA * tA = Real.pi / 2) (hb : ΩB * tB = Real.pi / 2)
    (a b α β : ℝ) :
    Bell.outProb (pulse ΩA 0 a tA * delay α) (pulse ΩB 0 b tB * delay β)
      (evol 1 ((g : ℂ) • coupling) t (SpinBell.aligned 0)) = prob a b (α + β) := by
  funext i j
  rw [prepare h, pulse_half a hA ha, pulse_half b hB hb, prob_eq, Bell.outProb,
    mul_kronecker_mul, ← mulVec_mulVec, dark_pair]
  rfl

theorem pop (a b α : ℝ) :
    prob a b α = AtomicBell.fair (-Real.cos (a + b - α)) := by
  funext i j
  rw [prob_eq, Bell.outProb_splitter, AtomicBell.fair]
  ring

theorem score (α : ℝ) :
    Bell.bellS (fun a b => Bell.corr (prob a b α))
      α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) = 2 * Real.sqrt 2 := by
  simp only [prob, dark_pair, add_zero]
  exact Bell.chsh_pulses α

end
end PhyslibQuantumMechanics.Ramsey
