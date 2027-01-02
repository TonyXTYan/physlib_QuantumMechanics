/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.RepeaterWerner
import PhyslibQuantumMechanics.Nonlocality.SpinTensor
import PhyslibQuantumMechanics.Nonlocality.Circuit

/-!
# Projective readout at the endpoints of a repeater

`ket_eq` identifies the corrected Bell basis with the vectors used
for the Stern–Gerlach probabilities. Taking the Born probabilities
before averaging over Pauli errors gives a normalised nonsignalling
table. The tensor components follow directly from the three contrasts.

These are conditional predictions for a ready pair. The herald and
feedforward precede both choices. All terminal measurements are ideal
and all their outcomes count. No endpoint coincidence cut is made.
-/

namespace PhyslibQuantumMechanics.Repeater

open Network Real

noncomputable section

/-- The two label bits in the convention of the spin-pair amplitudes. -/
def kind (e : Bits) : SpinBell.Kind :=
  if e.1 = 0 then (if e.2 = 0 then .phiPlus else .phiMinus)
  else (if e.2 = 0 then .tripletZero else .singlet)

theorem ket_eq (e ij : Bits) : SpinBell.pair (kind e) ij = (Swap.ket e ij : ℂ) := by
  have h : CHSH.s = √2 / 2 := by
    unfold CHSH.s
    field_simp
    linarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rcases e with ⟨p,q⟩
  rcases ij with ⟨i,j⟩
  fin_cases p <;> fin_cases q <;> fin_cases i <;> fin_cases j <;>
    simp [kind, SpinBell.pair, SpinBell.coeff, Swap.ket, h, Network.sign]

/-- Mixture of the four Bell-state Born probabilities. The two angles
of each analyser are its polar angle and azimuth. -/
def settings (P : Law) (θ φ η ψ : Bool → ℝ) : Fine.Table := fun x y a b =>
  P.mean fun e => SpinBell.prob (kind e) (θ x) (φ x) (η y) (ψ y)
    (Circuit.index a) (Circuit.index b)

/-- Diagonal correlation tensor evaluated on the endpoint settings. -/
def correlation (P : Law) (θ φ η ψ : ℝ) : ℝ :=
  contrast (0,1) P * (sin θ * cos φ) * (sin η * cos ψ)
  - contrast (1,1) P * (sin θ * sin φ) * (sin η * sin ψ)
  + contrast (1,0) P * cos θ * cos η

theorem mean_tensor (P : Law) (θ φ η ψ : ℝ) :
    (P.mean fun e => SpinBell.E (kind e) θ φ η ψ) = correlation P θ φ η ψ := by
  simp only [correlation, contrast, Weights.mean, Finset.sum_mul,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨p,q⟩ _ => ?_
  fin_cases p <;> fin_cases q <;>
    norm_num [kind, SpinBell.E, SpinBell.tensor, character, Network.sign] <;> ring

theorem cell (P : Law) (θ φ η ψ : Bool → ℝ) (x y a b : Bool) :
    settings P θ φ η ψ x y a b =
      (1 + Circuit.sign a * Circuit.sign b * correlation P (θ x) (φ x) (η y) (ψ y)) / 4 := by
  have h : (if Circuit.index a = Circuit.index b then (1:ℝ) else -1) =
      Circuit.sign a * Circuit.sign b := by
    cases a <;> cases b <;> norm_num [Circuit.index, Circuit.sign]
  rw [← mean_tensor, ← P.total]
  simp only [settings, Weights.mean, SpinBell.prob_eq, h, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem valid_settings (P : Law) (θ φ η ψ : Bool → ℝ) :
    Fine.Valid (settings P θ φ η ψ) := by
  refine ⟨fun x y a b => ?_, fun x y => ?_⟩
  · unfold settings Weights.mean
    exact Finset.sum_nonneg fun e _ => mul_nonneg (P.nonneg e) (SpinBell.nonneg ..)
  norm_num [Fintype.sum_bool, cell, Circuit.sign]
  ring

theorem no_signalling (P : Law) (θ φ η ψ : Bool → ℝ) :
    Fine.NoSignalling (settings P θ φ η ψ) := by
  constructor <;> intro x y z a <;> cases a <;> norm_num [Fintype.sum_bool, cell, Circuit.sign] <;> ring

theorem corr (P : Law) (θ φ η ψ : Bool → ℝ) (x y : Bool) :
    Fine.corr (settings P θ φ η ψ) x y = correlation P (θ x) (φ x) (η y) (ψ y) := by
  norm_num [Fine.corr, cell, Circuit.sign]
  ring

/-- Z and X on the left, and their bisectors on the right. -/
def table (P : Law) := settings P Circuit.alice 0 Circuit.bob 0

theorem valid (P : Law) : Fine.Valid (table P) := valid_settings ..

/-- Fixed-setting score for a general independent Bell-diagonal chain. -/
theorem chain_score (links : List Law) :
    Fine.score (table (chain links)) false false = √2 *
      ((links.map (contrast (1,0))).prod + (links.map (contrast (0,1))).prod) := by
  norm_num [table, Fine.score, corr, correlation, Circuit.alice, Circuit.bob,
    cos_pi_div_four, sin_pi_div_four, chain_contrast]
  ring

end
end PhyslibQuantumMechanics.Repeater
