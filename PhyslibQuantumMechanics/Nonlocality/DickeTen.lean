/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.DickePair
import PhyslibQuantumMechanics.Nonlocality.Werner
import PhyslibQuantumMechanics.Nonlocality.Fine

/-!
# A symmetric state of ten spins

Assign amplitude 1, 3, 1 per computational string in the sectors with
four, five and six down spins respectively, before normalisation. The
coefficients refer to individual strings, so a Dicke basis expansion
absorbs the square roots of the binomial multiplicities. The reduced
pair has a local model for every choice of two spin axes at each site.
-/

namespace PhyslibQuantumMechanics.Dicke

open Matrix TwoQubit Real InnerProductSpace
open scoped ComplexOrder Kronecker

noncomputable section

/-- The unnormalised amplitude per string. -/
def profile (k : ℕ) : ℂ := if k = 5 then 3 else if k = 4 ∨ k = 6 then 1 else 0

def ten (k : ℕ) : ℂ := ((√2688 : ℝ) : ℂ)⁻¹ * profile k

private theorem normaliser : ((√2688 : ℝ) : ℂ)⁻¹ * ((√2688 : ℝ) : ℂ)⁻¹ = 1/2688 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem ten_marginal :
    marginal 8 ten = (1/2688 : ℂ) • marginal 8 profile := by
  ext p q
  simp only [marginal, of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [nsmul_eq_mul, ten, star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← normaliser]
  ring

/-- Two-spin matrix in order 00, 01, 10, 11, before dividing by 192. -/
def entry (i j : ℕ) : ℂ :=
  if i = 1 ∧ j = 1 then 53 else if i = j then 43 else if i = 1 ∨ j = 1 then 27 else 5

private theorem values (i j : ℕ) (hi : i ≤ 2) (hj : j ≤ 2) :
    (∑ k ∈ Finset.range 9, Nat.choose 8 k • (profile (i+k) * star (profile (j+k)))) =
      14 * entry i j := by
  interval_cases i <;> interval_cases j <;>
    norm_num [Finset.sum_range_succ, nsmul_eq_mul, profile, entry, Nat.choose, map_ofNat]

theorem ten_entry (p q : Pair) : marginal 8 ten p q = entry (down p) (down q) / 192 := by
  rw [ten_marginal, Matrix.smul_apply, smul_eq_mul, marginal, of_apply,
    values (down p) (down q) (by unfold down; omega) (by unfold down; omega)]
  ring

theorem ten_trace : (marginal 8 ten).trace = 1 := by
  norm_num [trace, ten_entry, Fintype.sum_prod_type, Fin.sum_univ_two, down, entry]

theorem ten_unit : ∑ x : Sites 8 → Fin 2, Complex.normSq (ten (weight x)) = 1 := by
  rw [norm_sum, ten_trace, Complex.one_re]

def pair : State := ⟨marginal 8 ten, positive .., ten_trace⟩

/-- This same two-spin state occurs at all 90 ordered pairs. -/
theorem all_pairs (i j : Sites 8) (h : i ≠ j) :
    ∃ e : Equiv.Perm (Sites 8), e none = i ∧ e (some none) = j ∧
      amplitudes e ten * (amplitudes e ten)ᴴ = pair.ρ := by
  obtain ⟨e,hi,hj⟩ := choose_pair i j h
  exact ⟨e,hi,hj,partial_trace ..⟩

/-- Correlations along arbitrary axes, in X,Y,Z order. -/
theorem dot (a b : Axis) :
    ⟪a, tensor pair b⟫_ℝ =
      29/48 * a 0 * b 0 + 1/2 * a 1 * b 1 - 5/48 * a 2 * b 2 := by
  rw [dot_tensor]
  simp only [expect, pair, trace, diag_apply, Matrix.mul_apply, ten_entry,
    kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, pauli_apply]
  norm_num [SpinHalf.axisMatrix, down, entry, Complex.div_re, Complex.div_im]
  ring

theorem image (b : Axis) :
    tensor pair b = !₂[29/48 * b 0, 1/2 * b 1, -5/48 * b 2] := by
  apply ext_inner_left ℝ
  intro a
  rw [dot]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  ring

private theorem gain (i : Fin 3) : squaredGain (tensor pair) i ≤ (29/48 : ℝ)^2 := by
  let b := frame (tensor pair) i
  have hb : ‖b‖ = 1 := (frame _).orthonormal.1 i
  have hu := length_sq b
  rw [hb] at hu
  rw [gain_eq]
  change ‖tensor pair b‖ ^ 2 ≤ _
  rw [image, length_sq]
  simp
  nlinarith [sq_nonneg (b 1), sq_nonneg (b 2)]

/-- Every two-spin table is CHSH-local, even with pure projectors and
independent choices of both unit axes at both sites. -/
theorem pair_local {A B : Bool → Axis} (ha : ∀ x, ‖A x‖ = 1) (hb : ∀ y, ‖B y‖ = 1) :
    table pair A B ∈ Fine.localPolytope := by
  refine Fine.mem_localPolytope_iff.mpr ⟨valid pair ha hb, noSignalling .., fun x y => ?_⟩
  simp only [Fine.score, corr]
  apply (score_le (tensor pair) (ha x) (ha _) (hb y) (hb _)).trans
  have he : √(squaredGain (tensor pair) 0 + squaredGain (tensor pair) 1) ≤ 1 :=
    sqrt_le_iff.mpr ⟨by norm_num, by linarith [gain 0, gain 1]⟩
  linarith

end
end PhyslibQuantumMechanics.Dicke
