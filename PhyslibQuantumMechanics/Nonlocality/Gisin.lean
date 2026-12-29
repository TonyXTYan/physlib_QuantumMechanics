/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.PurePair

/-!
# Gisin's theorem for pure two-qubit states

The squared singular values of T are 1, τ, τ where τ is four times
the squared modulus of the determinant of the amplitude matrix.
A strict CHSH violation is attainable exactly for non-product states.
-/

namespace PhyslibQuantumMechanics.TwoQubit.Ket

open Matrix InnerProductSpace Real

noncomputable section

/-- The computational amplitudes factor into one vector on each side.
The factors may absorb an arbitrary reciprocal rescaling. -/
def Product (v : Ket) : Prop :=
  ∃ x y : Fin 2 → ℂ, ∀ i j, v.C i j = x i * y j

theorem product_iff (v : Ket) : v.Product ↔ v.C.det = 0 := by
  rw [det_fin_two]
  constructor
  · rintro ⟨x,y,h⟩
    simp only [h]
    ring
  · intro h
    obtain ⟨a,b,hab⟩ : ∃ a b, v.C a b ≠ 0 := by
      by_contra! hh
      have hz : v.C = 0 := by ext i j; exact hh i j
      simpa [hz] using v.unit
    refine ⟨fun i => v.C i b, fun j => v.C a j / v.C a b, fun i j => ?_⟩
    rw [← mul_div_assoc, eq_div_iff hab]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one] <;> first | ring1 | linear_combination h | linear_combination -h

private def component (v : Ket) (i : Fin 3) : ℝ :=
  ⟪frame (tensor v.state) i, bob v.state⟫_ℝ

private theorem gain_component (v : Ket) (i : Fin 3) :
    squaredGain (tensor v.state) i = v.component i ^ 2 + v.tangle := by
  rw [gain_eq, image_sq, (frame _).orthonormal.1, one_pow, mul_one]
  rfl

-- The rank-one term in the Gram matrix has no off-diagonal entries
-- in its eigenframe. Only the largest gain can exceed τ.
private theorem second_zero (v : Ket) (i : Fin 3) (hi : 0 < i) : v.component i = 0 := by
  let T := tensor v.state
  let e := frame T
  have ho : ⟪e 0, e i⟫_ℝ = 0 := by rw [e.inner_eq_ite, ite_eq_right hi.ne]
  have hp : ⟪T (e 0), T (e i)⟫_ℝ = 0 := by rw [spectral, ho, mul_zero]
  have hs := v.image_sq (e 0 + e i)
  rw [map_add, norm_add_sq_real, hp, inner_add_left, norm_add_sq_real,
    ho, e.orthonormal.1, e.orthonormal.1, ← gain_eq, ← gain_eq,
    gain_component, gain_component] at hs
  have hz : v.component 0 * v.component i = 0 := by
    unfold component at *
    linarith
  rcases mul_eq_zero.mp hz with h | h
  · have hm := gain_antitone (tensor v.state) hi.le
    rw [gain_component, gain_component, h] at hm
    nlinarith
  · exact h

/-- Full spectrum, including product states and maximally entangled states. -/
theorem spectrum (v : Ket) :
    squaredGain (tensor v.state) = ![1, v.tangle, v.tangle] := by
  have h := (frame (tensor v.state)).sum_inner_mul_inner (bob v.state) (bob v.state)
  simp_rw [real_inner_comm (frame _ _) (bob v.state)] at h
  rw [Fin.sum_univ_three, real_inner_self_eq_norm_sq, marginal_sq] at h
  change v.component 0 * v.component 0 + v.component 1 * v.component 1 +
    v.component 2 * v.component 2 = _ at h
  have h₁ := v.second_zero 1 (by decide)
  have h₂ := v.second_zero 2 (by decide)
  rw [h₁, h₂] at h
  funext i
  rw [gain_component]
  fin_cases i <;> simp [h₁, h₂]; linarith

theorem maximum (v : Ket) :
    IsGreatest (scores (tensor v.state)) (2 * √(1 + v.tangle)) := by
  simpa [v.spectrum] using horodecki (tensor v.state)

/-- A pure two-qubit state violates some CHSH inequality iff entangled. -/
theorem gisin (v : Ket) :
    (∃ s ∈ scores (tensor v.state), 2 < s) ↔ ¬v.Product := by
  rw [violation_iff, v.spectrum, product_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, lt_add_iff_pos_right, tangle]
  exact ⟨fun h hz => by simp [hz] at h, fun hn => mul_pos (by norm_num)
    (Complex.normSq_pos.mpr hn)⟩

end
end PhyslibQuantumMechanics.TwoQubit.Ket
