/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Notation
import Physlib.Relativity.PauliMatrices.Basic

/-!
# Spin one half: measurement along any axis

## Overview

A spin state is a column `ψ = (a, b)` of amplitudes for up and down along `z`. The spin component
along the unit vector `n = (sin θ cos φ, sin θ sin φ, cos θ)` is `(ħ/2) n·σ`, and results are given
here in units of `ħ/2`.

## Key results

* `axisMatrix_eq_pauli` : `x σ₁ + y σ₂ + z σ₃` in terms of Physlib's Pauli matrices.
* `axisMatrix_mulVec_up`, `axisMatrix_mulVec_down` : the eigenvectors of `n·σ` are
  `(cos(θ/2), e^{iφ} sin(θ/2))` and `(sin(θ/2), -e^{iφ} cos(θ/2))`, with eigenvalues `±1`.
* `amp_axisMatrix` : `⟨n·σ⟩ = n·s` with the arrow `s = (2Re(a*b), 2Im(a*b), |a|² - |b|²)`.
* `prob_up`, `prob_down` : `P(±n) = (|ψ|² ± n·s)/2`.
* `arrow_length`, `exists_certain_axis` : the arrow of a pure state has length one, and there is
  always one axis along which the result is certain.
* `prob_after_z_test`, `prob_with_records` : an ignored test along `z` removes the cross term, and
  records `A`, `B` of the two ways multiply it by `⟨A, B⟩`.
* `up_add_two_pi` : turning the axis by 360 degrees changes the sign of the column.
-/

namespace PhyslibQuantumMechanics.SpinHalf

open Complex Matrix
open scoped ComplexConjugate

/-- Amplitudes for up and down along `z`. -/
abbrev State := Fin 2 → ℂ

/-- The amplitude `⟨u, v⟩`, conjugate-linear in `u`. -/
noncomputable def amp (u v : State) : ℂ := conj (u 0) * v 0 + conj (u 1) * v 1

lemma amp_eq_dotProduct (u v : State) : amp u v = star u ⬝ᵥ v := by
  simp [amp, dotProduct, Fin.sum_univ_two]

/-- The probability `|⟨u, v⟩|²`. -/
noncomputable def prob (u v : State) : ℝ := normSq (amp u v)

/-- The squared norm `|a|² + |b|²`. -/
noncomputable def nsq (ψ : State) : ℝ := normSq (ψ 0) + normSq (ψ 1)

/-- The components of the arrow (Bloch vector) of a state. -/
noncomputable def sx (ψ : State) : ℝ := 2 * (conj (ψ 0) * ψ 1).re
/-- The `y` component of the arrow. -/
noncomputable def sy (ψ : State) : ℝ := 2 * (conj (ψ 0) * ψ 1).im
/-- The `z` component of the arrow. -/
noncomputable def sz (ψ : State) : ℝ := normSq (ψ 0) - normSq (ψ 1)

/-! ## A. The matrix `x σ₁ + y σ₂ + z σ₃` -/

/-- The matrix `x σ₁ + y σ₂ + z σ₃`. -/
noncomputable def axisMatrix (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(z : ℂ), x - I * y; x + I * y, -z]

/-- `axisMatrix` is the combination of Physlib's Pauli matrices. -/
theorem axisMatrix_eq_pauli (x y z : ℝ) :
    axisMatrix x y z = (x : ℂ) • PauliMatrix.pauliMatrix (Sum.inr 0) +
      (y : ℂ) • PauliMatrix.pauliMatrix (Sum.inr 1) +
      (z : ℂ) • PauliMatrix.pauliMatrix (Sum.inr 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisMatrix, PauliMatrix.pauliMatrix] <;> ring

lemma axisMatrix_mulVec (x y z : ℝ) (ψ : State) :
    axisMatrix x y z *ᵥ ψ = ![z * ψ 0 + (x - I * y) * ψ 1, (x + I * y) * ψ 0 - z * ψ 1] := by
  ext i; fin_cases i <;> simp [axisMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

lemma axisMatrix_isHermitian (x y z : ℝ) : (axisMatrix x y z).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisMatrix, Matrix.conjTranspose_apply]; ring

/-- `(d·σ)² = |d|²`. -/
theorem axisMatrix_mul_self (x y z : ℝ) :
    axisMatrix x y z * axisMatrix x y z = ((x ^ 2 + y ^ 2 + z ^ 2 : ℝ) : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (-(y : ℂ) ^ 2) * I_sq
  · ring
  · ring
  · linear_combination (-(y : ℂ) ^ 2) * I_sq

/-- **Mean spin.** `⟨ψ, (x σ₁ + y σ₂ + z σ₃) ψ⟩ = x sₓ + y s_y + z s_z`. -/
theorem amp_axisMatrix (x y z : ℝ) (ψ : State) :
    amp ψ (axisMatrix x y z *ᵥ ψ) = ((x * sx ψ + y * sy ψ + z * sz ψ : ℝ) : ℂ) := by
  rw [axisMatrix_mulVec]
  apply Complex.ext <;> simp [amp, sx, sy, sz, normSq_apply] <;> ring

/-- **The arrow has length `|ψ|²`**, so length one for a normalised pure state. -/
theorem arrow_length (ψ : State) : sx ψ ^ 2 + sy ψ ^ 2 + sz ψ ^ 2 = nsq ψ ^ 2 := by
  simp [sx, sy, sz, nsq, normSq_apply]; ring

/-! ## B. Eigenvectors along any axis -/

/-- Up along the axis with polar angles `θ`, `φ`. -/
noncomputable def up (θ φ : ℝ) : State :=
  ![(Real.cos (θ / 2) : ℂ), exp (φ * I) * (Real.sin (θ / 2) : ℂ)]

/-- Down along the axis with polar angles `θ`, `φ`. -/
noncomputable def down (θ φ : ℝ) : State :=
  ![(Real.sin (θ / 2) : ℂ), -(exp (φ * I) * (Real.cos (θ / 2) : ℂ))]

/-- The spin matrix along the axis `(θ, φ)`. -/
noncomputable def spinAlong (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  axisMatrix (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) (Real.cos θ)

lemma exp_phase (φ : ℝ) : exp (φ * I) = (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I := by
  rw [exp_mul_I]; push_cast; ring

lemma cos_eq_half (θ : ℝ) :
    Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
  rw [← Real.cos_two_mul']; congr 1; ring

lemma sin_eq_half (θ : ℝ) : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
  rw [← Real.sin_two_mul]; congr 1; ring

/-- `n·σ` has eigenvalue `+1` on `up`. -/
theorem axisMatrix_mulVec_up (θ φ : ℝ) : spinAlong θ φ *ᵥ up θ φ = up θ φ := by
  have h1 : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  have h2 : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq φ
  rw [spinAlong, axisMatrix_mulVec, up, exp_phase, cos_eq_half θ, sin_eq_half θ]
  generalize Real.cos (θ / 2) = c at *
  generalize Real.sin (θ / 2) = s at *
  generalize Real.cos φ = C at *
  generalize Real.sin φ = S at *
  ext i; fin_cases i <;> simp
  · linear_combination (c : ℂ) * h1 + 2 * (s : ℂ) ^ 2 * c * h2 -
      2 * (s : ℂ) ^ 2 * c * (S : ℂ) ^ 2 * I_sq
  · linear_combination ((C : ℂ) + S * I) * s * h1

/-- `n·σ` has eigenvalue `-1` on `down`. -/
theorem axisMatrix_mulVec_down (θ φ : ℝ) : spinAlong θ φ *ᵥ down θ φ = -down θ φ := by
  have h1 : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  have h2 : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq φ
  rw [spinAlong, axisMatrix_mulVec, down, exp_phase, cos_eq_half θ, sin_eq_half θ]
  generalize Real.cos (θ / 2) = c at *
  generalize Real.sin (θ / 2) = s at *
  generalize Real.cos φ = C at *
  generalize Real.sin φ = S at *
  ext i; fin_cases i <;> simp
  · linear_combination (-(s : ℂ)) * h1 - 2 * (c : ℂ) ^ 2 * s * h2 +
      2 * (c : ℂ) ^ 2 * s * (S : ℂ) ^ 2 * I_sq
  · linear_combination ((C : ℂ) + S * I) * c * h1

lemma nsq_up (θ φ : ℝ) : nsq (up θ φ) = 1 := by
  have h : normSq (exp (φ * I)) = 1 := by
    rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
  simp only [nsq, up, cons_val_zero, cons_val_one, normSq_mul, h, normSq_ofReal]
  nlinarith [Real.cos_sq_add_sin_sq (θ / 2)]

lemma nsq_down (θ φ : ℝ) : nsq (down θ φ) = 1 := by
  have h : normSq (exp (φ * I)) = 1 := by
    rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
  simp only [nsq, down, cons_val_zero, cons_val_one, normSq_mul, normSq_neg, h, normSq_ofReal]
  nlinarith [Real.cos_sq_add_sin_sq (θ / 2)]

lemma prob_self (ψ : State) : prob ψ ψ = nsq ψ ^ 2 := by
  simp [prob, amp, nsq, normSq_apply]; ring

/-- Up and down along one axis exclude each other. -/
theorem amp_up_down (θ φ : ℝ) : amp (up θ φ) (down θ φ) = 0 := by
  have h : conj (exp (φ * I)) * exp (φ * I) = 1 := by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]; simp
  simp only [amp, up, down, cons_val_zero, cons_val_one, map_mul, conj_ofReal]
  linear_combination (-(Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ)) * h

/-- **Probability of up along any axis**, `P(+n) = (|ψ|² + n·s)/2`. -/
theorem prob_up (θ φ : ℝ) (ψ : State) :
    prob (up θ φ) ψ = (nsq ψ + (Real.sin θ * Real.cos φ * sx ψ + Real.sin θ * Real.sin φ * sy ψ +
      Real.cos θ * sz ψ)) / 2 := by
  have h1 := Real.cos_sq_add_sin_sq (θ / 2)
  have h2 := Real.cos_sq_add_sin_sq φ
  rw [cos_eq_half θ, sin_eq_half θ, prob, amp, up, exp_phase]
  generalize Real.cos (θ / 2) = c at *
  generalize Real.sin (θ / 2) = s at *
  generalize Real.cos φ = C at *
  generalize Real.sin φ = S at *
  simp [sx, sy, sz, nsq, normSq_apply]
  linear_combination ((ψ 0).re ^ 2 + (ψ 0).im ^ 2 + (ψ 1).re ^ 2 + (ψ 1).im ^ 2) / 2 * h1 +
    s ^ 2 * ((ψ 1).re ^ 2 + (ψ 1).im ^ 2) * h2

/-- **Probability of down along any axis**, `P(-n) = (|ψ|² - n·s)/2`. -/
theorem prob_down (θ φ : ℝ) (ψ : State) :
    prob (down θ φ) ψ = (nsq ψ - (Real.sin θ * Real.cos φ * sx ψ + Real.sin θ * Real.sin φ * sy ψ +
      Real.cos θ * sz ψ)) / 2 := by
  have h1 := Real.cos_sq_add_sin_sq (θ / 2)
  have h2 := Real.cos_sq_add_sin_sq φ
  rw [cos_eq_half θ, sin_eq_half θ, prob, amp, down, exp_phase]
  generalize Real.cos (θ / 2) = c at *
  generalize Real.sin (θ / 2) = s at *
  generalize Real.cos φ = C at *
  generalize Real.sin φ = S at *
  simp [sx, sy, sz, nsq, normSq_apply]
  linear_combination ((ψ 0).re ^ 2 + (ψ 0).im ^ 2 + (ψ 1).re ^ 2 + (ψ 1).im ^ 2) / 2 * h1 +
    c ^ 2 * ((ψ 1).re ^ 2 + (ψ 1).im ^ 2) * h2

/-- The two results along an axis exhaust all cases. -/
theorem prob_up_add_down (θ φ : ℝ) (ψ : State) :
    prob (up θ φ) ψ + prob (down θ φ) ψ = nsq ψ := by
  rw [prob_up, prob_down]; ring

/-- `P(+n) = |a|² cos²(θ/2) + |b|² sin²(θ/2) + sin θ Re(e^{-iφ} a* b)`. -/
theorem prob_up_eq_cross_term (θ φ : ℝ) (ψ : State) :
    prob (up θ φ) ψ = normSq (ψ 0) * Real.cos (θ / 2) ^ 2 + normSq (ψ 1) * Real.sin (θ / 2) ^ 2 +
      Real.sin θ * (exp (-(φ * I)) * (conj (ψ 0) * ψ 1)).re := by
  have h1 := Real.cos_sq_add_sin_sq (θ / 2)
  have h3 : exp (-(φ * I)) = (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * I := by
    rw [show -((φ : ℂ) * I) = ((-φ : ℝ) : ℂ) * I by push_cast; ring, exp_phase]
    simp [Real.cos_neg, Real.sin_neg]; ring
  rw [prob_up, cos_eq_half θ, h3]
  simp only [sx, sy, sz, nsq, mul_re, sub_re, sub_im, ofReal_re, ofReal_im, mul_im, I_re, I_im]
  linear_combination (-(normSq (ψ 0) + normSq (ψ 1)) / 2) * h1

/-! ## C. Special axes -/

/-- Up along `z`. -/
lemma up_zero (φ : ℝ) : up 0 φ = ![1, 0] := by
  ext i; fin_cases i <;> simp [up]

lemma prob_z_up (ψ : State) : prob ![1, 0] ψ = normSq (ψ 0) := by simp [prob, amp]

lemma prob_z_down (ψ : State) : prob ![0, 1] ψ = normSq (ψ 1) := by simp [prob, amp]

/-- `P(+x) = |a + b|²/2`. -/
theorem prob_x_up (ψ : State) : prob (up (Real.pi / 2) 0) ψ = normSq (ψ 0 + ψ 1) / 2 := by
  rw [prob_up]; simp [nsq, sx, normSq_apply]; ring

/-- `P(+y) = |a - ib|²/2`. -/
theorem prob_y_up (ψ : State) :
    prob (up (Real.pi / 2) (Real.pi / 2)) ψ = normSq (ψ 0 - I * ψ 1) / 2 := by
  rw [prob_up]; simp [nsq, sy, normSq_apply]; ring

/-- Up along `x` is `(1, 1)/√2`. -/
theorem up_x : up (Real.pi / 2) 0 = ![((√2 / 2 : ℝ) : ℂ), ((√2 / 2 : ℝ) : ℂ)] := by
  have h : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  ext i; fin_cases i <;> simp [up, h]

/-- Up along `y` is `(1, i)/√2`. -/
theorem up_y : up (Real.pi / 2) (Real.pi / 2) =
    ![((√2 / 2 : ℝ) : ℂ), I * ((√2 / 2 : ℝ) : ℂ)] := by
  have h : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  ext i; fin_cases i
  · simp [up, h]
  · simp only [up, h, Fin.mk_one, cons_val_one, Real.sin_pi_div_four, exp_phase]
    simp

lemma sx_up (θ φ : ℝ) : sx (up θ φ) = Real.sin θ * Real.cos φ := by
  rw [sin_eq_half θ]; simp only [sx, up, cons_val_zero, cons_val_one, exp_phase]
  generalize Real.cos (θ / 2) = c
  generalize Real.sin (θ / 2) = s
  generalize Real.cos φ = C
  generalize Real.sin φ = S
  simp; ring

lemma sy_up (θ φ : ℝ) : sy (up θ φ) = Real.sin θ * Real.sin φ := by
  rw [sin_eq_half θ]; simp only [sy, up, cons_val_zero, cons_val_one, exp_phase]
  generalize Real.cos (θ / 2) = c
  generalize Real.sin (θ / 2) = s
  generalize Real.cos φ = C
  generalize Real.sin φ = S
  simp; ring

lemma sz_up (θ φ : ℝ) : sz (up θ φ) = Real.cos θ := by
  have h : normSq (exp (φ * I)) = 1 := by
    rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
  rw [cos_eq_half]
  simp only [sz, up, cons_val_zero, cons_val_one, normSq_mul, h, normSq_ofReal]; ring

/-- **Two axes.** After up along `n`, the chance of up along `n'` is `(1 + n·n')/2`. -/
theorem prob_up_up (θ φ θ' φ' : ℝ) :
    prob (up θ' φ') (up θ φ) = (1 + (Real.sin θ' * Real.cos φ' * (Real.sin θ * Real.cos φ) +
      Real.sin θ' * Real.sin φ' * (Real.sin θ * Real.sin φ) + Real.cos θ' * Real.cos θ)) / 2 := by
  rw [prob_up, nsq_up, sx_up, sy_up, sz_up]

/-- After up along `z`, up along an axis tilted by `θ` has probability `cos²(θ/2)`. -/
theorem prob_up_of_z_up (θ φ : ℝ) : prob (up θ φ) ![1, 0] = Real.cos (θ / 2) ^ 2 := by
  rw [prob_up_eq_cross_term]; simp

/-- After down along `z`, up along an axis tilted by `θ` has probability `sin²(θ/2)`. -/
theorem prob_up_of_z_down (θ φ : ℝ) : prob (up θ φ) ![0, 1] = Real.sin (θ / 2) ^ 2 := by
  rw [prob_up_eq_cross_term]; simp

/-- After up along `z` the mean result along an axis tilted by `θ` is `cos θ`. -/
theorem mean_of_z_up (θ φ : ℝ) :
    prob (up θ φ) ![1, 0] - prob (down θ φ) ![1, 0] = Real.cos θ := by
  rw [prob_up, prob_down]; simp [sx, sy, sz, nsq]; ring

/-- **Repeating a test** along the same axis gives the same result with certainty. -/
theorem prob_repeat (θ φ : ℝ) :
    prob (up θ φ) (up θ φ) = 1 ∧ prob (down θ φ) (up θ φ) = 0 := by
  refine ⟨by rw [prob_self, nsq_up, one_pow], ?_⟩
  have h := prob_up_add_down θ φ (up θ φ)
  rw [prob_self, nsq_up] at h; linarith

/-- **A test along another axis erases the first result.** Up along `z`, then up along `x`, then
down along `z`: the last two steps have probability `1/2 · 1/2 = 1/4`. -/
theorem prob_erase :
    prob (up (Real.pi / 2) 0) ![1, 0] * prob ![0, 1] (up (Real.pi / 2) 0) = 1 / 4 := by
  have h : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  rw [prob_x_up, prob_z_down, up_x]
  simp only [cons_val_one, cons_val_zero, normSq_ofReal, add_zero, normSq_one]
  linear_combination h / 8

/-- **Every pure state has one certain axis.** -/
theorem exists_certain_axis {ψ : State} (h : nsq ψ = 1) : ∃ θ φ : ℝ, prob (up θ φ) ψ = 1 := by
  have hl := arrow_length ψ
  rw [h] at hl
  have hz1 : -1 ≤ sz ψ := by nlinarith [sq_nonneg (sx ψ), sq_nonneg (sy ψ)]
  have hz2 : sz ψ ≤ 1 := by nlinarith [sq_nonneg (sx ψ), sq_nonneg (sy ψ)]
  set w : ℂ := ⟨sx ψ, sy ψ⟩ with hw
  refine ⟨Real.arccos (sz ψ), arg w, ?_⟩
  have hn : ‖w‖ = √(1 - sz ψ ^ 2) := by
    rw [Complex.norm_def, normSq_apply]; congr 1; simp only [hw]; linarith
  have hx : ‖w‖ * Real.cos (arg w) = sx ψ := by rw [Complex.norm_mul_cos_arg]
  have hy : ‖w‖ * Real.sin (arg w) = sy ψ := by rw [Complex.norm_mul_sin_arg]
  rw [prob_up, h, Real.sin_arccos, Real.cos_arccos hz1 hz2, ← hn, hx, hy]
  linarith

/-! ## D. A test in between, and records -/

/-- **An ignored test along `z` removes the cross term.** Adding the two ways through `z` gives
`|a|² cos²(θ/2) + |b|² sin²(θ/2)`. -/
theorem prob_after_z_test (θ φ : ℝ) (ψ : State) :
    prob ![1, 0] ψ * prob (up θ φ) ![1, 0] + prob ![0, 1] ψ * prob (up θ φ) ![0, 1] =
      normSq (ψ 0) * Real.cos (θ / 2) ^ 2 + normSq (ψ 1) * Real.sin (θ / 2) ^ 2 := by
  rw [prob_z_up, prob_z_down, prob_up_of_z_up, prob_up_of_z_down]

/-- **Back to the first axis after an ignored `z` test**: `1 - sin²θ/2`. -/
theorem prob_back_after_z_test (θ φ : ℝ) :
    prob ![1, 0] (up θ φ) * prob (up θ φ) ![1, 0] + prob ![0, 1] (up θ φ) * prob (up θ φ) ![0, 1] =
      1 - Real.sin θ ^ 2 / 2 := by
  have h : normSq (exp (φ * I)) = 1 := by
    rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
  rw [prob_after_z_test, sin_eq_half θ]
  simp only [up, cons_val_zero, cons_val_one, normSq_mul, h, normSq_ofReal]
  linear_combination (Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 + 1) *
    Real.cos_sq_add_sin_sq (θ / 2)

/-- **Records of the way.** Let the two ways leave a second system in the states `A` and `B`. The
amplitude for up along `(θ, φ)` is then the vector `cos(θ/2) a A + e^{-iφ} sin(θ/2) b B`, and
its squared length carries the cross term `sin θ Re(e^{-iφ} a* b ⟨A, B⟩)`. -/
theorem prob_with_records {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (θ φ : ℝ) (ψ : State) (A B : E) :
    ‖((Real.cos (θ / 2) : ℂ) * ψ 0) • A + (exp (-(φ * I)) * (Real.sin (θ / 2) : ℂ) * ψ 1) • B‖ ^ 2
      = normSq (ψ 0) * Real.cos (θ / 2) ^ 2 * ‖A‖ ^ 2 +
        normSq (ψ 1) * Real.sin (θ / 2) ^ 2 * ‖B‖ ^ 2 +
        Real.sin θ * (exp (-(φ * I)) * (conj (ψ 0) * ψ 1) * inner ℂ A B).re := by
  have h3 : ‖exp (-(φ * I))‖ = 1 := by
    rw [show -((φ : ℂ) * I) = ((-φ : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  rw [@norm_add_sq ℂ, norm_smul, norm_smul, inner_smul_left, inner_smul_right, sin_eq_half θ]
  simp only [norm_mul, h3, mul_pow, normSq_eq_norm_sq, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, one_mul, map_mul, conj_ofReal]
  have h4 : (Real.cos (θ / 2) : ℂ) * conj (ψ 0) *
      (exp (-(φ * I)) * (Real.sin (θ / 2) : ℂ) * ψ 1 * inner ℂ A B) =
      ((Real.sin (θ / 2) * Real.cos (θ / 2) : ℝ) : ℂ) *
        (exp (-(φ * I)) * (conj (ψ 0) * ψ 1) * inner ℂ A B) := by push_cast; ring
  have h5 : RCLike.re ((Real.cos (θ / 2) : ℂ) * conj (ψ 0) *
      (exp (-(φ * I)) * (Real.sin (θ / 2) : ℂ) * ψ 1 * inner ℂ A B)) =
      Real.sin (θ / 2) * Real.cos (θ / 2) *
        (exp (-(φ * I)) * (conj (ψ 0) * ψ 1) * inner ℂ A B).re := by
    rw [h4]; exact re_ofReal_mul _ _
  rw [h5]; ring

/-- **On the equator.** With weights `p`, `1 - p` and relative phase `α`,
`P(+) = 1/2 + √(p(1-p)) cos(α - φ)`. -/
theorem prob_equator {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (α φ : ℝ) :
    prob (up (Real.pi / 2) φ) ![(√p : ℂ), exp (α * I) * (√(1 - p) : ℂ)] =
      1 / 2 + √(p * (1 - p)) * Real.cos (α - φ) := by
  have h1 : √p ^ 2 = p := Real.sq_sqrt hp
  have h2 : √(1 - p) ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
  have h : normSq (exp (α * I)) = 1 := by
    rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
  have hr : exp (-(φ * I)) * (conj (√p : ℂ) * (exp (α * I) * (√(1 - p) : ℂ))) =
      ((√p * √(1 - p) : ℝ) : ℂ) * exp (((α - φ : ℝ) : ℂ) * I) := by
    rw [conj_ofReal, show ((α - φ : ℝ) : ℂ) * I = -(φ * I) + α * I by push_cast; ring, exp_add]
    push_cast; ring
  have hq : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  have h8 : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [prob_up_eq_cross_term, Real.sin_pi_div_two, Real.sqrt_mul hp, hq, Real.cos_pi_div_four,
    Real.sin_pi_div_four, h8]
  simp only [cons_val_zero, cons_val_one]
  rw [hr, re_ofReal_mul, exp_ofReal_mul_I_re, normSq_mul, h, normSq_ofReal, normSq_ofReal]
  linear_combination h1 / 2 + h2 / 2

/-- **After a `z` test** the state is a mixture of up and down with weights `p`, `1 - p`; its arrow
is the weighted mean `(0, 0, 2p - 1)`, of length `|2p - 1|`. -/
theorem arrow_mixture (p : ℝ) :
    p * sx ![1, 0] + (1 - p) * sx ![0, 1] = 0 ∧ p * sy ![1, 0] + (1 - p) * sy ![0, 1] = 0 ∧
      p * sz ![1, 0] + (1 - p) * sz ![0, 1] = 2 * p - 1 := by
  refine ⟨by simp [sx], by simp [sy], by simp [sz]; ring⟩

/-- **Turning the axis by 360 degrees** gives minus the column, although the axis is the same. -/
theorem up_add_two_pi (θ φ : ℝ) : up (θ + 2 * Real.pi) φ = -up θ φ := by
  have h : (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi := by ring
  ext i; fin_cases i <;> simp only [up, h, Real.cos_add_pi, Real.sin_add_pi] <;> simp

/-- The overall sign, or any common phase, changes no probability. -/
theorem prob_phase (u ψ : State) (α : ℝ) : prob u (exp (α * I) • ψ) = prob u ψ := by
  have h : amp u (exp (α * I) • ψ) = exp (α * I) * amp u ψ := by
    simp only [amp, Pi.smul_apply, smul_eq_mul]; ring
  rw [prob, h, normSq_mul, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]; simp [prob]

/-- A phase between the two amplitudes does not show in a test along `z`. -/
theorem prob_z_relative_phase (a b : ℂ) (α : ℝ) :
    prob ![1, 0] ![a, exp (α * I) * b] = normSq a ∧
      prob ![0, 1] ![a, exp (α * I) * b] = normSq b := by
  have h : normSq (exp (α * I)) = 1 := by
    rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
  constructor
  · rw [prob_z_up]; simp
  · rw [prob_z_down]; simp [h]

end PhyslibQuantumMechanics.SpinHalf
