/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.Rabi
import PhyslibQuantumMechanics.States.TwoLevel

/-!
# Spin precession and the rotating frame

## Overview

A spin one half in a steady field along the unit vector `n` has `H = (ħω/2) n·σ`. More generally a
Hamiltonian `H = ħa N` with `N² = 1` evolves as `cos(at) - i N sin(at)`.

## Key results

* `evol_of_mul_self_eq_one`, `evol_of_sq` : `e^{-iKt/ħ} = cos(Wt/ħ) - (i/W) K sin(Wt/ħ)` when
  `K² = W²`.
* `hasDerivAt_arrow` : `ds/dt = ω n × s` for the arrow of every solution, any axis `n`.
* `precession_x`, `precession_y`, `precession_z` : from up along `x` in a field along `z`,
  `s = (cos ωt, sin ωt, 0)`.
* `return_amplitude`, `return_probability` : from up along `z` in a field tilted by `δ`, the
  amplitude to be found up is `cos(ωt/2) - i cos δ sin(ωt/2)` and the probability is
  `1 - sin²δ sin²(ωt/2)`.
* `full_turn`, `two_turns` : a turn by `2π` multiplies the state by `-1`, a turn by `4π` by `+1`.
* `rotating_frame`, `flip_probability` : a weak field turning at `ω` about `z` becomes the steady
  Hamiltonian of `Rabi` with detuning `ω₀ - ω`, and the exact flip probability is Rabi's formula.

## Hypotheses

Steady field and unit axis for precession. The turning field has the exact form
`(ħΩ/2) (σ₁ cos ωt + σ₂ sin ωt)`; no rotating-wave approximation is made for it. A field that
oscillates along one line is not treated.
-/

namespace PhyslibQuantumMechanics.SpinPrecession

open Complex Matrix PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.SpinHalf
open scoped ComplexConjugate

/-! ## A. Hamiltonians whose square is a number -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Closed form.** If `N² = 1` and `H = ħa N`, then
`e^{-iHt/ħ} v = cos(at) v - i sin(at) N v`. -/
theorem evol_of_mul_self_eq_one {ħ : ℝ} (hħ : ħ ≠ 0) (a : ℝ) {N : E →L[ℂ] E} (hN : N * N = 1)
    (t : ℝ) (v : E) :
    evol ħ (((ħ * a : ℝ) : ℂ) • N) t v =
      (Real.cos (a * t) : ℂ) • v - (I * (Real.sin (a * t) : ℂ)) • N v := by
  have hNN : ∀ w, N (N w) = w := fun w => by
    have := congrArg (fun T : E →L[ℂ] E => T w) hN; simpa using this
  have hat : ∀ s : ℝ, HasDerivAt (fun s => a * s) a s := fun s => by
    simpa using (hasDerivAt_id s).const_mul a
  have hd : ∀ s : ℝ, HasDerivAt
      (fun s : ℝ => (Real.cos (a * s) : ℂ) • v - (I * (Real.sin (a * s) : ℂ)) • N v)
      (gen ħ (((ħ * a : ℝ) : ℂ) • N)
        ((Real.cos (a * s) : ℂ) • v - (I * (Real.sin (a * s) : ℂ)) • N v)) s := fun s => by
    have h1 := (hat s).cos.ofReal_comp.smul_const v
    have h2 := ((hat s).sin.ofReal_comp.const_mul I).smul_const (N v)
    refine (h1.sub h2).congr_deriv ?_
    have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
    have hg : ∀ w, gen ħ (((ħ * a : ℝ) : ℂ) • N) w = (-(I * a)) • N w := fun w => by
      change (-(I / (ħ : ℂ))) • (((ħ * a : ℝ) : ℂ) • N w) = _
      rw [smul_smul]; congr 1; push_cast; field_simp
    rw [hg, map_sub, map_smul, map_smul, hNN, smul_sub, smul_smul, smul_smul]
    have e1 : (-(I * (a : ℂ))) * (I * (Real.sin (a * s) : ℂ)) =
        -((-Real.sin (a * s) * a : ℝ) : ℂ) := by
      push_cast; linear_combination (-(a : ℂ) * Complex.sin (a * s)) * I_sq
    have e2 : (-(I * (a : ℂ))) * (Real.cos (a * s) : ℂ) =
        -(I * ((Real.cos (a * s) * a : ℝ) : ℂ)) := by push_cast; ring
    rw [e1, e2, neg_smul, neg_smul]; abel
  have h := eq_evol_of_hasDerivAt ħ (((ħ * a : ℝ) : ℂ) • N) hd t
  rw [h]; simp

/-- If `K² = W²` with `W ≠ 0`, then `e^{-iKt/ħ} = cos(Wt/ħ) - (i/W) K sin(Wt/ħ)`. -/
theorem evol_of_sq {ħ W : ℝ} (hħ : ħ ≠ 0) (hW : W ≠ 0) {K : E →L[ℂ] E}
    (hK : K * K = ((W ^ 2 : ℝ) : ℂ) • 1) (t : ℝ) (v : E) :
    evol ħ K t v = (Real.cos (W * t / ħ) : ℂ) • v -
      (I / W * (Real.sin (W * t / ħ) : ℂ)) • K v := by
  have hW' : (W : ℂ) ≠ 0 := by exact_mod_cast hW
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hN : (((W : ℂ)⁻¹) • K) * (((W : ℂ)⁻¹) • K) = 1 := by
    rw [smul_mul_smul_comm, hK, smul_smul]
    have : (W : ℂ)⁻¹ * (W : ℂ)⁻¹ * ((W ^ 2 : ℝ) : ℂ) = 1 := by push_cast; field_simp
    rw [this, one_smul]
  have h := evol_of_mul_self_eq_one hħ (W / ħ) hN t v
  have hs : ((ħ * (W / ħ) : ℝ) : ℂ) • ((W : ℂ)⁻¹ • K) = K := by
    rw [smul_smul]
    have : ((ħ * (W / ħ) : ℝ) : ℂ) * (W : ℂ)⁻¹ = 1 := by push_cast; field_simp
    rw [this, one_smul]
  rw [hs] at h
  rw [h, show W / ħ * t = W * t / ħ by ring]
  congr 1
  rw [FunLike.coe_smul, Pi.smul_apply, smul_smul]
  congr 1; field_simp

end General

/-! ## B. A steady field -/

/-- A 2×2 matrix as an operator. -/
noncomputable def op (A : Matrix (Fin 2) (Fin 2) ℂ) : State →L[ℂ] State :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' A)

@[simp] lemma op_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (v : State) : op A v = A *ᵥ v := by
  simp [op]

/-- `H = (ħω/2) (x σ₁ + y σ₂ + z σ₃)`. -/
noncomputable def fieldHam (ħ ω x y z : ℝ) : State →L[ℂ] State :=
  ((ħ * (ω / 2) : ℝ) : ℂ) • op (axisMatrix x y z)

/-- Evolution in a steady field along a unit vector. -/
theorem evol_fieldHam {ħ : ℝ} (hħ : ħ ≠ 0) (ω : ℝ) {x y z : ℝ} (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (t : ℝ) (v : State) :
    evol ħ (fieldHam ħ ω x y z) t v = (Real.cos (ω * t / 2) : ℂ) • v -
      (I * (Real.sin (ω * t / 2) : ℂ)) • (axisMatrix x y z *ᵥ v) := by
  have hN : op (axisMatrix x y z) * op (axisMatrix x y z) = 1 := by
    ext1 w
    change op (axisMatrix x y z) (op (axisMatrix x y z) w) = w
    rw [op_apply, op_apply, mulVec_mulVec, axisMatrix_mul_self, hn]
    simp
  have h := evol_of_mul_self_eq_one hħ (ω / 2) hN t v
  rw [show ω / 2 * t = ω * t / 2 by ring, op_apply] at h
  exact h

/-- **A full turn** (`ωt = 2π`) multiplies every spin state by `-1`. -/
theorem full_turn {ħ : ℝ} (hħ : ħ ≠ 0) {ω x y z t : ℝ} (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (ht : ω * t = 2 * Real.pi) (v : State) : evol ħ (fieldHam ħ ω x y z) t v = -v := by
  rw [evol_fieldHam hħ ω hn, ht, show 2 * Real.pi / 2 = Real.pi by ring]; simp

/-- **Two turns** (`ωt = 4π`) restore the state. -/
theorem two_turns {ħ : ℝ} (hħ : ħ ≠ 0) {ω x y z t : ℝ} (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (ht : ω * t = 4 * Real.pi) (v : State) : evol ħ (fieldHam ħ ω x y z) t v = v := by
  rw [evol_fieldHam hħ ω hn, ht, show 4 * Real.pi / 2 = 2 * Real.pi by ring]; simp

/-- Up along `x` in a field along `z`: `ψ(t) = (e^{-iωt/2}, e^{iωt/2})/√2`, written with cosines
and sines. -/
lemma evol_up_x {ħ : ℝ} (hħ : ħ ≠ 0) (ω t : ℝ) :
    evol ħ (fieldHam ħ ω 0 0 1) t (up (Real.pi / 2) 0) =
      ![((√2 / 2 : ℝ) : ℂ) * (Real.cos (ω * t / 2) - I * Real.sin (ω * t / 2)),
        ((√2 / 2 : ℝ) : ℂ) * (Real.cos (ω * t / 2) + I * Real.sin (ω * t / 2))] := by
  rw [evol_fieldHam hħ ω (by norm_num), up_x, axisMatrix_mulVec]
  ext i; fin_cases i <;> simp <;> ring

lemma sqrt_two_half_sq : (√2 / 2 : ℝ) * (√2 / 2) = 1 / 2 := by
  have : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  linear_combination this / 4

/-- `sₓ = cos ωt`. -/
theorem precession_x {ħ : ℝ} (hħ : ħ ≠ 0) (ω t : ℝ) :
    sx (evol ħ (fieldHam ħ ω 0 0 1) t (up (Real.pi / 2) 0)) = Real.cos (ω * t) := by
  rw [evol_up_x hħ, show ω * t = 2 * (ω * t / 2) by ring, Real.cos_two_mul',
    show 2 * (ω * t / 2) / 2 = ω * t / 2 by ring]
  simp only [sx, cons_val_zero, cons_val_one, map_mul, map_sub, conj_ofReal, conj_I]
  generalize Real.cos (ω * t / 2) = c
  generalize Real.sin (ω * t / 2) = s
  have h := sqrt_two_half_sq
  generalize (√2 / 2 : ℝ) = r at *
  simp
  linear_combination 2 * (c ^ 2 - s ^ 2) * h

/-- `s_y = sin ωt`. -/
theorem precession_y {ħ : ℝ} (hħ : ħ ≠ 0) (ω t : ℝ) :
    sy (evol ħ (fieldHam ħ ω 0 0 1) t (up (Real.pi / 2) 0)) = Real.sin (ω * t) := by
  rw [evol_up_x hħ, show ω * t = 2 * (ω * t / 2) by ring, Real.sin_two_mul,
    show 2 * (ω * t / 2) / 2 = ω * t / 2 by ring]
  simp only [sy, cons_val_zero, cons_val_one, map_mul, map_sub, conj_ofReal, conj_I]
  generalize Real.cos (ω * t / 2) = c
  generalize Real.sin (ω * t / 2) = s
  have h := sqrt_two_half_sq
  generalize (√2 / 2 : ℝ) = r at *
  simp
  linear_combination 4 * s * c * h

/-- `s_z = 0`. -/
theorem precession_z {ħ : ℝ} (hħ : ħ ≠ 0) (ω t : ℝ) :
    sz (evol ħ (fieldHam ħ ω 0 0 1) t (up (Real.pi / 2) 0)) = 0 := by
  rw [evol_up_x hħ]
  simp only [sz, cons_val_zero, cons_val_one]
  generalize Real.cos (ω * t / 2) = c
  generalize Real.sin (ω * t / 2) = s
  generalize (√2 / 2 : ℝ) = r
  simp [normSq_apply]

/-- **The arrow turns about the field.** For every solution of `iħψ' = Hψ` with
`H = (ħω/2) n·σ`, `ds/dt = ω n × s`. -/
theorem hasDerivAt_arrow {ħ : ℝ} (hħ : ħ ≠ 0) (ω x y z : ℝ) {ψ : ℝ → State}
    (hψ : ∀ t, HasDerivAt ψ (gen ħ (fieldHam ħ ω x y z) (ψ t)) t) (t : ℝ) :
    HasDerivAt (fun t => sx (ψ t)) (ω * (y * sz (ψ t) - z * sy (ψ t))) t ∧
    HasDerivAt (fun t => sy (ψ t)) (ω * (z * sx (ψ t) - x * sz (ψ t))) t ∧
    HasDerivAt (fun t => sz (ψ t)) (ω * (x * sy (ψ t) - y * sx (ψ t))) t := by
  have hg : gen ħ (fieldHam ħ ω x y z) (ψ t) =
      (-(I * (ω / 2 : ℝ) : ℂ)) • (axisMatrix x y z *ᵥ ψ t) := by
    change (-(I / (ħ : ℂ))) • (((ħ * (ω / 2) : ℝ) : ℂ) • op (axisMatrix x y z) (ψ t)) = _
    have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
    rw [op_apply, smul_smul]; congr 1; push_cast; field_simp
  have h := hψ t
  rw [hg, axisMatrix_mulVec, hasDerivAt_pi] at h
  have h0 := h 0
  have h1 := h 1
  simp only [Pi.smul_apply, cons_val_zero, cons_val_one, smul_eq_mul] at h0 h1
  have r0 : HasDerivAt (fun t => (ψ t 0).re) _ t := (reCLM.hasFDerivAt.comp_hasDerivAt t h0)
  have i0 : HasDerivAt (fun t => (ψ t 0).im) _ t := (imCLM.hasFDerivAt.comp_hasDerivAt t h0)
  have r1 : HasDerivAt (fun t => (ψ t 1).re) _ t := (reCLM.hasFDerivAt.comp_hasDerivAt t h1)
  have i1 : HasDerivAt (fun t => (ψ t 1).im) _ t := (imCLM.hasFDerivAt.comp_hasDerivAt t h1)
  have e1 : (fun t => sx (ψ t)) = fun t =>
      2 * ((ψ t 0).re * (ψ t 1).re + (ψ t 0).im * (ψ t 1).im) := by
    funext t; simp [sx]
  have e2 : (fun t => sy (ψ t)) = fun t =>
      2 * ((ψ t 0).re * (ψ t 1).im - (ψ t 0).im * (ψ t 1).re) := by
    funext t; simp [sy]; ring
  have e3 : (fun t => sz (ψ t)) = fun t =>
      ((ψ t 0).re * (ψ t 0).re + (ψ t 0).im * (ψ t 0).im) -
        ((ψ t 1).re * (ψ t 1).re + (ψ t 1).im * (ψ t 1).im) := by
    funext t; simp [sz, normSq_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]
    refine (((r0.mul r1).add (i0.mul i1)).const_mul 2).congr_deriv ?_
    simp [sy, sz, normSq_apply]; ring
  · rw [e2]
    refine (((r0.mul i1).sub (i0.mul r1)).const_mul 2).congr_deriv ?_
    simp [sx, sz, normSq_apply]; ring
  · rw [e3]
    refine (((r0.mul r0).add (i0.mul i0)).sub ((r1.mul r1).add (i1.mul i1))).congr_deriv ?_
    simp [sx, sy]; ring

/-! ## C. A tilted field -/

/-- `H = (ħω/2) n·σ` with `n` tilted by `δ` from `z` in the direction `φ`. -/
noncomputable def tiltedHam (ħ ω δ φ : ℝ) : State →L[ℂ] State :=
  fieldHam ħ ω (Real.sin δ * Real.cos φ) (Real.sin δ * Real.sin φ) (Real.cos δ)

lemma tilted_unit (δ φ : ℝ) :
    (Real.sin δ * Real.cos φ) ^ 2 + (Real.sin δ * Real.sin φ) ^ 2 + Real.cos δ ^ 2 = 1 := by
  linear_combination Real.sin δ ^ 2 * Real.cos_sq_add_sin_sq φ + Real.sin_sq_add_cos_sq δ

/-- **Energy weights in a tilted field.** From up along `z` the energies `±ħω/2` have
probabilities `cos²(δ/2)` and `sin²(δ/2)`. -/
theorem energy_weights (ħ ω δ φ : ℝ) :
    tiltedHam ħ ω δ φ (up δ φ) = ((ħ * (ω / 2) : ℝ) : ℂ) • up δ φ ∧
    tiltedHam ħ ω δ φ (down δ φ) = ((-(ħ * (ω / 2)) : ℝ) : ℂ) • down δ φ ∧
    prob (up δ φ) ![1, 0] = Real.cos (δ / 2) ^ 2 ∧
    prob (down δ φ) ![1, 0] = Real.sin (δ / 2) ^ 2 := by
  refine ⟨?_, ?_, prob_up_of_z_up δ φ, ?_⟩
  · change ((ħ * (ω / 2) : ℝ) : ℂ) • op (spinAlong δ φ) (up δ φ) = _
    rw [op_apply, axisMatrix_mulVec_up]
  · change ((ħ * (ω / 2) : ℝ) : ℂ) • op (spinAlong δ φ) (down δ φ) = _
    rw [op_apply, axisMatrix_mulVec_down, smul_neg, ← neg_smul]; push_cast; rfl
  · have h := prob_up_add_down δ φ ![1, 0]
    rw [prob_up_of_z_up] at h
    have h2 : nsq ![1, 0] = 1 := by simp [nsq]
    rw [h2] at h
    linarith [Real.cos_sq_add_sin_sq (δ / 2)]

/-- `⟨H⟩ = (ħω/2) cos δ` in the state up along `z`. -/
theorem mean_energy_tilted (ħ ω δ φ : ℝ) :
    amp ![1, 0] (tiltedHam ħ ω δ φ ![1, 0]) = ((ħ * ω / 2 * Real.cos δ : ℝ) : ℂ) := by
  change amp ![1, 0] (((ħ * (ω / 2) : ℝ) : ℂ) • op (axisMatrix _ _ _) ![1, 0]) = _
  rw [op_apply, axisMatrix_mulVec]
  simp [amp, -mul_eq_mul_right_iff]; ring

/-- `(ΔE)² = ((ħω/2) sin δ)²`: the squared length of `(H - ⟨H⟩)ψ` for up along `z`. -/
theorem spread_energy_tilted (ħ ω δ φ : ℝ) :
    nsq (tiltedHam ħ ω δ φ ![1, 0] - ((ħ * ω / 2 * Real.cos δ : ℝ) : ℂ) • ![1, 0]) =
      (ħ * ω / 2 * Real.sin δ) ^ 2 := by
  have h2 := Real.cos_sq_add_sin_sq φ
  change nsq (((ħ * (ω / 2) : ℝ) : ℂ) • op (axisMatrix _ _ _) ![1, 0] - _) = _
  rw [op_apply, axisMatrix_mulVec]
  generalize Real.cos φ = C at *
  generalize Real.sin φ = S at *
  generalize Real.cos δ = c at *
  generalize Real.sin δ = s at *
  simp only [nsq, Pi.sub_apply, Pi.smul_apply, cons_val_zero, cons_val_one, smul_eq_mul]
  simp [normSq_apply]
  linear_combination (ħ * ω / 2 * s) ^ 2 * h2

/-- **Overlap with the initial state** for up along `z` in a field tilted by `δ`:
`cos(ωt/2) - i cos δ sin(ωt/2)`. -/
theorem return_amplitude {ħ : ℝ} (hħ : ħ ≠ 0) (ω δ φ t : ℝ) :
    amp ![1, 0] (evol ħ (tiltedHam ħ ω δ φ) t ![1, 0]) =
      (Real.cos (ω * t / 2) : ℂ) - I * (Real.cos δ : ℂ) * (Real.sin (ω * t / 2) : ℂ) := by
  rw [tiltedHam, evol_fieldHam hħ ω (tilted_unit δ φ), axisMatrix_mulVec]
  simp [amp]; ring

/-- **Return probability** `1 - sin²δ sin²(ωt/2)`. -/
theorem return_probability {ħ : ℝ} (hħ : ħ ≠ 0) (ω δ φ t : ℝ) :
    prob ![1, 0] (evol ħ (tiltedHam ħ ω δ φ) t ![1, 0]) =
      1 - Real.sin δ ^ 2 * Real.sin (ω * t / 2) ^ 2 := by
  have h1 := Real.cos_sq_add_sin_sq (ω * t / 2)
  have h2 := Real.cos_sq_add_sin_sq δ
  rw [prob, return_amplitude hħ]
  generalize Real.cos (ω * t / 2) = c at *
  generalize Real.sin (ω * t / 2) = s at *
  generalize Real.cos δ = C at *
  generalize Real.sin δ = S at *
  simp [normSq_apply]
  linear_combination h1 + s ^ 2 * h2

/-- A field tilted by 60 degrees: `P = 1 - (3/4) sin²(ωt/2)`. -/
theorem return_probability_sixty {ħ : ℝ} (hħ : ħ ≠ 0) (ω φ t : ℝ) :
    prob ![1, 0] (evol ħ (tiltedHam ħ ω (Real.pi / 3) φ) t ![1, 0]) =
      1 - 3 / 4 * Real.sin (ω * t / 2) ^ 2 := by
  rw [return_probability hħ, Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]; ring

/-! ## D. Two levels with a coupling -/

/-- `ε ((3, 6), (6, -2))` from the first state: the second has probability
`(144/169) sin²(13εt/2ħ)`. The solution is written for `H - ε/2`, which differs from `H` by a
common phase. -/
theorem example_three_six {ħ ε : ℝ} (hħ : ħ ≠ 0) (hε : ε ≠ 0) (t : ℝ) :
    prob ![0, 1] (evol ħ (op (axisMatrix (6 * ε) 0 (5 / 2 * ε))) t ![1, 0]) =
      144 / 169 * Real.sin (13 / 2 * ε * t / ħ) ^ 2 := by
  have hK : op (axisMatrix (6 * ε) 0 (5 / 2 * ε)) * op (axisMatrix (6 * ε) 0 (5 / 2 * ε)) =
      (((13 / 2 * ε) ^ 2 : ℝ) : ℂ) • 1 := by
    ext1 w
    rw [mul_apply_eq_comp, _root_.smul_apply,
      one_apply_eq_self, op_apply, op_apply, mulVec_mulVec, axisMatrix_mul_self, smul_mulVec, one_mulVec]
    congr 2; ring
  rw [evol_of_sq hħ (mul_ne_zero (by norm_num) hε) hK, prob_z_down, op_apply, axisMatrix_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, cons_val_zero, cons_val_one, smul_eq_mul]
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
  calc _ = normSq (-(I * ((12 / 13 * Real.sin (13 / 2 * ε * t / ħ) : ℝ) : ℂ))) := by
        congr 1; push_cast; field_simp; ring
    _ = _ := by rw [normSq_neg, normSq_mul, normSq_I, normSq_ofReal]; ring

/-- `H = ħω diag(3, 1)` from `(1, -i)/√2`: the results `±q` of `Q = q σ₁`, with states
`(1, ±1)/√2`, have probabilities `(1 ± sin 2ωt)/2`. The two amplitudes carry the phases of the
energies `3ħω` and `ħω`. -/
theorem example_three_one (ω t : ℝ) :
    normSq (((√2 / 2 : ℝ) : ℂ) * (((√2 / 2 : ℝ) : ℂ) * exp (((-(3 * ω * t) : ℝ) : ℂ) * I)) +
      ((√2 / 2 : ℝ) : ℂ) * (-I * ((√2 / 2 : ℝ) : ℂ) * exp (((-(ω * t) : ℝ) : ℂ) * I))) =
        (1 + Real.sin (2 * ω * t)) / 2 ∧
    normSq (((√2 / 2 : ℝ) : ℂ) * (((√2 / 2 : ℝ) : ℂ) * exp (((-(3 * ω * t) : ℝ) : ℂ) * I)) -
      ((√2 / 2 : ℝ) : ℂ) * (-I * ((√2 / 2 : ℝ) : ℂ) * exp (((-(ω * t) : ℝ) : ℂ) * I))) =
        (1 - Real.sin (2 * ω * t)) / 2 := by
  have hs : Real.sin (2 * ω * t) = Real.sin (3 * ω * t) * Real.cos (ω * t) -
      Real.cos (3 * ω * t) * Real.sin (ω * t) := by rw [← Real.sin_sub]; congr 1; ring
  have h1 := Real.cos_sq_add_sin_sq (3 * ω * t)
  have h2 := Real.cos_sq_add_sin_sq (ω * t)
  have h := sqrt_two_half_sq
  rw [hs, exp_phase, exp_phase, Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg]
  generalize Real.cos (3 * ω * t) = c₃ at *
  generalize Real.sin (3 * ω * t) = s₃ at *
  generalize Real.cos (ω * t) = c at *
  generalize Real.sin (ω * t) = s at *
  generalize (√2 / 2 : ℝ) = r at *
  have h4 : r ^ 4 = 1 / 4 := by nlinarith
  constructor
  · simp [normSq_apply]
    linear_combination ((c₃ - s) ^ 2 + (s₃ + c) ^ 2) * h4 + h1 / 4 + h2 / 4
  · simp [normSq_apply]
    linear_combination ((c₃ + s) ^ 2 + (s₃ - c) ^ 2) * h4 + h1 / 4 + h2 / 4

/-! ## E. The rotating frame -/

/-- `H(t) = (ħ/2) (ω₀ σ₃ + Ω (σ₁ cos ωt + σ₂ sin ωt))` applied to a state. -/
noncomputable def turningHam (ħ ω₀ Ω ω t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((ħ / 2 : ℝ) : ℂ) • axisMatrix (Ω * Real.cos (ω * t)) (Ω * Real.sin (ω * t)) ω₀

/-- The state seen from the frame turning at `ω` about `z`. -/
noncomputable def toFrame (ω t : ℝ) (ψ : State) : State :=
  ![exp ((ω * t / 2 : ℝ) * I) * ψ 0, exp ((-(ω * t / 2) : ℝ) * I) * ψ 1]

/-- **The rotating frame.** If `iħψ' = H(t)ψ` with the turning field, then the state in the frame
turning with the field obeys the steady equation of `Rabi` with detuning `Δ = ω₀ - ω`. -/
theorem rotating_frame {ħ : ℝ} (hħ : ħ ≠ 0) (ω₀ Ω ω : ℝ) {ψ : ℝ → State}
    (hψ : ∀ t, HasDerivAt ψ ((-(I / ħ)) • (turningHam ħ ω₀ Ω ω t *ᵥ ψ t)) t) (t : ℝ) :
    HasDerivAt (fun t => toFrame ω t (ψ t))
      (gen ħ (Rabi.ham ħ Ω (ω₀ - ω)) (toFrame ω t (ψ t))) t := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have h := hψ t
  rw [turningHam, smul_mulVec, axisMatrix_mulVec, hasDerivAt_pi] at h
  have h0 := h 0
  have h1 := h 1
  simp only [Pi.smul_apply, cons_val_zero, cons_val_one, smul_eq_mul] at h0 h1
  have hp : ∀ a : ℝ, HasDerivAt (fun t : ℝ => exp ((a * t : ℝ) * I))
      (a * I * exp ((a * t : ℝ) * I)) t := fun a => by
    have h2 : HasDerivAt (fun t : ℝ => ((a * t : ℝ) : ℂ) * I) (a * I) t := by
      have : HasDerivAt (fun t : ℝ => a * t) a t := by simpa using (hasDerivAt_id t).const_mul a
      exact this.ofReal_comp.mul_const I
    exact h2.cexp.congr_deriv (by ring)
  have hu := hp (ω / 2)
  have hd := hp (-(ω / 2))
  have eu : ∀ t : ℝ, ω * t / 2 = ω / 2 * t := fun t => by ring
  have ed : ∀ t : ℝ, -(ω / 2 * t) = -(ω / 2) * t := fun t => by ring
  -- `e^{iωt/2} (cos ωt - i sin ωt) = e^{-iωt/2}` and its conjugate
  have k1 : exp ((ω / 2 * t : ℝ) * I) * ((Real.cos (ω * t) : ℂ) - I * (Real.sin (ω * t) : ℂ)) =
      exp ((-(ω / 2) * t : ℝ) * I) := by
    have : (Real.cos (ω * t) : ℂ) - I * (Real.sin (ω * t) : ℂ) = exp ((-(ω * t) : ℝ) * I) := by
      rw [exp_phase, Real.cos_neg, Real.sin_neg]; push_cast; ring
    rw [this, ← exp_add]; congr 1; push_cast; ring
  have k2 : exp ((-(ω / 2) * t : ℝ) * I) * ((Real.cos (ω * t) : ℂ) + I * (Real.sin (ω * t) : ℂ)) =
      exp ((ω / 2 * t : ℝ) * I) := by
    have : (Real.cos (ω * t) : ℂ) + I * (Real.sin (ω * t) : ℂ) = exp ((ω * t : ℝ) * I) := by
      rw [exp_phase]; ring
    rw [this, ← exp_add]; congr 1; push_cast; ring
  rw [hasDerivAt_pi]
  intro i
  have hg : gen ħ (Rabi.ham ħ Ω (ω₀ - ω)) (toFrame ω t (ψ t)) =
      (-(I / (ħ : ℂ))) • Rabi.ham ħ Ω (ω₀ - ω) (toFrame ω t (ψ t)) := rfl
  rw [hg, Rabi.ham_apply]
  fin_cases i
  · simp only [toFrame, Fin.zero_eta, cons_val_zero, cons_val_one, eu, ed, Pi.smul_apply,
      smul_eq_mul]
    refine (hu.mul h0).congr_deriv ?_
    rw [← k1]
    push_cast; field_simp; ring
  · simp only [toFrame, Fin.mk_one, cons_val_zero, cons_val_one, eu, ed, Pi.smul_apply,
      smul_eq_mul]
    refine (hd.mul h1).congr_deriv ?_
    rw [← k2]
    push_cast; field_simp; ring

/-- **Spin flip in a turning field.** From up along `z`, every solution has
`P(down) = Ω²/(Ω² + (ω₀-ω)²) sin²(Wt/2)` with `W = √(Ω² + (ω₀-ω)²)`. -/
theorem flip_probability {ħ ω₀ Ω ω : ℝ} (hħ : ħ ≠ 0) (hW : Ω ^ 2 + (ω₀ - ω) ^ 2 ≠ 0)
    {ψ : ℝ → State}
    (hψ : ∀ t, HasDerivAt ψ ((-(I / ħ)) • (turningHam ħ ω₀ Ω ω t *ᵥ ψ t)) t)
    (h0 : ψ 0 = ![1, 0]) (t : ℝ) :
    normSq (ψ t 1) = Ω ^ 2 / (Ω ^ 2 + (ω₀ - ω) ^ 2) *
      Real.sin (Rabi.rabiFreq Ω (ω₀ - ω) * t / 2) ^ 2 := by
  have hi : toFrame ω 0 (ψ 0) = ![1, 0] := by
    rw [h0]; ext i; fin_cases i <;> simp [toFrame]
  have h := Rabi.rabi hħ hW (rotating_frame hħ ω₀ Ω ω hψ) hi t
  rw [← h]
  simp only [toFrame, cons_val_one, cons_val_fin_one]
  rw [normSq_mul, normSq_eq_norm_sq (exp _), norm_exp_ofReal_mul_I]; ring

/-- On resonance (`ω = ω₀`) the spin flips completely, at `|Ω|t = π`. -/
theorem flip_resonant {ħ ω₀ Ω : ℝ} (hħ : ħ ≠ 0) (hΩ : Ω ≠ 0) {ψ : ℝ → State}
    (hψ : ∀ t, HasDerivAt ψ ((-(I / ħ)) • (turningHam ħ ω₀ Ω ω₀ t *ᵥ ψ t)) t)
    (h0 : ψ 0 = ![1, 0]) (t : ℝ) : normSq (ψ t 1) = Real.sin (|Ω| * t / 2) ^ 2 := by
  have h := flip_probability hħ (by simpa using hΩ) hψ h0 t
  rw [h, sub_self, Rabi.rabiFreq]
  simp [Real.sqrt_sq_eq_abs, hΩ]

end PhyslibQuantumMechanics.SpinPrecession
