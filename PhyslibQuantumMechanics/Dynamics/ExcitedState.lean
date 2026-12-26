/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.BraggLadder
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Where the light potential comes from: an atom with an excited state

## Overview

Light that is far from the resonance of an atom acts on its ground state like a potential. This file derives it. The atom has a ground state and an excited state, each with
its motion, and the light couples them by `W`:

  `i g' = W† e`,  `i e' = -z e + W g`,  `z = D + iΓ/2`,

in the frame that turns with the kinetic energies and the light. `D` is how far the light is above the resonance, as an angular frequency, and `Γ` is the rate at which an
excited atom emits a photon by itself. An atom that emits is counted as lost, so the norm falls. The excited state follows the ground state,
`e ≈ W g/z`, so the ground state alone obeys `i G' = (W†W/z) G`. For one beam of the Rabi frequency `Ω` and no emission this is the light shift `Ω²/4D`, and for two beams the cross terms couple momentum states.

The proof looks at `x = e - W g/z`, which has a source of the order `1/z` only, and at `u = g + W† e/z`, which obeys the equation of `G` up to the order `1/z²`. In both equations
the large terms don't raise the norm. So the errors add up in proportion to the time and don't grow exponentially.

## Key results

* `norm_le_of_source` : a generator that is self-adjoint or has a loss, and a source of at most `ε`, give a growth of at most `εt`.
* `ExcitedAtom.norm_excited_le` : the excited state holds at most the amplitude `(w/|z|)(2 + s)` with `s = (ν + w²/|z|) t`.
* `ExcitedAtom.norm_ground_sub_le` : **the ground state obeys the equation with the light potential `W†W/z`**, up to `(w/|z|)² (1 + s)(2 + s)`.
* `ExcitedAtom.lost_le` : **at most the part `Γt (w/|z|)² (2 + s)²` of the atoms emits.**

Here `w` bounds `W`, and `ν` is the rate at which `W` changes: the shape of the pulse, the Doppler shift, the recoil, and the difference of the frequencies of the beams.

## Hypotheses

One ground state and one excited state, light as a classical field in the rotating-wave approximation, and an atom that starts in its ground state. Spontaneous emission is the rate `Γ`, not derived
from the quantum field, and nothing is said about an atom after it has emitted.
-/

namespace PhyslibQuantumMechanics.Bragg

open Complex Set
open scoped ComplexConjugate InnerProductSpace

section Growth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- If `Re⟨e, e'⟩ ≤ ε‖e‖` along a curve during `[0, T]`, then `‖e(t)‖ ≤ ‖e(0)‖ + εt`. -/
theorem norm_le_of_re_inner_le_on {e e' : ℝ → E} {ε T : ℝ} (hε : 0 ≤ ε) (he : ∀ t ∈ Icc 0 T, HasDerivAt e (e' t) t)
    (h : ∀ t ∈ Icc 0 T, (inner ℂ (e t) (e' t)).re ≤ ε * ‖e t‖) {t : ℝ} (ht : t ∈ Icc 0 T) : ‖e t‖ ≤ ‖e 0‖ + ε * t := by
  refine le_of_forall_pos_le_add fun a ha => ?_
  have hsq : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => ‖e s‖ ^ 2) (2 * (inner ℂ (e s) (e' s)).re) s := fun s hs => by
    have h1 := (he s hs).inner ℂ (he s hs)
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h1
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    · simp only [Complex.reCLM_apply, Complex.add_re]
      rw [← inner_conj_symm (e' s) (e s), Complex.conj_re]; ring
    · simp only [Function.comp_apply, Complex.reCLM_apply]
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) (e r)).symm
  have hpos : ∀ s, 0 < ‖e s‖ ^ 2 + a ^ 2 := fun s => by positivity
  have hf : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => Real.sqrt (‖e s‖ ^ 2 + a ^ 2)) (2 * (inner ℂ (e s) (e' s)).re / (2 * Real.sqrt (‖e s‖ ^ 2 + a ^ 2))) s := fun s hs =>
    ((hsq s hs).add_const _).sqrt (hpos s).ne'
  have hle : ∀ s, ‖e s‖ ≤ Real.sqrt (‖e s‖ ^ 2 + a ^ 2) := fun s => Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg a])
  have key := (convex_Icc 0 T).image_sub_le_mul_sub_of_deriv_le (f := fun s => Real.sqrt (‖e s‖ ^ 2 + a ^ 2)) (C := ε)
    (fun s hs => (hf s hs).continuousAt.continuousWithinAt) (fun s hs => (hf s (interior_subset hs)).differentiableAt.differentiableWithinAt) (fun s hs => by
      have hs0 : 0 < Real.sqrt (‖e s‖ ^ 2 + a ^ 2) := Real.sqrt_pos.mpr (hpos s)
      rw [(hf s (interior_subset hs)).deriv, div_le_iff₀ (by positivity)]
      nlinarith [h s (interior_subset hs), mul_le_mul_of_nonneg_left (hle s) hε]) 0 (left_mem_Icc.2 (ht.1.trans ht.2)) t ht ht.1
  have h0 : Real.sqrt (‖e 0‖ ^ 2 + a ^ 2) ≤ ‖e 0‖ + a := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [norm_nonneg (e 0)]
  have := hle t
  simp only [sub_zero] at key
  linarith

/-- **A self-adjoint generator doesn't change the norm, one with a loss lowers it, and a source of at most `ε` adds at most `εt`.** -/
theorem norm_le_of_source {y s : ℝ → E} {A : ℝ → E →L[ℂ] E} {ε T : ℝ} (hε : 0 ≤ ε) (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (I • A t (y t) + s t) t)
    (hA : ∀ t ∈ Icc 0 T, 0 ≤ (inner ℂ (y t) (A t (y t))).im) (hs : ∀ t ∈ Icc 0 T, ‖s t‖ ≤ ε) {t : ℝ} (ht : t ∈ Icc 0 T) : ‖y t‖ ≤ ‖y 0‖ + ε * t := by
  refine norm_le_of_re_inner_le_on hε hy (fun t ht => ?_) ht
  rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
  refine (add_le_of_nonpos_left (neg_nonpos.2 (hA t ht))).trans ?_
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hs t ht) (norm_nonneg _)

/-- The slope of the square of the norm. -/
lemma hasDerivAt_norm_sq {y : ℝ → E} {y' : E} {t : ℝ} (hy : HasDerivAt y y' t) : HasDerivAt (fun s => ‖y s‖ ^ 2) (2 * (inner ℂ (y t) y').re) t := by
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hy.inner ℂ hy)
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
  · simp only [Complex.reCLM_apply, Complex.add_re]
    rw [← inner_conj_symm y' (y t), Complex.conj_re]; ring
  · simp only [Function.comp_apply, Complex.reCLM_apply]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (y r)).symm

end Growth

variable {Hg He : Type*} [NormedAddCommGroup Hg] [InnerProductSpace ℂ Hg] [CompleteSpace Hg] [NormedAddCommGroup He] [InnerProductSpace ℂ He] [CompleteSpace He]

omit [CompleteSpace Hg] [CompleteSpace He] in
/-- The slope in time of an operator on a moving vector. -/
lemma hasDerivAt_clm_apply {W : ℝ → Hg →L[ℂ] He} {W' : Hg →L[ℂ] He} {v : ℝ → Hg} {v' : Hg} {t : ℝ} (hW : HasDerivAt W W' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => W s (v s)) (W' (v t) + W t v') t :=
  (((ContinuousLinearMap.restrictScalarsL ℂ Hg He ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hW).clm_apply hv :)

/-- The slope in time of the adjoint. -/
lemma hasDerivAt_adjoint {W : ℝ → Hg →L[ℂ] He} {W' : Hg →L[ℂ] He} {t : ℝ} (hW : HasDerivAt W W' t) :
    HasDerivAt (fun s => ContinuousLinearMap.adjoint (W s)) (ContinuousLinearMap.adjoint W') t := by
  let L : (Hg →L[ℂ] He) →L[ℝ] (He →L[ℂ] Hg) := LinearMap.mkContinuous
    { toFun := fun A => ContinuousLinearMap.adjoint A
      map_add' := fun A B => map_add _ A B
      map_smul' := fun c A => by
        have := map_smulₛₗ (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := Hg) (F := He)) (c : ℂ) A
        simpa using this } 1 fun A => by
      rw [one_mul]; exact (LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint A).le
  exact L.hasFDerivAt.comp_hasDerivAt t hW

/-- **An atom with an excited state in the light**, during the time `T`. `g` and `e` are the motion in the ground state and in the excited state, `W` is the coupling and `W'` its slope in time,
`z = D + iΓ/2` has the detuning `D` of the light and the rate `Γ` at which an excited atom emits. An atom that emits is counted as lost. `w` bounds `W`, and `ν` is the rate at which it changes. -/
structure ExcitedAtom (W W' : ℝ → Hg →L[ℂ] He) (z : ℂ) (w ν T : ℝ) (g : ℝ → Hg) (e : ℝ → He) : Prop where
  detuned : z ≠ 0
  decay : 0 ≤ z.im
  w_nonneg : 0 ≤ w
  ν_nonneg : 0 ≤ ν
  ground : ∀ t ∈ Icc 0 T, HasDerivAt g (-(I • ContinuousLinearMap.adjoint (W t) (e t))) t
  excited : ∀ t ∈ Icc 0 T, HasDerivAt e (I • (z • e t - W t (g t))) t
  slope : ∀ t ∈ Icc 0 T, HasDerivAt W (W' t) t
  le : ∀ t ∈ Icc 0 T, ‖W t‖ ≤ w
  slope_le : ∀ t ∈ Icc 0 T, ‖W' t‖ ≤ ν * w
  start : e 0 = 0

namespace ExcitedAtom

variable {W W' : ℝ → Hg →L[ℂ] He} {z : ℂ} {w ν T : ℝ} {g : ℝ → Hg} {e : ℝ → He} (h : ExcitedAtom W W' z w ν T g e)
include h

local notation "adj" => ContinuousLinearMap.adjoint

/-- **Atoms are lost at the rate `Γ = 2 Im z` times the population of the excited state.** -/
lemma hasDerivAt_norm_sq_add {t : ℝ} (ht : t ∈ Icc 0 T) : HasDerivAt (fun s => ‖g s‖ ^ 2 + ‖e s‖ ^ 2) (-(2 * z.im * ‖e t‖ ^ 2)) t := by
  refine ((hasDerivAt_norm_sq (h.ground t ht)).add (hasDerivAt_norm_sq (h.excited t ht))).congr_deriv ?_
  rw [inner_neg_right, inner_smul_right, inner_smul_right, inner_sub_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  have c : (inner ℂ (e t) (W t (g t))).im = -(inner ℂ (W t (g t)) (e t)).im := inner_im_symm (𝕜 := ℂ) _ _
  simp [← Complex.ofReal_pow, c]
  ring

/-- No atom is gained. -/
lemma norm_sq_add_le {t : ℝ} (ht : t ∈ Icc 0 T) : ‖g t‖ ^ 2 + ‖e t‖ ^ 2 ≤ ‖g 0‖ ^ 2 := by
  have k := antitoneOn_of_deriv_nonpos (f := fun s => ‖g s‖ ^ 2 + ‖e s‖ ^ 2) (convex_Icc 0 T) (fun s hs => (h.hasDerivAt_norm_sq_add hs).continuousAt.continuousWithinAt)
    (fun s hs => (h.hasDerivAt_norm_sq_add (interior_subset hs)).differentiableAt.differentiableWithinAt) (fun s hs => by
      rw [(h.hasDerivAt_norm_sq_add (interior_subset hs)).deriv]
      have := h.decay
      exact neg_nonpos.2 (by positivity)) (left_mem_Icc.2 (ht.1.trans ht.2)) ht ht.1
  simpa [h.start] using k

lemma norm_ground_le {t : ℝ} (ht : t ∈ Icc 0 T) : ‖g t‖ ≤ ‖g 0‖ := by
  have := h.norm_sq_add_le ht
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖e t‖]) (norm_nonneg _)

/-- **The excited state holds little.** -/
theorem norm_excited_le {t : ℝ} (ht : t ∈ Icc 0 T) : ‖e t‖ ≤ w / ‖z‖ * (2 + (ν + w ^ 2 / ‖z‖) * t) * ‖g 0‖ := by
  have D0 : 0 < ‖z‖ := norm_pos_iff.2 h.detuned
  have w0 := h.w_nonneg
  have ν0 := h.ν_nonneg
  have Dc : z ≠ 0 := h.detuned
  have nD : ‖z⁻¹‖ = ‖z‖⁻¹ := norm_inv z
  rcases le_or_gt ‖z‖ w with big | small
  · have e1 : ‖e t‖ ≤ ‖g 0‖ := by
      have := h.norm_sq_add_le ht
      exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖g t‖]) (norm_nonneg _)
    have q : 1 ≤ w / ‖z‖ := (one_le_div D0).2 big
    have q2 : 0 ≤ (ν + w ^ 2 / ‖z‖) * t := by have := ht.1; positivity
    exact e1.trans (le_mul_of_one_le_left (norm_nonneg _) (by nlinarith))
  have wg : ∀ s ∈ Icc 0 T, ‖z⁻¹ • W s (g s)‖ ≤ w / ‖z‖ * ‖g 0‖ := fun s hs => by
    rw [norm_smul, nD]
    calc _ ≤ ‖z‖⁻¹ * (w * ‖g 0‖) := by
          gcongr
          exact ((W s).le_opNorm _).trans (mul_le_mul (h.le s hs) (h.norm_ground_le hs) (norm_nonneg _) w0)
      _ = _ := by rw [div_eq_mul_inv]; ring
  obtain ⟨x, hx⟩ : ∃ x : ℝ → He, x = fun s => e s - z⁻¹ • W s (g s) := ⟨_, rfl⟩
  have dx : ∀ s ∈ Icc 0 T, HasDerivAt x (I • (z • ContinuousLinearMap.id ℂ He + z⁻¹ • (W s ∘L adj (W s))) (x s) +
      ((I * z⁻¹ ^ 2) • W s (adj (W s) (W s (g s))) - z⁻¹ • W' s (g s))) s := fun s hs => by
    have k := (h.excited s hs).sub ((hasDerivAt_clm_apply (h.slope s hs) (h.ground s hs)).const_smul (z⁻¹))
    rw [hx]
    refine k.congr_deriv ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, map_sub, map_smul, map_neg, smul_sub, smul_add, smul_neg,
      smul_smul]
    match_scalars <;> field_simp
    ring
  have b := norm_le_of_source (ε := (w ^ 3 / ‖z‖ ^ 2 + ν * w / ‖z‖) * ‖g 0‖) (by positivity) dx (fun s hs => ?_) (fun s hs => ?_) ht
  · have x0 : ‖x 0‖ ≤ w / ‖z‖ * ‖g 0‖ := by
      rw [hx]; simp only [h.start, zero_sub, norm_neg]
      exact wg 0 ⟨le_rfl, ht.1.trans ht.2⟩
    have e1 : e t = x t + z⁻¹ • W t (g t) := by rw [hx]; simp
    rw [e1]
    refine (norm_add_le _ _).trans ((add_le_add (b.trans (add_le_add x0 le_rfl)) (wg t ht)).trans (le_of_eq ?_))
    field_simp
    ring
  · have r : inner ℂ (x s) ((z • ContinuousLinearMap.id ℂ He + z⁻¹ • (W s ∘L adj (W s))) (x s)) = z * ((‖x s‖ ^ 2 : ℝ) : ℂ) + z⁻¹ * ((‖adj (W s) (x s)‖ ^ 2 : ℝ) : ℂ) := by
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
      rw [inner_add_right, inner_smul_right, inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    rw [r, Complex.add_im, Complex.im_mul_ofReal, Complex.im_mul_ofReal, Complex.inv_im, Complex.normSq_eq_norm_sq]
    have n1 : ‖adj (W s) (x s)‖ ≤ ‖z‖ * ‖x s‖ := by
      refine ((adj (W s)).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [LinearIsometryEquiv.norm_map]; exact (h.le s hs).trans small.le
    have n2 : ‖adj (W s) (x s)‖ ^ 2 / ‖z‖ ^ 2 ≤ ‖x s‖ ^ 2 := by
      rw [div_le_iff₀ (by positivity), ← mul_pow, mul_comm (‖x s‖)]
      exact pow_le_pow_left₀ (norm_nonneg _) n1 2
    have n3 := mul_nonneg h.decay (sub_nonneg.2 n2)
    refine n3.trans (le_of_eq ?_)
    ring
  · refine (norm_sub_le _ _).trans ?_
    have g1 := h.norm_ground_le hs
    have a1 : ‖(I * z⁻¹ ^ 2) • W s (adj (W s) (W s (g s)))‖ ≤ w ^ 3 / ‖z‖ ^ 2 * ‖g 0‖ := by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, norm_pow, nD]
      have q : ‖W s (adj (W s) (W s (g s)))‖ ≤ w * (w * (w * ‖g 0‖)) := by
        refine ((W s).le_opNorm _).trans (mul_le_mul (h.le s hs) (((adj (W s)).le_opNorm _).trans (mul_le_mul ?_ (((W s).le_opNorm _).trans (mul_le_mul (h.le s hs) g1 (norm_nonneg _) w0)) (norm_nonneg _) w0))
          (norm_nonneg _) w0)
        rw [LinearIsometryEquiv.norm_map]; exact h.le s hs
      calc _ ≤ ‖z‖⁻¹ ^ 2 * (w * (w * (w * ‖g 0‖))) := by gcongr
        _ = _ := by rw [div_eq_mul_inv, inv_pow]; ring
    have a2 : ‖z⁻¹ • W' s (g s)‖ ≤ ν * w / ‖z‖ * ‖g 0‖ := by
      rw [norm_smul, nD]
      calc _ ≤ ‖z‖⁻¹ * (ν * w * ‖g 0‖) := by
            gcongr
            exact ((W' s).le_opNorm _).trans (mul_le_mul (h.slope_le s hs) g1 (norm_nonneg _) (by positivity))
        _ = _ := by rw [div_eq_mul_inv]; ring
    exact (add_le_add a1 a2).trans (le_of_eq (by ring))

/-- The light potential, for a `G` that solves the equation up to a small source `r`. -/
theorem norm_ground_sub_le_of_source {G r : ℝ → Hg} {ρ : ℝ} (hG : ∀ t ∈ Icc 0 T, HasDerivAt G (-(I • z⁻¹ • adj (W t) (W t (G t))) - r t) t) (hr : ∀ t ∈ Icc 0 T, ‖r t‖ ≤ ρ) (h0 : G 0 = g 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖g t - G t‖ ≤ (w / ‖z‖) ^ 2 * ((1 + (ν + w ^ 2 / ‖z‖) * t) * (2 + (ν + w ^ 2 / ‖z‖) * t)) * ‖g 0‖ + ρ * t := by
  have D0 : 0 < ‖z‖ := norm_pos_iff.2 h.detuned
  have w0 := h.w_nonneg
  have ν0 := h.ν_nonneg
  have Dc : z ≠ 0 := h.detuned
  have nD : ‖z⁻¹‖ = ‖z‖⁻¹ := norm_inv z
  obtain ⟨m, hm⟩ : ∃ m, m = w / ‖z‖ * (2 + (ν + w ^ 2 / ‖z‖) * t) * ‖g 0‖ := ⟨_, rfl⟩
  have m0 : 0 ≤ m := by have := ht.1; rw [hm]; positivity
  have r0 : 0 ≤ ρ := (norm_nonneg _).trans (hr t ht)
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have em : ∀ s ∈ Icc 0 t, ‖e s‖ ≤ m := fun s hs => (h.norm_excited_le (sub hs)).trans (by rw [hm]; gcongr; exact hs.2)
  have na : ∀ s ∈ Icc 0 T, ‖adj (W s)‖ ≤ w := fun s hs => by rw [LinearIsometryEquiv.norm_map]; exact h.le s hs
  obtain ⟨y, hy⟩ : ∃ y : ℝ → Hg, y = fun s => g s + z⁻¹ • adj (W s) (e s) - G s := ⟨_, rfl⟩
  have dy : ∀ s ∈ Icc 0 t, HasDerivAt y (I • (-(z⁻¹ • (adj (W s) ∘L W s))) (y s) + ((I * z⁻¹ ^ 2) • adj (W s) (W s (adj (W s) (e s))) + z⁻¹ • adj (W' s) (e s) + r s)) s := fun s hs => by
    have hs := sub hs
    have k := ((h.ground s hs).add ((hasDerivAt_clm_apply (hasDerivAt_adjoint (h.slope s hs)) (h.excited s hs)).const_smul (z⁻¹))).sub (hG s hs)
    rw [hy]
    refine k.congr_deriv ?_
    simp only [neg_apply, smul_apply, ContinuousLinearMap.comp_apply, map_sub, map_add, map_smul, smul_sub, smul_add, smul_neg, smul_smul]
    have e1 : z⁻¹ * (I * z) = I := by field_simp
    rw [e1]
    module
  have b := norm_le_of_source (ε := (w ^ 3 / ‖z‖ ^ 2 + ν * w / ‖z‖) * m + ρ) (by positivity) dy (fun s hs => ?_) (fun s hs => ?_) (right_mem_Icc.2 ht.1)
  · have y0 : y 0 = 0 := by rw [hy]; simp [h.start, h0]
    rw [y0, norm_zero, zero_add] at b
    have e1 : g t - G t = y t - z⁻¹ • adj (W t) (e t) := by rw [hy]; simp only; abel
    have a1 : ‖z⁻¹ • adj (W t) (e t)‖ ≤ w / ‖z‖ * m := by
      rw [norm_smul, nD]
      calc _ ≤ ‖z‖⁻¹ * (w * m) := by
            gcongr
            exact ((adj (W t)).le_opNorm _).trans (mul_le_mul (na t ht) (em t (right_mem_Icc.2 ht.1)) (norm_nonneg _) w0)
        _ = _ := by rw [div_eq_mul_inv]; ring
    rw [e1]
    refine (norm_sub_le _ _).trans ((add_le_add b a1).trans (le_of_eq ?_))
    rw [hm]
    field_simp
    ring
  · have q : inner ℂ (y s) ((-(z⁻¹ • (adj (W s) ∘L W s))) (y s)) = -(z⁻¹ * ((‖W s (y s)‖ ^ 2 : ℝ) : ℂ)) := by
      simp only [neg_apply, smul_apply, ContinuousLinearMap.comp_apply]
      rw [inner_neg_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    rw [q, Complex.neg_im, Complex.im_mul_ofReal, Complex.inv_im, neg_div, neg_mul, neg_neg]
    have := h.decay
    have := Complex.normSq_nonneg z
    positivity
  · have e1 := em s hs
    have hs := sub hs
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) (hr s hs))
    have a1 : ‖(I * z⁻¹ ^ 2) • adj (W s) (W s (adj (W s) (e s)))‖ ≤ w ^ 3 / ‖z‖ ^ 2 * m := by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, norm_pow, nD]
      have q : ‖adj (W s) (W s (adj (W s) (e s)))‖ ≤ w * (w * (w * m)) :=
        ((adj (W s)).le_opNorm _).trans (mul_le_mul (na s hs) (((W s).le_opNorm _).trans (mul_le_mul (h.le s hs) (((adj (W s)).le_opNorm _).trans
          (mul_le_mul (na s hs) e1 (norm_nonneg _) w0)) (norm_nonneg _) w0)) (norm_nonneg _) w0)
      calc _ ≤ ‖z‖⁻¹ ^ 2 * (w * (w * (w * m))) := by gcongr
        _ = _ := by rw [div_eq_mul_inv, inv_pow]; ring
    have a2 : ‖z⁻¹ • adj (W' s) (e s)‖ ≤ ν * w / ‖z‖ * m := by
      rw [norm_smul, nD]
      calc _ ≤ ‖z‖⁻¹ * (ν * w * m) := by
            gcongr
            refine ((adj (W' s)).le_opNorm _).trans (mul_le_mul ?_ e1 (norm_nonneg _) (by positivity))
            rw [LinearIsometryEquiv.norm_map]; exact h.slope_le s hs
        _ = _ := by rw [div_eq_mul_inv]; ring
    exact (add_le_add a1 a2).trans (le_of_eq (by ring))

/-- **The light potential.** The ground state of the atom stays close to the solution `G` of the equation with the potential `W†W/z`. Its imaginary part is the loss by spontaneous emission. -/
theorem norm_ground_sub_le {G : ℝ → Hg} (hG : ∀ t ∈ Icc 0 T, HasDerivAt G (-(I • z⁻¹ • adj (W t) (W t (G t)))) t) (h0 : G 0 = g 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖g t - G t‖ ≤ (w / ‖z‖) ^ 2 * ((1 + (ν + w ^ 2 / ‖z‖) * t) * (2 + (ν + w ^ 2 / ‖z‖) * t)) * ‖g 0‖ := by
  have k := h.norm_ground_sub_le_of_source (r := fun _ => 0) (ρ := 0) (fun s hs => by simpa using hG s hs) (fun _ _ => by simp) h0 ht
  simpa using k

/-- **Few atoms emit.** The part of the atoms that is lost by the time `t` is at most `Γt` times the largest population of the excited state. -/
theorem lost_le {t : ℝ} (ht : t ∈ Icc 0 T) : ‖g 0‖ ^ 2 - (‖g t‖ ^ 2 + ‖e t‖ ^ 2) ≤ 2 * z.im * t * (w / ‖z‖ * (2 + (ν + w ^ 2 / ‖z‖) * t)) ^ 2 * ‖g 0‖ ^ 2 := by
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have z0 := h.decay
  have w0 := h.w_nonneg
  have ν0 := h.ν_nonneg
  have k := (convex_Icc 0 t).mul_sub_le_image_sub_of_le_deriv (f := fun s => ‖g s‖ ^ 2 + ‖e s‖ ^ 2) (C := -(2 * z.im * (w / ‖z‖ * (2 + (ν + w ^ 2 / ‖z‖) * t) * ‖g 0‖) ^ 2))
    (fun s hs => (h.hasDerivAt_norm_sq_add (sub hs)).continuousAt.continuousWithinAt) (fun s hs => (h.hasDerivAt_norm_sq_add (sub (interior_subset hs))).differentiableAt.differentiableWithinAt) (fun s hs => by
      have hs := interior_subset hs
      rw [(h.hasDerivAt_norm_sq_add (sub hs)).deriv]
      have b := h.norm_excited_le (sub hs)
      have b' : ‖e s‖ ≤ w / ‖z‖ * (2 + (ν + w ^ 2 / ‖z‖) * t) * ‖g 0‖ := b.trans (by gcongr; exact hs.2)
      gcongr) 0 (left_mem_Icc.2 ht.1) t (right_mem_Icc.2 ht.1) ht.1
  simp only [h.start, norm_zero, sub_zero] at k
  nlinarith [k]

end ExcitedAtom

end PhyslibQuantumMechanics.Bragg
