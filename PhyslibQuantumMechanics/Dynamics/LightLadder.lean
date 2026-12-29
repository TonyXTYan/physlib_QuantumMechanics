/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.ExcitedState
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# A Bragg pulse from the light, the excited state and every momentum of the atom

## Overview

`BraggLadder` has every momentum state of an atom in a light potential, and `TwoBeams` has the excited state, but only the two resonant momenta. Here both are together. Two laser beams with the wave numbers
`k₁`, `k₂` take the ground state with the momentum `p + nħ(k₁ - k₂)` to two excited states, and each of these back to two ground states. So the atom moves on a ladder without an end:

  `i gₙ' = ωₙ gₙ + (Ω₂/2) e^{-iφ₂} eₙ + (Ω₁/2) e^{-iφ₁} eₙ₊₁`,
  `i eₘ' = (κₘ - D - iΓ/2) eₘ + (Ω₂/2) e^{iφ₂} gₘ + (Ω₁/2) e^{iφ₁} gₘ₋₁`.

`gₙ` is the ground state with the momentum `p + nħ(k₁ - k₂)`, and `eₘ` the excited state with the momentum `p + mħ(k₁ - k₂) + ħk₂`. The amplitudes are in the frame that turns with the light, so the energies are
`ħωₙ = Eₙ - nħ(ω₁ - ω₂) - ħμ` and `ħ(κₘ - D) = Fₘ - mħ(ω₁ - ω₂) - ħω₂ - ħμ`, with the kinetic energies `Eₙ`, the energies `Fₘ` of the excited states and one free constant `μ`. `D` is the detuning of the light from the
resonance, `κₘ` holds the Doppler shifts and the recoil, and `Γ` is the rate of the spontaneous emission. An atom that emits is counted as lost.

The proof puts the state of the simple pulse into these equations, with the first corrections: the neighbours on the ladder and the excited state that follows the ground state. This state has only a few momenta. So the
energies of the far states of the ladder, which have no bound, never enter the error.

## Key results

* `LadderAtom` : the equations of motion.
* `LadderAtom.norm_sub_pulse_le` : **after the time `t` the whole atom is in the state of the pulse with `Ω = Ω₁Ω₂/2D`**, up to

    `(|Ω|/δ)(1 + t√(3Ω² + Δ²)/4) + (w/|D|)(1 + |Ω|/2δ)(2 + t(√(Ω² + Δ²)/2 + ν + Γ/2))`

  times the size of the start. `δ` is the distance to the neighbours on the ladder, `w = (|Ω₁| + |Ω₂|)/2`, and `ν` bounds five of the numbers `κₘ`.
* `LadderAtom.elsewhere_le` : the atoms in the excited state and in all other momentum states are at most the square of this.

The second term is `O(1/√|D|)` for `w = O(√|D|)`, bounded `t, Δ, ν, Γ` and `δ` bounded away from zero.
Fixing `Ω` alone allows one beam to grow like `D`. The first term need not fall with optical detuning.
The separate two-momentum model in `TwoBeams` gives a ground-state bound of order `1/|D|` under the same scaling.

## Hypotheses

Classical light in the rotating-wave approximation, plane waves of constant strength, the emission as a rate, one momentum `p` at the start (each is treated separately), and a start in the two resonant ground states. The theorems are about every
solution of the equations with square-summable amplitudes. `LightLadderExistence` constructs such a solution with
a norm derivative and proves uniqueness on the pulse interval. The approximation requires `D ≠ 0`,
`Ω² + Δ² ≠ 0` and a common shift `S = (Ω₁² + Ω₂²)/(4D)` such that the ground frequencies plus `S`
are `Δ/2` and `-Δ/2` on the resonant rungs and have magnitude at least `δ > 0` on their neighbours.
-/

namespace PhyslibQuantumMechanics.Bragg

open Complex Set Matrix PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Rabi
open scoped ComplexConjugate InnerProductSpace

/-! ## A. Steps on the ladder -/

/-- A step of `k` rungs up the ladder. -/
noncomputable def step (k : ℤ) : Ladder →L[ℂ] Ladder :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => x (n - k), memℓp_gen (by simpa [Function.comp_def] using (Equiv.subRight k).summable_iff.mpr (summable_norm_sq x))⟩
      map_add' := fun x y => by ext n; rfl
      map_smul' := fun c x => by ext n; rfl } 1 fun x => by
    rw [one_mul]
    refine le_of_sq_le_sq (le_of_eq ?_) (norm_nonneg _)
    refine (hasSum_norm_sq _).unique ?_
    exact (Equiv.subRight k).hasSum_iff.mpr (hasSum_norm_sq x)

@[simp] lemma step_apply (k : ℤ) (x : Ladder) (n : ℤ) : step k x n = x (n - k) := rfl

lemma norm_step_le (k : ℤ) : ‖step k‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The way back is the adjoint. -/
lemma adjoint_step (k : ℤ) : ContinuousLinearMap.adjoint (step k) = step (-k) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  have h1 : HasSum (fun n : ℤ => (inner ℂ (step (-k) x n) (y n) : ℂ)) (inner ℂ (step (-k) x) y) := lp.hasSum_inner _ _
  have h2 := (Equiv.subRight k).hasSum_iff.mpr h1
  refine h2.unique ?_
  have h3 : HasSum (fun n : ℤ => (inner ℂ (x n) (step k y n) : ℂ)) (inner ℂ x (step k y)) := lp.hasSum_inner _ _
  refine h3.congr_fun ?_
  intro n
  simp

/-- **The coupling by two beams on the ladder.** The first beam takes the ground state `m - 1` and the second beam the ground state `m` to the excited state `m`. -/
noncomputable def lightStep (Ω₁ Ω₂ φ₁ φ₂ : ℝ) : Ladder →L[ℂ] Ladder :=
  (((Ω₁ / 2 : ℝ) : ℂ) * ph φ₁) • step 1 + (((Ω₂ / 2 : ℝ) : ℂ) * ph φ₂) • ContinuousLinearMap.id ℂ Ladder

section Coupling

variable (Ω₁ Ω₂ φ₁ φ₂ : ℝ)

lemma lightStep_apply (x : Ladder) (n : ℤ) : lightStep Ω₁ Ω₂ φ₁ φ₂ x n = ((Ω₁ / 2 : ℝ) : ℂ) * ph φ₁ * x (n - 1) + ((Ω₂ / 2 : ℝ) : ℂ) * ph φ₂ * x n := rfl

lemma adjoint_lightStep : ContinuousLinearMap.adjoint (lightStep Ω₁ Ω₂ φ₁ φ₂) = (((Ω₁ / 2 : ℝ) : ℂ) * ph (-φ₁)) • step (-1) + (((Ω₂ / 2 : ℝ) : ℂ) * ph (-φ₂)) • ContinuousLinearMap.id ℂ Ladder := by
  rw [lightStep, map_add, map_smulₛₗ, map_smulₛₗ, adjoint_step, ContinuousLinearMap.adjoint_id]
  simp only [map_mul, Complex.conj_ofReal, conj_ph]

lemma adjoint_lightStep_apply (x : Ladder) (n : ℤ) :
    ContinuousLinearMap.adjoint (lightStep Ω₁ Ω₂ φ₁ φ₂) x n = ((Ω₁ / 2 : ℝ) : ℂ) * ph (-φ₁) * x (n + 1) + ((Ω₂ / 2 : ℝ) : ℂ) * ph (-φ₂) * x n := by
  rw [adjoint_lightStep]
  have : n - -1 = n + 1 := by ring
  change _ * x (n - -1) + _ = _
  rw [this]; rfl

lemma norm_lightStep_le : ‖lightStep Ω₁ Ω₂ φ₁ φ₂‖ ≤ (|Ω₁| + |Ω₂|) / 2 := by
  have n : ∀ Ω φ : ℝ, ‖((Ω / 2 : ℝ) : ℂ) * ph φ‖ = |Ω| / 2 := fun Ω φ => by
    rw [norm_mul, norm_ph, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, n, n]
  have a := norm_step_le 1
  have b := ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := Ladder)
  calc _ ≤ |Ω₁| / 2 * 1 + |Ω₂| / 2 * 1 := by gcongr
    _ = _ := by ring

/-- **What the two beams leave for the ground state**: one shift for every momentum, and the ladder of `BraggLadder`. -/
lemma adjoint_lightStep_lightStep (x : Ladder) (n : ℤ) : ContinuousLinearMap.adjoint (lightStep Ω₁ Ω₂ φ₁ φ₂) (lightStep Ω₁ Ω₂ φ₁ φ₂ x) n =
    (((Ω₁ ^ 2 + Ω₂ ^ 2) / 4 : ℝ) : ℂ) * x n + ((Ω₁ * Ω₂ / 4 : ℝ) : ℂ) * ph (φ₁ - φ₂) * x (n - 1) + ((Ω₁ * Ω₂ / 4 : ℝ) : ℂ) * ph (-(φ₁ - φ₂)) * x (n + 1) := by
  rw [adjoint_lightStep_apply, lightStep_apply, lightStep_apply, add_sub_cancel_right]
  have e1 : ph (φ₁ - φ₂) = ph (-φ₂) * ph φ₁ := by rw [← ph_add]; congr 1; ring
  have e2 : ph (-(φ₁ - φ₂)) = ph (-φ₁) * ph φ₂ := by rw [← ph_add]; congr 1; ring
  rw [e1, e2]
  push_cast
  linear_combination ((Ω₁ : ℂ) ^ 2 / 4 * x n) * ph_neg_mul φ₁ + ((Ω₂ : ℂ) ^ 2 / 4 * x n) * ph_neg_mul φ₂

end Coupling

/-! ## B. The atom -/

/-- **The equations of motion of an atom with an excited state and every momentum in the light of two beams**, during the time `T`. `g` holds the amplitudes of the ground state and `e` those of the excited state. -/
structure LadderAtom (ω κ : ℤ → ℝ) (D Γ Ω₁ Ω₂ φ₁ φ₂ T : ℝ) (g g' e e' : ℝ → Ladder) : Prop where
  ground : ∀ t ∈ Icc 0 T, HasDerivAt g (g' t) t
  excited : ∀ t ∈ Icc 0 T, HasDerivAt e (e' t) t
  ground_eq : ∀ t ∈ Icc 0 T, ∀ n : ℤ, I * g' t n = ω n * g t n + (((Ω₁ / 2 : ℝ) : ℂ) * ph (-φ₁) * e t (n + 1) + ((Ω₂ / 2 : ℝ) : ℂ) * ph (-φ₂) * e t n)
  excited_eq : ∀ t ∈ Icc 0 T, ∀ m : ℤ, I * e' t m = (κ m - D - Γ / 2 * I) * e t m + (((Ω₁ / 2 : ℝ) : ℂ) * ph φ₁ * g t (m - 1) + ((Ω₂ / 2 : ℝ) : ℂ) * ph φ₂ * g t m)
  decay : 0 ≤ Γ

/-- The ground state and the excited state together. -/
abbrev WholeAtom := WithLp 2 (Ladder × Ladder)

/-- Energies on the ladder are real, and a loss has one sign. -/
lemma im_inner_diag_le {x y : Ladder} {c : ℤ → ℂ} (h : ∀ n, y n = c n * x n) (hc : ∀ n, (c n).im ≤ 0) : (inner ℂ x y).im ≤ 0 := by
  have k : HasSum (fun n => (inner ℂ (x n) (y n)).im) (inner ℂ x y).im := Complex.imCLM.hasSum (lp.hasSum_inner x y)
  refine k.nonpos fun n => ?_
  have e : inner ℂ (x n) (y n) = c n * ((‖x n‖ ^ 2 : ℝ) : ℂ) := by
    rw [h n, RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [e, Complex.im_mul_ofReal]
  exact mul_nonpos_of_nonpos_of_nonneg (hc n) (sq_nonneg _)

/-- The two parts of the atom move together. -/
lemma hasDerivAt_whole {x y : ℝ → Ladder} {x' y' : Ladder} {t : ℝ} (dx : HasDerivAt x x' t) (dy : HasDerivAt y y' t) :
    HasDerivAt (fun t => (WithLp.toLp 2 (x t, y t) : WholeAtom)) (WithLp.toLp 2 (x', y')) t :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ Ladder Ladder).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (dx.prodMk dy) :)

lemma whole_inner (x y r s : Ladder) : inner ℂ (WithLp.toLp 2 (x, y) : WholeAtom) (WithLp.toLp 2 (r, s) : WholeAtom) = inner ℂ x r + inner ℂ y s := rfl

lemma norm_whole_le (x y : Ladder) : ‖(WithLp.toLp 2 (x, y) : WholeAtom)‖ ≤ ‖x‖ + ‖y‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ _
  nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg y)]

lemma norm_whole_sq (x y : Ladder) : ‖(WithLp.toLp 2 (x, y) : WholeAtom)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _

/-- The energies and the coupling don't raise the norm. -/
lemma re_whole_le {ω : ℤ → ℝ} {c : ℤ → ℂ} (hc : ∀ n, (c n).im ≤ 0) (W : Ladder →L[ℂ] Ladder) {x y x' y' r s : Ladder} {ε : ℝ}
    (ex : ∀ n : ℤ, I * x' n = ω n * x n + ContinuousLinearMap.adjoint W y n + r n) (ey : ∀ n : ℤ, I * y' n = c n * y n + W x n + s n)
    (hr : ‖(WithLp.toLp 2 (r, s) : WholeAtom)‖ ≤ ε) :
    (inner ℂ (WithLp.toLp 2 (x, y) : WholeAtom) (WithLp.toLp 2 (x', y') : WholeAtom)).re ≤ ε * ‖(WithLp.toLp 2 (x, y) : WholeAtom)‖ := by
  have b : (inner ℂ x r + inner ℂ y s : ℂ).im ≤ ε * ‖(WithLp.toLp 2 (x, y) : WholeAtom)‖ := by
    rw [← whole_inner, mul_comm]
    exact (Complex.im_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _)))
  rw [whole_inner]
  generalize ε * ‖(WithLp.toLp 2 (x, y) : WholeAtom)‖ = M at b ⊢
  obtain ⟨a, ha⟩ : ∃ a, a = ContinuousLinearMap.adjoint W y := ⟨_, rfl⟩
  have c0 : (inner ℂ x a : ℂ).im + (inner ℂ y (W x) : ℂ).im = 0 := by
    rw [ha, ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm y, Complex.conj_im]; ring
  rw [← ha] at ex
  generalize W x = d at ey c0
  obtain ⟨u, hu⟩ : ∃ u : Ladder, u = I • x' - a - r := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Ladder, v = I • y' - d - s := ⟨_, rfl⟩
  have hu' : ∀ n, u n = (ω n : ℂ) * x n := fun n => by
    have k := ex n
    simp only [hu, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination k
  have hv' : ∀ n, v n = c n * y n := fun n => by
    have k := ey n
    simp only [hv, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination k
  have iu := im_inner_diag_le hu' fun n => by simp
  have iv := im_inner_diag_le hv' hc
  have e1 : x' = (-I) • (u + a + r) := by
    have k : I • x' - a - r + a + r = I • x' := by abel
    rw [hu, k, smul_smul]; simp
  have e2 : y' = (-I) • (v + d + s) := by
    have k : I • y' - d - s + d + s = I • y' := by abel
    rw [hv, k, smul_smul]; simp
  rw [e1, e2, inner_smul_right, inner_smul_right, inner_add_right, inner_add_right, inner_add_right, inner_add_right]
  simp only [Complex.add_im, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at b ⊢
  linarith

/-! ## C. The state of the pulse in these equations -/

/-- The size of what stays of the ground state of the pulse, its neighbours on the ladder included. -/
lemma norm_embed_add_chi_le {ω : ℤ → ℝ} {Ω δ : ℝ} (φ : ℝ) (hδ : 0 < δ) (hm : δ ≤ |ω (-1)|) (h2 : δ ≤ |ω 2|) (a : State) :
    ‖embed a + chi ω Ω φ a‖ ≤ (1 + |Ω| / (2 * δ)) * ‖embed a‖ :=
  (norm_add_le _ _).trans ((add_le_add le_rfl (norm_chi_le φ hδ hm h2 a)).trans (le_of_eq (by ring)))

/-- Only five excited states are next to the four ground states. -/
lemma lightStep_support {Ω₁ Ω₂ φ₁ φ₂ : ℝ} {ω : ℤ → ℝ} {Ω φ : ℝ} (a : State) {m : ℤ} (h : m ∉ ({-1, 0, 1, 2, 3} : Finset ℤ)) :
    lightStep Ω₁ Ω₂ φ₁ φ₂ (embed a + chi ω Ω φ a) m = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  obtain ⟨n0, n1, n2, n3, n4⟩ := h
  have a1 : ¬ m - 1 = 0 := by omega
  have a2 : ¬ m - 1 = 1 := by omega
  have a3 : ¬ m - 1 = -1 := by omega
  have a4 : ¬ m - 1 = 2 := by omega
  rw [lightStep_apply]
  simp [embed_apply, chi_apply, a1, a2, a3, a4, n0, n1, n2, n3]

/-- The five numbers `κₘ` acting on the excited state. -/
noncomputable def shifts (c : ℤ → ℂ) (x : Ladder) : Ladder := ∑ m ∈ ({-1, 0, 1, 2, 3} : Finset ℤ), lp.single 2 m (c m * x m)

lemma shifts_apply (c : ℤ → ℂ) {x : Ladder} (hx : ∀ m ∉ ({-1, 0, 1, 2, 3} : Finset ℤ), x m = 0) (n : ℤ) : shifts c x n = c n * x n := by
  rw [shifts, lp.coeFn_sum, Finset.sum_apply]
  simp only [single_apply']
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [hx n h, mul_zero]

lemma norm_shifts_le {c : ℤ → ℂ} {b : ℝ} (hb : 0 ≤ b) (hc : ∀ m ∈ ({-1, 0, 1, 2, 3} : Finset ℤ), ‖c m‖ ≤ b) {x : Ladder} (hx : ∀ m ∉ ({-1, 0, 1, 2, 3} : Finset ℤ), x m = 0) :
    ‖shifts c x‖ ≤ b * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_sq_of_support _ fun m h => by rw [shifts_apply c hx, hx m h, mul_zero], norm_sq_of_support _ hx, Finset.mul_sum]
  refine Finset.sum_le_sum fun m h => ?_
  rw [shifts_apply c hx, norm_mul, mul_pow]
  have := hc m h
  gcongr

/-! ## D. The pulse -/

namespace LadderAtom

variable {ω κ : ℤ → ℝ} {D Γ Ω₁ Ω₂ φ₁ φ₂ T : ℝ} {g g' e e' : ℝ → Ladder}

/-- **A Bragg pulse from the light, the excited state and every momentum of the atom.** `a` is the start in the two resonant ground states, and `q` is what the pulse with the coupling `Ω = Ω₁Ω₂/2D`, the phase `φ₁ - φ₂` and the
detuning `Δ` makes of it. After adding the common light shift `S = (Ω₁² + Ω₂²)/4D`, the two frequencies must be
`±Δ/2` and the neighbouring frequencies must have magnitude at least `δ > 0`. -/
theorem norm_sub_pulse_le (h : LadderAtom ω κ D Γ Ω₁ Ω₂ φ₁ φ₂ T g g' e e') {Ω Δ S δ ν w : ℝ} (hD : D ≠ 0) (hΩ : Ω = Ω₁ * Ω₂ / (2 * D)) (hS : S = (Ω₁ ^ 2 + Ω₂ ^ 2) / (4 * D)) (hw : w = (|Ω₁| + |Ω₂|) / 2)
    (hW : Ω ^ 2 + Δ ^ 2 ≠ 0) (hδ : 0 < δ) (h0 : ω 0 + S = Δ / 2) (h1 : ω 1 + S = -(Δ / 2)) (hm : δ ≤ |ω (-1) + S|) (h2 : δ ≤ |ω 2 + S|) (hκ : ∀ m ∈ ({-1, 0, 1, 2, 3} : Finset ℤ), |κ m| ≤ ν)
    {a q : State} (g0 : g 0 = embed a) (e0 : e 0 = 0) {t : ℝ} (ht : t ∈ Icc 0 T) (hq : q = pulse Ω Δ (φ₁ - φ₂) t *ᵥ a) :
    ‖(WithLp.toLp 2 (g t - embed q, e t) : WholeAtom)‖ ≤ (|Ω| / δ * (1 + t * Real.sqrt (3 * Ω ^ 2 + Δ ^ 2) / 4) +
      w / |D| * (1 + |Ω| / (2 * δ)) * (2 + t * (Real.sqrt (Ω ^ 2 + Δ ^ 2) / 2 + ν + Γ / 2))) * ‖embed a‖ := by
  have Dc : (D : ℂ) ≠ 0 := by exact_mod_cast hD
  have D0 : 0 < |D| := abs_pos.2 hD
  have w0 : 0 ≤ w := by rw [hw]; positivity
  have ν0 : 0 ≤ ν := (abs_nonneg _).trans (hκ 0 (by decide))
  have Γ0 := h.decay
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℤ → ℝ, ζ = fun n => ω n + S := ⟨_, rfl⟩
  have z0 : ζ 0 = Δ / 2 := by rw [hζ]; exact h0
  have z1 : ζ 1 = -(Δ / 2) := by rw [hζ]; exact h1
  have zm : δ ≤ |ζ (-1)| := by rw [hζ]; exact hm
  have z2 : δ ≤ |ζ 2| := by rw [hζ]; exact h2
  have zm0 : ζ (-1) ≠ 0 := fun h => by rw [h, abs_zero] at zm; linarith
  have z20 : ζ 2 ≠ 0 := fun h => by rw [h, abs_zero] at z2; linarith
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = φ₁ - φ₂ := ⟨_, rfl⟩
  rw [← hφ] at hq
  obtain ⟨p, hp⟩ : ∃ p : ℝ → State, p = fun s => pulse Ω Δ φ s *ᵥ a := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p' : ℝ → State, p' = fun s => gen 1 (ham 1 Ω Δ φ) (p s) := ⟨_, rfl⟩
  have dp : ∀ s, HasDerivAt p (p' s) s := fun s => by rw [hp', hp]; exact hasDerivAt_pulse φ one_ne_zero hW a s
  have np : ∀ s, ‖embed (p s)‖ = ‖embed a‖ := fun s => by rw [hp]; exact norm_embed_pulse φ s hW a
  have np' : ∀ s, ‖embed (p' s)‖ = Real.sqrt (Ω ^ 2 + Δ ^ 2) / 2 * ‖embed a‖ := fun s => by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [hp', norm_embed_gen_sq, np, mul_pow, div_pow, Real.sq_sqrt (by positivity)]; ring
  have p0 : p 0 = a := by rw [hp]; simp
  obtain ⟨W, hW'⟩ : ∃ W, W = lightStep Ω₁ Ω₂ φ₁ φ₂ := ⟨_, rfl⟩
  have nW : ‖W‖ ≤ w := by rw [hW', hw]; exact norm_lightStep_le _ _ _ _
  obtain ⟨G, hG⟩ : ∃ G : ℝ → Ladder, G = fun s => embed (p s) + chi ζ Ω φ (p s) := ⟨_, rfl⟩
  obtain ⟨G', hG'⟩ : ∃ G' : ℝ → Ladder, G' = fun s => embed (p' s) + chi ζ Ω φ (p' s) := ⟨_, rfl⟩
  have dG : ∀ s, HasDerivAt G (G' s) s := fun s => by rw [hG, hG']; exact hasDerivAt_embed_add_chi ζ Ω φ (dp s)
  obtain ⟨b, hb⟩ : ∃ b, b = 1 + |Ω| / (2 * δ) := ⟨_, rfl⟩
  have b0 : 0 ≤ b := by rw [hb]; positivity
  have nG : ∀ s, ‖G s‖ ≤ b * ‖embed a‖ := fun s => by rw [hG, hb, ← np s]; exact norm_embed_add_chi_le φ hδ zm z2 (p s)
  have nG' : ∀ s, ‖G' s‖ ≤ b * (Real.sqrt (Ω ^ 2 + Δ ^ 2) / 2 * ‖embed a‖) := fun s => by rw [hG', hb, ← np' s]; exact norm_embed_add_chi_le φ hδ zm z2 (p' s)
  obtain ⟨X, hX⟩ : ∃ X : ℝ → Ladder, X = fun s => (D : ℂ)⁻¹ • W (G s) := ⟨_, rfl⟩
  have nD : ‖(D : ℂ)⁻¹‖ = |D|⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
  have nXW : ∀ (v : Ladder) (M : ℝ), ‖v‖ ≤ M → ‖(D : ℂ)⁻¹ • W v‖ ≤ w / |D| * M := fun v M hv => by
    rw [norm_smul, nD]
    calc _ ≤ |D|⁻¹ * (w * M) := by gcongr; exact (W.le_opNorm _).trans (mul_le_mul nW hv (norm_nonneg _) w0)
      _ = _ := by rw [div_eq_mul_inv]; ring
  have nX : ∀ s, ‖X s‖ ≤ w / |D| * (b * ‖embed a‖) := fun s => by rw [hX]; exact nXW _ _ (nG s)
  have dX : ∀ s, HasDerivAt X ((D : ℂ)⁻¹ • W (G' s)) s := fun s => by
    rw [hX]; exact (((W.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (dG s)).const_smul ((D : ℂ)⁻¹) :)
  have sX : ∀ s, ∀ m ∉ ({-1, 0, 1, 2, 3} : Finset ℤ), X s m = 0 := fun s m hm => by
    rw [hX, lp.coeFn_smul, Pi.smul_apply, hG, hW', lightStep_support (p s) hm, smul_zero]
  obtain ⟨c, hc⟩ : ∃ c : ℤ → ℂ, c = fun m => κ m - Γ / 2 * I := ⟨_, rfl⟩
  have nc : ∀ m ∈ ({-1, 0, 1, 2, 3} : Finset ℤ), ‖c m‖ ≤ ν + Γ / 2 := fun m hm => by
    rw [hc]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (le_of_eq ?_))
    · rw [Complex.norm_real]; exact hκ m hm
    · rw [norm_mul, Complex.norm_I, mul_one, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg Γ0]; norm_num
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ → Ladder, ρ = fun s => -resid ζ Ω φ (p s) (p' s) := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ → Ladder, σ = fun s => shifts c (X s) - I • (D : ℂ)⁻¹ • W (G' s) := ⟨_, rfl⟩
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁, ε₁ = |Ω| / (2 * δ) * (Real.sqrt (3 * Ω ^ 2 + Δ ^ 2) / 2) * ‖embed a‖ := ⟨_, rfl⟩
  obtain ⟨ε₂, hε₂⟩ : ∃ ε₂, ε₂ = (ν + Γ / 2) * (w / |D| * (b * ‖embed a‖)) + w / |D| * (b * (Real.sqrt (Ω ^ 2 + Δ ^ 2) / 2 * ‖embed a‖)) := ⟨_, rfl⟩
  have nρ : ∀ s, ‖ρ s‖ ≤ ε₁ := fun s => by
    have k := norm_resid_le (ω := ζ) (Ω := Ω) Δ φ hδ zm z2 (p s)
    rw [np] at k
    rw [hρ, hε₁, hp']; simpa using k
  have nσ : ∀ s, ‖σ s‖ ≤ ε₂ := fun s => by
    rw [hσ, hε₂]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_shifts_le (by positivity) nc (sX s)).trans (mul_le_mul_of_nonneg_left (nX s) (by positivity))) ?_)
    rw [norm_smul, Complex.norm_I, one_mul]; exact nXW _ _ (nG' s)
  have eG : ∀ s n, I * G' s n = ω n * G s n + ContinuousLinearMap.adjoint W (X s) n - ρ s n := fun s n => by
    have k := dressed_eq z0 z1 zm0 z20 (φ := φ) (a := p s) (a' := p' s) (by rw [hp']) n
    have l : ContinuousLinearMap.adjoint W (X s) n = (D : ℂ)⁻¹ * ContinuousLinearMap.adjoint W (W (G s)) n := by rw [hX, map_smul]; rfl
    have S' : (D : ℂ)⁻¹ * (((Ω₁ ^ 2 + Ω₂ ^ 2) / 4 : ℝ) : ℂ) = S := by rw [hS]; push_cast; field_simp
    have O' : (D : ℂ)⁻¹ * ((Ω₁ * Ω₂ / 4 : ℝ) : ℂ) = ((Ω / 2 : ℝ) : ℂ) := by rw [hΩ]; push_cast; field_simp; norm_num
    rw [l, hW', adjoint_lightStep_lightStep, ← hφ, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, S', O']
    have m : ρ s n = -resid ζ Ω φ (p s) (p' s) n := by rw [hρ]; rfl
    rw [m, hG', hG, k, hζ]
    push_cast
    ring
  have eX : ∀ s n, I * ((D : ℂ)⁻¹ • W (G' s)) n = (κ n - D - Γ / 2 * I) * X s n + W (G s) n - σ s n := fun s n => by
    have k : σ s n = c n * X s n - I * ((D : ℂ)⁻¹ • W (G' s)) n := by
      rw [← shifts_apply c (sX s) n, hσ]; rfl
    have l : (D : ℂ) * X s n = W (G s) n := by
      rw [hX]; change (D : ℂ) * ((D : ℂ)⁻¹ * W (G s) n) = _; field_simp
    rw [k, hc]
    linear_combination l
  have key := norm_le_of_re_inner_le_on (E := WholeAtom) (e := fun s => WithLp.toLp 2 (g s - G s, e s - X s)) (e' := fun s => WithLp.toLp 2 (g' s - G' s, e' s - (D : ℂ)⁻¹ • W (G' s))) (ε := ε₁ + ε₂) (T := T)
    (add_nonneg ((norm_nonneg _).trans (nρ 0)) ((norm_nonneg _).trans (nσ 0))) (fun s hs => hasDerivAt_whole ((h.ground s hs).sub (dG s)) ((h.excited s hs).sub (dX s))) (fun s hs => ?_) ht
  swap
  · refine re_whole_le (ω := ω) (c := fun n => κ n - D - Γ / 2 * I) (fun n => by simp; positivity) W (r := ρ s) (s := σ s) (fun n => ?_) (fun n => ?_) ((norm_whole_le _ _).trans (add_le_add (nρ s) (nσ s)))
    · have k := h.ground_eq s hs n
      have l := adjoint_lightStep_apply Ω₁ Ω₂ φ₁ φ₂ (e s) n
      rw [← hW'] at l
      rw [← l] at k
      rw [map_sub]
      simp only [lp.coeFn_sub, Pi.sub_apply]
      linear_combination k - eG s n
    · have k := h.excited_eq s hs n
      have l := lightStep_apply Ω₁ Ω₂ φ₁ φ₂ (g s) n
      rw [← hW'] at l
      rw [← l] at k
      rw [map_sub]
      simp only [lp.coeFn_sub, Pi.sub_apply]
      linear_combination k - eX s n
  have start : ‖(WithLp.toLp 2 (g 0 - G 0, e 0 - X 0) : WholeAtom)‖ ≤ |Ω| / (2 * δ) * ‖embed a‖ + w / |D| * (b * ‖embed a‖) := by
    refine (norm_whole_le _ _).trans (add_le_add ?_ ?_)
    · have : g 0 - G 0 = -chi ζ Ω φ a := by rw [hG, g0]; simp only [p0]; abel
      rw [this, norm_neg]; exact norm_chi_le φ hδ zm z2 a
    · rw [e0, zero_sub, norm_neg]; exact nX 0
  have fin : ‖(WithLp.toLp 2 (chi ζ Ω φ (p t), X t) : WholeAtom)‖ ≤ |Ω| / (2 * δ) * ‖embed a‖ + w / |D| * (b * ‖embed a‖) := by
    refine (norm_whole_le _ _).trans (add_le_add ?_ (nX t))
    rw [← np t]; exact norm_chi_le φ hδ zm z2 (p t)
  have split : (WithLp.toLp 2 (g t - embed q, e t) : WholeAtom) = WithLp.toLp 2 (g t - G t, e t - X t) + WithLp.toLp 2 (chi ζ Ω φ (p t), X t) := by
    have : q = p t := by rw [hq, hp]
    have k : g t - embed (p t) = g t - G t + chi ζ Ω φ (p t) := by simp only [hG]; abel
    rw [← WithLp.toLp_add, Prod.mk_add_mk, sub_add_cancel, this, k]
  rw [split]
  refine (norm_add_le _ _).trans ((add_le_add (key.trans (add_le_add start le_rfl)) fin).trans (le_of_eq ?_))
  rw [hε₁, hε₂, ← hb]
  field_simp
  ring

/-- **What is anywhere else**, in the excited state or in another momentum state, is at most the square of any bound for the distance from the pulse. -/
theorem elsewhere_le {q : State} {x y : Ladder} {R : ℝ} (h : ‖(WithLp.toLp 2 (x - embed q, y) : WholeAtom)‖ ≤ R) :
    ‖y‖ ^ 2 + ∑' n : ℤ, (if n = 0 ∨ n = 1 then 0 else ‖x n‖ ^ 2) ≤ R ^ 2 := by
  have k := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_whole_sq] at k
  have hle : ∀ n : ℤ, (if n = 0 ∨ n = 1 then 0 else ‖x n‖ ^ 2) ≤ ‖(x - embed q) n‖ ^ 2 := fun n => by
    split_ifs with h
    · positivity
    · rw [not_or] at h
      simp [embed_apply, h.1, h.2]
  have hs := Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) hle (summable_norm_sq (x - embed q))
  have l := hs.tsum_le_tsum hle (summable_norm_sq _)
  rw [(hasSum_norm_sq (x - embed q)).tsum_eq] at l
  linarith

end LadderAtom

end PhyslibQuantumMechanics.Bragg
