/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.BraggPulse
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Bragg diffraction: from the optical lattice to two momentum states, with an error bound

## Overview

An atom of mass `m` in the optical lattice potential `ħΩ cos(Kx + φ)` has the Hamiltonian
`-(ħ²/2m) ∂²ₓ + ħΩ cos(Kx + φ)`. On plane waves `|n⟩ = e^{i(k₀ + nK)x}` it is a ladder:

  `H |n⟩ = Eₙ |n⟩ + (ħΩ/2) (e^{iφ} |n+1⟩ + e^{-iφ} |n-1⟩)`,  `Eₙ = ħ²(k₀ + nK)²/2m`

(`latticeHam_planeWave`, exact). Near the Bragg condition `k₀ = -K/2` the states `|0⟩`, `|1⟩` are
degenerate and `|-1⟩`, `|2⟩` lie higher by `ħ²K²/m` (`8` recoil energies `ħ²k²/2m` for `K = 2k`).
Dropping every state except `|0⟩, |1⟩` gives the two-level pulse of
`PhyslibQuantumMechanics.Dynamics.BraggPulse`. Here that step is a theorem with an explicit error,
not an assumption.

## Key results

* `latticeHam_planeWave` : the lattice Hamiltonian acts on plane waves as the ladder.
* `kinetic_eq_iff`, `kinetic_braggFreq` : the Bragg condition, and the ladder energies near it,
  `Eₙ - const = ħ·braggFreq n`, with detuning `Δ = -ħKκ/m` for an atom off resonance by `κ`.
* `norm_sub_pulse_le` : **two-level reduction.** Let `ψ(t) ∈ ℓ²(ℤ)` be any solution of the full
  (infinite) ladder starting in the span of `|0⟩, |1⟩`, and let the neighbouring levels be at least
  `ħδ` away. Then for `t ≥ 0`

    `‖ψ(t) - pulse(t) ψ(0)‖ ≤ (|Ω|/δ) (1 + t √(3Ω² + Δ²)/4) ‖ψ(0)‖`.

  Here the common kinetic energy `C = ħ²(K²/4 + κ²)/(2m)` has been subtracted. The state in this
  comparison is `exp(iCt/ħ) ψ_phys(t)`. At fixed pulse area the bound is of order `|Ω|/δ`
  when `|Δ/Ω|` stays bounded, including resonance.
* `leakage_le` : the total population outside `|0⟩, |1⟩` is at most the square of that bound.
* `norm_sub_pulse_le_of_pi` : on resonance, for pulse area `|Ω| t ≤ π`, the bound is
  `(|Ω|/δ)(1 + π√3/4)`.

## Hypotheses

One-dimensional lattice at rest, with the internal excited state already eliminated (that is what
makes the light a potential `ħΩ cos(Kx + φ)`, see `PhyslibQuantumMechanics.Dynamics.ExcitedState`, and
`PhyslibQuantumMechanics.Dynamics.LightLadder` for both together); constant `Ω` and `φ` during the pulse; no
interactions between atoms; one momentum class `k₀` (each class is treated separately, with its own
`Δ`). The norm comparison uses the shifted energies. For a start on the two resonant rungs,
`LadderExistence` supplies a strong solution and `LadderCutoff` proves uniqueness.
-/

namespace PhyslibQuantumMechanics.Bragg

open Complex Matrix PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Rabi
open scoped ComplexConjugate

/-! ## A. The lattice Hamiltonian on plane waves -/

section Lattice

/-- The plane wave `x ↦ e^{iqx}`. -/
noncomputable def planeWave (q : ℝ) (x : ℝ) : ℂ := Complex.exp (I * q * x)

/-- Kinetic energy `ħ²q²/2m`. -/
noncomputable def kinetic (ħ m q : ℝ) : ℝ := ħ ^ 2 * q ^ 2 / (2 * m)

/-- The optical-lattice Hamiltonian `-(ħ²/2m) f'' + ħΩ cos(Kx + φ) f`. -/
noncomputable def latticeHam (ħ m Ω K φ : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * deriv (deriv f) x +
    ((ħ * Ω * Real.cos (K * x + φ) : ℝ) : ℂ) * f x

lemma hasDerivAt_planeWave (q x : ℝ) : HasDerivAt (planeWave q) (I * q * planeWave q x) x := by
  have h : HasDerivAt (fun z : ℂ => Complex.exp (I * q * z))
      (Complex.exp (I * q * x) * (I * q)) (x : ℂ) := by
    simpa using ((hasDerivAt_id (x : ℂ)).const_mul (I * (q : ℂ))).cexp
  exact (hasDerivAt_comp_ofReal h).congr_deriv (mul_comm _ _)

lemma deriv_deriv_planeWave (q x : ℝ) :
    deriv (deriv (planeWave q)) x = -((q : ℂ) ^ 2) * planeWave q x := by
  have h1 : deriv (planeWave q) = fun y => I * q * planeWave q y :=
    funext fun y => (hasDerivAt_planeWave q y).deriv
  rw [h1, ((hasDerivAt_planeWave q x).const_mul (I * (q : ℂ))).deriv]
  linear_combination ((q : ℂ) ^ 2 * planeWave q x) * I_sq

/-- `cos(Kx + φ)` shifts a plane wave by `±K`, with phases `e^{±iφ}`. -/
lemma cos_mul_planeWave (K φ q x : ℝ) :
    ((Real.cos (K * x + φ) : ℝ) : ℂ) * planeWave q x =
      (ph φ * planeWave (q + K) x + ph (-φ) * planeWave (q - K) x) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos]
  simp only [planeWave, ph, ← Complex.exp_add, div_mul_eq_mul_div, add_mul]
  congr 3 <;> · push_cast; ring

/-- **The ladder.** On the plane waves `e^{i(k₀ + nK)x}` the lattice Hamiltonian is
`H|n⟩ = Eₙ|n⟩ + (ħΩ/2)(e^{iφ}|n+1⟩ + e^{-iφ}|n-1⟩)`, exactly. -/
theorem latticeHam_planeWave (ħ m Ω K φ k₀ : ℝ) (n : ℤ) (x : ℝ) :
    latticeHam ħ m Ω K φ (planeWave (k₀ + n * K)) x =
      ((kinetic ħ m (k₀ + n * K) : ℝ) : ℂ) * planeWave (k₀ + n * K) x +
        ((ħ * Ω / 2 : ℝ) : ℂ) * (ph φ * planeWave (k₀ + (n + 1 : ℤ) * K) x +
          ph (-φ) * planeWave (k₀ + (n - 1 : ℤ) * K) x) := by
  have h := cos_mul_planeWave K φ (k₀ + n * K) x
  have e1 : k₀ + (n + 1 : ℤ) * K = k₀ + n * K + K := by push_cast; ring
  have e2 : k₀ + (n - 1 : ℤ) * K = k₀ + n * K - K := by push_cast; ring
  rw [latticeHam, deriv_deriv_planeWave, e1, e2, Complex.ofReal_mul (ħ * Ω), mul_assoc, h, kinetic]
  push_cast
  ring

/-- **The Bragg condition**: `|k₀⟩` and `|k₀ + K⟩` have the same kinetic energy iff `k₀ = -K/2`. -/
theorem kinetic_eq_iff {ħ m K : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (hK : K ≠ 0) (k₀ : ℝ) :
    kinetic ħ m (k₀ + K) = kinetic ħ m k₀ ↔ k₀ = -K / 2 := by
  have hc : ħ ^ 2 / (2 * m) ≠ 0 := by positivity
  have e : kinetic ħ m (k₀ + K) - kinetic ħ m k₀ = ħ ^ 2 / (2 * m) * (K * (2 * k₀ + K)) := by
    unfold kinetic; ring
  rw [← sub_eq_zero, e, mul_eq_zero, mul_eq_zero]
  constructor
  · rintro (h | h | h)
    · exact absurd h hc
    · exact absurd h hK
    · linarith
  · intro h; right; right; linarith

/-- Ladder frequencies near the Bragg condition, for initial wavenumber `k₀ = -K/2 + κ`, measured
from the mean of the two resonant levels: `(ħ/2m)(n(n-1)K² + (2n-1)Kκ)`. -/
noncomputable def braggFreq (ħ m K κ : ℝ) (n : ℤ) : ℝ :=
  ħ / (2 * m) * (n * (n - 1) * K ^ 2 + (2 * n - 1) * K * κ)

/-- The Doppler detuning `Δ = -ħKκ/m` of an atom off resonance by `κ`. -/
noncomputable def dopplerDetuning (ħ m K κ : ℝ) : ℝ := -(ħ * K * κ / m)

/-- The kinetic energies are `ħ·braggFreq n` above a constant common to all levels. -/
theorem kinetic_braggFreq (ħ m K κ : ℝ) (n : ℤ) :
    kinetic ħ m (-K / 2 + κ + n * K) =
      ħ ^ 2 / (2 * m) * (K ^ 2 / 4 + κ ^ 2) + ħ * braggFreq ħ m K κ n := by
  unfold kinetic braggFreq; ring

lemma braggFreq_zero (ħ m K κ : ℝ) : braggFreq ħ m K κ 0 = dopplerDetuning ħ m K κ / 2 := by
  simp [braggFreq, dopplerDetuning]; ring

lemma braggFreq_one (ħ m K κ : ℝ) : braggFreq ħ m K κ 1 = -(dopplerDetuning ħ m K κ / 2) := by
  simp [braggFreq, dopplerDetuning]; ring

/-- The lower neighbour is at least `ħK²/m - 3|Δ|/2` away (in frequency). -/
lemma le_abs_braggFreq_neg_one (ħ m K κ : ℝ) :
    ħ * K ^ 2 / m - 3 / 2 * |dopplerDetuning ħ m K κ| ≤ |braggFreq ħ m K κ (-1)| := by
  have e : braggFreq ħ m K κ (-1) = ħ * K ^ 2 / m + 3 / 2 * dopplerDetuning ħ m K κ := by
    simp only [braggFreq, dopplerDetuning]; push_cast; ring
  rw [e]
  have h1 := le_abs_self (ħ * K ^ 2 / m + 3 / 2 * dopplerDetuning ħ m K κ)
  have h2 := neg_abs_le (dopplerDetuning ħ m K κ)
  linarith

/-- The upper neighbour is at least `ħK²/m - 3|Δ|/2` away (in frequency). -/
lemma le_abs_braggFreq_two (ħ m K κ : ℝ) :
    ħ * K ^ 2 / m - 3 / 2 * |dopplerDetuning ħ m K κ| ≤ |braggFreq ħ m K κ 2| := by
  have e : braggFreq ħ m K κ 2 = ħ * K ^ 2 / m - 3 / 2 * dopplerDetuning ħ m K κ := by
    simp only [braggFreq, dopplerDetuning]; push_cast; ring
  rw [e]
  have h1 := le_abs_self (ħ * K ^ 2 / m - 3 / 2 * dopplerDetuning ħ m K κ)
  have h2 := le_abs_self (dopplerDetuning ħ m K κ)
  linarith

end Lattice

/-! ## B. A stability estimate -/

section Stability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- If `Re⟨e, e'⟩ ≤ ε‖e‖` along a differentiable curve then `‖e(t)‖ ≤ ‖e(0)‖ + εt`. -/
theorem norm_le_of_re_inner_le {e e' : ℝ → E} {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ t, HasDerivAt e (e' t) t)
    (h : ∀ t, (inner ℂ (e t) (e' t)).re ≤ ε * ‖e t‖) {t : ℝ} (ht : 0 ≤ t) :
    ‖e t‖ ≤ ‖e 0‖ + ε * t := by
  refine le_of_forall_pos_le_add fun a ha => ?_
  have hsq : ∀ s, HasDerivAt (fun s => ‖e s‖ ^ 2) (2 * (inner ℂ (e s) (e' s)).re) s := by
    intro s
    have h1 := (he s).inner ℂ (he s)
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h1
    convert h2 using 1
    · funext r
      simp only [Function.comp_apply, Complex.reCLM_apply]
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) (e r)).symm
    · simp only [Complex.reCLM_apply, Complex.add_re]
      rw [← inner_conj_symm (e' s) (e s), Complex.conj_re]; ring
  have hpos : ∀ s, 0 < ‖e s‖ ^ 2 + a ^ 2 := fun s => by positivity
  have hf : ∀ s, HasDerivAt (fun s => Real.sqrt (‖e s‖ ^ 2 + a ^ 2))
      (2 * (inner ℂ (e s) (e' s)).re / (2 * Real.sqrt (‖e s‖ ^ 2 + a ^ 2))) s := fun s =>
    ((hsq s).add_const _).sqrt (hpos s).ne'
  have hle : ∀ s, ‖e s‖ ≤ Real.sqrt (‖e s‖ ^ 2 + a ^ 2) := fun s =>
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg a])
  have hd : ∀ s, deriv (fun s => Real.sqrt (‖e s‖ ^ 2 + a ^ 2)) s ≤ ε := fun s => by
    have hs : 0 < Real.sqrt (‖e s‖ ^ 2 + a ^ 2) := Real.sqrt_pos.mpr (hpos s)
    rw [(hf s).deriv, div_le_iff₀ (by positivity)]
    nlinarith [h s, mul_le_mul_of_nonneg_left (hle s) hε]
  have key := image_sub_le_mul_sub_of_deriv_le (fun s => (hf s).differentiableAt) hd ht
  have h0 : Real.sqrt (‖e 0‖ ^ 2 + a ^ 2) ≤ ‖e 0‖ + a := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [norm_nonneg (e 0)]
  have := hle t
  simp only [sub_zero] at key
  linarith

end Stability

/-! ## C. The infinite ladder -/

/-- Square-summable amplitudes `c : ℤ → ℂ` of the plane waves `|n⟩`. -/
noncomputable abbrev Ladder := lp (fun _ : ℤ => ℂ) 2

/-- `ψ` solves the ladder equations
`i ψₙ' = ωₙ ψₙ + (Ω/2)(e^{iφ} ψₙ₋₁ + e^{-iφ} ψₙ₊₁)` in `ℓ²(ℤ)` (energies in units of `ħ`). -/
def IsLadderSolution (ω : ℤ → ℝ) (Ω φ : ℝ) (ψ : ℝ → Ladder) : Prop :=
  ∃ η : ℝ → Ladder, ∀ t, HasDerivAt ψ (η t) t ∧ ∀ n : ℤ,
    I * η t n = (ω n : ℂ) * ψ t n + ((Ω / 2 : ℝ) : ℂ) * ph φ * ψ t (n - 1) +
      ((Ω / 2 : ℝ) : ℂ) * ph (-φ) * ψ t (n + 1)

lemma summable_norm_sq (e : Ladder) : Summable fun n => ‖e n‖ ^ 2 := by
  have := (lp.memℓp e).summable (by norm_num)
  simpa using this

lemma hasSum_norm_sq (e : Ladder) : HasSum (fun n => ‖e n‖ ^ 2) (‖e‖ ^ 2) := by
  have := lp.hasSum_norm (p := 2) (by norm_num) e
  simpa using this

/-- The ladder Hamiltonian is symmetric: `⟨e, He⟩` is real whenever `He ∈ ℓ²`. -/
lemma im_inner_ladder {e g : Ladder} {w : ℂ} {ω : ℤ → ℝ}
    (hg : ∀ n : ℤ, g n = (ω n : ℂ) * e n + w * e (n - 1) + conj w * e (n + 1)) :
    (inner ℂ e g).im = 0 := by
  have him : HasSum (fun n => (inner ℂ (e n) (g n)).im) (inner ℂ e g).im :=
    Complex.imCLM.hasSum (lp.hasSum_inner e g)
  set τ : ℤ → ℝ := fun n => (conj (e n) * w * e (n - 1)).im with hτdef
  have hs := summable_norm_sq e
  have hs' : Summable fun n : ℤ => ‖e (n - 1)‖ ^ 2 :=
    (Equiv.subRight (1 : ℤ)).summable_iff.mpr hs
  have hτ : Summable τ := by
    refine Summable.of_norm_bounded ((hs.add hs').mul_left ‖w‖) fun n => ?_
    rw [Real.norm_eq_abs]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg w, mul_nonneg (norm_nonneg w) (sq_nonneg (‖e n‖ - ‖e (n - 1)‖)),
      mul_nonneg (norm_nonneg w) (add_nonneg (sq_nonneg ‖e n‖) (sq_nonneg ‖e (n - 1)‖))]
  have h1 : HasSum (fun n => τ n - τ (n + 1)) 0 := by
    have := hτ.hasSum.sub ((Equiv.addRight (1 : ℤ)).hasSum_iff.mpr hτ.hasSum)
    simpa using this
  refine him.unique ?_
  convert h1 using 1
  funext n
  simp only [hτdef, hg n, add_sub_cancel_right, RCLike.inner_apply, Complex.mul_im, Complex.mul_re,
    Complex.add_im, Complex.add_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- The amplitudes `a = (a₀, a₁)` placed in the two resonant states. -/
noncomputable def embed (a : State) : Ladder := lp.single 2 0 (a 0) + lp.single 2 1 (a 1)

lemma single_apply' (i n : ℤ) (z : ℂ) :
    (lp.single 2 i z : Ladder) n = if n = i then z else 0 := by
  rw [lp.single_apply, Pi.single_apply]

lemma embed_apply (a : State) (n : ℤ) :
    embed a n = (if n = 0 then a 0 else 0) + if n = 1 then a 1 else 0 := by
  rw [embed, lp.coeFn_add, Pi.add_apply, single_apply', single_apply']

@[simp] lemma embed_zero_apply (a : State) : embed a 0 = a 0 := by simp [embed_apply]
@[simp] lemma embed_one_apply (a : State) : embed a 1 = a 1 := by simp [embed_apply]

/-- The norm of a finitely supported ladder vector. -/
lemma norm_sq_of_support {v : Ladder} (s : Finset ℤ) (h : ∀ n ∉ s, v n = 0) :
    ‖v‖ ^ 2 = ∑ n ∈ s, ‖v n‖ ^ 2 :=
  (hasSum_norm_sq v).unique (hasSum_sum_of_ne_finset_zero fun n hn => by simp [h n hn])

lemma norm_embed_sq (a : State) : ‖embed a‖ ^ 2 = ‖a 0‖ ^ 2 + ‖a 1‖ ^ 2 := by
  rw [norm_sq_of_support {0, 1}]
  · simp
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [embed_apply, hn.1, hn.2]

/-! ## D. The first-order dressed state and its residual -/

/-- First-order admixture of the neighbours `|-1⟩`, `|2⟩`. -/
noncomputable def chi (ω : ℤ → ℝ) (Ω φ : ℝ) (a : State) : Ladder :=
  lp.single 2 (-1) (-(((Ω / 2 : ℝ) : ℂ) * ph (-φ) / ω (-1)) * a 0) +
    lp.single 2 2 (-(((Ω / 2 : ℝ) : ℂ) * ph φ / ω 2) * a 1)

lemma chi_apply (ω : ℤ → ℝ) (Ω φ : ℝ) (a : State) (n : ℤ) :
    chi ω Ω φ a n =
      (if n = -1 then -(((Ω / 2 : ℝ) : ℂ) * ph (-φ) / ω (-1)) * a 0 else 0) +
        if n = 2 then -(((Ω / 2 : ℝ) : ℂ) * ph φ / ω 2) * a 1 else 0 := by
  rw [chi, lp.coeFn_add, Pi.add_apply, single_apply', single_apply']

/-- Coefficients of size `(|Ω|/2)/δ`. -/
lemma norm_coef_le {Ω φ δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ |x|) :
    ‖-(((Ω / 2 : ℝ) : ℂ) * ph φ / x)‖ ≤ |Ω| / (2 * δ) := by
  rw [norm_neg, norm_div, norm_mul, norm_ph, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_two, div_div]
  gcongr

lemma norm_chi_le {ω : ℤ → ℝ} {Ω δ : ℝ} (φ : ℝ) (hδ : 0 < δ) (hm : δ ≤ |ω (-1)|)
    (h2 : δ ≤ |ω 2|) (a : State) : ‖chi ω Ω φ a‖ ≤ |Ω| / (2 * δ) * ‖embed a‖ := by
  have k1 := norm_coef_le (Ω := Ω) (φ := -φ) hδ hm
  have k2 := norm_coef_le (Ω := Ω) (φ := φ) hδ h2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, norm_embed_sq, norm_sq_of_support {-1, 2}]
  · rw [Finset.sum_pair (by norm_num)]
    simp only [chi_apply]
    norm_num
    rw [mul_pow, mul_pow, mul_add]
    norm_num at k1 k2
    gcongr
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [chi_apply, hn.1, hn.2]

/-- What is left over when the dressed state is put into the ladder equations. Here `a'` stands
for the time derivative of the two-level amplitudes `a`. -/
noncomputable def resid (ω : ℤ → ℝ) (Ω φ : ℝ) (a a' : State) : Ladder :=
  lp.single 2 0 (-(((Ω / 2 : ℝ) : ℂ) * ph φ * chi ω Ω φ a (-1))) +
    lp.single 2 1 (-(((Ω / 2 : ℝ) : ℂ) * ph (-φ) * chi ω Ω φ a 2)) +
    lp.single 2 (-1) (I * chi ω Ω φ a' (-1)) + lp.single 2 2 (I * chi ω Ω φ a' 2) +
    lp.single 2 (-2) (-(((Ω / 2 : ℝ) : ℂ) * ph (-φ) * chi ω Ω φ a (-1))) +
    lp.single 2 3 (-(((Ω / 2 : ℝ) : ℂ) * ph φ * chi ω Ω φ a 2))

lemma resid_apply (ω : ℤ → ℝ) (Ω φ : ℝ) (a a' : State) (n : ℤ) :
    resid ω Ω φ a a' n =
      (if n = 0 then -(((Ω / 2 : ℝ) : ℂ) * ph φ * chi ω Ω φ a (-1)) else 0) +
      (if n = 1 then -(((Ω / 2 : ℝ) : ℂ) * ph (-φ) * chi ω Ω φ a 2) else 0) +
      (if n = -1 then I * chi ω Ω φ a' (-1) else 0) +
      (if n = 2 then I * chi ω Ω φ a' 2 else 0) +
      (if n = -2 then -(((Ω / 2 : ℝ) : ℂ) * ph (-φ) * chi ω Ω φ a (-1)) else 0) +
      (if n = 3 then -(((Ω / 2 : ℝ) : ℂ) * ph φ * chi ω Ω φ a 2) else 0) := by
  simp only [resid, lp.coeFn_add, Pi.add_apply, single_apply']

/-- The dressed state solves the ladder equations up to `resid`. -/
lemma dressed_eq {ω : ℤ → ℝ} {Ω Δ φ : ℝ} (h0 : ω 0 = Δ / 2) (h1 : ω 1 = -(Δ / 2))
    (hm : ω (-1) ≠ 0) (h2 : ω 2 ≠ 0) {a a' : State}
    (ha : a' = gen 1 (ham 1 Ω Δ φ) a) (n : ℤ) :
    I * (embed a' + chi ω Ω φ a') n =
      (ω n : ℂ) * (embed a + chi ω Ω φ a) n +
        ((Ω / 2 : ℝ) : ℂ) * ph φ * (embed a + chi ω Ω φ a) (n - 1) +
        ((Ω / 2 : ℝ) : ℂ) * ph (-φ) * (embed a + chi ω Ω φ a) (n + 1) +
        resid ω Ω φ a a' n := by
  have hm' : (ω (-1) : ℂ) ≠ 0 := by exact_mod_cast hm
  have h2' : (ω 2 : ℂ) ≠ 0 := by exact_mod_cast h2
  have e0 : I * a' 0 = ((Δ / 2 : ℝ) : ℂ) * a 0 + ((Ω / 2 : ℝ) : ℂ) * ph (-φ) * a 1 := by
    rw [ha]
    simp only [gen, FunLike.coe_smul, Pi.smul_apply, ham_apply, Matrix.cons_val_zero, smul_eq_mul]
    push_cast
    linear_combination (-((Δ : ℂ) / 2 * a 0 + (Ω : ℂ) / 2 * ph (-φ) * a 1)) * I_sq
  have e1 : I * a' 1 = ((Ω / 2 : ℝ) : ℂ) * ph φ * a 0 + ((-(Δ / 2) : ℝ) : ℂ) * a 1 := by
    rw [ha]
    simp only [gen, FunLike.coe_smul, Pi.smul_apply, ham_apply, Matrix.cons_val_one, smul_eq_mul]
    push_cast
    linear_combination (-((Ω : ℂ) / 2 * ph φ * a 0 - (Δ : ℂ) / 2 * a 1)) * I_sq
  push_cast at e0 e1
  simp only [lp.coeFn_add, Pi.add_apply]
  by_cases c0 : n = 0
  · subst c0
    simp only [embed_apply, resid_apply, chi_apply, h0]
    norm_num
    linear_combination e0
  by_cases c1 : n = 1
  · subst c1
    simp only [embed_apply, resid_apply, chi_apply, h1]
    norm_num
    linear_combination e1
  by_cases c2 : n = 2
  · subst c2
    simp only [embed_apply, resid_apply, chi_apply]
    norm_num
    field_simp
    ring
  by_cases c3 : n = 3
  · subst c3
    simp only [embed_apply, resid_apply, chi_apply]
    norm_num
  by_cases c4 : n = -1
  · subst c4
    simp only [embed_apply, resid_apply, chi_apply]
    norm_num
    field_simp
    ring
  by_cases c5 : n = -2
  · subst c5
    simp only [embed_apply, resid_apply, chi_apply]
    norm_num
  have a1 : ¬ n - 1 = 0 := by omega
  have a2 : ¬ n - 1 = 1 := by omega
  have a3 : ¬ n - 1 = -1 := by omega
  have a4 : ¬ n - 1 = 2 := by omega
  have b1 : ¬ n + 1 = 0 := by omega
  have b2 : ¬ n + 1 = 1 := by omega
  have b3 : ¬ n + 1 = -1 := by omega
  have b4 : ¬ n + 1 = 2 := by omega
  simp only [embed_apply, resid_apply, chi_apply, c0, c1, c2, c3, c4, c5, a1, a2, a3, a4, b1, b2,
    b3, b4, ite_false, add_zero, mul_zero]

/-- The two-level Hamiltonian stretches every vector by the factor `W/2`. -/
lemma norm_embed_gen_sq (Ω Δ φ : ℝ) (a : State) :
    ‖embed (gen 1 (ham 1 Ω Δ φ) a)‖ ^ 2 = (Ω ^ 2 + Δ ^ 2) / 4 * ‖embed a‖ ^ 2 := by
  rw [norm_embed_sq, norm_embed_sq]
  apply Complex.ofReal_injective
  have hp := ph_mul_neg φ
  simp only [gen, FunLike.coe_smul, Pi.smul_apply, ham_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul, norm_mul, mul_pow]
  push_cast
  simp only [← Complex.mul_conj', map_add, map_mul, map_neg, map_div₀, Complex.conj_ofReal, conj_ph,
    neg_neg, Complex.conj_I, map_one, map_ofNat]
  linear_combination (Ω ^ 2 / 4 * (a 1 * conj (a 1) + a 0 * conj (a 0)) : ℂ) * hp -
    ((Δ ^ 2 + Ω ^ 2 * ph φ * ph (-φ)) / 4 * (a 1 * conj (a 1) + a 0 * conj (a 0)) : ℂ) * I_sq

lemma norm_resid_le {ω : ℤ → ℝ} {Ω δ : ℝ} (Δ φ : ℝ) (hδ : 0 < δ) (hm : δ ≤ |ω (-1)|)
    (h2 : δ ≤ |ω 2|) (a : State) :
    ‖resid ω Ω φ a (gen 1 (ham 1 Ω Δ φ) a)‖ ≤
      |Ω| / (2 * δ) * (Real.sqrt (3 * Ω ^ 2 + Δ ^ 2) / 2) * ‖embed a‖ := by
  set a' := gen 1 (ham 1 Ω Δ φ) a with ha'
  have hr : Real.sqrt (3 * Ω ^ 2 + Δ ^ 2) ^ 2 = 3 * Ω ^ 2 + Δ ^ 2 := Real.sq_sqrt (by positivity)
  have hX : ∀ b : State, ‖chi ω Ω φ b (-1)‖ ^ 2 + ‖chi ω Ω φ b 2‖ ^ 2 ≤
      (|Ω| / (2 * δ)) ^ 2 * ‖embed b‖ ^ 2 := fun b => by
    have h := norm_chi_le φ hδ hm h2 (Ω := Ω) b
    have e : ‖chi ω Ω φ b‖ ^ 2 = ‖chi ω Ω φ b (-1)‖ ^ 2 + ‖chi ω Ω φ b 2‖ ^ 2 := by
      rw [norm_sq_of_support {-1, 2}, Finset.sum_pair (by norm_num)]
      intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [chi_apply, hn.1, hn.2]
    rw [← e, ← mul_pow]
    gcongr
  have hw : ∀ θ : ℝ, ∀ z : ℂ, ‖-(((Ω / 2 : ℝ) : ℂ) * ph θ * z)‖ ^ 2 = Ω ^ 2 / 4 * ‖z‖ ^ 2 := by
    intro θ z
    rw [norm_neg, norm_mul, norm_mul, norm_ph, mul_one, Complex.norm_real, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  have key : ‖resid ω Ω φ a a'‖ ^ 2 =
      Ω ^ 2 / 2 * (‖chi ω Ω φ a (-1)‖ ^ 2 + ‖chi ω Ω φ a 2‖ ^ 2) +
        (‖chi ω Ω φ a' (-1)‖ ^ 2 + ‖chi ω Ω φ a' 2‖ ^ 2) := by
    rw [norm_sq_of_support {0, 1, -1, 2, -2, 3}]
    · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      have r0 : resid ω Ω φ a a' 0 = -(((Ω / 2 : ℝ) : ℂ) * ph φ * chi ω Ω φ a (-1)) := by
        rw [resid_apply]; norm_num
      have r1 : resid ω Ω φ a a' 1 = -(((Ω / 2 : ℝ) : ℂ) * ph (-φ) * chi ω Ω φ a 2) := by
        rw [resid_apply]; norm_num
      have r2 : resid ω Ω φ a a' (-1) = I * chi ω Ω φ a' (-1) := by
        rw [resid_apply]; norm_num
      have r3 : resid ω Ω φ a a' 2 = I * chi ω Ω φ a' 2 := by
        rw [resid_apply]; norm_num
      have r4 : resid ω Ω φ a a' (-2) = -(((Ω / 2 : ℝ) : ℂ) * ph (-φ) * chi ω Ω φ a (-1)) := by
        rw [resid_apply]; norm_num
      have r5 : resid ω Ω φ a a' 3 = -(((Ω / 2 : ℝ) : ℂ) * ph φ * chi ω Ω φ a 2) := by
        rw [resid_apply]; norm_num
      rw [r0, r1, r2, r3, r4, r5, hw, hw, hw, hw, norm_mul, norm_mul, Complex.norm_I]
      ring
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hn
      simp only [resid_apply, n0, n1, n2, n3, n4, n5, ite_false, add_zero]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [key]
  have k1 := hX a
  have k2 := hX a'
  rw [ha', norm_embed_gen_sq, ← ha'] at k2
  calc _ ≤ Ω ^ 2 / 2 * ((|Ω| / (2 * δ)) ^ 2 * ‖embed a‖ ^ 2) +
        (|Ω| / (2 * δ)) ^ 2 * ((Ω ^ 2 + Δ ^ 2) / 4 * ‖embed a‖ ^ 2) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, div_pow (Real.sqrt _), hr]; ring

/-! ## E. The two-level reduction -/

/-- `embed` and `chi` commute with time derivatives. -/
lemma hasDerivAt_embed_add_chi (ω : ℤ → ℝ) (Ω φ : ℝ) {p : ℝ → State} {p' : State} {t : ℝ}
    (hp : HasDerivAt p p' t) :
    HasDerivAt (fun s => embed (p s) + chi ω Ω φ (p s)) (embed p' + chi ω Ω φ p') t := by
  have hc := hasDerivAt_pi.mp hp
  have hs : ∀ (i : ℤ) {f : ℝ → ℂ} {f' : ℂ}, HasDerivAt f f' t →
      HasDerivAt (fun s => (lp.single 2 i (f s) : Ladder)) (lp.single 2 i f') t := by
    intro i f f' hf
    exact ((lp.singleContinuousLinearMap ℂ (fun _ : ℤ => ℂ) 2 i).hasFDerivAt.restrictScalars
      ℝ).comp_hasDerivAt t hf
  exact ((hs 0 (hc 0)).add (hs 1 (hc 1))).add
    ((hs (-1) ((hc 0).const_mul _)).add (hs 2 ((hc 1).const_mul _)))

/-- The two-level pulse conserves the norm. -/
lemma norm_embed_pulse {Ω Δ : ℝ} (φ t : ℝ) (hW : Ω ^ 2 + Δ ^ 2 ≠ 0) (a : State) :
    ‖embed (pulse Ω Δ φ t *ᵥ a)‖ = ‖embed a‖ := by
  have hu := (Matrix.mem_unitaryGroup_iff'.mp (pulse_mem_unitaryGroup φ t hW))
  have h : star (pulse Ω Δ φ t *ᵥ a) ⬝ᵥ (pulse Ω Δ φ t *ᵥ a) = star a ⬝ᵥ a := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.star_eq_conjTranspose, hu, Matrix.vecMul_one]
  have e : ∀ b : State, star b ⬝ᵥ b = ((‖embed b‖ ^ 2 : ℝ) : ℂ) := fun b => by
    rw [norm_embed_sq]
    simp [dotProduct, Fin.sum_univ_two, Complex.conj_mul']
  rw [e, e] at h
  have h' : ‖embed (pulse Ω Δ φ t *ᵥ a)‖ ^ 2 = ‖embed a‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h'

/-- **Two-level reduction of Bragg diffraction.** Let `ψ` be any solution of the infinite ladder
equations that starts in the two resonant states, `ψ(0) = a₀|0⟩ + a₁|1⟩`. Let the resonant levels
be at `±Δ/2` after subtracting the common energy and the two neighbouring frequencies have magnitude at least `δ`. Then the two-level pulse is correct
up to `(|Ω|/δ)(1 + t√(3Ω² + Δ²)/4)`, in norm. -/
theorem norm_sub_pulse_le {ω : ℤ → ℝ} {Ω Δ φ δ : ℝ} (hW : Ω ^ 2 + Δ ^ 2 ≠ 0) (hδ : 0 < δ)
    (h0 : ω 0 = Δ / 2) (h1 : ω 1 = -(Δ / 2)) (hm : δ ≤ |ω (-1)|) (h2 : δ ≤ |ω 2|)
    {ψ : ℝ → Ladder} (hψ : IsLadderSolution ω Ω φ ψ) {a : State} (hi : ψ 0 = embed a)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖ψ t - embed (pulse Ω Δ φ t *ᵥ a)‖ ≤
      |Ω| / δ * (1 + t * Real.sqrt (3 * Ω ^ 2 + Δ ^ 2) / 4) * ‖embed a‖ := by
  obtain ⟨η, hη⟩ := hψ
  have hm0 : ω (-1) ≠ 0 := fun h => by rw [h, abs_zero] at hm; linarith
  have h20 : ω 2 ≠ 0 := fun h => by rw [h, abs_zero] at h2; linarith
  set p : ℝ → State := fun s => pulse Ω Δ φ s *ᵥ a with hp
  set p' : ℝ → State := fun s => gen 1 (ham 1 Ω Δ φ) (p s) with hp'
  have dp : ∀ s, HasDerivAt p (p' s) s := fun s => hasDerivAt_pulse φ one_ne_zero hW a s
  set e : ℝ → Ladder := fun s => ψ s - (embed (p s) + chi ω Ω φ (p s)) with he
  set e' : ℝ → Ladder := fun s => η s - (embed (p' s) + chi ω Ω φ (p' s)) with he'
  have de : ∀ s, HasDerivAt e (e' s) s := fun s =>
    (hη s).1.sub (hasDerivAt_embed_add_chi ω Ω φ (dp s))
  set ε : ℝ := |Ω| / (2 * δ) * (Real.sqrt (3 * Ω ^ 2 + Δ ^ 2) / 2) * ‖embed a‖ with hε
  have hε0 : 0 ≤ ε := by positivity
  have hre : ∀ s, (inner ℂ (e s) (e' s)).re ≤ ε * ‖e s‖ := by
    intro s
    set ρ := resid ω Ω φ (p s) (p' s) with hρ
    set g : Ladder := I • e' s + ρ with hg
    have hgn : ∀ n : ℤ, g n = (ω n : ℂ) * e s n + ((Ω / 2 : ℝ) : ℂ) * ph φ * e s (n - 1) +
        conj (((Ω / 2 : ℝ) : ℂ) * ph φ) * e s (n + 1) := by
      intro n
      have k1 := (hη s).2 n
      have k2 := dressed_eq h0 h1 hm0 h20 (a := p s) (a' := p' s) rfl n
      simp only [hg, he, he', lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, conj_ph] at k2 ⊢
      linear_combination k1 - k2
    have him := im_inner_ladder hgn
    have e1 : e' s = (-I) • (g - ρ) := by
      rw [hg, add_sub_cancel_right, smul_smul]; simp
    have hb : ‖ρ‖ ≤ ε := by
      have := norm_resid_le (ω := ω) (Ω := Ω) Δ φ hδ hm h2 (p s)
      rwa [hp, norm_embed_pulse φ s hW a] at this
    have hin : ‖inner ℂ (e s) ρ‖ ≤ ‖e s‖ * ‖ρ‖ := norm_inner_le_norm _ _
    have habs := Complex.abs_im_le_norm (inner ℂ (e s) ρ)
    rw [e1, inner_smul_right, inner_sub_right]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.sub_im, him]
    have := neg_abs_le (inner ℂ (e s) ρ).im
    nlinarith [norm_nonneg (e s)]
  have key := norm_le_of_re_inner_le hε0 de hre ht
  have p0 : p 0 = a := by simp [hp]
  have he0 : ‖e 0‖ ≤ |Ω| / (2 * δ) * ‖embed a‖ := by
    have : e 0 = -chi ω Ω φ a := by simp only [he, hi, p0]; abel
    rw [this, norm_neg]
    exact norm_chi_le φ hδ hm h2 a
  have hct : ‖chi ω Ω φ (p t)‖ ≤ |Ω| / (2 * δ) * ‖embed a‖ := by
    have := norm_chi_le (Ω := Ω) φ hδ hm h2 (p t)
    rwa [hp, norm_embed_pulse φ t hW a] at this
  have hsplit : ψ t - embed (p t) = e t + chi ω Ω φ (p t) := by simp only [he]; abel
  calc ‖ψ t - embed (p t)‖ ≤ ‖e t‖ + ‖chi ω Ω φ (p t)‖ := by rw [hsplit]; exact norm_add_le _ _
    _ ≤ (|Ω| / (2 * δ) * ‖embed a‖ + ε * t) + |Ω| / (2 * δ) * ‖embed a‖ := by linarith
    _ = _ := by rw [hε]; field_simp; ring

/-- **Leakage.** The total population outside the two resonant states is at most the square of the
bound of `norm_sub_pulse_le`. -/
theorem leakage_le {ω : ℤ → ℝ} {Ω Δ φ δ : ℝ} (hW : Ω ^ 2 + Δ ^ 2 ≠ 0) (hδ : 0 < δ)
    (h0 : ω 0 = Δ / 2) (h1 : ω 1 = -(Δ / 2)) (hm : δ ≤ |ω (-1)|) (h2 : δ ≤ |ω 2|)
    {ψ : ℝ → Ladder} (hψ : IsLadderSolution ω Ω φ ψ) {a : State} (hi : ψ 0 = embed a)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑' n : ℤ, (if n = 0 ∨ n = 1 then 0 else ‖ψ t n‖ ^ 2) ≤
      (|Ω| / δ * (1 + t * Real.sqrt (3 * Ω ^ 2 + Δ ^ 2) / 4) * ‖embed a‖) ^ 2 := by
  have key := norm_sub_pulse_le hW hδ h0 h1 hm h2 hψ hi ht
  set d : Ladder := ψ t - embed (pulse Ω Δ φ t *ᵥ a) with hd
  have hle : ∀ n : ℤ, (if n = 0 ∨ n = 1 then 0 else ‖ψ t n‖ ^ 2) ≤ ‖d n‖ ^ 2 := by
    intro n
    split_ifs with h
    · positivity
    · rw [not_or] at h
      simp [hd, embed_apply, h.1, h.2]
  have hnn : ∀ n : ℤ, 0 ≤ (if n = 0 ∨ n = 1 then 0 else ‖ψ t n‖ ^ 2) := by
    intro n; split_ifs <;> positivity
  have hs := Summable.of_nonneg_of_le hnn hle (summable_norm_sq d)
  calc _ ≤ ∑' n, ‖d n‖ ^ 2 := hs.tsum_le_tsum hle (summable_norm_sq d)
    _ = ‖d‖ ^ 2 := (hasSum_norm_sq d).tsum_eq
    _ ≤ _ := by gcongr

/-- **Resonant pulses up to a π pulse.** With `Δ = 0` and `|Ω| t ≤ π` the error of the two-level
pulse is at most `(|Ω|/δ)(1 + π√3/4)`: small when the Rabi frequency is small compared with the
distance `δ` to the neighbouring levels (Bragg regime). -/
theorem norm_sub_pulse_le_of_pi {ω : ℤ → ℝ} {Ω φ δ : ℝ} (hΩ : Ω ≠ 0) (hδ : 0 < δ)
    (h0 : ω 0 = 0) (h1 : ω 1 = 0) (hm : δ ≤ |ω (-1)|) (h2 : δ ≤ |ω 2|)
    {ψ : ℝ → Ladder} (hψ : IsLadderSolution ω Ω φ ψ) {a : State} (hi : ψ 0 = embed a)
    {t : ℝ} (ht : 0 ≤ t) (hπ : |Ω| * t ≤ Real.pi) :
    ‖ψ t - embed (pulse Ω 0 φ t *ᵥ a)‖ ≤
      |Ω| / δ * (1 + Real.pi * Real.sqrt 3 / 4) * ‖embed a‖ := by
  have hW : Ω ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by positivity
  refine (norm_sub_pulse_le hW hδ (by simpa using h0) (by simpa using h1) hm h2 hψ hi ht).trans ?_
  have e : Real.sqrt (3 * Ω ^ 2 + 0 ^ 2) = Real.sqrt 3 * |Ω| := by
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]
  rw [e]
  have : t * (Real.sqrt 3 * |Ω|) ≤ Real.pi * Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3]
  gcongr

/-- **The reduction for an atom in a lattice.** The ladder energies of an atom with initial
wavenumber `-K/2 + κ` satisfy the hypotheses of `norm_sub_pulse_le` with detuning
`Δ = -ħKκ/m` and gap `δ = ħK²/m - 3|Δ|/2`. -/
theorem norm_sub_pulse_le_bragg {ħ m K κ Ω φ : ℝ} (hΩ : Ω ≠ 0)
    (hδ : 0 < ħ * K ^ 2 / m - 3 / 2 * |dopplerDetuning ħ m K κ|)
    {ψ : ℝ → Ladder} (hψ : IsLadderSolution (braggFreq ħ m K κ) Ω φ ψ) {a : State}
    (hi : ψ 0 = embed a) {t : ℝ} (ht : 0 ≤ t) :
    ‖ψ t - embed (pulse Ω (dopplerDetuning ħ m K κ) φ t *ᵥ a)‖ ≤
      |Ω| / (ħ * K ^ 2 / m - 3 / 2 * |dopplerDetuning ħ m K κ|) *
        (1 + t * Real.sqrt (3 * Ω ^ 2 + dopplerDetuning ħ m K κ ^ 2) / 4) * ‖embed a‖ :=
  norm_sub_pulse_le (by positivity) hδ (braggFreq_zero ..) (braggFreq_one ..)
    (le_abs_braggFreq_neg_one ..) (le_abs_braggFreq_two ..) hψ hi ht

end PhyslibQuantumMechanics.Bragg
