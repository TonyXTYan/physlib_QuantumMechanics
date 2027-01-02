/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.CutoffConvergence
import PhyslibQuantumMechanics.Dynamics.LadderExistence

/-!
# A Bragg splitter with errors in strength, phase and detuning

## Overview

How close is a square pulse on an infinite momentum ladder to the intended
50:50 splitter? First compare the actual evolution with a two-level pulse at
the actual drive and detuning. Then compare that pulse with the intended
unitary. The difference of the two generators is itself a two-level generator.
Its norm is half the distance between the drive vectors in three dimensions.

In units with `ħ = 1`, mass `1/2` and lattice wave number `2`, take nominal
drive `1/50` for duration `25π`. Give an atom on rung zero an initial wave
number within `1/40000` of `-1`. Even with a relative drive error of 0.1 per
cent and a phase error of 0.004 radians together, each output probability is
between 49 and 51 per cent. At most 0.002 per cent of the population leaks
to all other rungs combined.

## Key results

* `norm_sub_square_pulse_le` compares two square pulses of equal duration.
* `splitter_error` separates the two-level reduction and calibration errors.
* `splitter_one_percent` bounds the norm error by `0.00995` for every unit
  superposition on the two central rungs.
* `splitter_fourteen` gives a bound of `0.01` for a calculation retaining
  fourteen rungs, including the error of the momentum cutoff.
* `lattice_splitter` gives existence, uniqueness and the two port probabilities
  for the incident atom, counting all atoms in the normalisation.

## Hypotheses

A single atom in the stationary one-dimensional lattice of `BraggLadder`, with
the excited state already eliminated. The drive, phase and detuning are constant
throughout the pulse. The state comparison removes the common kinetic energy
`ħ²(K²/4 + κ²)/(2m)`. The physical state evolves on the full ladder. The
finite comparison uses an exact matrix exponential. There is no model for
spontaneous emission, interactions or the detection process.
-/

namespace PhyslibQuantumMechanics.Bragg

open Matrix Complex PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Rabi
open scoped ComplexConjugate InnerProductSpace

section Calibration

private lemma hasDerivAt_embed_state {p : ℝ → State} {p' : State} {t : ℝ}
    (hp : HasDerivAt p p' t) : HasDerivAt (fun s => embed (p s)) (embed p') t := by
  have hs (i : ℤ) (j : Fin 2) :
      HasDerivAt (fun s => (lp.single 2 i (p s j) : Ladder)) (lp.single 2 i (p' j)) t :=
    ((lp.singleContinuousLinearMap ℂ (fun _ : ℤ => ℂ) 2 i).hasFDerivAt.restrictScalars
      ℝ).comp_hasDerivAt t (hasDerivAt_pi.mp hp j)
  exact (hs 0 0).add (hs 1 1)

private lemma embed_state_sub (a b : State) : embed (a - b) = embed a - embed b := by
  ext n
  simp only [lp.coeFn_sub, Pi.sub_apply, embed_apply]
  split_ifs <;> abel

private lemma re_inner_pulse_gen {Ω Δ : ℝ} (φ : ℝ) (hW : Ω ^ 2 + Δ ^ 2 ≠ 0)
    (a : State) : (inner ℂ (embed a) (embed (gen 1 (ham 1 Ω Δ φ) a))).re = 0 := by
  have hd := hasDerivAt_norm_sq
    (hasDerivAt_embed_state (hasDerivAt_pulse φ one_ne_zero hW a 0))
  have hc : (fun s => ‖embed (pulse Ω Δ φ s *ᵥ a)‖ ^ 2) = fun _ => ‖embed a‖ ^ 2 :=
    funext fun s => by rw [norm_embed_pulse φ s hW]
  rw [hc] at hd
  have h := hd.unique (hasDerivAt_const (0 : ℝ) (‖embed a‖ ^ 2))
  simpa using h

/-- The difference of two generators is a generator with the difference of their
complex drives and the difference of their detunings. -/
private lemma gen_sub_drive (Ω Δ φ Ω' Δ' φ' : ℝ) (a : State) :
    let z := (Ω : ℂ) * ph φ - (Ω' : ℂ) * ph φ'
    gen 1 (ham 1 Ω Δ φ) a - gen 1 (ham 1 Ω' Δ' φ') a =
      gen 1 (ham 1 ‖z‖ (Δ - Δ') z.arg) a := by
  intro z
  have hz : (‖z‖ : ℂ) * ph z.arg = (Ω : ℂ) * ph φ - (Ω' : ℂ) * ph φ' :=
    Complex.norm_mul_exp_arg_mul_I z
  have hc := congrArg (starRingEnd ℂ) hz
  simp only [map_sub, map_mul, conj_ofReal, conj_ph] at hc
  ext i
  fin_cases i <;> simp only [gen, FunLike.coe_smul, Pi.smul_apply, Pi.sub_apply, ham_apply,
    smul_eq_mul]
  · push_cast
    linear_combination (I * a 1 / 2) * hc
  · push_cast
    linear_combination (I * a 0 / 2) * hz

/-- **Calibration error for a square pulse.** The state error for equal durations is
bounded by half the duration times the Euclidean distance between the drive vectors
`(Ω cos φ, Ω sin φ, Δ)`, times the norm of the initial state. -/
theorem norm_sub_square_pulse_le {Ω Δ Ω' Δ' t : ℝ} (φ φ' : ℝ)
    (hW : Ω ^ 2 + Δ ^ 2 ≠ 0) (hW' : Ω' ^ 2 + Δ' ^ 2 ≠ 0) (ht : 0 ≤ t) (a : State) :
    ‖embed (pulse Ω Δ φ t *ᵥ a) - embed (pulse Ω' Δ' φ' t *ᵥ a)‖ ≤
      t / 2 * Real.sqrt (‖(Ω : ℂ) * ph φ - (Ω' : ℂ) * ph φ'‖ ^ 2 + (Δ - Δ') ^ 2) *
        ‖embed a‖ := by
  let p := fun s => pulse Ω Δ φ s *ᵥ a
  let q := fun s => pulse Ω' Δ' φ' s *ᵥ a
  let A := gen 1 (ham 1 Ω Δ φ)
  let B := gen 1 (ham 1 Ω' Δ' φ')
  let z := (Ω : ℂ) * ph φ - (Ω' : ℂ) * ph φ'
  let ε := Real.sqrt (‖z‖ ^ 2 + (Δ - Δ') ^ 2) / 2 * ‖embed a‖
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hd : ∀ s, HasDerivAt (fun u => embed (p u) - embed (q u))
      (embed (A (p s)) - embed (B (q s))) s := fun s =>
    (hasDerivAt_embed_state (hasDerivAt_pulse φ one_ne_zero hW a s)).sub
      (hasDerivAt_embed_state (hasDerivAt_pulse φ' one_ne_zero hW' a s))
  have he : ∀ s, (inner ℂ (embed (p s) - embed (q s))
      (embed (A (p s)) - embed (B (q s)))).re ≤ ε * ‖embed (p s) - embed (q s)‖ := by
    intro s
    have hsplit : embed (A (p s)) - embed (B (q s)) =
        embed (A (p s - q s)) + embed (A (q s) - B (q s)) := by
      rw [map_sub, embed_state_sub, embed_state_sub]
      abel
    have herr : ‖embed (A (q s) - B (q s))‖ = ε := by
      rw [show A (q s) - B (q s) = gen 1 (ham 1 ‖z‖ (Δ - Δ') z.arg) (q s) from
        gen_sub_drive Ω Δ φ Ω' Δ' φ' (q s)]
      refine (sq_eq_sq₀ (norm_nonneg _) hε).mp ?_
      rw [norm_embed_gen_sq, show ‖embed (q s)‖ = ‖embed a‖ from norm_embed_pulse φ' s hW' a]
      unfold ε
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hsplit, ← embed_state_sub, inner_add_right, Complex.add_re, re_inner_pulse_gen φ hW,
      zero_add, mul_comm, ← herr]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h := norm_le_of_re_inner_le hε hd he ht
  simp only [p, q, pulse_zero, Matrix.one_mulVec, sub_self, norm_zero, zero_add] at h
  exact h.trans_eq (by unfold ε z; ring)

end Calibration

/-- A bound in terms of the drive strength error and the phase error in radians. -/
lemma drive_sub_le (Ω R φ θ : ℝ) :
    ‖(Ω : ℂ) * ph φ - (R : ℂ) * ph θ‖ ≤ |Ω - R| + |R| * |φ - θ| := by
  have hp : ‖ph φ - ph θ‖ ≤ |φ - θ| := by
    rw [show ph φ - ph θ = (ph (φ - θ) - 1) * ph θ by
      rw [sub_mul, ← ph_add, sub_add_cancel, one_mul], norm_mul, norm_ph, mul_one, ph,
      mul_comm _ I, ← Real.norm_eq_abs]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  rw [show (Ω : ℂ) * ph φ - (R : ℂ) * ph θ =
      ((Ω - R : ℝ) : ℂ) * ph φ + (R : ℂ) * (ph φ - ph θ) by push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_ph, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  gcongr

section Splitter

variable {ω : ℤ → ℝ} {Ω Δ φ R θ δ t : ℝ} {ψ : ℝ → Ladder} {a : State}

/-- **An imperfect square splitter on the infinite ladder.** The intended pulse has
drive `R`, phase `θ` and area `π/2`. The actual drive is `Ω` at phase `φ`, with
detuning `Δ`. The first error term controls the two-level approximation. Its square
alone bounds the leaked population. The second controls the calibration error on
the two levels. Both comparisons use the same shifted energy reference. -/
theorem splitter_error (hΩ : Ω ≠ 0) (hR : 0 < R) (ht : 0 ≤ t)
    (harea : R * t = Real.pi / 2) (hδ : 0 < δ)
    (h0 : ω 0 = Δ / 2) (h1 : ω 1 = -(Δ / 2)) (hm : δ ≤ |ω (-1)|) (h2 : δ ≤ |ω 2|)
    (hψ : IsLadderSolution ω Ω φ ψ) (hi : ψ 0 = embed a) (θ : ℝ) :
    let L := |Ω| / δ * (1 + t * Real.sqrt (3 * Ω ^ 2 + Δ ^ 2) / 4) * ‖embed a‖
    ‖ψ t - embed (splitter θ *ᵥ a)‖ ≤ L +
      t / 2 * Real.sqrt ((|Ω - R| + |R| * |φ - θ|) ^ 2 + Δ ^ 2) * ‖embed a‖ ∧
    ∑' n : ℤ, (if n = 0 ∨ n = 1 then 0 else ‖ψ t n‖ ^ 2) ≤ L ^ 2 := by
  have hW : Ω ^ 2 + Δ ^ 2 ≠ 0 := by positivity
  have hR' : R ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by positivity
  have hp := norm_sub_square_pulse_le φ θ hW hR' ht a
  rw [pulse_half θ hR harea, sub_zero] at hp
  refine ⟨(norm_sub_le_norm_sub_add_norm_sub _ (embed (pulse Ω Δ φ t *ᵥ a)) _).trans
    (add_le_add (norm_sub_pulse_le hW hδ h0 h1 hm h2 hψ hi ht) (hp.trans ?_)),
    leakage_le hW hδ h0 h1 hm h2 hψ hi ht⟩
  gcongr
  exact drive_sub_le Ω R φ θ

/-- **A one per cent bound for any unit input on rungs zero and one.** Set the
nominal drive to `1/50` for time `25π`. The tolerances allow, for example, a
relative strength error of 0.1 per cent and phase error of 0.004 radians together,
with detuning at most `0.0001`. The total leakage is at most `0.00002`. -/
theorem splitter_one_percent (hΔ : |Δ| ≤ 0.0001)
    (hcal : |Ω - 1 / 50| + 1 / 50 * |φ - θ| ≤ 0.0001)
    (h0 : ω 0 = Δ / 2) (h1 : ω 1 = -(Δ / 2)) (hm : 7.99 ≤ |ω (-1)|) (h2 : 7.99 ≤ |ω 2|)
    (hψ : IsLadderSolution ω Ω φ ψ) (hi : ψ 0 = embed a) (ha : ‖embed a‖ = 1) :
    ‖ψ (25 * Real.pi) - embed (splitter θ *ᵥ a)‖ ≤ 0.00995 ∧
    ∑' n : ℤ, (if n = 0 ∨ n = 1 then 0 else ‖ψ (25 * Real.pi) n‖ ^ 2) ≤ 0.00002 := by
  have hΩ : |Ω - 1 / 50| ≤ 0.0001 := by linarith [abs_nonneg (φ - θ)]
  have hpos : 0 < Ω := by linarith [(abs_le.mp hΩ).1]
  have hu : Ω ≤ 0.0201 := by linarith [(abs_le.mp hΩ).2]
  have ht : 25 * Real.pi ≤ 79 := by linarith [Real.pi_lt_d2]
  have hl : Real.sqrt (3 * Ω ^ 2 + Δ ^ 2) ≤ 0.035 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith only [pow_le_pow_left₀ hpos.le hu 2, sq_le_sq.mpr (hΔ.trans (le_abs_self _))]
  have hc : Real.sqrt ((|Ω - 1 / 50| + 1 / 50 * |φ - θ|) ^ 2 + Δ ^ 2) ≤ 0.000142 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith only [pow_le_pow_left₀ (by positivity) hcal 2, sq_le_sq.mpr (hΔ.trans (le_abs_self _))]
  have herr : Ω / 7.99 * (1 + 25 * Real.pi * Real.sqrt (3 * Ω ^ 2 + Δ ^ 2) / 4) ≤ 0.0043 := by
    calc
      _ ≤ (0.0201 : ℝ) / 7.99 * (1 + 79 * 0.035 / 4) := by gcongr
      _ ≤ _ := by norm_num
  have hdrive : 25 * Real.pi / 2 *
      Real.sqrt ((|Ω - 1 / 50| + 1 / 50 * |φ - θ|) ^ 2 + Δ ^ 2) ≤ 0.00565 := by
    calc
      _ ≤ (79 : ℝ) / 2 * 0.000142 := by gcongr
      _ ≤ _ := by norm_num
  have h := splitter_error hpos.ne' (show (0 : ℝ) < 1 / 50 by norm_num)
    (show 0 ≤ 25 * Real.pi by positivity) (by ring) (by norm_num) h0 h1 hm h2 hψ hi θ
  simp only [ha, mul_one, abs_of_pos hpos, abs_of_pos (show (0 : ℝ) < 1 / 50 by norm_num)] at h
  exact ⟨h.1.trans (by linarith only [herr, hdrive]), h.2.trans
    ((pow_le_pow_left₀ (by positivity) herr 2).trans (by norm_num))⟩

/-- **A fourteen-rung calculation.** At the same tolerances as `splitter_one_percent`
the exact matrix exponential on rungs `-6, …, 7` is within `0.00005` of the full
ladder and within `0.01` of the intended splitter. This controls the momentum
cutoff. Any rounding or time integration errors need a separate estimate. -/
theorem splitter_fourteen (hΔ : |Δ| ≤ 0.0001)
    (hcal : |Ω - 1 / 50| + 1 / 50 * |φ - θ| ≤ 0.0001)
    (h0 : ω 0 = Δ / 2) (h1 : ω 1 = -(Δ / 2)) (hm : 7.99 ≤ |ω (-1)|) (h2 : 7.99 ≤ |ω 2|)
    (hψ : IsLadderSolution ω Ω φ ψ) (hi : ψ 0 = embed a) (ha : ‖embed a‖ = 1) :
    let y := cutoffEmbed (evol 1 (cutoffHamiltonian (l := -6) (u := 7) ω Ω φ)
      (25 * Real.pi) (fun i => embed a i.val))
    ‖ψ (25 * Real.pi) - y‖ ≤ 0.00005 ∧ ‖y - embed (splitter θ *ᵥ a)‖ ≤ 0.01 := by
  intro y
  have hs : ∀ n ∉ Set.Icc (0 : ℤ) 1, ψ 0 n = 0 := by
    intro n hn
    simp only [Set.mem_Icc] at hn
    simp [hi, embed_apply, show n ≠ 0 by omega, show n ≠ 1 by omega]
  have hinit : ψ 0 = cutoffEmbed (l := -6) (u := 7) (fun i => embed a i.val) := by
    ext n
    rw [cutoffEmbed_apply]
    split
    · rw [hi]
    · apply hs
      simp only [Set.mem_Icc] at *
      omega
  have hΩ : |Ω| ≤ 0.0201 := by
    have h : |Ω - 1 / 50| ≤ 0.0001 := by linarith [abs_nonneg (φ - θ)]
    rw [abs_le] at h ⊢
    constructor <;> linarith
  have hc : ‖ψ (25 * Real.pi) - y‖ ≤ 0.00005 := by
    refine (norm_sub_cutoff_le_factorial 6 (by norm_num) hψ
      (isCutoffSolution_evol ω Ω φ (l := -6) (u := 7) (fun i => embed a i.val))
      (by simpa using hinit) (by norm_num at hs ⊢; exact hs) (by positivity)).trans ?_
    rw [hi, ha, mul_one]
    have ht : 25 * Real.pi ≤ 79 := by linarith [Real.pi_lt_d2]
    have harea : |Ω| / 2 * (25 * Real.pi) ≤ 0.8 :=
      (mul_le_mul (div_le_div_of_nonneg_right hΩ (by norm_num : (0 : ℝ) ≤ 2)) ht
        (by positivity) (by norm_num)).trans (by norm_num)
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) harea 7)
      (by positivity)).trans ?_
    norm_num [Nat.factorial]
  have he := (splitter_one_percent hΔ hcal h0 h1 hm h2 hψ hi ha).1
  rw [norm_sub_rev] at hc
  refine ⟨by rwa [norm_sub_rev], (norm_sub_le_norm_sub_add_norm_sub _ (ψ (25 * Real.pi)) _).trans ?_⟩
  linarith only [hc, he]

end Splitter

section Populations

private lemma re_sub_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) : (inner ℂ (x - y) (x + y)).re = ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
  rw [inner_sub_left, inner_add_right, inner_add_right, Complex.sub_re,
    Complex.add_re, Complex.add_re, ← inner_conj_symm x y, Complex.conj_re]
  have h (a : E) : (inner ℂ a a).re = ‖a‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) a
  rw [h, h]
  ring

/-- **Probability of a single rung.** For unit vectors the absolute population error
is at most the norm distance of the states. Reflecting in the chosen rung avoids
the factor of two in an estimate of the difference of two squared amplitudes. -/
theorem rung_population_sub_le {x y : Ladder} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (n : ℤ) :
    |‖x n‖ ^ 2 - ‖y n‖ ^ 2| ≤ ‖x - y‖ := by
  let z := x + y
  let v : Ladder := lp.single 2 n (z n)
  have href : ‖v + v - z‖ = ‖z‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((hasSum_norm_sq _).unique ?_)
    convert hasSum_norm_sq z using 1
    funext i
    by_cases h : i = n
    · subst i
      simp [v]
    · simp [v, h]
  have hz : (inner ℂ (x - y) z).re = 0 := by unfold z; rw [re_sub_add, hx, hy, sub_self]
  have hv : (inner ℂ (x - y) v).re = ‖x n‖ ^ 2 - ‖y n‖ ^ 2 := by
    unfold v z
    rw [lp.inner_single_right, lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply, re_sub_add]
  have h := (Complex.abs_re_le_norm (inner ℂ (x - y) (v + v - z))).trans (norm_inner_le_norm _ _)
  rw [inner_sub_right, inner_add_right, Complex.sub_re, Complex.add_re, hv, hz, sub_zero,
    ← two_mul, abs_mul, abs_two, href] at h
  have h' : ‖z‖ ≤ 2 := by
    unfold z
    linarith only [norm_add_le x y, hx, hy]
  linarith only [h, mul_le_mul_of_nonneg_left h' (norm_nonneg (x - y))]

/-- A strong solution of the momentum ladder conserves the norm. -/
theorem IsLadderSolution.norm_eq {ω : ℤ → ℝ} {Ω φ : ℝ} {ψ : ℝ → Ladder}
    (hψ : IsLadderSolution ω Ω φ ψ) (t : ℝ) : ‖ψ t‖ = ‖ψ 0‖ := by
  have hz : IsLadderSolution ω Ω φ (fun _ => 0) :=
    ⟨fun _ => 0, fun s => ⟨hasDerivAt_const s 0, fun n => by simp⟩⟩
  simpa using hψ.norm_sub_eq hz t

/-- **A splitter for an atom in a lattice.** With `ħ = 1`, mass `1/2` and lattice
wave number `2`, the incident wave number is `-1 + κ`. For the atom starting on
rung zero the full evolution exists and is unique. Both output probabilities
lie in `[0.49, 0.51]`, without renormalising on the output ports. -/
theorem lattice_splitter {κ Ω φ θ : ℝ} (hκ : |κ| ≤ 1 / 40000)
    (hcal : |Ω - 1 / 50| + 1 / 50 * |φ - θ| ≤ 0.0001) :
    ∃! ψ : ℝ → Ladder, IsLadderSolution (braggFreq 1 (1/2) 2 κ) Ω φ ψ ∧
      ψ 0 = embed ![1, 0] ∧
      ‖ψ (25 * Real.pi) - embed (splitter θ *ᵥ ![1, 0])‖ ≤ 0.01 ∧
      (∑' n : ℤ, if n = 0 ∨ n = 1 then 0 else ‖ψ (25 * Real.pi) n‖ ^ 2) ≤ 0.00002 ∧
      ∀ n : ℤ, n = 0 ∨ n = 1 → |‖ψ (25 * Real.pi) n‖ ^ 2 - 1 / 2| ≤ 0.01 := by
  let ω := braggFreq 1 (1/2) 2 κ
  have hΔ : |dopplerDetuning 1 (1/2) 2 κ| ≤ 0.0001 := by
    rw [show dopplerDetuning 1 (1/2) 2 κ = -(4 * κ) by unfold dopplerDetuning; ring,
      abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hgap : 7.99 ≤ 1 * 2 ^ 2 / (1/2) - 3 / 2 * |dopplerDetuning 1 (1/2) 2 κ| := by
    linarith
  obtain ⟨ψ, hψ, hi⟩ := exists_ladderSolution ω Ω φ ![1, 0]
  have ha : ‖embed ![1, 0]‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    simp [norm_embed_sq]
  obtain ⟨he, hl⟩ := splitter_one_percent hΔ hcal (braggFreq_zero ..) (braggFreq_one ..)
    (hgap.trans (le_abs_braggFreq_neg_one ..)) (hgap.trans (le_abs_braggFreq_two ..)) hψ hi ha
  have hb := he.trans (by norm_num : (0.00995 : ℝ) ≤ 0.01)
  refine ⟨ψ, ⟨hψ, hi, hb, hl, fun n hn => ?_⟩, fun χ hχ => hχ.1.unique hψ (hχ.2.1.trans hi.symm)⟩
  have hs : ‖embed (splitter θ *ᵥ ![1, 0])‖ = 1 := by
    rw [← pulse_half θ one_pos (one_mul (Real.pi / 2)), norm_embed_pulse θ _ (by norm_num), ha]
  have hhalf : ‖embed (splitter θ *ᵥ ![1, 0]) n‖ ^ 2 = 1 / 2 := by
    rcases hn with rfl | rfl <;>
      simp [splitter, norm_ph, div_pow, Real.sq_sqrt, sq_abs] <;> norm_num
  rw [← hhalf]
  exact (rung_population_sub_le ((hψ.norm_eq _).trans (hi ▸ ha)) hs n).trans hb

end Populations

end PhyslibQuantumMechanics.Bragg
