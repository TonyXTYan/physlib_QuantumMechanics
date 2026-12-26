/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.LadderGenerator
import PhyslibQuantumMechanics.Dynamics.LadderRounding
import PhyslibQuantumMechanics.Dynamics.CutoffConvergence
import PhyslibQuantumMechanics.Dynamics.LadderExistence

/-!
# Time integration of a square Bragg mirror pulse

## Overview

Use units in which the shifted frequency at rung `n` is `4 n (n - 1)`. The drive is
`Ω = 2/5` and the duration is `5π/2`. Take 4096 equal steps using a rational
approximation to the duration. After each degree-24 Taylor polynomial, round the
real and imaginary parts down to multiples of `2⁻⁴⁸`. Only 32 rungs are retained.

## Key results

* `norm_sub_steps_le_of_budget` bounds the accumulated error without requiring a
  separate bound on the intermediate states.
* `mirror_time_error` bounds the distance to the exact finite evolution by `2 × 10⁻¹⁰`,
  including the error in the duration.
* `mirror_endpoint_error` encloses the time integration error of an independently computed endpoint.
* `mirror_integration` includes the cutoff error as well. The state is within
  `3 × 10⁻¹⁰` of the infinite ladder in the same frame.

## Hypotheses

The initial state is normalised and supported on rungs zero and one. The drive has
constant phase. The rounded algorithm evaluates each polynomial exactly before
rounding once. For a different implementation it suffices to bound the Euclidean
discrepancy at each step from the specified polynomial by `3 × 10⁻¹⁴`.
-/

namespace PhyslibQuantumMechanics.Bragg

open PhyslibQuantumMechanics.Dynamics

variable {l u : ℤ} {ω : ℤ → ℝ} {Ω φ h K δ : ℝ} {p N : ℕ}

/-- If the accumulated error budget for inputs of norm at most two is at most one,
all intermediate inputs stay in that ball for a normalised initial state. -/
theorem norm_sub_steps_le_of_budget {y : ℕ → CutoffState l u}
    (hK₀ : 0 ≤ K) (hK : ∀ x : CutoffState l u,
      ‖cutoffEmbed (gen 1 (cutoffHamiltonian ω Ω φ) x)‖ ≤ K * ‖cutoffEmbed x‖)
    (hh : 0 ≤ h) (hδ : 0 ≤ δ) (hn : ‖cutoffEmbed (y 0)‖ = 1)
    (hstep : ∀ n < N, ‖cutoffEmbed (y (n + 1) - ladderTaylor ω Ω φ p h (y n))‖ ≤ δ)
    (hb : (N : ℝ) * ((h * K) ^ (p + 1) / (p + 1).factorial * 2 + δ) ≤ 1) :
    ‖cutoffEmbed (evol 1 (cutoffHamiltonian ω Ω φ) ((N : ℝ) * h) (y 0)) - cutoffEmbed (y N)‖ ≤
      (N : ℝ) * ((h * K) ^ (p + 1) / (p + 1).factorial * 2 + δ) := by
  refine norm_sub_ladderTaylor_steps_le hK₀ hK hh ?_ hstep
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hnN
    have he := norm_sub_ladderTaylor_steps_le (N := n) (M := 2) hK₀ hK hh
      (fun i hi => ih i hi (hi.trans hnN)) (fun i hi => hstep i (hi.trans hnN))
    have hn' : (n : ℝ) ≤ N := by exact_mod_cast hnN.le
    have he' := he.trans ((mul_le_mul_of_nonneg_right hn' (by positivity)).trans hb)
    let z := evol 1 (cutoffHamiltonian ω Ω φ) ((n : ℝ) * h) (y 0)
    have hz : ‖cutoffEmbed z‖ = 1 := by
      simpa only [evol_zero, one_apply_eq_self, hn, z] using
        norm_cutoff_eq (isCutoffSolution_evol ω Ω φ (y 0)) ((n : ℝ) * h)
    rw [norm_sub_rev] at he'
    exact (norm_le_norm_sub_add (cutoffEmbed (y n)) (cutoffEmbed z)).trans
      ((add_le_add he' hz.le).trans_eq (by norm_num))

/-- Shifted kinetic frequencies in recoil units on resonance. -/
noncomputable def mirrorFreq (n : ℤ) : ℝ := 4 * n * ((n : ℝ) - 1)

/-- The duration of one step, with π rounded down to twenty decimal places. -/
noncomputable def mirrorStep : ℝ := 5 * 3.14159265358979323846 / (2 * 4096)

private lemma mirror_freq_bound (n : ℤ) (hn : n ∈ Set.Icc (-15 : ℤ) 16) :
    |mirrorFreq n| ≤ 960 := by
  have hl : -15 ≤ (n : ℝ) := by exact_mod_cast hn.1
  have hu : (n : ℝ) ≤ 16 := by exact_mod_cast hn.2
  unfold mirrorFreq
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ((n : ℝ) - 1 / 2)]

private lemma mirror_budget :
    (4096 : ℝ) * ((mirrorStep * (960 + |(2 : ℝ) / 5|)) ^ (24 + 1) /
      ((24 + 1 : ℕ).factorial : ℝ) * 2 + 3 / 10 ^ 14) ≤ 19 / 10 ^ 11 := by
  have ha : mirrorStep * (960 + |(2 : ℝ) / 5|) ≤ 1.85 := by norm_num [mirrorStep]
  have hp := pow_le_pow_left₀ (by unfold mirrorStep; positivity) ha 25
  have h25 : (25 : ℕ).factorial = 15511210043330985984000000 := by norm_num [Nat.factorial]
  rw [show (24 + 1 : ℕ) = 25 by rfl, h25]
  norm_num at hp ⊢
  linarith

/-- Compare a sequence of steps with the exact finite evolution at the exact mirror time.
Each step may deviate from the degree-24 polynomial by up to `3 × 10⁻¹⁴` in Euclidean norm. -/
theorem mirror_time_error {y : ℕ → CutoffState l u} (hl : -15 ≤ l) (hu : u ≤ 16)
    (hn : ‖cutoffEmbed (y 0)‖ = 1)
    (hs : ∀ n < 4096, ‖cutoffEmbed (y (n + 1) -
      ladderTaylor mirrorFreq (2 / 5) φ 24 mirrorStep (y n))‖ ≤ 3 / 10 ^ 14) :
    ‖cutoffEmbed (evol 1 (cutoffHamiltonian mirrorFreq (2 / 5) φ)
      (5 * Real.pi / 2) (y 0)) - cutoffEmbed (y 4096)‖ ≤ 2 / 10 ^ 10 := by
  let H := cutoffHamiltonian (l := l) (u := u) mirrorFreq (2 / 5) φ
  have hw : ∀ n ∈ Set.Icc l u, |mirrorFreq n| ≤ 960 :=
    fun n hn => mirror_freq_bound n ⟨hl.trans hn.1, hn.2.trans hu⟩
  have hB : ((4096 : ℕ) : ℝ) * ((mirrorStep * (960 + |(2 : ℝ) / 5|)) ^ (24 + 1) /
      ((24 + 1 : ℕ).factorial : ℝ) * 2 + 3 / 10 ^ 14) ≤ 19 / 10 ^ 11 := by
    exact_mod_cast mirror_budget
  have he := (norm_sub_steps_le_of_budget (by positivity)
    (norm_cutoff_gen_le _ _ (by norm_num : (0 : ℝ) ≤ 960) hw)
    (by unfold mirrorStep; positivity) (by norm_num) hn hs (hB.trans (by norm_num))).trans hB
  have ht : |5 * Real.pi / 2 - ((4096 : ℕ) : ℝ) * mirrorStep| ≤ 1 / 10 ^ 18 := by
    unfold mirrorStep
    rw [abs_le]
    push_cast
    constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]
  have hd := norm_sub_cutoff_evol_le (2 / 5) φ (by norm_num : (0 : ℝ) ≤ 960)
    hw (isCutoffSolution_evol mirrorFreq (2 / 5) φ (y 0))
    (5 * Real.pi / 2) (((4096 : ℕ) : ℝ) * mirrorStep)
  rw [evol_zero, one_apply_eq_self, hn] at hd
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (cutoffEmbed (evol 1 H (((4096 : ℕ) : ℝ) * mirrorStep) (y 0))) _).trans
    ((add_le_add (hd.trans (mul_le_mul_of_nonneg_left ht (by positivity))) he).trans ?_)
  norm_num

/-- On a fixed interval the rounded reference gives an enclosure for the
error of any other endpoint `z`. Both states must use the same energy reference. -/
theorem mirror_endpoint_error (φ : ℝ) (x : CutoffState l u) (z : Ladder)
    (hl : -15 ≤ l) (hu : u ≤ 16) (hn : ‖cutoffEmbed x‖ = 1) :
    |‖z - cutoffEmbed (evol 1 (cutoffHamiltonian mirrorFreq (2 / 5) φ)
      (5 * Real.pi / 2) x)‖ - ‖z - cutoffEmbed
      (roundedLadderIterate mirrorFreq (2 / 5) φ 24 mirrorStep x 4096)‖| ≤ 2 / 10 ^ 10 := by
  let y := roundedLadderIterate mirrorFreq (2 / 5) φ 24 mirrorStep x
  have hy : y 0 = x := roundedLadderIterate_zero _ _ _ _ _ _
  have he := mirror_time_error (y := y) (φ := φ) hl hu (by rw [hy, hn])
    (fun n _ => roundedLadderIterate_step_le _ _ _ _ _ _ n hl hu)
  rw [hy] at he
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left, norm_sub_rev]
  exact he

/-- The approximation after the entire mirror pulse, with 48 fractional bits
after each completed step and the same phase convention as the exact ladder. -/
noncomputable def mirrorReadout (φ : ℝ) (x : Ladder) : Ladder :=
  cutoffEmbed (roundedLadderIterate (l := -15) (u := 16) mirrorFreq (2 / 5) φ 24
    mirrorStep (fun i => x i.val) 4096)

/-- **Total state error**, including the neglected rungs, polynomial approximation,
rational duration and fixed-point rounding at the end of each time step. -/
theorem mirror_integration {ψ : ℝ → Ladder} (hψ : IsLadderSolution mirrorFreq (2 / 5) φ ψ)
    (hs : ∀ n ∉ Set.Icc (0 : ℤ) 1, ψ 0 n = 0) (hn : ‖ψ 0‖ = 1) :
    ‖ψ (5 * Real.pi / 2) - mirrorReadout φ (ψ 0)‖ ≤ 3 / 10 ^ 10 := by
  let x : CutoffState (-15) 16 := fun i => ψ 0 i.val
  have h0 : cutoffEmbed x = ψ 0 := by
    ext n
    rw [cutoffEmbed_apply]
    split
    · rfl
    · symm
      apply hs
      simp only [Set.mem_Icc] at *
      omega
  let y := roundedLadderIterate mirrorFreq (2 / 5) φ 24 mirrorStep x
  have hy : y 0 = x := roundedLadderIterate_zero _ _ _ _ _ _
  have he := mirror_time_error (y := y) (φ := φ) le_rfl le_rfl (by rw [hy, h0, hn])
    (fun n _ => roundedLadderIterate_step_le _ _ _ _ _ _ n le_rfl le_rfl)
  rw [hy] at he
  have hc : ‖ψ (5 * Real.pi / 2) - cutoffEmbed
      (evol 1 (cutoffHamiltonian mirrorFreq (2 / 5) φ) (5 * Real.pi / 2) x)‖ ≤
      1 / 10 ^ 10 := by
    refine (norm_sub_cutoff_le_factorial 15 (by norm_num) hψ
      (isCutoffSolution_evol _ _ _ x) (by simpa using h0.symm)
      (by norm_num at hs ⊢; exact hs) (by positivity)).trans ?_
    rw [hn, mul_one]
    have hp := pow_le_pow_left₀
      (by positivity : 0 ≤ |(2 : ℝ) / 5| / 2 * (5 * Real.pi / 2))
      (show |(2 : ℝ) / 5| / 2 * (5 * Real.pi / 2) ≤ 3.15 / 2 by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
        linarith [Real.pi_lt_d2]) 16
    refine (div_le_div_of_nonneg_right hp (by positivity)).trans ?_
    norm_num [Nat.factorial]
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (cutoffEmbed (evol 1 (cutoffHamiltonian mirrorFreq (2 / 5) φ) (5 * Real.pi / 2) x)) _).trans
    ((add_le_add hc he).trans (by norm_num))

/-- The initial plane wave on rung zero has an exact strong evolution with
the stated error guarantee for the rounded algorithm. -/
theorem exists_mirror_integration (φ : ℝ) :
    ∃ ψ : ℝ → Ladder, IsLadderSolution mirrorFreq (2 / 5) φ ψ ∧
      ψ 0 = lp.single 2 (0 : ℤ) (1 : ℂ) ∧
      ‖ψ (5 * Real.pi / 2) - mirrorReadout φ (ψ 0)‖ ≤ 3 / 10 ^ 10 := by
  let a : Rabi.State := fun i => if i = 0 then 1 else 0
  obtain ⟨ψ, hψ, hi⟩ := exists_ladderSolution mirrorFreq (2 / 5) φ a
  have hz : ψ 0 = lp.single 2 (0 : ℤ) (1 : ℂ) := by simp [hi, embed, a]
  refine ⟨ψ, hψ, hz, mirror_integration hψ ?_ ?_⟩
  · intro n hn
    rw [hz, single_apply', ite_eq_right]
    exact fun en => hn (by simp [en])
  · rw [hi]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [norm_embed_sq, a]

end PhyslibQuantumMechanics.Bragg
