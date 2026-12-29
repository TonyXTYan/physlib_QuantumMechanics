/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.AtomicPhysics.ShelvingTransient

/-!
# Accuracy of a single exponential for shelving

## Overview

A rate approximation would replace the instantaneous excited population
by its steady value times the population still on the driven transition.
It predicts exponential approach of the dark population to its steady
value at rate κ + βR, with R the scattering rate without shelving.
The exact three-level quantum evolution differs from this prediction
by at most 2β in absolute population at every time.

If repumping is turned off, the active population itself decays to zero
under any nonzero drive and positive leakage. This also gives the exact
total integrated bright rate in an indefinitely long experiment.

## Key results

* `dark_response` controls the rate approximation with repumping.
* `active_decay` gives an exponential envelope when there is no return.
* `dark_limit` and `bright_limit` give the corresponding limits.

## Hypotheses

Assume the full Markovian shelving model, an initial density matrix and
forward time. The bound 2β is useful primarily at small leakage. No
separation of optical and shelving time scales is assumed.
-/

namespace PhyslibQuantumMechanics.AtomicPhysics.Shelving

open Matrix Real Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

private theorem decay_comparison {f f' : ℝ → ℝ} {a T : ℝ}
    (hd : ∀ t, HasDerivAt f (f' t) t)
    (h : ∀ t, 0 ≤ t → f' t ≤ -a * f t) (hT : 0 ≤ T) :
    f T ≤ f 0 * exp (-a * T) := by
  have hg (t : ℝ) := (hd t).mul (((hasDerivAt_id' t).const_mul a).exp)
  have hm := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ))
    (f := fun t => f t * exp (a * t))
    (fun t _ => (hg t).continuousAt.continuousWithinAt)
    (fun t _ => (hg t).hasDerivWithinAt)
    (fun t ht => by
      have hf := mul_le_mul_of_nonneg_right (h t (interior_subset ht)) (exp_pos (a * t)).le
      linarith only [hf])
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  simpa using hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hT) hT

private theorem decay_upper {f g : ℝ → ℝ} {a ε T : ℝ} (ha : 0 ≤ a)
    (hd : ∀ t, HasDerivAt g (-a * f t) t)
    (h : ∀ t, 0 ≤ t → |g t - f t| ≤ ε) (hT : 0 ≤ T) :
    f T - f 0 * exp (-a * T) ≤ 2 * ε := by
  have hb := decay_comparison (a := a) (f := fun t => g t - ε)
    (f' := fun t => -a * f t) (fun t => (hd t).sub_const ε)
    (fun t ht => mul_le_mul_of_nonpos_left
      (sub_le_comm.mp (abs_le.mp (h t ht)).2) (neg_nonpos.mpr ha)) hT
  have hi := mul_le_mul_of_nonneg_right
    (sub_le_comm.mp (abs_le.mp (h 0 le_rfl)).2) (exp_pos (-a * T)).le
  linarith only [hb, hi, (abs_le.mp (h T hT)).1]

variable {Γ Δ Ω β κ T : ℝ} {A : Mat}

/-- For every initial state and duration, the error from using a
two-state rate equation for the dark population is at most 2β. -/
theorem dark_response (hΓ : 0 < Γ) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hκ : 0 < κ) (Δ Ω : ℝ) (hA : A.PosSemidef) (h1 : A.trace = 1) (hT : 0 ≤ T) :
    let Z := κ + β * scattering Γ Δ Ω
    let d := dark (stationary Γ Δ Ω β κ)
    |dark (flow Γ Δ Ω β κ A T) - d - (dark A - d) * exp (-Z * T)| ≤ 2 * β := by
  intro Z d
  let B := flow Γ Δ Ω β κ A
  let f := fun t => dark (B t) - d
  let g := fun t => f t - β * delay Γ Δ Ω (B t)
  have hZ : 0 < Z := add_pos_of_pos_of_nonneg hκ
    (mul_nonneg hβ.1 (mul_nonneg hΓ.le (div_nonneg (sq_nonneg _) (width_pos hΓ Δ Ω).le)))
  have he : Z * d = β * scattering Γ Δ Ω := by
    unfold d
    rw [stationary_dark hΓ hβ hκ]
    exact mul_div_cancel₀ _ hZ.ne'
  have hd (t : ℝ) : HasDerivAt g (-Z * f t) t := by
    have h := (dark_flow_deriv hΓ.le hβ hκ.le Δ Ω A t).sub_const d
    have h' := (delay_deriv hΓ hβ hκ.le Δ Ω hA.isHermitian h1 t).const_mul β
    convert h.sub h' using 1
    unfold f B
    unfold Z at he ⊢
    linear_combination he
  have hb (t : ℝ) (ht : 0 ≤ t) : |g t - f t| ≤ β := by
    obtain ⟨hp, hn⟩ := propagate_density Γ Δ Ω β κ ht hA h1
    have hdark : 0 ≤ dark (B t) := (hp.diag_nonneg (i := 2)).1
    have hf : |delay Γ Δ Ω (B t)| ≤ 1 :=
      (delay_bound hΓ Δ Ω hp hn).trans (sub_le_self _ hdark)
    unfold g
    rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul, abs_of_nonneg hβ.1]
    exact mul_le_of_le_one_right hβ.1 hf
  have upper := decay_upper hZ.le hd hb hT
  have lower := decay_upper (a := Z) (f := fun t => -f t) (g := -g)
    (ε := β) hZ.le (fun t => by simpa using (hd t).neg)
    (fun t ht => by rw [Pi.neg_apply, neg_sub_neg, abs_sub_comm]; exact hb t ht) hT
  have heq : f 0 = dark A - d := by simp [f, B]
  rw [heq] at upper lower
  change |f T - (dark A - d) * exp (-Z * T)| ≤ _
  exact abs_le.mpr ⟨by linarith only [lower], upper⟩

/-- No repumping. The bound also allows β = 1 by weighting the
transient correction by half the branching fraction. -/
theorem active_decay (hΓ : 0 < Γ) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (Δ Ω : ℝ) (hA : A.PosSemidef) (h1 : A.trace = 1) (hT : 0 ≤ T) :
    1 - dark (flow Γ Δ Ω β 0 A T) ≤
      3 * (1 - dark A) * exp (-(β * scattering Γ Δ Ω / 3) * T) := by
  let B := flow Γ Δ Ω β 0 A
  let u := fun t => 1 - dark (B t)
  let V := fun t => u t + β / 2 * delay Γ Δ Ω (B t)
  let R := scattering Γ Δ Ω
  let D := fun t => -β / 2 * (Γ * (B t 1 1).re + R * u t)
  have hd (t : ℝ) : HasDerivAt V (D t) t := by
    have h := (dark_flow_deriv hΓ.le hβ le_rfl Δ Ω A t).const_sub 1
    have h' := (delay_deriv hΓ hβ le_rfl Δ Ω hA.isHermitian h1 t).const_mul (β / 2)
    convert h.add h' using 1
    unfold D u B R
    ring
  have hv (t : ℝ) (ht : 0 ≤ t) : u t / 2 ≤ V t ∧ V t ≤ 3 * u t / 2 := by
    obtain ⟨hp, hn⟩ := propagate_density Γ Δ Ω β 0 ht hA h1
    have hu : |delay Γ Δ Ω (B t)| ≤ u t := delay_bound hΓ Δ Ω hp hn
    have hb : |β * delay Γ Δ Ω (B t)| ≤ u t := by
      rw [abs_mul, abs_of_nonneg hβ.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hβ.2).trans hu
    unfold V
    constructor <;> linarith only [abs_le.mp hb]
  have hR : 0 ≤ R := mul_nonneg hΓ.le (div_nonneg (sq_nonneg _) (width_pos hΓ Δ Ω).le)
  have hl (t : ℝ) (ht : 0 ≤ t) : D t ≤ -(β * R / 3) * V t := by
    have hpos : 0 ≤ (B t 1 1).re :=
      ((propagate_density Γ Δ Ω β 0 ht hA h1).1.diag_nonneg (i := 1)).1
    unfold D
    linarith only [mul_nonneg (mul_nonneg hβ.1 hΓ.le) hpos,
      mul_le_mul_of_nonneg_left (hv t ht).2 (mul_nonneg hβ.1 hR)]
  have hbound := (decay_comparison hd hl hT).trans
    (mul_le_mul_of_nonneg_right (hv 0 le_rfl).2 (exp_pos _).le)
  have hz : u 0 = 1 - dark A := by simp [u, B]
  rw [hz] at hbound
  change u T ≤ 3 * (1 - dark A) * exp (-(β * R / 3) * T)
  linarith only [hbound, (hv T hT).1]

/-- Without return, an arbitrarily weak but nonzero drive eventually
shelves the entire population if the leakage probability is positive. -/
theorem dark_limit (hΓ : 0 < Γ) (hβ : β ∈ Set.Ioc (0 : ℝ) 1) (Δ : ℝ)
    (hΩ : Ω ≠ 0) (hA : A.PosSemidef) (h1 : A.trace = 1) :
    Tendsto (fun t => dark (flow Γ Δ Ω β 0 A t)) atTop (𝓝 1) := by
  have hr : 0 < β * scattering Γ Δ Ω / 3 :=
    div_pos (mul_pos hβ.1 (mul_pos hΓ (excitation_pos hΓ Δ hΩ))) (by norm_num)
  have he : Tendsto (fun t => exp (-(β * scattering Γ Δ Ω / 3) * t)) atTop (𝓝 0) := by
    simp only [neg_mul]
    exact tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr (tendsto_id.const_mul_atTop hr))
  have hl : Tendsto (fun t => 1 - 3 * (1 - dark A) * exp (-(β * scattering Γ Δ Ω / 3) * t))
      atTop (𝓝 1) := by
    simpa using (he.const_mul (3 * (1 - dark A))).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact sub_le_comm.mp (active_decay hΓ ⟨hβ.1.le, hβ.2⟩ Δ Ω hA h1 ht)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    obtain ⟨hp, hn⟩ := propagate_density Γ Δ Ω β 0 ht hA h1
    exact (dark_le_trace hp).trans (by rw [hn, Complex.one_re])

/-- Without return, the integrated bright emission per atom initially
outside the dark level approaches (1 − β)/β. -/
theorem bright_limit (hΓ : 0 < Γ) (hβ : β ∈ Set.Ioc (0 : ℝ) 1) (Δ : ℝ)
    (hΩ : Ω ≠ 0) (hA : A.PosSemidef) (h1 : A.trace = 1) :
    Tendsto (fun t => ∫ s in (0 : ℝ)..t, brightRate Γ β (flow Γ Δ Ω β 0 A s)) atTop
      (𝓝 ((1 - β) / β * (1 - dark A))) := by
  simp only [bright_without_return_eq hΓ.le hβ]
  exact ((dark_limit hΓ hβ Δ hΩ hA h1).sub_const (dark A)).const_mul _

end
end PhyslibQuantumMechanics.AtomicPhysics.Shelving
