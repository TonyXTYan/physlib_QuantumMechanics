/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.LadderCutoff
import PhyslibQuantumMechanics.Dynamics.LightLadder
import PhyslibQuantumMechanics.Dynamics.TwoBeams
import PhyslibQuantumMechanics.Dynamics.TimeDependent
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Existence on the infinite Bragg ladder

## Overview

The kinetic frequencies grow quadratically with momentum. In the interaction picture the free
phases drop out and only a bounded coupling remains. Its action on a continuous path is continuous
even if the phases turn arbitrarily fast on the distant rungs.

To get a derivative in the norm of the whole ladder, first evolve the initial *velocity* in this
picture. Integrate that velocity in the original frame. On every rung the difference between the
velocity and the right hand side of the equation has zero derivative and starts at zero.

## Key results

* `exists_diagonal_evolution` : a real diagonal Hamiltonian with an arbitrary bounded coupling.
* `exists_ladderSolution` : a square Bragg pulse has a strong solution for any initial amplitudes
  on the two resonant rungs, for all real times.
* `existsUnique_ladderSolution_cutoff` : for every finite start the unique solution is approximated
  by the finite matrix exponential with an error bounded by the integrated edge amplitudes.

## Hypotheses

The frequencies and coupling are constant in time. In the general statement the initial amplitudes
multiplied by their frequencies must be square summable. Every finitely supported start meets this
condition. The Bragg application uses the effective one-level lattice of `BraggLadder`.
-/

namespace PhyslibQuantumMechanics.Bragg

open Complex Filter MeasureTheory PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Rabi
open scoped Topology

noncomputable section

variable (ω : ℤ → ℝ)

/-- Free phases on all rungs, with positive sign for the change to the interaction picture. -/
def freePhase (t : ℝ) : Ladder →L[ℂ] Ladder :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => ph (ω n * t) * x n, memℓp_gen (by
        simpa [norm_mul, norm_ph] using summable_norm_sq x)⟩
      map_add' := fun x y => by ext n; exact mul_add _ _ _
      map_smul' := fun c x => by ext n; exact mul_left_comm _ _ _ } 1 fun x => by
    rw [one_mul]
    refine le_of_sq_le_sq (le_of_eq ?_) (norm_nonneg _)
    refine (hasSum_norm_sq _).unique ?_
    refine (hasSum_norm_sq x).congr_fun ?_
    intro n
    change ‖ph (ω n * t) * x n‖ ^ 2 = ‖x n‖ ^ 2
    rw [norm_mul, norm_ph, one_mul]

/-- The free change of frame multiplies each rung by its own phase. -/
@[simp] lemma freePhase_apply (t : ℝ) (x : Ladder) (n : ℤ) :
    freePhase ω t x n = ph (ω n * t) * x n := rfl

/-- The free change of frame preserves the norm of every square-summable state. -/
@[simp] lemma norm_freePhase (t : ℝ) (x : Ladder) : ‖freePhase ω t x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  refine (hasSum_norm_sq _).unique ((hasSum_norm_sq x).congr_fun ?_)
  intro n
  rw [freePhase_apply, norm_mul, norm_ph, one_mul]

/-- Free phases act continuously on each fixed state even for unbounded frequencies. -/
lemma continuous_freePhase (x : Ladder) : Continuous fun t => freePhase ω t x := by
  apply continuous_iff_continuousAt.2
  intro s
  let F (n : ℤ) (t : ℝ) := ‖ph (ω n * t) * x n - ph (ω n * s) * x n‖ ^ 2
  have cont : Continuous fun t => ∑' n, F n t := by
    refine continuous_tsum (fun n => by unfold F ph; fun_prop)
      ((summable_norm_sq x).mul_left 4) ?_
    intro n t
    unfold F
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := norm_sub_le (ph (ω n * t) * x n) (ph (ω n * s) * x n)
    rw [norm_mul, norm_mul, norm_ph, norm_ph, one_mul] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by nlinarith)
  have eq : (fun t => ‖freePhase ω t x - freePhase ω s x‖) =
      fun t => Real.sqrt (∑' n, F n t) := by
    funext t
    change _ = Real.sqrt (∑' n, ‖(freePhase ω t x - freePhase ω s x) n‖ ^ 2)
    rw [(hasSum_norm_sq _).tsum_eq, Real.sqrt_sq (norm_nonneg _)]
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have h : Continuous (fun t => ‖freePhase ω t x - freePhase ω s x‖) := eq.symm ▸ cont.sqrt
  simpa only [sub_self, norm_zero] using h.tendsto s

/-- Passing to the interaction picture preserves continuity of any ladder trajectory. -/
lemma continuous_freePhase_path {x : ℝ → Ladder} (hx : Continuous x) :
    Continuous fun t => freePhase ω t (x t) := by
  apply continuous_iff_continuousAt.2
  intro s
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hx' := tendsto_iff_norm_sub_tendsto_zero.1 (hx.tendsto s)
  have hp := tendsto_iff_norm_sub_tendsto_zero.1 ((continuous_freePhase ω (x s)).tendsto s)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) (by simpa using hx'.add hp)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (freePhase ω t (x s)) _).trans
    (by rw [← map_sub, norm_freePhase])

private lemma continuous_freePhase_neg_path {x : ℝ → Ladder} (hx : Continuous x) :
    Continuous fun t => freePhase ω (-t) (x t) := by
  have h := (continuous_freePhase_path ω (x := fun t => x (-t)) (by fun_prop)).comp
    (continuous_neg : Continuous fun t : ℝ => -t)
  simpa only [Function.comp_def, neg_neg] using h

private lemma deriv_rung {x : ℝ → Ladder} {v : Ladder} {t : ℝ}
    (h : HasDerivAt x v t) (n : ℤ) : HasDerivAt (fun s => x s n) (v n) t :=
  ((lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h

/-- Evolving an arbitrary square-summable state in the interaction picture gives a
norm-continuous path with the correct derivative on each individual rung. -/
theorem exists_rung_evolution (B : Ladder →L[ℂ] Ladder) (x : Ladder) :
    ∃ y : ℝ → Ladder, y 0 = x ∧ Continuous y ∧ ∀ t n,
      HasDerivAt (fun s => y s n) (-I * ω n * y t n + B (y t) n) t := by
  let A (t : ℝ) : Ladder →L[ℝ] Ladder :=
    ((freePhase ω t).comp (B.comp (freePhase ω (-t)))).restrictScalars ℝ
  have cA : ∀ z : ℝ → Ladder, Continuous z → Continuous fun t => A t (z t) := by
    intro z hz
    exact continuous_freePhase_path ω (B.continuous.comp (continuous_freePhase_neg_path ω hz))
  have bA : ∀ t, ‖A t‖ ≤ ‖B‖ := fun t => by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
    change ‖freePhase ω t (B (freePhase ω (-t) z))‖ ≤ _
    rw [norm_freePhase]
    simpa only [norm_freePhase] using B.le_opNorm (freePhase ω (-t) z)
  obtain ⟨z, hz, dz⟩ := exists_solution_of_continuous_apply cA bA x
  have cz : Continuous z := continuous_iff_continuousAt.2 fun t => (dz t).continuousAt
  refine ⟨fun t => freePhase ω (-t) (z t), ?_, ?_, ?_⟩
  · ext n
    simp [hz]
  · exact continuous_freePhase_neg_path ω cz
  · intro t n
    have h := hasDerivAt_turning (-ω n) (deriv_rung (dz t) n)
    change HasDerivAt (fun s => ph (ω n * -s) * z s n) _ t
    simp only [mul_neg, neg_mul] at h ⊢
    refine h.congr_deriv ?_
    change _ + _ * (freePhase ω t (B (freePhase ω (-t) (z t))) n) = _
    simp only [freePhase_apply, Complex.ofReal_neg, mul_neg, neg_mul, ← mul_assoc, ph_neg_mul, one_mul]

/-- A diagonal Hamiltonian with real frequencies and a bounded, time-independent perturbation
has a strong solution for any start in the domain of the diagonal. Here `B` includes the
factor `-i` on the perturbation and `d` is the diagonal applied to the start. -/
theorem exists_diagonal_evolution (B : Ladder →L[ℂ] Ladder) (x d : Ladder)
    (hd : ∀ n, d n = ω n * x n) :
    ∃ ψ v : ℝ → Ladder, ψ 0 = x ∧ ∀ t, HasDerivAt ψ (v t) t ∧
      ∀ n, v t n = -I * ω n * ψ t n + B (ψ t) n := by
  obtain ⟨v, h0, cv, dv⟩ := exists_rung_evolution ω B ((-I) • d + B x)
  let ψ (t : ℝ) := x + ∫ s in (0 : ℝ)..t, v s
  have hψ : ψ 0 = x := by simp [ψ]
  have dψ : ∀ t, HasDerivAt ψ (v t) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (cv.intervalIntegrable 0 t)
      cv.aestronglyMeasurable.stronglyMeasurableAtFilter cv.continuousAt).const_add x
  refine ⟨ψ, v, hψ, fun t => ⟨dψ t, fun n => ?_⟩⟩
  let r (s : ℝ) := v s n - (-I * ω n * ψ s n + B (ψ s) n)
  have dr : ∀ s, HasDerivAt r 0 s := by
    intro s
    have dB : HasDerivAt (fun u => B (ψ u)) (B (v s)) s :=
      (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (dψ s)
    exact ((dv s n).sub (((deriv_rung (dψ s) n).const_mul (-I * ω n)).add
      (deriv_rung dB n))).congr_deriv (sub_self _)
  have ht : r t = r 0 := is_const_of_deriv_eq_zero
    (fun s => (dr s).differentiableAt) (fun s => (dr s).deriv) t 0
  apply sub_eq_zero.mp
  change r t = 0
  rw [ht]
  simp only [r, h0, hψ, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, hd, mul_assoc, sub_self]

/-- The momentum ladder with a constant drive has a strong solution for every start
in the domain of the diagonal kinetic energy. -/
theorem exists_ladderSolution_of_domain (Ω φ : ℝ) (x d : Ladder) (hd : ∀ n, d n = ω n * x n) :
    ∃ ψ : ℝ → Ladder, IsLadderSolution ω Ω φ ψ ∧ ψ 0 = x := by
  let B : Ladder →L[ℂ] Ladder :=
    (-I) • ((((Ω / 2 : ℝ) : ℂ) * ph φ) • step 1 + (((Ω / 2 : ℝ) : ℂ) * ph (-φ)) • step (-1))
  obtain ⟨ψ, v, h0, h⟩ := exists_diagonal_evolution ω B x d hd
  refine ⟨ψ, ⟨v, fun t => ⟨(h t).1, fun n => ?_⟩⟩, h0⟩
  rw [(h t).2 n]
  simp only [B, smul_apply, add_apply, lp.coeFn_add,
    lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, step_apply, sub_neg_eq_add, smul_eq_mul]
  ring_nf
  simp [I_sq]

/-- A square pulse on the infinite momentum ladder has a strong solution from every
superposition of rungs zero and one, with no growth constraint on the real frequencies. -/
theorem exists_ladderSolution (Ω φ : ℝ) (a : State) :
    ∃ ψ : ℝ → Ladder, IsLadderSolution ω Ω φ ψ ∧ ψ 0 = embed a := by
  let d := embed (fun i : Fin 2 => (ω i.val : ℂ) * a i)
  have hd : ∀ n, d n = ω n * embed a n := by
    intro n
    by_cases h0 : n = 0
    · simp [d, h0]
    by_cases h1 : n = 1
    · simp [d, h1]
    simp [d, embed_apply, h0, h1]
  exact exists_ladderSolution_of_domain ω Ω φ (embed a) d hd

/-- For every finite start, the exact finite matrix exponential approximates the unique
infinite-ladder solution. The estimate uses just the two edge amplitudes during the pulse.
Both evolutions use the same energy reference and phase convention. -/
theorem existsUnique_ladderSolution_cutoff (Ω φ : ℝ) {l u : ℤ} (hlu : l ≤ u)
    (a : CutoffState l u) :
    ∃! ψ : ℝ → Ladder, IsLadderSolution ω Ω φ ψ ∧ ψ 0 = cutoffEmbed a ∧
      ∀ t : ℝ, 0 ≤ t →
        ‖ψ t - cutoffEmbed (evol 1 (cutoffHamiltonian ω Ω φ) t a)‖ ≤
          |Ω| / 2 * ∫ s in (0 : ℝ)..t, edgeNorm (evol 1 (cutoffHamiltonian ω Ω φ) s a) := by
  let d := cutoffEmbed (l := l) (u := u) (fun i => (ω i.val : ℂ) * a i)
  have hd : ∀ n, d n = ω n * cutoffEmbed a n := by
    intro n
    simp only [d, cutoffEmbed_apply]
    split <;> simp
  obtain ⟨ψ, hψ, hi⟩ := exists_ladderSolution_of_domain ω Ω φ (cutoffEmbed a) d hd
  refine ⟨ψ, ⟨hψ, hi, fun t ht => ?_⟩, fun χ hχ => hχ.1.unique hψ (hχ.2.1.trans hi.symm)⟩
  exact norm_sub_cutoff_le hlu hψ (isCutoffSolution_evol ω Ω φ a) (by simp [hi]) ht

end

end PhyslibQuantumMechanics.Bragg
