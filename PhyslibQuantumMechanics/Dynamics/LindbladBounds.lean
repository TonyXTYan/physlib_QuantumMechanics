/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.LindbladChannel
import QuantumInfo.Channels.Dual

/-!
# Stability of open quantum dynamics

## Overview

Two states subject to the same Markovian evolution become no more
distinguishable. A uniform bound on the residual in the master equation
also gives an error bound on a proposed trajectory. Propagate the
trajectory from time `s` to the final time `t` using the exact channel.
Its derivative with respect to `s` is the channel applied to the residual,
so the accumulated error grows at most linearly with the duration.

## Key results

* `traceNorm_map_le` gives trace-norm contraction for every quantum channel
  between finite spaces, including on non-Hermitian inputs.
* `traceNorm_evolve_sub_le` gives contraction for the Lindblad equation.
* `traceNorm_sub_evolve_le` bounds an approximate solution in terms of the
  initial error and a uniform bound on its residual.

## Hypotheses

The output space is nonempty. For the evolution, take a finite system, a
Hermitian Hamiltonian in angular-frequency units, a finite family of jumps
and a nonnegative time. The Hamiltonian and jumps are fixed. The error bounds
use the trace norm, twice the usual trace distance between density matrices.
-/

namespace PhyslibQuantumMechanics.Lindblad

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
local notation "M" => Matrix ι ι ℂ

/-- Expectation against a bound on the operator norm of a measurement. -/
theorem norm_trace_mul_le (X ρ : M) : ‖(X * ρ).trace‖ ≤ ‖X‖ * ρ.traceNorm :=
  (abs_trace_le_traceNorm _).trans (traceNorm_mul_le_opNorm_traceNorm X ρ)

private theorem traceNorm_witness [Nonempty ι] (X : M) :
    ∃ U : M, ‖U‖ = 1 ∧ (U * X).trace.re = X.traceNorm := by
  classical
  obtain ⟨U, hU⟩ := (traceNorm_eq_max_re_tr_U X).left
  -- The witness uses classical decidable equality. Transfer it to the local instance.
  have hu (d : DecidableEq ι) : U.val ∈ @unitaryGroup ι d _ ℂ _ _ := by
    rw [Subsingleton.elim d (fun a b : ι => Classical.propDecidable (a = b))]
    exact U.property
  exact ⟨U.val, CStarRing.norm_of_mem_unitary (hu inferInstance), hU⟩

/-- The dual of a trace-preserving quantum channel is completely positive
and fixes the identity. Pulling a unitary test back through the dual can
therefore only decrease its operator norm. -/
theorem traceNorm_map_le {ο : Type*} [Fintype ο] [DecidableEq ο] [Nonempty ο]
    (Φ : CPTPMap ι ο) (ρ : M) : (Φ.map ρ).traceNorm ≤ ρ.traceNorm := by
  obtain ⟨U, hnorm, hU⟩ := traceNorm_witness (Φ.map ρ)
  have h₁ : Φ.map.dual 1 = 1 := Φ.TP.dual
  have h₂ : ‖Φ.map.dual U‖ ≤ 1 :=
    (MatrixMap.cp_subunital_opNorm_le_one Φ.cp.dual h₁.le U).trans_eq hnorm
  rw [← hU, trace_mul_comm, MatrixMap.Dual.trace_eq, trace_mul_comm]
  exact (Complex.re_le_norm _).trans <| (norm_trace_mul_le _ _).trans <|
    mul_le_of_le_one_left (traceNorm_nonneg _) h₂

variable [Nonempty ι]

/-- The forward evolution contracts the trace norm, even on
unnormalised or non-Hermitian inputs. -/
theorem traceNorm_evolve_le {H : M} (hH : H.IsHermitian) (J : κ → M)
    {t : ℝ} (ht : 0 ≤ t) (ρ : M) : (evolve H J t ρ).traceNorm ≤ ρ.traceNorm :=
  traceNorm_map_le (channel hH J ht) ρ

/-- Trace-distance contraction for two states under the same evolution. -/
theorem traceNorm_evolve_sub_le {H : M} (hH : H.IsHermitian) (J : κ → M)
    {t : ℝ} (ht : 0 ≤ t) (ρ σ : M) :
    (evolve H J t ρ - evolve H J t σ).traceNorm ≤ (ρ - σ).traceNorm := by
  rw [← map_sub]
  exact traceNorm_evolve_le hH J ht _

/-- Compare a measurement made on either of two initial matrices. -/
theorem expectation_evolve_sub_le {H : M} (hH : H.IsHermitian) (J : κ → M)
    {t : ℝ} (ht : 0 ≤ t) (X ρ σ : M) :
    ‖(X * evolve H J t ρ).trace - (X * evolve H J t σ).trace‖ ≤
      ‖X‖ * (ρ - σ).traceNorm := by
  rw [← trace_sub, ← Matrix.mul_sub]
  exact (norm_trace_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (traceNorm_evolve_sub_le hH J ht _ _) (norm_nonneg X))

private theorem transport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (D : E →L[ℂ] E) (t : ℝ) {f : ℝ → E} {f' : E} {s : ℝ} {u : Set ℝ}
    (hf : HasDerivWithinAt f f' u s) :
    HasDerivWithinAt (fun r : ℝ => exp (((t - r : ℝ) : ℂ) • D) (f r))
      (exp (((t - s : ℝ) : ℂ) • D) (f' - D (f s))) u s := by
  let L := (ContinuousLinearMap.restrictScalarsIsometry ℂ E E ℝ ℝ).toContinuousLinearMap
  have h := Dynamics.hasDerivAt_comp_ofReal
    (hasDerivAt_exp_smul_const (𝕂 := ℂ) D ((t - s : ℝ) : ℂ))
  have hr := h.scomp s ((hasDerivAt_id' s).const_sub t)
  have hprod := (L.hasFDerivAt.comp_hasDerivAt s hr).hasDerivWithinAt.clm_apply hf
  apply hprod.congr_deriv
  simp only [Function.comp_apply, neg_smul, one_smul, map_neg, map_add, sub_eq_neg_add]
  rfl

/-- The mean-value bound for the trace norm. The usual mean-value theorem
is applied to the unitary test attaining the final trace norm. -/
private theorem traceNorm_segment {f f' : ℝ → M} {t C : ℝ} (ht : 0 ≤ t)
    (hd : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt f (f' s) (Set.Icc 0 t) s)
    (hb : ∀ s ∈ Set.Ico 0 t, (f' s).traceNorm ≤ C) :
    (f t - f 0).traceNorm ≤ C * t := by
  obtain ⟨U, hnorm, hU⟩ := traceNorm_witness (f t - f 0)
  let L := ((Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap.comp
    (ContinuousLinearMap.mul ℂ M U)).restrictScalars ℝ
  have hL : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt (fun r => L (f r))
      (L (f' s)) (Set.Icc 0 t) s :=
    fun s hs => L.hasFDerivAt.comp_hasDerivWithinAt s (hd s hs)
  have hL' : ∀ s ∈ Set.Ico 0 t, ‖L (f' s)‖ ≤ C := by
    intro s hs
    exact (norm_trace_mul_le U (f' s)).trans (by
      rw [hnorm, one_mul]
      exact hb s hs)
  rw [← hU, Matrix.mul_sub, trace_sub]
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hL hL' t (Set.right_mem_Icc.mpr ht)
  rw [sub_zero] at h
  exact (Complex.re_le_norm _).trans h

/-- A uniform trace-norm residual `ε` and initial error `δ` give an error
at most `εt + δ` at the end of the interval. The candidate trajectory
need not stay positive. -/
theorem traceNorm_sub_evolve_le {H : M} (hH : H.IsHermitian) (J : κ → M)
    {t ε : ℝ} (ht : 0 ≤ t) {f f' : ℝ → M} (ρ : M)
    (hd : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt f (f' s) (Set.Icc 0 t) s)
    (hb : ∀ s ∈ Set.Ico 0 t, (f' s - generator H J (f s)).traceNorm ≤ ε) :
    (f t - evolve H J t ρ).traceNorm ≤ ε * t + (f 0 - ρ).traceNorm := by
  let g := fun s => evolve H J (t - s) (f s)
  let g' := fun s => evolve H J (t - s) (f' s - generator H J (f s))
  have hg : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt g (g' s) (Set.Icc 0 t) s :=
    fun s hs => transport (generator H J) t (hd s hs)
  have hg' : ∀ s ∈ Set.Ico 0 t, (g' s).traceNorm ≤ ε := fun s hs =>
    (traceNorm_evolve_le hH J (sub_nonneg.mpr hs.2.le) _).trans (hb s hs)
  have h : (f t - evolve H J t (f 0)).traceNorm ≤ ε * t := by
    simpa [g] using traceNorm_segment ht hg hg'
  rw [← sub_add_sub_cancel (f t) (evolve H J t (f 0)) (evolve H J t ρ)]
  exact (traceNorm_add_le _ _).trans
    (add_le_add h (traceNorm_evolve_sub_le hH J ht _ _))

end

end PhyslibQuantumMechanics.Lindblad
