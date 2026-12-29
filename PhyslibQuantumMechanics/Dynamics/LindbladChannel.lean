/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.Lindblad
import QuantumInfo.Channels.Bundled

/-!
# A quantum channel for every forward time

## Overview

Write the Lindblad generator as `𝓛 ρ = Gρ + ρG† + ∑ₖ JₖρJₖ†`. A short step
`ρ ↦ (1 + hG)ρ(1 + hG)† + h ∑ₖ JₖρJₖ†` is completely positive. It differs from
`1 + h𝓛` by an explicit term of order `h²`. Subtract the identity, divide by
`h` and exponentiate for a time `t ≥ 0`. The subtraction becomes the positive
factor `exp(−t/h)`. The remaining exponential is a sum of completely positive
maps with nonnegative coefficients. Letting `h` decrease to zero gives the
exact channel, since the cone of positive Choi matrices is closed.

## Key results

* `isCompletelyPositive_exp_of_drift_gain` allows a general drift and completely
  positive gain, including conditional dynamics with loss of trace.
* `isCompletelyPositive_evolve` includes an untouched ancillary system of
  any finite size.
* `posSemidef_evolve` applies to a single input, normalised or otherwise.
* `channel` bundles the evolution as a `CPTPMap` from QuantumInfo.

## Hypotheses

The Hamiltonian is Hermitian, the state space and family of jumps are finite
and all coefficients are constant. Complete positivity is proved for forward
time. The auxiliary short step need not preserve trace.
-/

namespace PhyslibQuantumMechanics.Lindblad

open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

section Shift

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- The exponential series stays inside a closed cone containing the identity
and closed under multiplication. -/
private theorem exp_mem (S : Subsemiring A) (hc : IsClosed (S : Set A))
    (hs : ∀ {r : ℝ}, 0 ≤ r → ∀ {x : A}, x ∈ S → (r : ℂ) • x ∈ S)
    {x : A} (hx : x ∈ S) : exp x ∈ S := by
  refine (exp_series_hasSum_exp' (𝕂 := ℂ) x).mem hc ?_
  intro n
  simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using
    hs (inv_nonneg.mpr (Nat.cast_nonneg (n.factorial) : (0 : ℝ) ≤ _)) (S.pow_mem hx n)

/-- Correct a linear step in the cone by any fixed quadratic term. -/
private theorem exp_mem_of_step (S : Subsemiring A) (hc : IsClosed (S : Set A))
    (hs : ∀ {r : ℝ}, 0 ≤ r → ∀ {x : A}, x ∈ S → (r : ℂ) • x ∈ S)
    (D K : A) (step : ∀ h : ℝ, 0 < h → 1 + (h : ℂ) • (D + (h : ℂ) • K) ∈ S)
    {t : ℝ} (ht : 0 ≤ t) : exp ((t : ℂ) • D) ∈ S := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hlim : Tendsto (fun h : ℝ => exp ((t : ℂ) • (D + (h : ℂ) • K)))
      (𝓝[>] 0) (𝓝 (exp ((t : ℂ) • D))) := by
    have f : Continuous (fun h : ℝ => exp ((t : ℂ) • (D + (h : ℂ) • K))) := by fun_prop
    simpa only [ContinuousWithinAt, Complex.ofReal_zero, zero_smul, add_zero] using
      f.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  apply hc.mem_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hpos : 0 < h := hh
  set X := D + (h : ℂ) • K
  let r := t / h
  have eq : (t : ℂ) • X = ((-r : ℝ) : ℂ) • (1 : A) +
      (r : ℂ) • (1 + (h : ℂ) • X) := by
    have hrt : (r : ℂ) * (h : ℂ) = t := by exact_mod_cast div_mul_cancel₀ t hpos.ne'
    rw [smul_add (r : ℂ), smul_smul (r : ℂ), hrt, Complex.ofReal_neg, neg_smul, ← add_assoc,
      neg_add_cancel, zero_add]
  change exp ((t : ℂ) • X) ∈ S
  rw [eq, exp_add_of_commute ((Commute.one_left _).smul_left _)]
  refine S.mul_mem ?_ (exp_mem S hc hs (hs (div_nonneg ht hpos.le) (step h hpos)))
  rw [← Algebra.algebraMap_eq_smul_one, ← map_exp (algebraMap ℂ A) (continuous_algebraMap ℂ A),
    ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, Algebra.algebraMap_eq_smul_one]
  exact hs (Real.exp_pos _).le S.one_mem

end Shift

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

local notation "M" => Matrix ι ι ℂ
local notation "S" => M →L[ℂ] M

private def cp (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Subsemiring (Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) where
  carrier := {T | MatrixMap.IsCompletelyPositive T.toLinearMap}
  zero_mem' := MatrixMap.IsCompletelyPositive.zero ι ι
  one_mem' := MatrixMap.IsCompletelyPositive.id
  add_mem' := fun h₁ h₂ => MatrixMap.IsCompletelyPositive.add h₁ h₂
  mul_mem' := fun h₁ h₂ => MatrixMap.IsCompletelyPositive.comp h₂ h₁

private theorem cp_closed : IsClosed (cp ι : Set (S)) := by
  have h : Continuous (fun T : S => MatrixMap.choi_matrix T.toLinearMap) :=
    continuous_matrix fun ⟨a,b⟩ ⟨c,d⟩ =>
      (ContinuousLinearMap.apply ℂ M (Matrix.single b d 1)).continuous.matrix_elem a c
  have he : (cp ι : Set (S)) = (fun T : S => MatrixMap.choi_matrix T.toLinearMap) ⁻¹'
      {A | A.PosSemidef} := by
    ext T
    exact MatrixMap.choi_PSD_iff_CP_map T.toLinearMap
  rw [he]
  exact isClosed_setOfPred_posSemidef.preimage h

private theorem cp_smul {r : ℝ} (hr : 0 ≤ r) {T : S} (hT : T ∈ cp ι) :
    (r : ℂ) • T ∈ cp ι :=
  MatrixMap.IsCompletelyPositive.smul hT (show (0 : ℂ) ≤ r from ⟨hr, rfl⟩)

private def jump (A : M) : S :=
  ContinuousLinearMap.mulLeftRight ℂ M A Aᴴ

private theorem cp_jump (A : M) : jump A ∈ cp ι :=
  MatrixMap.conj_isCompletelyPositive A

/-- The term acting on a ket when no jump is recorded. -/
def drift (H : M) (J : κ → M) : M :=
  (-Complex.I) • H - (1 / 2 : ℂ) • ∑ k, (J k)ᴴ * J k

/-- The master equation as two drift terms plus the gain from jumps. -/
theorem generator_eq_drift {H : M} (hH : H.IsHermitian) (J : κ → M) (ρ : M) :
    generator H J ρ = drift H J * ρ + ρ * (drift H J)ᴴ + ∑ k, J k * ρ * (J k)ᴴ := by
  simp only [generator_apply, drift, conjTranspose_sub, conjTranspose_smul,
    conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose, hH.eq,
    star_neg, star_div₀, star_one, star_ofNat, Complex.star_def, Complex.conj_I,
    neg_neg, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc, smul_add, smul_sub,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum]
  simp only [neg_smul]
  abel

/-- A drift on both sides and a completely positive gain generate a
completely positive evolution for nonnegative times. This also covers
conditional evolutions that lose trace on an observed event. -/
theorem isCompletelyPositive_exp_of_drift_gain
    (D : S) (G : M) (A : S)
    (ha : MatrixMap.IsCompletelyPositive A.toLinearMap)
    (hd : ∀ ρ, D ρ = G * ρ + ρ * Gᴴ + A ρ)
    {t : ℝ} (ht : 0 ≤ t) :
    MatrixMap.IsCompletelyPositive (exp ((t : ℂ) • D)).toLinearMap := by
  refine exp_mem_of_step (cp ι) cp_closed cp_smul D (jump G) ?_ ht
  intro h hh
  have eq : 1 + (h : ℂ) • (D + (h : ℂ) • jump G) =
      jump (1 + (h : ℂ) • G) + (h : ℂ) • A := by
    ext1 ρ
    simp only [add_apply, smul_apply, one_apply_eq_self, hd, jump,
      ContinuousLinearMap.mulLeftRight_apply, conjTranspose_add, conjTranspose_one,
      conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
      smul_add]
    abel
  rw [eq]
  exact (cp ι).add_mem (cp_jump _) (cp_smul hh.le ha)

/-- The exponential is completely positive for nonnegative time. -/
theorem isCompletelyPositive_evolve {H : M} (hH : H.IsHermitian) (J : κ → M)
    {t : ℝ} (ht : 0 ≤ t) : MatrixMap.IsCompletelyPositive (evolve H J t).toLinearMap := by
  refine isCompletelyPositive_exp_of_drift_gain (generator H J) (drift H J)
    (∑ k, jump (J k)) ((cp ι).sum_mem fun k _ => cp_jump _) ?_ ht
  intro ρ
  rw [generator_eq_drift hH, _root_.sum_apply]
  rfl

/-- Every positive input remains positive for forward time. -/
theorem posSemidef_evolve {H : M} (hH : H.IsHermitian) (J : κ → M) {t : ℝ} (ht : 0 ≤ t)
    {ρ : M} (hρ : ρ.PosSemidef) : (evolve H J t ρ).PosSemidef :=
  (isCompletelyPositive_evolve hH J ht).IsPositive hρ

/-- Evolution as a completely positive trace-preserving map. -/
def channel {H : M} (hH : H.IsHermitian) (J : κ → M) {t : ℝ} (ht : 0 ≤ t) :
    CPTPMap ι ι where
  toLinearMap := (evolve H J t).toLinearMap
  cp := isCompletelyPositive_evolve hH J ht
  TP := trace_evolve_of_matrix H J t

/-- The underlying matrix map agrees with the exponential. -/
@[simp] theorem channel_map {H : M} (hH : H.IsHermitian) (J : κ → M) {t : ℝ} (ht : 0 ≤ t)
    (ρ : M) : (channel hH J ht).map ρ = evolve H J t ρ := rfl

end

end PhyslibQuantumMechanics.Lindblad
