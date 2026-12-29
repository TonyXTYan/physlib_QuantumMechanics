/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.NumberSSR

/-!
# When a local particle number supplies a hidden variable

If Alice's basis label is classical after local dephasing, its distribution
is independent of both settings. Alice's response is the diagonal of her
effect. Bob's response is the Born rule in his conditional state, which
may retain arbitrary coherence. Zero-probability labels can be assigned
any normalised response.

This gives a local plan even for mixed states and degenerate number sectors
at Bob. With one mode at Alice it applies in particular to every
superposition ∑ cₖ |k,N−k⟩ and every mixture of these states.
-/

namespace PhyslibQuantumMechanics.NumberSSR

open Matrix MeasureTheory
open scoped ComplexOrder Kronecker

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {n : ι → ℕ} {m : κ → ℕ} {ρ : Matrix (ι × κ) (ι × κ) ℂ}

/-- Bob's subnormalised state at Alice's basis label i. -/
def block (ρ : Matrix (ι × κ) (ι × κ) ℂ) (i : ι) : Matrix κ κ ℂ :=
  ρ.submatrix (Prod.mk i) (Prod.mk i)

omit [DecidableEq ι] [DecidableEq κ] in
theorem sum_block_trace (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    ∑ i, (block ρ i).trace.re = ρ.trace.re := by
  simp only [trace, block, diag_apply, submatrix_apply, Fintype.sum_prod_type, Complex.re_sum]

/-- Explicit decomposition into Alice's diagonal response and Bob's
subnormalised conditional probabilities. -/
theorem table_of_classical_left (A : Test n) (B : Test m)
    (hc : ∀ i j, i.1 ≠ j.1 → ρ i j = 0) (x y a b : Bool) :
    table ρ A B x y a b =
      ∑ i, (A.effect x a i i).re * (block ρ i * B.effect y b).trace.re := by
  simp only [table, trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, block, submatrix_apply]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (A.effect x a i i).im = 0 :=
    (Complex.nonneg_iff.mp (A.positive x a).diag_nonneg).2.symm
  rw [← sub_zero ((A.effect x a i i).re * _), ← zero_mul ((∑ k, ∑ l,
    ρ (i,k) (i,l) * B.effect y b l k).im), ← hi, ← Complex.mul_re]
  apply congrArg Complex.re
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  · intro j _ hj
    exact Finset.sum_eq_zero fun l _ => by
      rw [hc (i,k) (j,l) (Ne.symm hj), zero_mul]
  · simp

private def diagonalResponse [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (A : Test n) : Fine.Response ι where
  mass x a i := (A.effect x a i i).re
  measurable _ _ := measurable_of_finite _
  nonneg x a _ := (Complex.nonneg_iff.mp (A.positive x a).diag_nonneg).1
  total x i := by
    rw [← Complex.re_sum, ← Matrix.sum_apply, A.complete, one_apply_eq, Complex.one_re]

private def conditionalResponse [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (B : Test m) (hρ : ρ.PosSemidef) : Fine.Response ι where
  mass y b i := if (block ρ i).trace.re = 0 then 1 / 2
    else (block ρ i * B.effect y b).trace.re / (block ρ i).trace.re
  measurable _ _ := measurable_of_finite _
  nonneg y b i := by
    have hp : (block ρ i).PosSemidef := hρ.submatrix _
    split
    · norm_num
    · exact div_nonneg (trace_mul_nonneg hp (B.positive y b))
        (Complex.nonneg_iff.mp hp.trace_nonneg).1
  total y i := by
    by_cases hi : (block ρ i).trace.re = 0
    · norm_num [hi]
    simp only [hi, ↓reduceIte]
    rw [← Finset.sum_div, ← Complex.re_sum, ← trace_sum, ← Finset.mul_sum,
      B.complete, mul_one, div_self hi]

private theorem local_of_classical_left (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (A : Test n) (B : Test m) (hc : ∀ i j, i.1 ≠ j.1 → ρ i j = 0) :
    table ρ A B ∈ Fine.localPolytope := by
  let : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have hp (i : ι) : (block ρ i).PosSemidef := hρ.submatrix _
  have hw (i : ι) := (Complex.nonneg_iff.mp (hp i).trace_nonneg).1
  let μ := PMF.ofFintype (fun i => ENNReal.ofReal (block ρ i).trace.re) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), sum_block_trace,
      ht, Complex.one_re, ENNReal.ofReal_one])
  apply Fine.HasJoint.mem_localPolytope
  apply Fine.joint_of_responses (diagonalResponse A) (conditionalResponse B hρ) μ.toMeasure
  intro x y a b
  rw [table_of_classical_left A B hc, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.real, PMF.toMeasure_apply_singleton μ i (measurableSet_singleton _)]
  simp only [μ, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw i), smul_eq_mul,
    diagonalResponse, conditionalResponse]
  by_cases hi : (block ρ i).trace.re = 0
  · have he : block ρ i = 0 := (hp i).trace_eq_zero_iff.mp
      (Complex.ext hi (Complex.nonneg_iff.mp (hp i).trace_nonneg).2.symm)
    simp [he]
  · rw [ite_eq_right hi]
    field_simp

/-- A classical label on Alice's side after local dephasing suffices
for locality. Bob's conditional state need not be diagonal. -/
theorem local_of_dephase_classical_left (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (A : Test n) (B : Test m) (hc : ∀ i j, i.1 ≠ j.1 → dephase n m ρ i j = 0) :
    table ρ A B ∈ Fine.localPolytope := by
  rw [← table_dephase]
  exact local_of_classical_left (dephase_positive n m hρ) ((dephase_trace n m ρ).trans ht) A B hc

/-- Locality when every coherence between distinct joint basis states is
removed by the superselection rule. -/
theorem local_of_dephase_diagonal (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (A : Test n) (B : Test m) (hd : ∀ i j, i ≠ j → dephase n m ρ i j = 0) :
    table ρ A B ∈ Fine.localPolytope :=
  local_of_dephase_classical_left hρ ht A B fun i j h => hd i j (mt (congrArg Prod.fst) h)

/-- A single mode at Alice suffices for locality. No hypothesis is needed on
total number, purity or Bob's number degeneracy. -/
theorem local_of_injective (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (A : Test n) (B : Test m) (hn : Function.Injective n) :
    table ρ A B ∈ Fine.localPolytope := by
  refine local_of_dephase_classical_left hρ ht A B fun i j h => ?_
  simp [dephase, show n i.1 ≠ n j.1 from mt (@hn _ _) h]

/-- Exact maximum over all such binary POVMs, including deterministic ones. -/
theorem maximum (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hn : Function.Injective n) (m : κ → ℕ) :
    IsGreatest {s : ℝ | ∃ (A : Test n) (B : Test m),
      s = |Fine.score (table ρ A B) false false|} 2 := by
  constructor
  · exact ⟨.constant n, .constant m, by rw [constant_score n m ht, abs_of_pos (by norm_num)]⟩
  · rintro s ⟨A, B, rfl⟩
    exact (Fine.local_constraints (local_of_injective hρ ht A B hn)).2.2 false false

end
end PhyslibQuantumMechanics.NumberSSR
