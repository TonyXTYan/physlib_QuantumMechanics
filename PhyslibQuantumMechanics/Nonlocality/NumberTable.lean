/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.NumberSSR

/-!
# Born probabilities with local number sectors

The binary POVMs need only be positive and complete for normalisation
and no signalling. Number conservation then makes every joint probability
a sum of contributions from the pairs of local occupations. Each sector
retains its original weight, including sectors of weight zero.
-/

namespace PhyslibQuantumMechanics.NumberSSR

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {n : ι → ℕ} {m : κ → ℕ} {ρ : Matrix (ι × κ) (ι × κ) ℂ}

theorem marginal_left (ρ : Matrix (ι × κ) (ι × κ) ℂ) (A : Test n) (B : Test m)
    (x y a : Bool) :
    ∑ b, table ρ A B x y a b = (ρ * (A.effect x a ⊗ₖ (1 : Matrix κ κ ℂ))).trace.re := by
  rw [← B.complete y]
  simp only [table, Fintype.sum_bool, kronecker_add, mul_add, trace_add, Complex.add_re]

theorem marginal_right (ρ : Matrix (ι × κ) (ι × κ) ℂ) (A : Test n) (B : Test m)
    (x y b : Bool) :
    ∑ a, table ρ A B x y a b = (ρ * ((1 : Matrix ι ι ℂ) ⊗ₖ B.effect y b)).trace.re := by
  rw [← A.complete x]
  simp only [table, Fintype.sum_bool, add_kronecker, mul_add, trace_add, Complex.add_re]

/-- No dependence on the distant setting, before or after local dephasing. -/
theorem table_noSignalling (ρ : Matrix (ι × κ) (ι × κ) ℂ) (A : Test n) (B : Test m) :
    Fine.NoSignalling (table ρ A B) := by
  constructor <;> intros <;> simp only [marginal_left, marginal_right]

/-- Nonnegative, normalised outcome probabilities for each setting pair. -/
theorem table_valid (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (A : Test n) (B : Test m) :
    Fine.Valid (table ρ A B) := by
  refine ⟨fun x y a b => trace_mul_nonneg hρ
    ((A.positive x a).kronecker (B.positive y b)), fun x y => ?_⟩
  simp only [marginal_left]
  simp only [Fintype.sum_bool, ← Complex.add_re, ← trace_add,
    ← mul_add, ← add_kronecker]
  have h := A.complete x
  rw [Fintype.sum_bool] at h
  simp [h, ht]

/-- Joint number sectors represented by the chosen finite bases. -/
def sectors (n : ι → ℕ) (m : κ → ℕ) : Finset (ℕ × ℕ) :=
  Finset.univ.image (Prod.map n m)

/-- The subnormalised matrix on one sector, extended by zero elsewhere. -/
def sector (n : ι → ℕ) (m : κ → ℕ) (c : ℕ × ℕ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    Matrix (ι × κ) (ι × κ) ℂ :=
  of fun i j => if Prod.map n m i = c ∧ Prod.map n m j = c then ρ i j else 0

omit [DecidableEq ι] [DecidableEq κ] in
theorem sum_sectors (n : ι → ℕ) (m : κ → ℕ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    ∑ c ∈ sectors n m, sector n m c ρ = dephase n m ρ := by
  ext i j
  rw [Matrix.sum_apply, Finset.sum_eq_single (Prod.map n m i)]
  · simp [sector, dephase, Prod.ext_iff, eq_comm]
  · intro c _ hc
    simp [sector, Ne.symm hc]
  · exact fun h => (h (Finset.mem_image_of_mem _ (Finset.mem_univ i))).elim

/-- Full table as an unconditional sum over number sectors. -/
theorem table_sectors (ρ : Matrix (ι × κ) (ι × κ) ℂ) (A : Test n) (B : Test m) :
    table ρ A B = ∑ c ∈ sectors n m, table (sector n m c ρ) A B := by
  rw [← table_dephase ρ A B, ← sum_sectors]
  funext x y a b
  simp only [table, Finset.sum_apply, Finset.sum_mul, trace_sum, Complex.re_sum]

end
end PhyslibQuantumMechanics.NumberSSR
