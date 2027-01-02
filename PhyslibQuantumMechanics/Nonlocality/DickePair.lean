/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.QubitBorn
import Mathlib.Data.Nat.Choose.Sum

/-!
# Two-spin states of a symmetric preparation

An amplitude for each computational string depends only on the number
of down spins. Singling out any ordered pair leaves the same two-spin
density matrix. The trace over the other spins is a single binomial sum.
In particular the ten-spin example below needs nine terms per entry.
-/

namespace PhyslibQuantumMechanics.Dicke

open Matrix TwoQubit Finset
open scoped ComplexOrder

noncomputable section

abbrev Bits (n : ℕ) := Fin n → Fin 2

/-- Number of down spins. -/
def weight {ι : Type*} [Fintype ι] (x : ι → Fin 2) := ∑ i, (x i).val

variable {n : ℕ}

private def subsets (n : ℕ) : Bits n ≃ Finset (Fin n) where
  toFun x := univ.filter (fun i => x i = 1)
  invFun s i := if i ∈ s then 1 else 0
  left_inv x := by
    funext i
    simp
    split <;> omega
  right_inv s := by ext; simp

theorem sum_weight {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ∑ x : Bits n, f (weight x) =
      ∑ k ∈ range (n + 1), n.choose k • f k := by
  have h (x : Bits n) : weight x = ((subsets n) x).card := by
    simp only [weight, subsets, Equiv.coe_fn_mk, card_filter]
    exact sum_congr rfl fun i _ => by split <;> omega
  simp_rw [h]
  rw [(subsets n).sum_comp (fun s => f s.card)]
  simpa using sum_powerset_apply_card (x := (univ : Finset (Fin n))) f

/-- Two distinguished sites followed by n spectator sites. -/
abbrev Sites (n : ℕ) := Option (Option (Fin n))

theorem size (n : ℕ) : Fintype.card (Sites n) = n + 2 := by
  simp [Sites]

private def pack {n : ℕ} : Pair × Bits n ≃ (Sites n → Fin 2) where
  toFun z
    | none => z.1.1
    | some none => z.1.2
    | some (some i) => z.2 i
  invFun x := ((x none, x (some none)), fun i => x (some (some i)))
  left_inv _ := rfl
  right_inv x := by
    funext i
    rcases i with _|(_|i) <;> rfl

/-- Assign the first two positions to any two distinct labelled sites. -/
theorem choose_pair (i j : Sites n) (h : i ≠ j) :
    ∃ e : Equiv.Perm (Sites n), e none = i ∧ e (some none) = j := by
  let s := Equiv.swap none i
  have e : s (some none) ≠ i := by
    rw [show i = s none from (Equiv.swap_apply_left ..).symm]
    exact s.injective.ne (by simp)
  refine ⟨s.trans (Equiv.swap (s (some none)) j), ?_, ?_⟩
  · simp only [Equiv.trans_apply, s, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne e.symm h
  · exact Equiv.swap_apply_left ..

def down (p : Pair) : ℕ := p.1.val + p.2.val

/-- Rows are the selected pair and columns the remaining string.
The permutation e places the selected sites first. -/
def amplitudes (e : Equiv.Perm (Sites n)) (f : ℕ → ℂ) : Matrix Pair (Bits n) ℂ :=
  of fun p r => f (weight (pack (p,r) ∘ e.symm))

theorem amplitudes_eq (e : Equiv.Perm (Sites n)) (f : ℕ → ℂ) (p : Pair) (r : Bits n) :
    amplitudes e f p r = f (down p + weight r) := by
  have he := e.symm.sum_comp (fun i => (pack (p,r) i).val)
  simp only [amplitudes, of_apply, weight, Function.comp_apply]
  rw [he, Fintype.sum_option, Fintype.sum_option, ← add_assoc]
  rfl

/-- Unnormalised partial trace in the computational basis. -/
def marginal (n : ℕ) (f : ℕ → ℂ) : PairOp :=
  of fun p q => ∑ k ∈ range (n+1),
    n.choose k • (f (down p + k) * star (f (down q + k)))

theorem partial_trace (e : Equiv.Perm (Sites n)) (f : ℕ → ℂ) :
    amplitudes e f * (amplitudes e f)ᴴ = marginal n f := by
  ext p q
  simp only [Matrix.mul_apply, conjTranspose_apply, amplitudes_eq, marginal, of_apply]
  exact sum_weight n (fun k => f (down p + k) * star (f (down q + k)))

theorem positive (n : ℕ) (f : ℕ → ℂ) : (marginal n f).PosSemidef := by
  rw [← partial_trace (Equiv.refl _)]
  exact posSemidef_self_mul_conjTranspose _

/-- The trace fixes the normalisation on the full spin space. -/
theorem norm_sum (n : ℕ) (f : ℕ → ℂ) :
    ∑ x : Sites n → Fin 2, Complex.normSq (f (weight x)) = (marginal n f).trace.re := by
  rw [← pack.sum_comp (fun x : Sites n → Fin 2 => Complex.normSq (f (weight x))),
    ← partial_trace (Equiv.refl _)]
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
    Fintype.sum_prod_type, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rfl

end
end PhyslibQuantumMechanics.Dicke
