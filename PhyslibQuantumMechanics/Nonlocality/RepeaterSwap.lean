/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.NetworkSwap

/-!
# Bell measurements and Pauli feedforward at a repeater

Each elementary pair is labelled by parity and phase bits, in the
convention of the four projectors in `Network.Swap`. A Bell measurement
on the inner qubits broadcasts the two bits before endpoint analysis.
Apply Z on the left endpoint for phase one and X on the right endpoint
for parity one. These operations may instead be tracked in a Pauli frame.

* `feedforward` calculates the corrected vector including its global sign.
* `branch_weight` shows that every middle outcome has probability 1/4
  for every pair of input labels.
* `transition` computes the joint probability of the announced bits
  and the corrected Bell label.

This is the ideal four-outcome instrument. A separate success flag can
be used if conditioning on success leaves the assumed link distribution
and this instrument unchanged.
-/

namespace PhyslibQuantumMechanics.Repeater

open Network Network.Swap CHSH
open scoped Fin.CommRing

noncomputable section

/-- Unnormalised outer vector after taking the partial inner product
with the announced Bell ket on the two middle qubits. -/
def branch (u v b : Bits) (ac : Bits) : ℝ :=
  ∑ i : Bit, ket u (ac.1,i) * ∑ j : Bit, ket b (i,j) * ket v (j,ac.2)

/-- Z on Alice and X on Charlie, both determined by the one public
Bell result. Addition on a bit is modulo two. -/
def correct (b : Bits) (f : Bits → ℝ) (ac : Bits) : ℝ :=
  sign (b.2 * ac.1) * f (ac.1, ac.2 + b.1)

private theorem ket_at (u : Bits) (x y : Bit) :
    ket u (x,y) = if y = x + u.1 then sign (u.2 * x) * s else 0 := by
  rcases u with ⟨p,q⟩
  fin_cases x <;> fin_cases y <;> fin_cases p <;> simp [ket]

private theorem row (u : Bits) (x : Bit) (f : Bit → ℝ) :
    ∑ y : Bit, ket u (x,y) * f y = sign (u.2 * x) * s * f (x + u.1) := by
  simp [ket_at, ite_mul]

private theorem sign_add (x y : Bit) : sign (x+y) = sign x * sign y := by
  fin_cases x <;> fin_cases y <;> norm_num [sign]

private theorem twice (x : Bit) : x + x = 0 := by fin_cases x <;> rfl

/-- The measurement bits disappear after the two local corrections.
Only the parity and phase sums of the unknown input errors remain.
The global sign has no effect on probabilities. -/
theorem feedforward (u v b : Bits) (ac : Bits) :
    correct b (branch u v b) ac =
      sign (b.2 * u.1 + v.2 * (u.1 + b.1)) * ket (u + v) ac / 2 := by
  rcases ac with ⟨x,y⟩
  have add : x + u.1 + b.1 + v.1 = x + (u.1 + v.1) + b.1 := by abel
  have arg : b.2*x + (u.2*x + (b.2*(x+u.1) + v.2*(x+u.1+b.1))) =
      (b.2*u.1 + v.2*(u.1+b.1)) + (u.2+v.2)*x := by
    rw [show b.2*x + (u.2*x + (b.2*(x+u.1) + v.2*(x+u.1+b.1))) =
      b.2*x + b.2*x + ((b.2*u.1 + v.2*(u.1+b.1)) + (u.2+v.2)*x) by ring,
      twice, zero_add]
  have eq := congrArg sign arg
  simp only [sign_add] at eq
  simp only [correct, branch, row]
  simp only [ket_at, Prod.fst_add, Prod.snd_add, add,
    add_left_inj]
  split
  · calc
      _ = (sign (b.2*x) * (sign (u.2*x) * (sign (b.2*(x+u.1)) *
          sign (v.2*(x+u.1+b.1))))) * (s*s) * s := by ring
      _ = _ := by rw [eq,s_sq,sign_add]; ring
  · ring

/-- Feedforward preserves the norm of a branch. -/
theorem correct_norm (b : Bits) (f : Bits → ℝ) :
    correct b f ⬝ᵥ correct b f = f ⬝ᵥ f := by
  have h (i j : Bit) : correct b f (i,j) * correct b f (i,j) =
      f (i,j+b.1) * f (i,j+b.1) := by
    simp only [correct, mul_mul_mul_comm (sign _) _ (sign _), ← sq, sign_sq, one_mul]
  simp only [dotProduct, Fintype.sum_prod_type, h]
  exact Finset.sum_congr rfl fun i _ =>
    Equiv.sum_comp (Equiv.addRight b.1) (fun j => f (i,j) * f (i,j))

/-- A middle result cannot prefer one input error over another. -/
theorem branch_weight (u v b : Bits) :
    branch u v b ⬝ᵥ branch u v b = 1 / 4 := by
  rw [← correct_norm b]
  calc
    _ = (ket (u+v) ⬝ᵥ ket (u+v)) / 4 := by
      simp only [dotProduct, feedforward, Finset.sum_div]
      refine Finset.sum_congr rfl fun ac _ => ?_
      rw [div_mul_div_comm, mul_mul_mul_comm, ← sq, sign_sq]
      ring
    _ = _ := by simp [ket_dot]

/-- Squared projection on any output Bell ket. This joint law sums to
one over all four possible middle outcomes for the label u + v. -/
theorem transition (u v b e : Bits) :
    (ket e ⬝ᵥ correct b (branch u v b))^2 = if e = u + v then 1/4 else 0 := by
  have h : ket e ⬝ᵥ correct b (branch u v b) =
      sign (b.2 * u.1 + v.2 * (u.1 + b.1)) * (ket e ⬝ᵥ ket (u+v)) / 2 := by
    simp only [dotProduct, feedforward, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h, div_pow, mul_pow, sign_sq, ket_dot]
  split <;> norm_num

end
end PhyslibQuantumMechanics.Repeater
