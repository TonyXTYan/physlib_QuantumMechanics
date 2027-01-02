/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.RepeaterSwap
import PhyslibQuantumMechanics.Nonlocality.NetworkReduction

/-!
# Independent links and corrected Bell errors

A Bell-diagonal state is a classical mixture over the four parity and
phase labels. Each independent connection convolves the two label laws.
The three nontrivial binary characters multiply under this operation,
so all three contrasts are products along a repeater chain.

* `announced` follows from the Bell projections with feedforward.
* `chain_contrast` and `chain_fidelity` allow different errors on every link.
* `tied_cancel` gives a control with perfectly correlated errors.

The link laws describe ready pairs. Conditional independence of their
errors is an input, including after any herald and memory delay. A
separate independent Pauli error in a swap or memory can be included
as a further label in the list.
-/

namespace PhyslibQuantumMechanics.Repeater

open Network Network.Swap

noncomputable section

/-- Bell-diagonal mixture weights. The target Φ⁺ has label zero. -/
abbrev Law := Weights Bits

/-- Squared-overlap fidelity to Φ⁺, averaged over the mixture. -/
def fidelity (P : Law) : ℝ := P.mean fun e => (ket 0 ⬝ᵥ ket e)^2

theorem fidelity_eq (P : Law) : fidelity P = P.mass 0 := by
  simp [fidelity, Weights.mean, ket_dot, ite_pow, mul_ite]

/-- Corrected output of the two-link instrument for a general joint
input label law, adding the two parity bits and the two phase bits. -/
def swapped (W : Weights (Bits × Bits)) : Law where
  mass e := ∑ z, if e = z.1 + z.2 then W.mass z else 0
  nonneg _ := Finset.sum_nonneg fun z _ => by split; exact W.nonneg _; exact le_rfl
  total := by rw [Finset.sum_comm]; simp [W.total]

/-- Joint weight of the announced result and the residual label.
Consequently, keeping any one of the four announcements and dividing by
its probability gives the same corrected law as keeping all four. -/
theorem announced (W : Weights (Bits × Bits)) (b e : Bits) :
    (∑ z, W.mass z * (ket e ⬝ᵥ correct b (branch z.1 z.2 b))^2) =
      (swapped W).mass e / 4 := by
  simp only [transition, swapped, Finset.sum_div]
  refine Finset.sum_congr rfl fun _ _ => ?_
  split <;> ring

/-- An independent pair of links at a swap station. -/
def join (P Q : Law) : Law := swapped (Weights.product P Q)

/-- Perfect Φ⁺. Also the neutral element for extra Pauli errors. -/
def perfect : Law where
  mass e := if e = 0 then 1 else 0
  nonneg _ := by split <;> norm_num
  total := by simp

/-- A chain of links. The empty list represents the identity channel. -/
def chain : List Law → Law
  | [] => perfect
  | p :: ps => join p (chain ps)

/-- Characters selected by a pair of bits. The selectors (1,0),
(0,1) and (1,1) measure the Z, X and negative Y correlations. -/
def character (k e : Bits) : ℝ := sign (k.1 * e.1 + k.2 * e.2)

/-- Mean character of the error on a link. -/
def contrast (k : Bits) (P : Law) : ℝ := P.mean (character k)

private theorem multiplicative (k u v : Bits) :
    character k (u+v) = character k u * character k v := by
  have he (x y : Bit) : sign (x+y) = sign x * sign y := by
    fin_cases x <;> fin_cases y <;> norm_num [sign]
  have ha (x y z : Bit) : x * (y+z) = x*y + x*z := by
    fin_cases x <;> fin_cases y <;> fin_cases z <;> rfl
  simp only [character, Prod.fst_add, Prod.snd_add, ha]
  rw [add_add_add_comm, he]

theorem join_contrast (k : Bits) (P Q : Law) :
    contrast k (join P Q) = contrast k P * contrast k Q := by
  unfold contrast Weights.mean join swapped
  dsimp only
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fintype.sum_prod_type
    (α₁ := Bits) (α₂ := Bits), Weights.product, multiplicative, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

/-- For arbitrary independently prepared Bell-diagonal links. -/
theorem chain_contrast (k : Bits) (links : List Law) :
    contrast k (chain links) = (links.map (contrast k)).prod := by
  induction links with
  | nil => simp [chain, contrast, Weights.mean, perfect, character, ite_mul]
  | cons u us ih => rw [chain, join_contrast, ih, List.map_cons, List.prod_cons]

theorem fidelity_contrast (P : Law) :
    fidelity P = (1 + contrast (1,0) P + contrast (0,1) P + contrast (1,1) P) / 4 := by
  rw [fidelity_eq]
  have ht := P.total
  norm_num [contrast, Weights.mean, Fintype.sum_prod_type, Fin.sum_univ_two, character,
    sign, Prod.mk_zero_zero] at ht ⊢
  linarith

/-- Three products suffice for the final fidelity. -/
theorem chain_fidelity (links : List Law) :
    fidelity (chain links) = (1 + (links.map (contrast (1,0))).prod +
      (links.map (contrast (0,1))).prod + (links.map (contrast (1,1))).prod) / 4 := by
  rw [fidelity_contrast, chain_contrast, chain_contrast, chain_contrast]

/-- One Pauli label used at both sources, with the given marginal. -/
def tied (P : Law) : Weights (Bits × Bits) where
  mass z := if z.1 = z.2 then P.mass z.1 else 0
  nonneg _ := by split; exact P.nonneg _; exact le_rfl
  total := by simp [Fintype.sum_prod_type (α₁ := Bits) (α₂ := Bits), P.total]

theorem tied_marginals (P : Law) (u : Bits) :
    ∑ v, (tied P).mass (u,v) = P.mass u ∧ ∑ v, (tied P).mass (v,u) = P.mass u := by
  simp [tied]

/-- A Bell diagonal mixture is determined by its four label weights. -/
theorem law_ext {P Q : Law} (h : ∀ e, P.mass e = Q.mass e) : P = Q := by
  cases P; cases Q
  congr
  exact funext h

/-- The same random Pauli error on both links always cancels. Single
link fidelities alone therefore do not determine the swapped fidelity. -/
theorem tied_cancel (P : Law) : swapped (tied P) = perfect := by
  have hd (e : Bits) : e + e = 0 := by
    rcases e with ⟨x,y⟩
    fin_cases x <;> fin_cases y <;> rfl
  apply law_ext
  intro e
  simp only [swapped, tied, perfect, Fintype.sum_prod_type (α₁ := Bits) (α₂ := Bits)]
  have h (u v : Bits) :
      (if e = u+v then if u = v then P.mass u else 0 else 0) =
      if u = v then (if e = 0 then P.mass u else 0) else 0 := by
    by_cases hu : u = v
    · subst v; simp [hd]
    · simp [hu]
  simp_rw [h]
  by_cases he : e = 0 <;> simp [he, P.total]

end
end PhyslibQuantumMechanics.Repeater
