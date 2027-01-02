/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.ReferenceFrames.FrameChange
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Entanglement plus coherence does not depend on the frame

## Overview

A change of frame can turn entanglement into coherence and back. For positions in a finite
commutative group this file proves that the sum stays the same, when the entanglement is measured by
the linear entropy `1 - tr ρ²` of the body that is to become the frame, and the coherence by the sum
of `|ρ(a, a')|²` over `a ≠ a'`. This is the `l²` part of theorem 1 in Cepollaro and others,
arXiv:2406.19448.

## Key results

* `density_diag` : the laboratory is at `c` for A as often as A is at `-c` for the laboratory.
* `entropy_add_coherence` : **linear entropy plus coherence is the same in both frames.**
* `together_lab`, `together_seen` : on a group of `N` points, the maximally entangled state in which A
  and B are always at the same place has linear entropy `1 - 1/N` and coherence 0 for the laboratory.
  **For A it has linear entropy 0 and coherence `1 - 1/N`.** With `N = 2` this is the example of two
  qubits in that paper.

## Hypotheses

The group is finite and commutative. The sum rule needs no normalisation. For the entropy to be the
usual one, the state has norm 1.
-/

namespace PhyslibQuantumMechanics.ReferenceFrames

open Finset
open scoped ComplexConjugate

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- The density matrix of the first body, `ρ(a, a') = ∑ ψ(a, b) ψ(a', b)*`. -/
def density₁ (ψ : G × G → ℂ) (a a' : G) : ℂ := ∑ b, ψ (a, b) * conj (ψ (a', b))

/-- The density matrix of the second body. -/
def density₂ (ψ : G × G → ℂ) (c c' : G) : ℂ := ∑ b, ψ (b, c) * conj (ψ (b, c'))

/-- The linear entropy `1 - tr ρ²` of a Hermitian matrix. -/
noncomputable def linearEntropy (ρ : G → G → ℂ) : ℝ := 1 - ∑ a, ∑ a', ‖ρ a a'‖ ^ 2

/-- The coherence: the sum of `|ρ(a, a')|²` off the diagonal. -/
noncomputable def coherence (ρ : G → G → ℂ) : ℝ := ∑ a, ∑ a' with a' ≠ a, ‖ρ a a'‖ ^ 2

/-- Entropy and coherence add up to something that only the diagonal decides. -/
theorem entropy_add_coherence_eq (ρ : G → G → ℂ) :
    linearEntropy ρ + coherence ρ = 1 - ∑ a, ‖ρ a a‖ ^ 2 := by
  have h (a : G) : ∑ a', ‖ρ a a'‖ ^ 2 = ‖ρ a a‖ ^ 2 + ∑ a' with a' ≠ a, ‖ρ a a'‖ ^ 2 := by
    rw [← add_sum_erase _ _ (mem_univ a), filter_ne']
  simp only [linearEntropy, coherence, h, sum_add_distrib]
  ring

variable [AddCommGroup G]

/-- The state that A sees: the amplitude of `frameChange`, for a finite group. -/
def seenFrom (ψ : G × G → ℂ) (q : G × G) : ℂ := ψ (place.symm q)

omit [DecidableEq G] in
/-- **The laboratory is at `c` for A as often as A is at `-c` for the laboratory.** -/
theorem density_diag (ψ : G × G → ℂ) (c : G) :
    density₂ (seenFrom ψ) c c = density₁ ψ (-c) (-c) :=
  Fintype.sum_equiv (Equiv.subRight c) _ _ fun b => by simp [seenFrom]

/-- **Entanglement plus coherence does not depend on the frame.** For the laboratory it is that of
A. For A it is that of the laboratory. -/
theorem entropy_add_coherence (ψ : G × G → ℂ) :
    linearEntropy (density₂ (seenFrom ψ)) + coherence (density₂ (seenFrom ψ)) =
      linearEntropy (density₁ ψ) + coherence (density₁ ψ) := by
  rw [entropy_add_coherence_eq, entropy_add_coherence_eq]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg G) _ _ fun c => by rw [density_diag]; rfl

/-! ## A maximally entangled state turns into a product with coherence -/

/-- A and B always at the same place, and every place equally likely: `∑ |a a⟩ / √N` for a group of
`N` points. On two points it is the Bell state `(|00⟩ + |11⟩)/√2`. -/
noncomputable def together (G : Type*) [Fintype G] [DecidableEq G] (p : G × G) : ℂ :=
  if p.1 = p.2 then (((√(Fintype.card G))⁻¹ : ℝ) : ℂ) else 0

omit [AddCommGroup G] [DecidableEq G] in
private theorem sq_amplitude [Nonempty G] : (((√(Fintype.card G))⁻¹ : ℝ) : ℂ) *
    conj (((√(Fintype.card G))⁻¹ : ℝ) : ℂ) = ((Fintype.card G : ℝ)⁻¹ : ℝ) := by
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]

omit [AddCommGroup G] in
/-- For the laboratory A is at a place drawn at random, with no coherence. -/
theorem density_together [Nonempty G] (a a' : G) :
    density₁ (together G) a a' = if a = a' then (((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) else 0 := by
  simp only [density₁, together, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  by_cases h : a = a'
  · subst h; simp only [ite_true, sq_amplitude]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, map_zero, mul_zero]

/-- For A the laboratory is in an equal superposition of all places. -/
theorem density_seen_together (c c' : G) :
    density₂ (seenFrom (together G)) c c' = (((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) := by
  have h (b d : G) : (-d = b - d) ↔ 0 = b := by rw [← zero_sub, sub_left_inj]
  simp only [density₂, seenFrom, place_symm_apply, together, h, ite_mul, zero_mul, sum_ite_eq,
    mem_univ, ite_true, sq_amplitude]

/-- For the laboratory the state has linear entropy `1 - 1/N` and no coherence. -/
theorem together_lab : linearEntropy (density₁ (together G)) = 1 - (Fintype.card G : ℝ)⁻¹ ∧
    coherence (density₁ (together G)) = 0 := by
  have hN : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  constructor
  · have h (a a' : G) : ‖density₁ (together G) a a'‖ ^ 2 =
        if a = a' then ((Fintype.card G : ℝ)⁻¹) ^ 2 else 0 := by
      rw [density_together]; split_ifs <;> simp
    simp only [linearEntropy, h, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  · refine sum_eq_zero fun a _ => sum_eq_zero fun a' h => ?_
    rw [density_together, ite_eq_right (Ne.symm (mem_filter.1 h).2)]; simp

/-- **For A the same state has no entanglement, and coherence `1 - 1/N`.** -/
theorem together_seen : linearEntropy (density₂ (seenFrom (together G))) = 0 ∧
    coherence (density₂ (seenFrom (together G))) = 1 - (Fintype.card G : ℝ)⁻¹ := by
  have hN : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h : linearEntropy (density₂ (seenFrom (together G))) = 0 := by
    simp only [linearEntropy, density_seen_together, Complex.norm_real, sum_const, card_univ,
      nsmul_eq_mul, Real.norm_eq_abs, sq_abs]
    field_simp; ring
  have h2 := entropy_add_coherence (together G)
  rw [together_lab.1, together_lab.2, h] at h2
  exact ⟨h, by linarith⟩

end PhyslibQuantumMechanics.ReferenceFrames
