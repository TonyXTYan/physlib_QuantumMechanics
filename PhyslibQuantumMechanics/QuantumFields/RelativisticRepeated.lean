/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.QuantumFields.ContactBox
import PhyslibQuantumMechanics.QuantumFields.RelativisticEnergy

/-!
# Repeated collisions of two relativistic particles in a box

## Overview

Two particles meet at a point in a cubic box and can collide any number of times. With the
relativistic normalisation of the fields each mode in between has a weight `(m₁c²/E₁)(m₂c²/E₂)`,
which falls with the momentum. So the sum over repeated collisions should grow more slowly than for
Newtonian particles, which isn't proved here. This file shows that it still has no bound.

## Key results

* `not_summable_pair` : the sum over the modes in between diverges. Each face of the cube adds at
  least a fixed share of `1/(k + 1)`.
* `relativistic_repulsive` : **a repulsive contact interaction between relativistic particles
  disappears at rest** as the cut-off is removed, whatever its strength at each cut-off.

## Hypotheses

Both masses, the speed of light and `q = 2πħ/L` are positive. The pair is at rest as a whole, and
the mode at rest is left out. Only the repeated collisions of one pair are summed. A relativistic
field theory has more terms, with new pairs in between, and nothing is claimed about those.
-/

namespace PhyslibQuantumMechanics.QuantumFields.Relativistic

open Filter Topology
open PhyslibQuantumMechanics.QuantumFields.Contact
open PhyslibQuantumMechanics.ReferenceFrames.Relativistic (energy)

/-- The length of the momentum of a mode of the box, with `q = 2πħ/L`. -/
noncomputable def boxMomentum (q : ℝ) (n : BoxMode) : ℝ := q * √(∑ i, (n.1 i : ℝ) ^ 2)

/-- The energy that a pair at rest needs to reach the mode `n` with opposite momenta. -/
noncomputable def pairEnergy (m₁ m₂ c q : ℝ) (n : BoxMode) : ℝ :=
  energy m₁ c (boxMomentum q n) + energy m₂ c (boxMomentum q n) - (m₁ + m₂) * c ^ 2

/-- The weight of the mode in the sum over repeated collisions, from the relativistic normalisation
of the fields. -/
noncomputable def pairWeight (m₁ m₂ c q : ℝ) (n : BoxMode) : ℝ :=
  m₁ * c ^ 2 / energy m₁ c (boxMomentum q n) * (m₂ * c ^ 2 / energy m₂ c (boxMomentum q n))

variable {m₁ m₂ m c q : ℝ}

lemma energy_le_add (hm : 0 ≤ m) (hc : 0 < c) {p : ℝ} (hp : 0 ≤ p) :
    energy m c p ≤ p * c + m * c ^ 2 := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg (mul_nonneg hp hc.le) (mul_nonneg hm (sq_nonneg c))]

lemma rest_lt_energy (hm : 0 < m) (hc : 0 < c) {p : ℝ} (hp : 0 < p) :
    m * c ^ 2 < energy m c p :=
  Real.lt_sqrt_of_sq_lt (by nlinarith [pow_pos (mul_pos hp hc) 2])

lemma boxMomentum_pos (hq : 0 < q) (n : BoxMode) : 0 < boxMomentum q n :=
  mul_pos hq (Real.sqrt_pos.2 (one_pos.trans_le (one_le_sum_sq n)))

lemma pairEnergy_pos (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hc : 0 < c) (hq : 0 < q) (n : BoxMode) :
    0 < pairEnergy m₁ m₂ c q n := by
  have a := rest_lt_energy h₁ hc (boxMomentum_pos hq n)
  have b := rest_lt_energy h₂ hc (boxMomentum_pos hq n)
  unfold pairEnergy
  linarith

lemma pairWeight_pos (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hc : 0 < c) (hq : 0 < q) (n : BoxMode) :
    0 < pairWeight m₁ m₂ c q n := by
  have a := (by positivity : 0 < m₁ * c ^ 2).trans (rest_lt_energy h₁ hc (boxMomentum_pos hq n))
  have b := (by positivity : 0 < m₂ * c ^ 2).trans (rest_lt_energy h₂ hc (boxMomentum_pos hq n))
  unfold pairWeight
  positivity

/-- On the face `k` of the cube every mode adds at least a fixed share of `1/(k + 1)³`. -/
lemma le_weight_div (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hc : 0 < c) (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (x : Fin (k + 1) × Fin (k + 1)), C / ((k : ℝ) + 1) ^ 3 ≤
      pairWeight m₁ m₂ c q (face ⟨k, x⟩) / pairEnergy m₁ m₂ c q (face ⟨k, x⟩) := by
  set A₁ := q * 2 * c + m₁ * c ^ 2
  set A₂ := q * 2 * c + m₂ * c ^ 2
  have hA₁ : 0 < A₁ := by positivity
  have hA₂ : 0 < A₂ := by positivity
  refine ⟨m₁ * c ^ 2 * (m₂ * c ^ 2) / (A₁ * A₂ * (A₁ + A₂)), by positivity, fun k x => ?_⟩
  set n := face ⟨k, x⟩ with hn
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hp : boxMomentum q n ≤ q * (2 * ((k : ℝ) + 1)) := by
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) hq.le
    have ha : ((x.1 : ℕ) : ℝ) ≤ k + 1 := by exact_mod_cast x.1.2.le
    have hb : ((x.2 : ℕ) : ℝ) ≤ k + 1 := by exact_mod_cast x.2.2.le
    have ha2 := pow_le_pow_left₀ (by positivity) ha 2
    have hb2 := pow_le_pow_left₀ (by positivity) hb 2
    have : ∑ i, (n.1 i : ℝ) ^ 2 =
        ((k : ℝ) + 1) ^ 2 + ((x.1 : ℕ) : ℝ) ^ 2 + ((x.2 : ℕ) : ℝ) ^ 2 := by
      simp [hn, face, Fin.sum_univ_three]
    rw [this]
    nlinarith
  have key : ∀ {m A : ℝ}, 0 < m → A = q * 2 * c + m * c ^ 2 →
      energy m c (boxMomentum q n) ≤ A * ((k : ℝ) + 1) := fun {m A} hm hA => by
    have h := energy_le_add hm.le hc (boxMomentum_pos hq n).le
    have h' : m * c ^ 2 ≤ m * c ^ 2 * ((k : ℝ) + 1) := le_mul_of_one_le_right (by positivity) hk
    have h'' := mul_le_mul_of_nonneg_right hp hc.le
    rw [hA]
    nlinarith
  have e₁ := key h₁ (rfl : A₁ = _)
  have e₂ := key h₂ (rfl : A₂ = _)
  have p₁ := (by positivity : 0 < m₁ * c ^ 2).trans (rest_lt_energy h₁ hc (boxMomentum_pos hq n))
  have p₂ := (by positivity : 0 < m₂ * c ^ 2).trans (rest_lt_energy h₂ hc (boxMomentum_pos hq n))
  have hE := pairEnergy_pos h₁ h₂ hc hq n
  have hE' : pairEnergy m₁ m₂ c q n ≤ (A₁ + A₂) * ((k : ℝ) + 1) := by
    unfold pairEnergy
    have : 0 ≤ (m₁ + m₂) * c ^ 2 := by positivity
    linarith
  have h3 : m₁ * c ^ 2 * (m₂ * c ^ 2) / (A₁ * A₂ * (A₁ + A₂)) / ((k : ℝ) + 1) ^ 3 =
      m₁ * c ^ 2 / (A₁ * ((k : ℝ) + 1)) * (m₂ * c ^ 2 / (A₂ * ((k : ℝ) + 1))) /
        ((A₁ + A₂) * ((k : ℝ) + 1)) := by field_simp
  rw [h3]
  unfold pairWeight
  gcongr

/-- **The sum over repeated collisions still diverges** with relativistic energies and weights. -/
theorem not_summable_pair (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hc : 0 < c) (hq : 0 < q) :
    ¬ Summable fun n => pairWeight m₁ m₂ c q n / pairEnergy m₁ m₂ c q n := by
  intro h
  obtain ⟨C, hC, hle⟩ := le_weight_div h₁ h₂ hc hq
  have h1 := (h.comp_injective face_injective).sigma
  have h2 : Summable fun k : ℕ => C * (1 / ((k : ℝ) + 1)) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h1
    rw [tsum_fintype]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun x _ => hle k x)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    field_simp
  rw [summable_mul_left_iff hC.ne'] at h2
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 (by simpa using h2))

/-- **A repulsive contact interaction between relativistic particles disappears too**, at rest and
in the sum over repeated collisions of the same pair. -/
theorem relativistic_repulsive (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hc : 0 < c) (hq : 0 < q)
    {g : Finset BoxMode → ℝ} (hg : ∀ s, 0 ≤ g s) :
    Tendsto (fun s => atRest (fun n => pairEnergy m₁ m₂ c q n / pairWeight m₁ m₂ c q n) (g s) s)
      atTop (𝓝 0) := by
  have h0 : ∀ n, 0 ≤ pairWeight m₁ m₂ c q n / pairEnergy m₁ m₂ c q n := fun n =>
    (div_pos (pairWeight_pos h₁ h₂ hc hq n) (pairEnergy_pos h₁ h₂ hc hq n)).le
  refine tendsto_repulsive ?_ hg
  simp only [inv_div]
  refine tendsto_atTop_atTop_of_monotone
    (fun s t h => Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => h0 i) fun b => ?_
  by_contra hb
  push Not at hb
  exact not_summable_pair h₁ h₂ hc hq (summable_of_sum_le h0 fun s => (hb s).le)

end PhyslibQuantumMechanics.QuantumFields.Relativistic
