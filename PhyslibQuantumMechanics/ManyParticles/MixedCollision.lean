/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.ManyParticles.FockSpace

/-!
# Bose stimulation and Pauli blocking in a two-body matrix element

The operator `b†_q f†_l f_k b_p` moves a boson from `p` to `q` and a fermion from `k` to `l`.
For a change of mode in each species, the squared norm on an occupation state picks up
`n_p (1 + n_q) f_k (1 - f_l)`, where `f` is the indicator of the occupied fermion modes.
The incoming state may have any norm. Only the mixed mode rules and definite occupations enter.

On the orthonormal basis of `Fock`, the single outgoing ket and the fermionic sign are explicit.
`Fock.normSq_collision_matrix` gives the squared modulus of the matrix element for any complex
coupling. This is a kinematic factor. A transition probability also requires a dynamical model.
-/

namespace PhyslibQuantumMechanics.ManyParticles

open scoped InnerProductSpace

variable {B F E : Type*}

namespace MixedModes

variable [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The two-body operator taking the incoming modes `p, k` to the outgoing modes `q, l`. -/
def collision (M : MixedModes B F E) (p q : B) (k l : F) : Module.End ℂ E :=
  M.bose.cre q * M.fermi.cre l * M.fermi.ann k * M.bose.ann p

/-- The occupation factor for a change of mode in each species. The last two factors are the
occupation of the incoming fermion mode and the vacancy of the outgoing one. -/
def collisionFactor (n : B → ℕ) (s : Finset F) (p q : B) (k l : F) : ℝ :=
  (n p : ℝ) * (1 + n q) * (if k ∈ s then 1 else 0) * (1 - (if l ∈ s then 1 else 0))

variable (M : MixedModes B F E) {x : E} {n : B → ℕ} {s : Finset F} {p q : B} {k l : F}

/-- The reverse collision is the adjoint on the common domain of the mode operators. -/
theorem inner_collision (p q : B) (k l : F) (x y : E) :
    ⟪M.collision p q k l x, y⟫_ℂ = ⟪x, M.collision q p l k y⟫_ℂ := by
  simp only [collision, mul_apply_eq_comp]
  rw [M.bose.inner_cre, M.fermi.inner_cre, M.fermi.inner_ann, M.bose.inner_ann]

/-- The boson occupation loses one in `p` and gains one in `q`. A zero result also satisfies
the number equations. -/
theorem hasNumbers_collision (hb : M.bose.HasNumbers x n) (p q : B) (k l : F) :
    M.bose.HasNumbers (M.collision p q k l x) (n - Pi.single p 1 + Pi.single q 1) :=
  (M.hasNumbers_cre (M.hasNumbers_ann (hb.ann p) k) l).cre q

/-- A vacant fermion destination is filled after the incoming mode is emptied. -/
theorem isFilled_collision (hf : M.fermi.IsFilled x s) (p q : B) (k : F) (hl : l ∉ s) :
    M.fermi.IsFilled (M.collision p q k l x) (insert l (s.erase k)) :=
  M.isFilled_cre (((M.isFilled_ann hf p).ann k).cre
    (fun h => hl (Finset.mem_of_mem_erase h))) q

/-- An empty incoming mode or an occupied, distinct fermion destination forbids the collision. -/
theorem collision_eq_zero (hb : M.bose.HasNumbers x n) (hf : M.fermi.IsFilled x s)
    (q : B) (hkl : k ≠ l) (h : n p = 0 ∨ k ∉ s ∨ l ∈ s) :
    M.collision p q k l x = 0 := by
  simp only [collision, mul_apply_eq_comp]
  rcases h with hp | hk | hl
  · rw [hb.ann_eq_zero hp, map_zero, map_zero, map_zero]
  · rw [(M.isFilled_ann hf p).ann_eq_zero k hk, map_zero, map_zero]
  · rw [((M.isFilled_ann hf p).ann k).cre_eq_zero l (Finset.mem_erase.mpr ⟨hkl.symm, hl⟩),
      map_zero]

/-- **Bose stimulation and Pauli blocking.** For distinct incoming and outgoing modes of each
species, the squared norm gains the factor `n_p (1 + n_q) f_k (1 - f_l)`. -/
theorem normSq_collision (hb : M.bose.HasNumbers x n) (hf : M.fermi.IsFilled x s)
    (hpq : p ≠ q) (hkl : k ≠ l) :
    ‖M.collision p q k l x‖ ^ 2 = collisionFactor n s p q k l * ‖x‖ ^ 2 := by
  by_cases hk : k ∈ s
  · by_cases hl : l ∈ s
    · rw [M.collision_eq_zero hb hf q hkl (Or.inr (Or.inr hl))]
      simp [collisionFactor, hl]
    · have h := (M.isFilled_ann hf p).ann k
      have h' : l ∉ s.erase k := fun hm => hl (Finset.mem_of_mem_erase hm)
      simp only [collision, mul_apply_eq_comp]
      rw [(M.hasNumbers_cre (M.hasNumbers_ann (hb.ann p) k) l).normSq_cre q,
        h.normSq_cre h', (M.isFilled_ann hf p).normSq_ann hk, hb.normSq_ann]
      simp [collisionFactor, hk, hl, hpq.symm]
      ring
  · rw [M.collision_eq_zero hb hf q hkl (Or.inr (Or.inl hk))]
    simp [collisionFactor, hk]

/-- A complex coupling multiplies the squared norm by its squared modulus. -/
theorem normSq_smul_collision (hb : M.bose.HasNumbers x n) (hf : M.fermi.IsFilled x s)
    (hpq : p ≠ q) (hkl : k ≠ l) (g : ℂ) :
    ‖g • M.collision p q k l x‖ ^ 2 =
      ‖g‖ ^ 2 * collisionFactor n s p q k l * ‖x‖ ^ 2 := by
  rw [norm_smul, mul_pow, M.normSq_collision hb hf hpq hkl, mul_assoc]

/-- For a nonzero incoming occupation state and changes in both species, these are all the
selection rules for a nonzero outgoing state. -/
theorem collision_ne_zero_iff (hb : M.bose.HasNumbers x n) (hf : M.fermi.IsFilled x s)
    (hx : x ≠ 0) (hpq : p ≠ q) (hkl : k ≠ l) :
    M.collision p q k l x ≠ 0 ↔ n p ≠ 0 ∧ k ∈ s ∧ l ∉ s := by
  constructor
  · intro h
    have h' := mt (M.collision_eq_zero hb hf q hkl (p := p)) h
    simpa only [not_or, not_not] using h'
  · rintro ⟨hp, hk, hl⟩ h
    have hpos : 0 < collisionFactor n s p q k l * ‖x‖ ^ 2 := by
      simp only [collisionFactor, ite_eq_left hk, ite_eq_right hl, sub_zero]
      positivity
    rw [← M.normSq_collision hb hf hpq hkl, h, norm_zero] at hpos
    simp at hpos

/-- Changing the boson mode makes the outgoing state orthogonal to the incoming state. -/
theorem inner_self_collision (hb : M.bose.HasNumbers x n) (hpq : p ≠ q) (k l : F) :
    ⟪x, M.collision p q k l x⟫_ℂ = 0 := by
  apply hb.inner_eq_zero_of_ne (M.hasNumbers_collision hb p q k l) (p := q)
  simp [hpq.symm]

/-- Two distinct outgoing mode pairs from fixed incoming modes give orthogonal states.
Both fermion destinations are assumed initially vacant. -/
theorem inner_collision_collision_of_ne (hb : M.bose.HasNumbers x n) (hf : M.fermi.IsFilled x s)
    (p : B) (k : F) {q' : B} {l' : F} (hl : l ∉ s) (hl' : l' ∉ s)
    (hne : q ≠ q' ∨ l ≠ l') :
    ⟪M.collision p q k l x, M.collision p q' k l' x⟫_ℂ = 0 := by
  rcases hne with hq | hll
  · apply (M.hasNumbers_collision hb p q k l).inner_eq_zero_of_ne
      (M.hasNumbers_collision hb p q' k l') (p := q)
    simp [Pi.single_apply, hq]
  · exact (M.isFilled_collision hf p q k hl).inner_eq_zero_of_mem
      (M.isFilled_collision hf p q' k hl') (Finset.mem_insert_self _ _)
      (by simp [hll, hl])

end MixedModes

namespace Fock

variable [DecidableEq B] [LinearOrder F] {p q : B} {k l : F}

/-- The outgoing occupation label for an allowed change of modes. -/
noncomputable def collisionLabel (i : Label B F) (p q : B) (k l : F) : Label B F :=
  (insert l (i.1.erase k), i.2 - Finsupp.single p 1 + Finsupp.single q 1)

/-- The coefficient of the outgoing ket when both species change mode. The sign of the
fermion creation operator is evaluated after removing the incoming fermion. -/
noncomputable def collisionAmplitude (i : Label B F) (p q : B) (k l : F) : ℂ :=
  if k ∈ i.1 ∧ l ∉ i.1 then
    ((√(i.2 p) : ℝ) : ℂ) * sgn k i.1 * sgn l (i.1.erase k) * ((√(i.2 q + 1) : ℝ) : ℂ)
  else 0

/-- The collision acts on a Fock ket as a single signed transition, including zero amplitude
for blocked modes. -/
theorem collision_ket (i : Label B F) (hpq : p ≠ q) (hkl : k ≠ l) :
    modes.collision p q k l (ket i) =
      collisionAmplitude i p q k l • ket (collisionLabel i p q k l) := by
  by_cases hk : k ∈ i.1
  · by_cases hl : l ∈ i.1 <;>
      simp [MixedModes.collision, modes, lower, empty, fill, raise, hk, hl, hkl.symm,
        collisionAmplitude, collisionLabel, mul_smul, hpq]
  · simp [MixedModes.collision, modes, lower, empty, hk, collisionAmplitude]

/-- For any coupling, the squared matrix element between the incoming and outgoing Fock
kets is `|g|² n_p (1 + n_q) f_k (1 - f_l)`. Both species must change mode. -/
theorem normSq_collision_matrix (i : Label B F) (hpq : p ≠ q) (hkl : k ≠ l) (g : ℂ) :
    ‖⟪ket (collisionLabel i p q k l), g • modes.collision p q k l (ket i)⟫_ℂ‖ ^ 2 =
      ‖g‖ ^ 2 * MixedModes.collisionFactor i.2 i.1 p q k l := by
  have h := modes.normSq_smul_collision (hasNumbers_ket i) (isFilled_ket i) hpq hkl g
  rw [collision_ket i hpq hkl, norm_ket, one_pow, mul_one, norm_smul, norm_smul, norm_ket,
    mul_one] at h
  rw [collision_ket i hpq hkl, inner_smul_right, inner_smul_right, inner_ket,
    ite_eq_left rfl, mul_one, norm_mul]
  exact h

end Fock

end PhyslibQuantumMechanics.ManyParticles
