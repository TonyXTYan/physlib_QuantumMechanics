/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Angular momentum from its commutators

## Overview

`IsAngularMomentum ħ Jx Jy Jz` says that three operators on a complex vector space obey
`[Jx, Jy] = iħ Jz` and its cyclic versions. On an inner product space the operators are also taken to
be symmetric (`⟪J v, w⟫ = ⟪v, J w⟫`); the space can be any common domain of the operators, of any
dimension.

## Key results

* `sharp_two_components` : a state sharp in two components has all three equal to zero.
* `turn_commutator` : `U_x U_y - U_y U_x = -(ε²/ħ²)[J_x, J_y]` for the small turns `1 - iεJ/ħ`.
* `cross_turns` : for arrows, `x × (y × v) - y × (x × v) = (x × y) × v`.
* `sq_eigenvalue_le` : `m² ≤ λ`.
* `spin_spectrum` : if a nonzero state is sharp in `J² = ħ²λ` and `J_z = ħm`, then `λ = l(l+1)` with
  `2l` a whole number, `m` is one of `-l, -l+1, …, l`, and each of these `2l + 1` values occurs.
* `dirac_identity`, `selection_rule_l`, `selection_rule_m` : for a vector operator with
  `J · V = 0`, a nonzero matrix element between `l` and `l'` needs `l' = l ± 1` (or
  `l = l' = 0`), and one of its `z` component needs `m' = m`.
-/

namespace PhyslibQuantumMechanics.AngularMomentum

open Complex
open scoped ComplexConjugate

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `[Jx, Jy] = iħ Jz` and its cyclic versions. -/
structure IsAngularMomentum (ħ : ℝ) (Jx Jy Jz : Module.End ℂ V) : Prop where
  xy : Jx * Jy - Jy * Jx = (I * ħ) • Jz
  yz : Jy * Jz - Jz * Jy = (I * ħ) • Jx
  zx : Jz * Jx - Jx * Jz = (I * ħ) • Jy

variable {ħ : ℝ} {Jx Jy Jz : Module.End ℂ V}

/-- **Two sharp components.** If `ψ` is an eigenstate of `Jx` and `Jy`, then all three components
send it to zero; for `ψ ≠ 0` both eigenvalues are zero. -/
theorem sharp_two_components (h : IsAngularMomentum ħ Jx Jy Jz) (hħ : ħ ≠ 0) {ψ : V} {a b : ℂ}
    (hx : Jx ψ = a • ψ) (hy : Jy ψ = b • ψ) : Jx ψ = 0 ∧ Jy ψ = 0 ∧ Jz ψ = 0 := by
  have hc : I * (ħ : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hħ)
  have h1 := LinearMap.congr_fun h.xy ψ
  have h2 := LinearMap.congr_fun h.yz ψ
  have h3 := LinearMap.congr_fun h.zx ψ
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at h1 h2 h3
  have hz : Jz ψ = 0 := by
    rw [hy, hx, map_smul, map_smul, hx, hy, smul_comm, sub_self] at h1
    exact (smul_eq_zero.mp h1.symm).resolve_left hc
  have hx0 : Jx ψ = 0 := by
    rw [hz, hy, map_smul, hz, map_zero, smul_zero, sub_zero] at h2
    exact (smul_eq_zero.mp h2.symm).resolve_left hc
  have hy0 : Jy ψ = 0 := by
    rw [hz, hx, map_smul, hz, map_zero, smul_zero, sub_zero] at h3
    exact (smul_eq_zero.mp h3.symm).resolve_left hc
  exact ⟨hx0, hy0, hz⟩

/-- **Order of two small turns.** With `U_x = 1 - iεJ_x/ħ` and `U_y = 1 - iεJ_y/ħ`,
`U_x U_y - U_y U_x = -(ε²/ħ²) [J_x, J_y]`, with no further terms. -/
theorem turn_commutator (ε ħ : ℝ) (A B : Module.End ℂ V) :
    (1 - (I * ε / ħ) • A) * (1 - (I * ε / ħ) • B) - (1 - (I * ε / ħ) • B) * (1 - (I * ε / ħ) • A) =
      (-((ε : ℂ) ^ 2 / ħ ^ 2)) • (A * B - B * A) := by
  have h : (I * (ε : ℂ) / ħ) * (I * ε / ħ) = -((ε : ℂ) ^ 2 / ħ ^ 2) := by
    rw [div_mul_div_comm, show I * (ε : ℂ) * (I * ε) = I * I * ε ^ 2 by ring, I_mul_I]; ring
  rw [← h]
  simp only [mul_sub, sub_mul, one_mul, mul_one, smul_mul_smul_comm, smul_sub]
  abel

end Algebra

open Matrix in
/-- **Small turns of an arrow.** The difference of two small turns in either order is a small turn
about the third axis: `x × (y × v) - y × (x × v) = (x × y) × v`. -/
theorem cross_turns (x y v : Fin 3 → ℝ) :
    crossProduct x (crossProduct y v) - crossProduct y (crossProduct x v) =
      crossProduct (crossProduct x y) v := by
  rw [sub_eq_iff_eq_add, leibniz_cross]

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ħ : ℝ} {Jx Jy Jz : E →ₗ[ℂ] E}

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- `J² = Jx² + Jy² + Jz²`. -/
def sq (Jx Jy Jz : E →ₗ[ℂ] E) (v : E) : E := Jx (Jx v) + Jy (Jy v) + Jz (Jz v)

/-- The raising operator `Jx + iJy`. -/
def up (Jx Jy : E →ₗ[ℂ] E) : E →ₗ[ℂ] E := Jx + I • Jy

/-- The lowering operator `Jx - iJy`. -/
def down (Jx Jy : E →ₗ[ℂ] E) : E →ₗ[ℂ] E := Jx - I • Jy

variable (h : IsAngularMomentum ħ Jx Jy Jz)
include h

lemma comm_xy (v : E) : Jx (Jy v) = Jy (Jx v) + (I * ħ) • Jz v := by
  have := LinearMap.congr_fun h.xy v
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at this
  rw [← this]; abel

lemma comm_yz (v : E) : Jy (Jz v) = Jz (Jy v) + (I * ħ) • Jx v := by
  have := LinearMap.congr_fun h.yz v
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at this
  rw [← this]; abel

lemma comm_zx (v : E) : Jz (Jx v) = Jx (Jz v) + (I * ħ) • Jy v := by
  have := LinearMap.congr_fun h.zx v
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at this
  rw [← this]; abel

/-- `Jz (J₊ v) = J₊ (Jz v) + ħ J₊ v`. -/
lemma jz_up (v : E) : Jz (up Jx Jy v) = up Jx Jy (Jz v) + (ħ : ℂ) • up Jx Jy v := by
  simp only [up, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, comm_zx h,
    comm_yz h, smul_add, smul_smul]
  have e : I * (I * (ħ : ℂ)) = -(ħ : ℂ) := by rw [← mul_assoc, I_mul_I]; ring
  rw [e, mul_comm (ħ : ℂ) I]; module

/-- `Jz (J₋ v) = J₋ (Jz v) - ħ J₋ v`. -/
lemma jz_down (v : E) : Jz (down Jx Jy v) = down Jx Jy (Jz v) - (ħ : ℂ) • down Jx Jy v := by
  simp only [down, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, comm_zx h,
    comm_yz h, smul_sub, smul_add, smul_smul]
  have e : I * (I * (ħ : ℂ)) = -(ħ : ℂ) := by rw [← mul_assoc, I_mul_I]; ring
  rw [e, mul_comm (ħ : ℂ) I]; module

/-- `J₋ J₊ = J² - Jz² - ħ Jz`. -/
lemma down_up (v : E) :
    down Jx Jy (up Jx Jy v) = sq Jx Jy Jz v - Jz (Jz v) - (ħ : ℂ) • Jz v := by
  simp only [down, up, sq, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add,
    map_smul, comm_xy h, smul_add, smul_sub, smul_smul]
  have e : I * (I * (ħ : ℂ)) = -(ħ : ℂ) := by rw [← mul_assoc, I_mul_I]; ring
  rw [e, I_mul_I]; module

/-- `J₊ J₋ = J² - Jz² + ħ Jz`. -/
lemma up_down (v : E) :
    up Jx Jy (down Jx Jy v) = sq Jx Jy Jz v - Jz (Jz v) + (ħ : ℂ) • Jz v := by
  simp only [down, up, sq, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, map_sub,
    map_smul, comm_xy h, smul_add, smul_smul]
  have e : I * (I * (ħ : ℂ)) = -(ħ : ℂ) := by rw [← mul_assoc, I_mul_I]; ring
  rw [e, I_mul_I]; module

/-- `J²` commutes with `J₊`. -/
lemma sq_up (v : E) : sq Jx Jy Jz (up Jx Jy v) = up Jx Jy (sq Jx Jy Jz v) := by
  have h1 := up_down h (up Jx Jy v)
  rw [down_up h v] at h1
  have h2 := jz_up h v
  have h3 := jz_up h (Jz v)
  have h4 : sq Jx Jy Jz (up Jx Jy v) = up Jx Jy (sq Jx Jy Jz v - Jz (Jz v) - (ħ : ℂ) • Jz v) +
      Jz (Jz (up Jx Jy v)) - (ħ : ℂ) • Jz (up Jx Jy v) := by rw [h1]; abel
  rw [h4, h2, map_add, map_smul, h3, h2]
  simp only [map_sub, map_smul, smul_add]; module

/-- `J²` commutes with `J₋`. -/
lemma sq_down (v : E) : sq Jx Jy Jz (down Jx Jy v) = down Jx Jy (sq Jx Jy Jz v) := by
  have h1 := down_up h (down Jx Jy v)
  rw [up_down h v] at h1
  have h2 := jz_down h v
  have h3 := jz_down h (Jz v)
  have h4 : sq Jx Jy Jz (down Jx Jy v) = down Jx Jy (sq Jx Jy Jz v - Jz (Jz v) + (ħ : ℂ) • Jz v) +
      Jz (Jz (down Jx Jy v)) + (ħ : ℂ) • Jz (down Jx Jy v) := by rw [h1]; abel
  rw [h4, h2, map_sub, map_smul, h3, h2]
  simp only [map_sub, map_add, map_smul, smul_sub]; module

omit h in
lemma inner_down_up (sx : ∀ v w, ⟪Jx v, w⟫ = ⟪v, Jx w⟫) (sy : ∀ v w, ⟪Jy v, w⟫ = ⟪v, Jy w⟫)
    (v w : E) : ⟪up Jx Jy v, w⟫ = ⟪v, down Jx Jy w⟫ := by
  simp only [up, down, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right, sx, sy, conj_I]
  ring

omit h in
lemma inner_up_down (sx : ∀ v w, ⟪Jx v, w⟫ = ⟪v, Jx w⟫) (sy : ∀ v w, ⟪Jy v, w⟫ = ⟪v, Jy w⟫)
    (v w : E) : ⟪down Jx Jy v, w⟫ = ⟪v, up Jx Jy w⟫ := by
  simp only [up, down, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    inner_sub_left, inner_add_right, inner_smul_left, inner_smul_right, sx, sy, conj_I]
  ring

/-- `‖J₊ψ‖² = ħ²(λ - m(m+1)) ‖ψ‖²`. -/
lemma norm_up_sq (sx : ∀ v w, ⟪Jx v, w⟫ = ⟪v, Jx w⟫) (sy : ∀ v w, ⟪Jy v, w⟫ = ⟪v, Jy w⟫)
    {ψ : E} {l2 m : ℝ} (h2 : sq Jx Jy Jz ψ = ((ħ ^ 2 * l2 : ℝ) : ℂ) • ψ)
    (hz : Jz ψ = ((ħ * m : ℝ) : ℂ) • ψ) :
    ‖up Jx Jy ψ‖ ^ 2 = ħ ^ 2 * (l2 - m * (m + 1)) * ‖ψ‖ ^ 2 := by
  have e : down Jx Jy (up Jx Jy ψ) = ((ħ ^ 2 * (l2 - m * (m + 1)) : ℝ) : ℂ) • ψ := by
    rw [down_up h, h2, hz, map_smul, hz, smul_smul, smul_smul, ← sub_smul, ← sub_smul]
    congr 1; push_cast; ring
  have h3 : ((‖up Jx Jy ψ‖ ^ 2 : ℝ) : ℂ) = ((ħ ^ 2 * (l2 - m * (m + 1)) * ‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    have h4 := inner_down_up sx sy ψ (up Jx Jy ψ)
    rw [e, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h4
    push_cast at h4 ⊢; exact h4
  exact_mod_cast h3

/-- `‖J₋ψ‖² = ħ²(λ - m(m-1)) ‖ψ‖²`. -/
lemma norm_down_sq (sx : ∀ v w, ⟪Jx v, w⟫ = ⟪v, Jx w⟫) (sy : ∀ v w, ⟪Jy v, w⟫ = ⟪v, Jy w⟫)
    {ψ : E} {l2 m : ℝ} (h2 : sq Jx Jy Jz ψ = ((ħ ^ 2 * l2 : ℝ) : ℂ) • ψ)
    (hz : Jz ψ = ((ħ * m : ℝ) : ℂ) • ψ) :
    ‖down Jx Jy ψ‖ ^ 2 = ħ ^ 2 * (l2 - m * (m - 1)) * ‖ψ‖ ^ 2 := by
  have e : up Jx Jy (down Jx Jy ψ) = ((ħ ^ 2 * (l2 - m * (m - 1)) : ℝ) : ℂ) • ψ := by
    rw [up_down h, h2, hz, map_smul, hz, smul_smul, smul_smul, ← sub_smul, ← add_smul]
    congr 1; push_cast; ring
  have h3 : ((‖down Jx Jy ψ‖ ^ 2 : ℝ) : ℂ) =
      ((ħ ^ 2 * (l2 - m * (m - 1)) * ‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    have h4 := inner_up_down sx sy ψ (down Jx Jy ψ)
    rw [e, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h4
    push_cast at h4 ⊢; exact h4
  exact_mod_cast h3

/-- **The `z` component is bounded by the length**: `m² ≤ λ`. -/
theorem sq_eigenvalue_le (hħ : ħ ≠ 0) (sx : ∀ v w, ⟪Jx v, w⟫ = ⟪v, Jx w⟫)
    (sy : ∀ v w, ⟪Jy v, w⟫ = ⟪v, Jy w⟫) {ψ : E} (hψ : ψ ≠ 0) {l2 m : ℝ}
    (h2 : sq Jx Jy Jz ψ = ((ħ ^ 2 * l2 : ℝ) : ℂ) • ψ) (hz : Jz ψ = ((ħ * m : ℝ) : ℂ) • ψ) :
    m ^ 2 ≤ l2 := by
  have h3 := norm_up_sq h sx sy h2 hz
  have h4 := norm_down_sq h sx sy h2 hz
  have h5 : 0 < ħ ^ 2 * ‖ψ‖ ^ 2 := by have := norm_pos_iff.mpr hψ; positivity
  have h6 : 0 ≤ (ħ ^ 2 * ‖ψ‖ ^ 2) * (2 * (l2 - m ^ 2)) := by
    have : (ħ ^ 2 * ‖ψ‖ ^ 2) * (2 * (l2 - m ^ 2)) = ‖up Jx Jy ψ‖ ^ 2 + ‖down Jx Jy ψ‖ ^ 2 := by
      rw [h3, h4]; ring
    rw [this]; positivity
  have := nonneg_of_mul_nonneg_right h6 h5
  linarith

/-- One step up keeps `λ` and adds one to `m`. -/
lemma up_state {ψ : E} {l2 m : ℝ} (h2 : sq Jx Jy Jz ψ = ((ħ ^ 2 * l2 : ℝ) : ℂ) • ψ)
    (hz : Jz ψ = ((ħ * m : ℝ) : ℂ) • ψ) :
    sq Jx Jy Jz (up Jx Jy ψ) = ((ħ ^ 2 * l2 : ℝ) : ℂ) • up Jx Jy ψ ∧
      Jz (up Jx Jy ψ) = ((ħ * (m + 1) : ℝ) : ℂ) • up Jx Jy ψ := by
  refine ⟨by rw [sq_up h, h2, map_smul], ?_⟩
  rw [jz_up h, hz, map_smul, ← add_smul]; congr 1; push_cast; ring

/-- One step down keeps `λ` and takes one from `m`. -/
lemma down_state {ψ : E} {l2 m : ℝ} (h2 : sq Jx Jy Jz ψ = ((ħ ^ 2 * l2 : ℝ) : ℂ) • ψ)
    (hz : Jz ψ = ((ħ * m : ℝ) : ℂ) • ψ) :
    sq Jx Jy Jz (down Jx Jy ψ) = ((ħ ^ 2 * l2 : ℝ) : ℂ) • down Jx Jy ψ ∧
      Jz (down Jx Jy ψ) = ((ħ * (m - 1) : ℝ) : ℂ) • down Jx Jy ψ := by
  refine ⟨by rw [sq_down h, h2, map_smul], ?_⟩
  rw [jz_down h, hz, map_smul, ← sub_smul]; congr 1; push_cast; ring

/-- Climbing from `ψ` ends at a top state: some `k` steps up give a nonzero state that one more
step sends to zero, so `λ = l(l+1)` with `l = m + k`. -/
lemma exists_top (hħ : ħ ≠ 0) (sx : ∀ v w, ⟪Jx v, w⟫ = ⟪v, Jx w⟫)
    (sy : ∀ v w, ⟪Jy v, w⟫ = ⟪v, Jy w⟫) {ψ : E} (hψ : ψ ≠ 0) {l2 m : ℝ}
    (h2 : sq Jx Jy Jz ψ = ((ħ ^ 2 * l2 : ℝ) : ℂ) • ψ) (hz : Jz ψ = ((ħ * m : ℝ) : ℂ) • ψ) :
    ∃ (k : ℕ) (φ : E), φ ≠ 0 ∧ sq Jx Jy Jz φ = ((ħ ^ 2 * l2 : ℝ) : ℂ) • φ ∧
      Jz φ = ((ħ * (m + k) : ℝ) : ℂ) • φ ∧ l2 = (m + k) * (m + k + 1) := by
  by_contra hcon
  push Not at hcon
  have all : ∀ k : ℕ, ∃ φ : E, φ ≠ 0 ∧ sq Jx Jy Jz φ = ((ħ ^ 2 * l2 : ℝ) : ℂ) • φ ∧
      Jz φ = ((ħ * (m + k) : ℝ) : ℂ) • φ := by
    intro k
    induction k with
    | zero => exact ⟨ψ, hψ, h2, by simpa using hz⟩
    | succ k ih =>
      obtain ⟨φ, h0, h3, h4⟩ := ih
      obtain ⟨h5, h6⟩ := up_state h h3 h4
      refine ⟨up Jx Jy φ, fun h7 => ?_, h5, by rw [h6]; congr 2; push_cast; ring⟩
      have h8 := norm_up_sq h sx sy h3 h4
      rw [h7, norm_zero] at h8
      have h9 : 0 < ‖φ‖ := norm_pos_iff.mpr h0
      have h10 : l2 - (m + k) * (m + k + 1) = 0 := by
        have : ħ ^ 2 * (l2 - (m + k) * (m + k + 1)) * ‖φ‖ ^ 2 = 0 := by rw [← h8]; norm_num
        simpa [hħ, h9.ne'] using this
      exact hcon k φ h0 h3 h4 (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_gt (l2 + 1 - m)
  obtain ⟨φ, h0, h3, h4⟩ := all k
  have h5 := sq_eigenvalue_le h hħ sx sy h0 h3 h4
  nlinarith

/-- Descending from `ψ` ends at a bottom state, so `λ = l'(l'-1)` with `l' = m - k`. -/
lemma exists_bottom (hħ : ħ ≠ 0) (sx : ∀ v w, ⟪Jx v, w⟫ = ⟪v, Jx w⟫)
    (sy : ∀ v w, ⟪Jy v, w⟫ = ⟪v, Jy w⟫) {ψ : E} (hψ : ψ ≠ 0) {l2 m : ℝ}
    (h2 : sq Jx Jy Jz ψ = ((ħ ^ 2 * l2 : ℝ) : ℂ) • ψ) (hz : Jz ψ = ((ħ * m : ℝ) : ℂ) • ψ) :
    ∃ k : ℕ, l2 = (m - k) * (m - k - 1) := by
  by_contra hcon
  push Not at hcon
  have all : ∀ k : ℕ, ∃ φ : E, φ ≠ 0 ∧ sq Jx Jy Jz φ = ((ħ ^ 2 * l2 : ℝ) : ℂ) • φ ∧
      Jz φ = ((ħ * (m - k) : ℝ) : ℂ) • φ := by
    intro k
    induction k with
    | zero => exact ⟨ψ, hψ, h2, by simpa using hz⟩
    | succ k ih =>
      obtain ⟨φ, h0, h3, h4⟩ := ih
      obtain ⟨h5, h6⟩ := down_state h h3 h4
      refine ⟨down Jx Jy φ, fun h7 => ?_, h5, by rw [h6]; congr 2; push_cast; ring⟩
      have h8 := norm_down_sq h sx sy h3 h4
      rw [h7, norm_zero] at h8
      have h9 : 0 < ‖φ‖ := norm_pos_iff.mpr h0
      have h10 : l2 - (m - k) * (m - k - 1) = 0 := by
        have : ħ ^ 2 * (l2 - (m - k) * (m - k - 1)) * ‖φ‖ ^ 2 = 0 := by rw [← h8]; norm_num
        simpa [hħ, h9.ne'] using this
      exact hcon k (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_gt (l2 + 1 + m)
  obtain ⟨φ, h0, h3, h4⟩ := all k
  have h5 := sq_eigenvalue_le h hħ sx sy h0 h3 h4
  nlinarith

/-- **The allowed values.** Let `ψ ≠ 0` be sharp in `J²`, with value `ħ²λ`, and in `Jz`, with value
`ħm`. Then there is a whole number `N = 2l` with `λ = l(l+1)`; `m = l - k` for some
`k = 0, …, N`; and for each `k = 0, …, N` the value `m = l - k` occurs. -/
theorem spin_spectrum (hħ : ħ ≠ 0) (sx : ∀ v w, ⟪Jx v, w⟫ = ⟪v, Jx w⟫)
    (sy : ∀ v w, ⟪Jy v, w⟫ = ⟪v, Jy w⟫) {ψ : E} (hψ : ψ ≠ 0) {l2 m : ℝ}
    (h2 : sq Jx Jy Jz ψ = ((ħ ^ 2 * l2 : ℝ) : ℂ) • ψ) (hz : Jz ψ = ((ħ * m : ℝ) : ℂ) • ψ) :
    ∃ N : ℕ, l2 = (N / 2 : ℝ) * (N / 2 + 1) ∧ (∃ k ≤ N, m = N / 2 - k) ∧
      ∀ k ≤ N, ∃ φ : E, φ ≠ 0 ∧ sq Jx Jy Jz φ = ((ħ ^ 2 * l2 : ℝ) : ℂ) • φ ∧
        Jz φ = ((ħ * (N / 2 - k) : ℝ) : ℂ) • φ := by
  obtain ⟨k, top, ht0, ht2, htz, hk⟩ := exists_top h hħ sx sy hψ h2 hz
  obtain ⟨j, hj⟩ := exists_bottom h hħ sx sy hψ h2 hz
  -- the two ends are `l` and `-l`
  have hl : m = ((k + j : ℕ) : ℝ) / 2 - k := by
    have e : (m + k + (m - j)) * ((k : ℝ) + j + 1) = 0 := by
      have := hk.symm.trans hj; linear_combination this
    have hpos : ((k : ℝ) + j + 1) ≠ 0 := by positivity
    have := (mul_eq_zero.mp e).resolve_right hpos
    push_cast; linarith
  have hN : m + k = ((k + j : ℕ) : ℝ) / 2 := by rw [hl]; ring
  rw [hN] at htz hk
  refine ⟨k + j, hk, ⟨k, by omega, hl⟩, fun i hi => ?_⟩
  induction i with
  | zero => exact ⟨top, ht0, ht2, by simpa using htz⟩
  | succ i ih =>
    obtain ⟨φ, h0, h3, h4⟩ := ih (by omega)
    obtain ⟨h5, h6⟩ := down_state h h3 h4
    refine ⟨down Jx Jy φ, fun h7 => ?_, h5, by rw [h6]; congr 2; push_cast; ring⟩
    have h8 := norm_down_sq h sx sy h3 h4
    rw [h7, norm_zero] at h8
    have h9 : 0 < ‖φ‖ := norm_pos_iff.mpr h0
    set L : ℝ := ((k + j : ℕ) : ℝ) / 2 with hL
    have h10 : l2 - (L - i) * (L - i - 1) = 0 := by
      have : ħ ^ 2 * (l2 - (L - i) * (L - i - 1)) * ‖φ‖ ^ 2 = 0 := by rw [← h8]; norm_num
      simpa [hħ, h9.ne'] using this
    -- `l(l+1) - m(m-1) = (l+m)(l-m+1)` is positive for `m > -l`
    have h11 : (2 * L - i) * ((i : ℝ) + 1) = 0 := by rw [hk] at h10; linear_combination h10
    have h12 : (i : ℝ) + 1 ≤ 2 * L := by
      have hi' : ((i + 1 : ℕ) : ℝ) ≤ ((k + j : ℕ) : ℝ) := by exact_mod_cast hi
      rw [hL]; push_cast at hi' ⊢; linarith
    have h13 : 0 < (2 * L - i) * ((i : ℝ) + 1) := by
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      apply mul_pos <;> linarith
    exact h13.ne' h11

end Hilbert

/-! ## Selection rules -/

/-- **Dirac's identity.** Let `[Jᵢ, Jⱼ] = c εᵢⱼₖ Jₖ`, `[Jᵢ, Vⱼ] = c εᵢⱼₖ Vₖ` and `J · V = 0`. With
`T = J²`, `[T, [T, V_z]] = -2c² (T V_z + V_z T)`. For `c = iħ` the factor is `2ħ²`. -/
theorem dirac_identity {A : Type*} [Ring A] [Algebra ℂ A] (c : ℂ) {Jx Jy Jz Vx Vy Vz : A}
    (jxy : Jx * Jy - Jy * Jx = c • Jz) (jyz : Jy * Jz - Jz * Jy = c • Jx)
    (jzx : Jz * Jx - Jx * Jz = c • Jy)
    (xx : Jx * Vx - Vx * Jx = 0) (yy : Jy * Vy - Vy * Jy = 0) (zz : Jz * Vz - Vz * Jz = 0)
    (xy : Jx * Vy - Vy * Jx = c • Vz) (yz : Jy * Vz - Vz * Jy = c • Vx)
    (zx : Jz * Vx - Vx * Jz = c • Vy) (yx : Jy * Vx - Vx * Jy = -(c • Vz))
    (zy : Jz * Vy - Vy * Jz = -(c • Vx)) (xz : Jx * Vz - Vz * Jx = -(c • Vy))
    (dot : Jx * Vx + Jy * Vy + Jz * Vz = 0) :
    let T := Jx * Jx + Jy * Jy + Jz * Jz
    T * (T * Vz) - 2 • (T * (Vz * T)) + (Vz * T) * T = (-(2 * c ^ 2)) • (T * Vz + Vz * T) := by
  intro T
  have r1 : Jy * Jx = Jx * Jy - c • Jz := by rw [← jxy]; abel
  have r2 : Jz * Jy = Jy * Jz - c • Jx := by rw [← jyz]; abel
  have r3 : Jz * Jx = Jx * Jz + c • Jy := by rw [← jzx]; abel
  have v1 : Vx * Jx = Jx * Vx := (sub_eq_zero.mp xx).symm
  have v2 : Vy * Jy = Jy * Vy := (sub_eq_zero.mp yy).symm
  have v3 : Vz * Jz = Jz * Vz := (sub_eq_zero.mp zz).symm
  have v4 : Vy * Jx = Jx * Vy - c • Vz := by rw [← xy]; abel
  have v5 : Vz * Jy = Jy * Vz - c • Vx := by rw [← yz]; abel
  have v6 : Vx * Jz = Jz * Vx - c • Vy := by rw [← zx]; abel
  have v7 : Vx * Jy = Jy * Vx + c • Vz := by
    have : c • Vz = -(Jy * Vx - Vx * Jy) := by rw [yx, neg_neg]
    rw [this]; abel
  have v8 : Vy * Jz = Jz * Vy + c • Vx := by
    have : c • Vx = -(Jz * Vy - Vy * Jz) := by rw [zy, neg_neg]
    rw [this]; abel
  have v9 : Vz * Jx = Jx * Vz + c • Vy := by
    have : c • Vy = -(Jx * Vz - Vz * Jx) := by rw [xz, neg_neg]
    rw [this]; abel
  have d : Jz * Vz = -(Jx * Vx) - Jy * Vy := by
    have := eq_neg_of_add_eq_zero_right dot; rw [this]; abel
  -- `[T, V_z]`, `[T, V_x]`, `[T, V_y]`
  have cz : T * Vz - Vz * T = (2 * c) • (Jy * Vx) - (2 * c) • (Jx * Vy) + (2 * c ^ 2) • Vz := by
    have e1 : Vz * (Jx * Jx) = Jx * Jx * Vz + (2 * c) • (Jx * Vy) - c ^ 2 • Vz := by
      rw [← mul_assoc, v9, add_mul, mul_assoc, v9, smul_mul_assoc, v4, mul_add, mul_smul_comm,
        ← mul_assoc]; module
    have e2 : Vz * (Jy * Jy) = Jy * Jy * Vz - (2 * c) • (Jy * Vx) - c ^ 2 • Vz := by
      rw [← mul_assoc, v5, sub_mul, mul_assoc, v5, smul_mul_assoc, v7, mul_sub, mul_smul_comm,
        ← mul_assoc]; module
    have e3 : Vz * (Jz * Jz) = Jz * Jz * Vz := by rw [← mul_assoc, v3, mul_assoc, v3, ← mul_assoc]
    simp only [T, add_mul, mul_add, e1, e2, e3]; module
  have cx : T * Vx - Vx * T = (2 * c) • (Jz * Vy) - (2 * c) • (Jy * Vz) + (2 * c ^ 2) • Vx := by
    have e1 : Vx * (Jy * Jy) = Jy * Jy * Vx + (2 * c) • (Jy * Vz) - c ^ 2 • Vx := by
      rw [← mul_assoc, v7, add_mul, mul_assoc, v7, smul_mul_assoc, v5, mul_add, mul_smul_comm,
        ← mul_assoc]; module
    have e2 : Vx * (Jz * Jz) = Jz * Jz * Vx - (2 * c) • (Jz * Vy) - c ^ 2 • Vx := by
      rw [← mul_assoc, v6, sub_mul, mul_assoc, v6, smul_mul_assoc, v8, mul_sub, mul_smul_comm,
        ← mul_assoc]; module
    have e3 : Vx * (Jx * Jx) = Jx * Jx * Vx := by rw [← mul_assoc, v1, mul_assoc, v1, ← mul_assoc]
    simp only [T, add_mul, mul_add, e1, e2, e3]; module
  have cy : T * Vy - Vy * T = (2 * c) • (Jx * Vz) - (2 * c) • (Jz * Vx) + (2 * c ^ 2) • Vy := by
    have e1 : Vy * (Jz * Jz) = Jz * Jz * Vy + (2 * c) • (Jz * Vx) - c ^ 2 • Vy := by
      rw [← mul_assoc, v8, add_mul, mul_assoc, v8, smul_mul_assoc, v6, mul_add, mul_smul_comm,
        ← mul_assoc]; module
    have e2 : Vy * (Jx * Jx) = Jx * Jx * Vy - (2 * c) • (Jx * Vz) - c ^ 2 • Vy := by
      rw [← mul_assoc, v4, sub_mul, mul_assoc, v4, smul_mul_assoc, v9, mul_sub, mul_smul_comm,
        ← mul_assoc]; module
    have e3 : Vy * (Jy * Jy) = Jy * Jy * Vy := by rw [← mul_assoc, v2, mul_assoc, v2, ← mul_assoc]
    simp only [T, add_mul, mul_add, e1, e2, e3]; module
  -- `T` commutes with `J_x` and `J_y`
  have tx : T * Jx = Jx * T := by
    have e1 : Jy * Jy * Jx = Jx * (Jy * Jy) - c • (Jz * Jy) - c • (Jy * Jz) := by
      rw [mul_assoc, r1, mul_sub, ← mul_assoc, r1, sub_mul, mul_assoc, smul_mul_assoc,
        mul_smul_comm]
    have e2 : Jz * Jz * Jx = Jx * (Jz * Jz) + c • (Jy * Jz) + c • (Jz * Jy) := by
      rw [mul_assoc, r3, mul_add, ← mul_assoc, r3, add_mul, mul_assoc, smul_mul_assoc,
        mul_smul_comm]
    simp only [T, add_mul, mul_add, e1, e2, mul_assoc]; module
  have ty : T * Jy = Jy * T := by
    have s1 : Jx * Jy = Jy * Jx + c • Jz := by rw [← jxy]; abel
    have e1 : Jx * Jx * Jy = Jy * (Jx * Jx) + c • (Jz * Jx) + c • (Jx * Jz) := by
      rw [mul_assoc, s1, mul_add, ← mul_assoc, s1, add_mul, mul_assoc, smul_mul_assoc,
        mul_smul_comm]
    have e2 : Jz * Jz * Jy = Jy * (Jz * Jz) - c • (Jx * Jz) - c • (Jz * Jx) := by
      rw [mul_assoc, r2, mul_sub, ← mul_assoc, r2, sub_mul, mul_assoc, smul_mul_assoc,
        mul_smul_comm]
    simp only [T, add_mul, mul_add, e1, e2, mul_assoc]; module
  -- the double commutator
  set K := T * Vz - Vz * T with hK
  have hTK : T * K - K * T = (2 * c) • (Jy * (T * Vx - Vx * T)) - (2 * c) • (Jx * (T * Vy - Vy * T)) +
      (2 * c ^ 2) • K := by
    have h2 : (2 * c ^ 2) • K = (2 * c ^ 2) • (T * Vz - Vz * T) := by rw [hK]
    rw [h2, cz]
    have a1 : T * (Jy * Vx) = Jy * (T * Vx) := by rw [← mul_assoc, ty, mul_assoc]
    have a2 : T * (Jx * Vy) = Jx * (T * Vy) := by rw [← mul_assoc, tx, mul_assoc]
    simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, a1, a2, mul_assoc]
    module
  have b1 : Jy * (Jz * Vy) + Jx * (Jz * Vx) = -(Jz * (Jz * Vz)) + c • (Jx * Vy) - c • (Jy * Vx) := by
    have s1 : Jy * Jz = Jz * Jy + c • Jx := by rw [← jyz]; abel
    have s2 : Jx * Jz = Jz * Jx - c • Jy := by rw [← jzx]; abel
    rw [← mul_assoc, ← mul_assoc, s1, s2, d]
    simp only [mul_sub, mul_neg, add_mul, sub_mul, smul_mul_assoc, mul_assoc]; module
  have hfin : T * K - K * T = (-(4 * c ^ 2)) • (T * Vz) + (2 * c ^ 2) • K := by
    rw [hTK, cx, cy]
    have b2 : Jy * (Jz * Vy) = -(Jz * (Jz * Vz)) + c • (Jx * Vy) - c • (Jy * Vx) -
        Jx * (Jz * Vx) := by rw [← b1]; abel
    simp only [mul_add, mul_sub, mul_smul_comm, b2, T, add_mul, mul_assoc]
    module
  have e : T * (T * Vz) - 2 • (T * (Vz * T)) + (Vz * T) * T = T * K - K * T := by
    simp only [hK, mul_sub, sub_mul, mul_assoc]; abel
  rw [e, hfin, hK]; module

/-- **Rule for `m`.** If `[Jz, Vz] = 0`, a nonzero matrix element of `Vz` between states with
`Jz = ħm` and `Jz = ħm'` needs `m' = m`. -/
theorem selection_rule_m {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Jz Vz : E →ₗ[ℂ] E} (hħ : ħ ≠ 0) (sz : ∀ v w, inner ℂ (Jz v) w = inner ℂ v (Jz w))
    (hc : ∀ v, Jz (Vz v) = Vz (Jz v)) {φ ψ : E} {m m' : ℝ} (hφ : Jz φ = ((ħ * m' : ℝ) : ℂ) • φ)
    (hψ : Jz ψ = ((ħ * m : ℝ) : ℂ) • ψ) (hne : inner ℂ φ (Vz ψ) ≠ 0) : m' = m := by
  have h1 := sz φ (Vz ψ)
  rw [hc, hψ, map_smul, hφ, inner_smul_left, inner_smul_right, conj_ofReal] at h1
  have h2 := mul_right_cancel₀ hne h1
  have h3 : ħ * m' = ħ * m := by exact_mod_cast h2
  exact mul_left_cancel₀ hħ h3

/-- If `[J², [J², V]] = 2ħ²(J² V + V J²)`, a nonzero matrix element of `V` between `l` and `l'` needs
`l' = l + 1`, `l = l' + 1`, or `l = l' = 0`. -/
theorem selection_rule_of_dirac {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J2 W : E →ₗ[ℂ] E} (hħ : ħ ≠ 0) (s2 : ∀ v w, inner ℂ (J2 v) w = inner ℂ v (J2 w))
    (hD : ∀ v, J2 (J2 (W v)) - 2 • J2 (W (J2 v)) + W (J2 (J2 v)) =
      ((2 * ħ ^ 2 : ℝ) : ℂ) • (J2 (W v) + W (J2 v))) {φ ψ : E} {l l' : ℕ}
    (hφ : J2 φ = ((ħ ^ 2 * (l' * (l' + 1)) : ℝ) : ℂ) • φ)
    (hψ : J2 ψ = ((ħ ^ 2 * (l * (l + 1)) : ℝ) : ℂ) • ψ) (hne : inner ℂ φ (W ψ) ≠ 0) :
    l' = l + 1 ∨ l = l' + 1 ∨ (l = 0 ∧ l' = 0) := by
  have hJ : ∀ v, inner ℂ φ (J2 v) = ((ħ ^ 2 * (l' * (l' + 1)) : ℝ) : ℂ) * inner ℂ φ v := fun v => by
    rw [← s2, hφ, inner_smul_left, conj_ofReal]
  have h1 := congrArg (inner ℂ φ) (hD ψ)
  rw [inner_add_right, inner_sub_right, two_smul, inner_add_right, inner_smul_right,
    inner_add_right, hJ, hJ, hJ, hψ, map_smul, map_smul, map_smul, hψ, map_smul, smul_smul,
    inner_smul_right, inner_smul_right] at h1
  set a : ℝ := l' * (l' + 1) with ha
  set b : ℝ := l * (l + 1) with hb
  have h2 : (((ħ ^ 2) ^ 2 * ((a - b) ^ 2 - 2 * (a + b)) : ℝ) : ℂ) * inner ℂ φ (W ψ) = 0 := by
    push_cast at h1 ⊢; linear_combination h1
  have h3 := (mul_eq_zero.mp h2).resolve_right hne
  have h4 : (ħ ^ 2) ^ 2 * ((a - b) ^ 2 - 2 * (a + b)) = 0 := by exact_mod_cast h3
  have h5 := (mul_eq_zero.mp h4).resolve_left (by positivity)
  -- `(a-b)² - 2(a+b) = ((l'-l)² - 1)((l'+l+1)² - 1)`
  have h6 : ((l' : ℝ) - l - 1) * (l' - l + 1) * ((l' + l) * (l' + l + 2)) = 0 := by
    rw [ha, hb] at h5; linear_combination h5
  rcases mul_eq_zero.mp h6 with h7 | h7
  · rcases mul_eq_zero.mp h7 with h8 | h8
    · left; have : (l' : ℝ) = l + 1 := by linarith
      exact_mod_cast this
    · right; left; have : (l : ℝ) = l' + 1 := by linarith
      exact_mod_cast this
  · right; right
    have p1 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have p2 : (0 : ℝ) ≤ l' := Nat.cast_nonneg l'
    have h8 := (mul_eq_zero.mp h7).resolve_right (by positivity)
    constructor
    · have : (l : ℝ) = 0 := by linarith
      exact_mod_cast this
    · have : (l' : ℝ) = 0 := by linarith
      exact_mod_cast this

/-- **Rule for `l`.** Let `Vx, Vy, Vz` be a vector operator for `J` (`[Jᵢ, Vⱼ] = iħ εᵢⱼₖ Vₖ`) with
`J · V = 0`, as the position of a particle is for its orbital angular momentum. A nonzero matrix
element of `Vz` between states with `J² = ħ²l(l+1)` and `J² = ħ²l'(l'+1)` needs `l' = l + 1`,
`l = l' + 1`, or `l = l' = 0`. -/
theorem selection_rule_l {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Jx Jy Jz Vx Vy Vz : Module.End ℂ E} (hħ : ħ ≠ 0) (h : IsAngularMomentum ħ Jx Jy Jz)
    (sx : ∀ v w, inner ℂ (Jx v) w = inner ℂ v (Jx w))
    (sy : ∀ v w, inner ℂ (Jy v) w = inner ℂ v (Jy w))
    (sz : ∀ v w, inner ℂ (Jz v) w = inner ℂ v (Jz w))
    (xx : Jx * Vx - Vx * Jx = 0) (yy : Jy * Vy - Vy * Jy = 0) (zz : Jz * Vz - Vz * Jz = 0)
    (xy : Jx * Vy - Vy * Jx = (I * ħ) • Vz) (yz : Jy * Vz - Vz * Jy = (I * ħ) • Vx)
    (zx : Jz * Vx - Vx * Jz = (I * ħ) • Vy) (yx : Jy * Vx - Vx * Jy = -((I * ħ) • Vz))
    (zy : Jz * Vy - Vy * Jz = -((I * ħ) • Vx)) (xz : Jx * Vz - Vz * Jx = -((I * ħ) • Vy))
    (dot : Jx * Vx + Jy * Vy + Jz * Vz = 0) {φ ψ : E} {l l' : ℕ}
    (hφ : (Jx * Jx + Jy * Jy + Jz * Jz) φ = ((ħ ^ 2 * (l' * (l' + 1)) : ℝ) : ℂ) • φ)
    (hψ : (Jx * Jx + Jy * Jy + Jz * Jz) ψ = ((ħ ^ 2 * (l * (l + 1)) : ℝ) : ℂ) • ψ)
    (hne : inner ℂ φ (Vz ψ) ≠ 0) : l' = l + 1 ∨ l = l' + 1 ∨ (l = 0 ∧ l' = 0) := by
  have hD := dirac_identity (I * (ħ : ℂ)) h.xy h.yz h.zx xx yy zz xy yz zx yx zy xz dot
  have hc : -(2 * (I * (ħ : ℂ)) ^ 2) = ((2 * ħ ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, I_sq]; push_cast; ring
  rw [hc] at hD
  refine selection_rule_of_dirac hħ (J2 := Jx * Jx + Jy * Jy + Jz * Jz) (W := Vz) (fun v w => ?_)
    (fun v => ?_) hφ hψ hne
  · simp only [LinearMap.add_apply, mul_apply_eq_comp, inner_add_left, inner_add_right, sx, sy, sz]
  · exact LinearMap.congr_fun hD v

end PhyslibQuantumMechanics.AngularMomentum
