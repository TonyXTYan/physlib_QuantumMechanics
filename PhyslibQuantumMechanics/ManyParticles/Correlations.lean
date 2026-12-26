/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.ManyParticles.PairedState

/-!
# Correlation functions of thermal and paired states

## Overview

A field `ψ(r) = ∑ u_p(r) a_p` takes a particle out at `r`, where `r` may be a position, a momentum or
any other label and the `u_p` are the wave functions of the modes. The first-order correlation
function `G₁(r, r') = ⟨ψ†(r) ψ(r')⟩` holds the density `ρ(r) = G₁(r, r)` and the coherence between two
points, and

  `g₁(r, r') = G₁(r, r')/√(ρ(r) ρ(r'))`,  `g₂(r, r') = ⟨ψ†(r) ψ†(r') ψ(r') ψ(r)⟩/(ρ(r) ρ(r'))`.

`g₂` is the chance to find particles at `r` and `r'` together, compared with independent particles.
Wick's theorem gives it from the pair means, for bosons (`ε = 1`) and fermions (`ε = -1`).

## Key results

* `IsWickState.g2_eq` : `g₂(r, r') = 1 + ε|g₁(r, r')|² + |⟨ψ(r')ψ(r)⟩|²/(ρ(r)ρ(r'))` in every thermal
  or paired state.
* `IsThermal.g2` : **in a thermal state `g₂ = 1 ± |g₁|²`** (Hanbury Brown and Twiss): bosons bunch and
  fermions keep apart over the distance on which `g₁` falls off. `norm_g1_le_one` : `|g₁| ≤ 1`;
  `g1_self` : `g₁(r, r) = 1`, so at one point `g₂` is `2` or `0`.
* `IsThermal.correlation_boson`, `correlation_fermion` : correlations of order `m` are the
  permanent or the determinant of `G₁(rᵢ, rⱼ)`; `correlation_boson_same` : `m!` at one point for thermal bosons.
* `Fock.g2_bose`, `Fock.g2_fermi` : the same for the thermal state on the Fock space, and
  `Fock.tendsto_g2_bose`, `Fock.tendsto_g2_fermi` for a field with infinitely many modes, as the
  limit of fields with finitely many.
* `IsPaired.g2_cross` : **between the two sides of a pair source**
  `g₂ = 1 + |M(r, r')|²/(ρ_A(r) ρ_B(r'))`, `M = ∑ m_k f_k(r) h_k(r')`, `|m_k|² = n_k(1 + εn_k)`;
  `IsPaired.g2_sameA` : on one side `g₂ = 1 ± |g₁|²`, as if the source were thermal.
* `IsPaired.g2_whole` : both peaks in one field, for atoms that can't be told apart.
* `IsPaired.tendsto_g2_cross`, `tendsto_g2_sameA` : the same with infinitely many pairs of modes.
* `cauchySchwarz_violated_iff` : for bosons with same-side pair densities `2ρ²` the classical
  bound `G_AB² ≤ G_AA G_BB` is broken exactly when `|M|² > ρ_A ρ_B`.
  `cauchySchwarz_one_pair` proves this for one pair of boson modes with positive densities.
  `IsPaired.dens_mul_dens_lt_partner` : for bosons at a point of positive density, when the waves
  are conjugate and the nonzero pair amplitudes have a common phase and modulus below one.

## Hypotheses

The densities at the points considered are not zero. The states are those of `IsThermal` and
`IsPaired`: free particles, with no interaction left when they are counted.
-/

namespace PhyslibQuantumMechanics.ManyParticles

open scoped ComplexConjugate

variable {A : Type*} [Ring A] [Algebra ℂ A] {X : Type*}

/-! ## A. Fields and correlation functions -/

section defs

/-- `G₁(r, r') = ⟨ψ†(r) ψ(r')⟩`. -/
def corr1 (ω : A →ₗ[ℂ] ℂ) (ψd ψ : X → A) (r r' : X) : ℂ := ω (ψd r * ψ r')

/-- The density `ρ(r) = ⟨ψ†(r) ψ(r)⟩`. -/
def dens (ω : A →ₗ[ℂ] ℂ) (ψd ψ : X → A) (r : X) : ℝ := (corr1 ω ψd ψ r r).re

/-- `g₁(r, r') = G₁(r, r')/√(ρ(r) ρ(r'))`. -/
noncomputable def g1 (ω : A →ₗ[ℂ] ℂ) (ψd ψ : X → A) (r r' : X) : ℂ :=
  corr1 ω ψd ψ r r' / (√(dens ω ψd ψ r * dens ω ψd ψ r') : ℝ)

/-- `g₂(r, r') = ⟨ψ†(r) φ†(r') φ(r') ψ(r)⟩/(ρ_ψ(r) ρ_φ(r'))`, for two fields or, with `φ = ψ`, for
one. -/
noncomputable def g2 (ω : A →ₗ[ℂ] ℂ) (ψd ψ φd φ : X → A) (r r' : X) : ℂ :=
  ω (ψd r * φd r' * φ r' * ψ r) / ((dens ω ψd ψ r * dens ω φd φ r' : ℝ) : ℂ)

end defs

namespace IsWickState

variable {ε : ℂ} {G : Set A} {ω : A →ₗ[ℂ] ℂ} {ψd ψ φd φ : X → A}

/-- **The pair density from Wick's theorem**, for two fields `ψ`, `φ`. -/
theorem pair_density (h : IsWickState ε G ω) (h1 : ∀ r, ψd r ∈ Submodule.span ℂ G)
    (h2 : ∀ r, ψ r ∈ Submodule.span ℂ G) (h3 : ∀ r, φd r ∈ Submodule.span ℂ G)
    (h4 : ∀ r, φ r ∈ Submodule.span ℂ G) (r r' : X) :
    ω (ψd r * φd r' * φ r' * ψ r) = ω (ψd r * ψ r) * ω (φd r' * φ r') +
      ε * ω (ψd r * φ r') * ω (φd r' * ψ r) + ω (ψd r * φd r') * ω (φ r' * ψ r) := by
  rw [h.four (h1 r) (h3 r') (h4 r') (h2 r)]; ring

/-- **`g₂` in a thermal or paired state**: `1 + ε|g₁|² + |⟨ψψ⟩|²/ρρ'`. -/
theorem g2_eq (h : IsWickState ε G ω) (h1 : ∀ r, ψd r ∈ Submodule.span ℂ G)
    (h2 : ∀ r, ψ r ∈ Submodule.span ℂ G)
    (hc : ∀ r r', ω (ψd r * ψ r') = conj (ω (ψd r' * ψ r)))
    (ha : ∀ r r', ω (ψd r * ψd r') = conj (ω (ψ r' * ψ r))) {r r' : X}
    (hr : 0 < dens ω ψd ψ r) (hr' : 0 < dens ω ψd ψ r') :
    g2 ω ψd ψ ψd ψ r r' = 1 + ε * ((‖g1 ω ψd ψ r r'‖ ^ 2 : ℝ) : ℂ) +
      ((‖ω (ψ r' * ψ r)‖ ^ 2 / (dens ω ψd ψ r * dens ω ψd ψ r') : ℝ) : ℂ) := by
  have e : ∀ s, ω (ψd s * ψ s) = ((dens ω ψd ψ s : ℝ) : ℂ) := fun s =>
    (Complex.conj_eq_iff_re.1 (hc s s).symm).symm
  have hne : ((dens ω ψd ψ r * dens ω ψd ψ r' : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos hr hr').ne'
  have e1 : ((‖g1 ω ψd ψ r r'‖ ^ 2 : ℝ) : ℂ) =
      ω (ψd r * ψ r') * ω (ψd r' * ψ r) / ((dens ω ψd ψ r * dens ω ψd ψ r' : ℝ) : ℂ) := by
    rw [g1, corr1, norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (mul_pos hr hr').le, Complex.ofReal_div, hc r' r, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  rw [g2, h.pair_density h1 h2 h1 h2, e1, e, e, ha, mul_comm (conj _), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_div, add_div, add_div, ← Complex.ofReal_mul,
    div_self hne, mul_assoc, mul_div_assoc]

end IsWickState

/-! ## B. Fields made of modes -/

section field

variable {B : Type*}

/-- The field `ψ(r) = ∑_{p ∈ S} u_p(r) a_p` of the modes in `S`. -/
def field (S : Finset B) (u : B → X → ℂ) (a : B → A) (r : X) : A := ∑ p ∈ S, u p r • a p

/-- The adjoint field `ψ†(r) = ∑_{p ∈ S} ū_p(r) a_p†`. -/
def fieldDag (S : Finset B) (u : B → X → ℂ) (ad : B → A) (r : X) : A := ∑ p ∈ S, conj (u p r) • ad p

variable {S : Finset B} {u : B → X → ℂ} {a ad : B → A}

lemma field_mem {V : Submodule ℂ A} (h : ∀ p, a p ∈ V) (r : X) : field S u a r ∈ V :=
  V.sum_mem fun p _ => V.smul_mem _ (h p)

lemma fieldDag_mem {V : Submodule ℂ A} (h : ∀ p, ad p ∈ V) (r : X) : fieldDag S u ad r ∈ V :=
  V.sum_mem fun p _ => V.smul_mem _ (h p)

lemma map_sum_mul_sum {C : Type*} (ω : A →ₗ[ℂ] ℂ) (S : Finset B) (T : Finset C) (c : B → ℂ)
    (d : C → ℂ) (x : B → A) (y : C → A) : ω ((∑ p ∈ S, c p • x p) * ∑ q ∈ T, d q • y q) =
      ∑ p ∈ S, ∑ q ∈ T, c p * d q * ω (x p * y q) := by
  rw [Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mul_smul_comm, map_smul, smul_eq_mul]

/-- `G₁` of modes with occupations `n_p`: `∑ n_p ū_p(r) u_p(r')`. -/
def modeCorr (S : Finset B) (n : B → ℝ) (u : B → X → ℂ) (r r' : X) : ℂ :=
  ∑ p ∈ S, ((n p : ℝ) : ℂ) * (conj (u p r) * u p r')

/-- The density of modes with occupations `n_p`: `∑ n_p |u_p(r)|²`. -/
noncomputable def modeDens (S : Finset B) (n : B → ℝ) (u : B → X → ℂ) (r : X) : ℝ := ∑ p ∈ S, n p * ‖u p r‖ ^ 2

lemma modeCorr_self (S : Finset B) (n : B → ℝ) (u : B → X → ℂ) (r : X) :
    modeCorr S n u r r = ((modeDens S n u r : ℝ) : ℂ) := by
  rw [modeCorr, modeDens, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]

lemma modeCorr_conj (S : Finset B) (n : B → ℝ) (u : B → X → ℂ) (r r' : X) :
    modeCorr S n u r r' = conj (modeCorr S n u r' r) := by
  rw [modeCorr, modeCorr, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_conj, mul_comm (conj _)]

/-- `|G₁(r, r')|² ≤ ρ(r) ρ(r')`. -/
theorem normSq_modeCorr_le (S : Finset B) {n : B → ℝ} (hn : ∀ p, 0 ≤ n p) (u : B → X → ℂ)
    (r r' : X) : ‖modeCorr S n u r r'‖ ^ 2 ≤ modeDens S n u r * modeDens S n u r' := by
  have h1 : ‖modeCorr S n u r r'‖ ≤ ∑ p ∈ S, (√(n p) * ‖u p r‖) * (√(n p) * ‖u p r'‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hn p), RCLike.norm_conj]
    have := Real.mul_self_sqrt (hn p)
    exact le_of_eq (by linear_combination -(‖u p r‖ * ‖u p r'‖) * this)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq S (fun p => √(n p) * ‖u p r‖) fun p => √(n p) * ‖u p r'‖
  have h3 : ∀ s, ∑ p ∈ S, (√(n p) * ‖u p s‖) ^ 2 = modeDens S n u s := fun s =>
    Finset.sum_congr rfl fun p _ => by rw [mul_pow, Real.sq_sqrt (hn p)]
  rw [h3, h3] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- `g₁` of modes with occupations `n_p`. -/
noncomputable def modeG1 (S : Finset B) (n : B → ℝ) (u : B → X → ℂ) (r r' : X) : ℂ :=
  modeCorr S n u r r' / (√(modeDens S n u r * modeDens S n u r') : ℝ)

/-- **`|g₁| ≤ 1`.** -/
theorem norm_modeG1_le_one (S : Finset B) {n : B → ℝ} (hn : ∀ p, 0 ≤ n p) (u : B → X → ℂ)
    (r r' : X) : ‖modeG1 S n u r r'‖ ≤ 1 := by
  rw [modeG1, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine div_le_one_of_le₀ (Real.le_sqrt_of_sq_le (normSq_modeCorr_le S hn u r r'))
    (Real.sqrt_nonneg _)

/-- `g₁(r, r) = 1`. -/
theorem modeG1_self {S : Finset B} {n : B → ℝ} {u : B → X → ℂ} {r : X}
    (hr : 0 < modeDens S n u r) : modeG1 S n u r r = 1 := by
  rw [modeG1, modeCorr_self, Real.sqrt_mul_self hr.le, div_self (by exact_mod_cast hr.ne')]

end field

/-! ## C. The thermal state -/

namespace IsThermal

variable {B : Type*} [DecidableEq B] {ε : ℝ} {a ad : B → A} {x : B → ℝ} {ω : A →ₗ[ℂ] ℂ}
  {S : Finset B} {u : B → X → ℂ}

/-- The occupation `n_p = x_p/(1 - ε x_p)`. -/
noncomputable def occ (ε : ℝ) (x : B → ℝ) (p : B) : ℝ := x p / (1 - ε * x p)

/-- **`G₁` of a thermal state** is `∑ n_p ū_p(r) u_p(r')`. -/
theorem corr1_field (h : IsThermal (ε : ℂ) a ad (fun p => ((x p : ℝ) : ℂ)) ω) (r r' : X) :
    corr1 ω (fieldDag S u ad) (field S u a) r r' = modeCorr S (occ ε x) u r r' := by
  rw [corr1, fieldDag, field, map_sum_mul_sum, modeCorr]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_eq_single p]
  · rw [h.cre_ann, ite_eq_left rfl, occ]; push_cast; ring
  · intro q _ hq
    rw [h.cre_ann, ite_eq_right (Ne.symm hq), mul_zero]
  · exact fun h' => absurd hp h'

theorem dens_field (h : IsThermal (ε : ℂ) a ad (fun p => ((x p : ℝ) : ℂ)) ω) (r : X) :
    dens ω (fieldDag S u ad) (field S u a) r = modeDens S (occ ε x) u r := by
  rw [dens, h.corr1_field, modeCorr_self, Complex.ofReal_re]

theorem g1_field (h : IsThermal (ε : ℂ) a ad (fun p => ((x p : ℝ) : ℂ)) ω) (r r' : X) :
    g1 ω (fieldDag S u ad) (field S u a) r r' = modeG1 S (occ ε x) u r r' := by
  rw [g1, h.corr1_field, h.dens_field, h.dens_field, modeG1]

theorem ann_ann_field (h : IsThermal (ε : ℂ) a ad (fun p => ((x p : ℝ) : ℂ)) ω) (r r' : X) :
    ω (field S u a r * field S u a r') = 0 := by
  rw [field, field, map_sum_mul_sum]
  exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by rw [h.ann_ann, mul_zero]

theorem cre_cre_field (h : IsThermal (ε : ℂ) a ad (fun p => ((x p : ℝ) : ℂ)) ω) (r r' : X) :
    ω (fieldDag S u ad r * fieldDag S u ad r') = 0 := by
  rw [fieldDag, fieldDag, map_sum_mul_sum]
  exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by rw [h.cre_cre, mul_zero]

omit [DecidableEq B] in
lemma field_mem_span (r : X) :
    field S u a r ∈ Submodule.span ℂ (Set.range a ∪ Set.range ad) :=
  field_mem (fun p => Submodule.subset_span (Or.inl ⟨p, rfl⟩)) r

omit [DecidableEq B] in
lemma fieldDag_mem_span (r : X) :
    fieldDag S u ad r ∈ Submodule.span ℂ (Set.range a ∪ Set.range ad) :=
  fieldDag_mem (fun p => Submodule.subset_span (Or.inr ⟨p, rfl⟩)) r

/-- **Hanbury Brown and Twiss**: in a thermal state `g₂(r, r') = 1 + ε|g₁(r, r')|²`, that is `1 + |g₁|²`
for bosons and `1 - |g₁|²` for fermions. -/
theorem g2 (h : IsThermal (ε : ℂ) a ad (fun p => ((x p : ℝ) : ℂ)) ω) {r r' : X}
    (hr : 0 < modeDens S (occ ε x) u r) (hr' : 0 < modeDens S (occ ε x) u r') :
    ManyParticles.g2 ω (fieldDag S u ad) (field S u a) (fieldDag S u ad) (field S u a) r r' =
      ((1 + ε * ‖modeG1 S (occ ε x) u r r'‖ ^ 2 : ℝ) : ℂ) := by
  have h1 := h.isWickState.g2_eq (ψd := fieldDag S u ad) (ψ := field S u a) (r := r) (r' := r')
    fieldDag_mem_span field_mem_span
    (fun s s' => by
      change corr1 ω _ _ s s' = conj (corr1 ω _ _ s' s)
      rw [h.corr1_field, h.corr1_field, modeCorr_conj])
    (fun s s' => by rw [h.cre_cre_field, h.ann_ann_field, map_zero])
    (by rwa [h.dens_field]) (by rwa [h.dens_field])
  rw [h1, h.ann_ann_field, h.g1_field]
  push_cast
  simp

/-- **Correlations of order `m`, bosons**: `⟨ψ†(r₁)⋯ψ†(r_m) ψ(r_m)⋯ψ(r₁)⟩` is the permanent of
`G₁(rᵢ, rⱼ)`. -/
theorem correlation_boson (h : IsThermal 1 a ad (fun p => ((x p : ℝ) : ℂ)) ω) {m : ℕ}
    (r : Fin m → X) : ω ((List.ofFn fun i => fieldDag S u ad (r i)).prod *
      (List.ofFn fun i => field S u a (r i)).reverse.prod) =
        (Matrix.of fun i j => modeCorr S (occ 1 x) u (r i) (r j)).permanent := by
  have h' : IsThermal ((1 : ℝ) : ℂ) a ad (fun p => ((x p : ℝ) : ℂ)) ω := by simpa using h
  rw [h.isWickState.normal_order_boson (fun i => fieldDag_mem_span _) (fun i => field_mem_span _)
    fun i j => h'.cre_cre_field _ _]
  congr 1
  ext i j
  exact h'.corr1_field _ _

/-- **Correlations of order `m`, fermions**: the determinant of `G₁(rᵢ, rⱼ)`. -/
theorem correlation_fermion (h : IsThermal (-1) a ad (fun p => ((x p : ℝ) : ℂ)) ω) {m : ℕ}
    (r : Fin m → X) : ω ((List.ofFn fun i => fieldDag S u ad (r i)).prod *
      (List.ofFn fun i => field S u a (r i)).reverse.prod) =
        (Matrix.of fun i j => modeCorr S (occ (-1) x) u (r i) (r j)).det := by
  have h' : IsThermal ((-1 : ℝ) : ℂ) a ad (fun p => ((x p : ℝ) : ℂ)) ω := by simpa using h
  rw [h.isWickState.normal_order_fermion (fun i => fieldDag_mem_span _) (fun i => field_mem_span _)
    fun i j => h'.cre_cre_field _ _]
  congr 1
  ext i j
  exact h'.corr1_field _ _

/-- **`m` thermal bosons at one point** are found `m!` times more often than independent ones. -/
theorem correlation_boson_same (h : IsThermal 1 a ad (fun p => ((x p : ℝ) : ℂ)) ω) (m : ℕ) (r : X) :
    ω (fieldDag S u ad r ^ m * field S u a r ^ m) =
      ((m.factorial * modeDens S (occ 1 x) u r ^ m : ℝ) : ℂ) := by
  have h1 := h.correlation_boson (S := S) (u := u) (fun _ : Fin m => r)
  rw [List.ofFn_const, List.ofFn_const, List.reverse_replicate, List.prod_replicate,
    List.prod_replicate] at h1
  rw [h1, Matrix.permanent]
  simp [modeCorr_self, Fintype.card_perm]

end IsThermal

/-! ## D. Many modes -/

section limit

variable {B : Type*} {n : B → ℝ} {u : B → X → ℂ}

/-- `G₁` of infinitely many modes. -/
noncomputable def modeCorrInf (n : B → ℝ) (u : B → X → ℂ) (r r' : X) : ℂ :=
  ∑' p, ((n p : ℝ) : ℂ) * (conj (u p r) * u p r')

/-- The density of infinitely many modes. -/
noncomputable def modeDensInf (n : B → ℝ) (u : B → X → ℂ) (r : X) : ℝ := ∑' p, n p * ‖u p r‖ ^ 2

/-- `g₁` of infinitely many modes. -/
noncomputable def modeG1Inf (n : B → ℝ) (u : B → X → ℂ) (r r' : X) : ℂ :=
  modeCorrInf n u r r' / (√(modeDensInf n u r * modeDensInf n u r') : ℝ)

/-- A finite density at two points makes the sum for `G₁` converge. -/
lemma summable_modeCorr (hn : ∀ p, 0 ≤ n p) {r r' : X} (h : Summable fun p => n p * ‖u p r‖ ^ 2)
    (h' : Summable fun p => n p * ‖u p r'‖ ^ 2) :
    Summable fun p => ((n p : ℝ) : ℂ) * (conj (u p r) * u p r') := by
  refine Summable.of_norm_bounded (h.add h') fun p => ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hn p), RCLike.norm_conj]
  nlinarith [hn p, mul_nonneg (hn p) (sq_nonneg (‖u p r‖ - ‖u p r'‖)),
    mul_nonneg (hn p) (sq_nonneg ‖u p r‖), mul_nonneg (hn p) (sq_nonneg ‖u p r'‖)]

/-- `g₁` of the first modes tends to `g₁` of all of them. -/
theorem tendsto_modeG1 (hn : ∀ p, 0 ≤ n p) {r r' : X} (h : Summable fun p => n p * ‖u p r‖ ^ 2)
    (h' : Summable fun p => n p * ‖u p r'‖ ^ 2) (hr : 0 < modeDensInf n u r)
    (hr' : 0 < modeDensInf n u r') :
    Filter.Tendsto (fun S => modeG1 S n u r r') Filter.atTop (nhds (modeG1Inf n u r r')) := by
  have h1 : Filter.Tendsto (fun S => modeCorr S n u r r') Filter.atTop
      (nhds (modeCorrInf n u r r')) := (summable_modeCorr hn h h').hasSum
  have h2 : Filter.Tendsto (fun S => modeDens S n u r) Filter.atTop (nhds (modeDensInf n u r)) :=
    h.hasSum
  have h3 : Filter.Tendsto (fun S => modeDens S n u r') Filter.atTop
      (nhds (modeDensInf n u r')) := h'.hasSum
  refine h1.div ((Complex.continuous_ofReal.tendsto _).comp (h2.mul h3).sqrt) ?_
  exact_mod_cast (Real.sqrt_pos.2 (mul_pos hr hr')).ne'

lemma eventually_modeDens_pos {r : X} (h : Summable fun p => n p * ‖u p r‖ ^ 2)
    (hr : 0 < modeDensInf n u r) : ∀ᶠ S in Filter.atTop, 0 < modeDens S n u r :=
  h.hasSum.eventually (lt_mem_nhds hr)

theorem norm_modeG1Inf_le_one (hn : ∀ p, 0 ≤ n p) {r r' : X}
    (h : Summable fun p => n p * ‖u p r‖ ^ 2) (h' : Summable fun p => n p * ‖u p r'‖ ^ 2)
    (hr : 0 < modeDensInf n u r) (hr' : 0 < modeDensInf n u r') : ‖modeG1Inf n u r r'‖ ≤ 1 :=
  le_of_tendsto (tendsto_modeG1 hn h h' hr hr').norm
    (Filter.Eventually.of_forall fun S => norm_modeG1_le_one S hn u r r')

theorem modeCorrInf_self (n : B → ℝ) (u : B → X → ℂ) (r : X) :
    modeCorrInf n u r r = ((modeDensInf n u r : ℝ) : ℂ) := by
  rw [modeCorrInf, modeDensInf, Complex.ofReal_tsum]
  refine tsum_congr fun p => ?_
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]

theorem modeG1Inf_self {r : X} (hr : 0 < modeDensInf n u r) : modeG1Inf n u r r = 1 := by
  rw [modeG1Inf, modeCorrInf_self, Real.sqrt_mul_self hr.le, div_self (by exact_mod_cast hr.ne')]

end limit

namespace Fock

variable {B F : Type*} [DecidableEq B] [LinearOrder F] {x : B → ℝ} {y : F → ℝ}

/-- `g₂` of a field of finitely many modes in the thermal state on the Fock space. -/
noncomputable def thermalG2 (x : B → ℝ) (y : F → ℝ) (ψd ψ : X → Module.End ℂ (Fock B F))
    (r r' : X) : ℂ := thermalMean x y (ψd r * ψd r' * ψ r' * ψ r) /
      (thermalMean x y (ψd r * ψ r) * thermalMean x y (ψd r' * ψ r'))

private lemma coe_field {C : Type*} (S : Finset C) (u : C → X → ℂ) (a : C → ladderAlgebra B F)
    (r : X) : ((field S u a r : ladderAlgebra B F) : Module.End ℂ (Fock B F)) =
      field S u (fun p => (a p : Module.End ℂ (Fock B F))) r := by
  rw [field, field, ← Subalgebra.coe_val, map_sum]; rfl

private lemma coe_fieldDag {C : Type*} (S : Finset C) (u : C → X → ℂ) (a : C → ladderAlgebra B F)
    (r : X) : ((fieldDag S u a r : ladderAlgebra B F) : Module.End ℂ (Fock B F)) =
      fieldDag S u (fun p => (a p : Module.End ℂ (Fock B F))) r := by
  rw [fieldDag, fieldDag, ← Subalgebra.coe_val, map_sum]; rfl

private lemma thermalG2_eq {C : Type*} (h : IsBoltzmann x y) {ε : ℝ} [DecidableEq C]
    {a ad : C → ladderAlgebra B F} {z : C → ℝ}
    (ht : IsThermal (ε : ℂ) a ad (fun p => ((z p : ℝ) : ℂ)) (thermal h)) (S : Finset C)
    (u : C → X → ℂ) {r r' : X} (hr : 0 < modeDens S (IsThermal.occ ε z) u r)
    (hr' : 0 < modeDens S (IsThermal.occ ε z) u r') :
    thermalG2 x y (fieldDag S u fun p => (ad p : Module.End ℂ (Fock B F)))
      (field S u fun p => (a p : Module.End ℂ (Fock B F))) r r' =
        ((1 + ε * ‖modeG1 S (IsThermal.occ ε z) u r r'‖ ^ 2 : ℝ) : ℂ) := by
  rw [← ht.g2 hr hr', ManyParticles.g2, Complex.ofReal_mul]
  have e : ∀ s, ((dens (thermal h) (fieldDag S u ad) (field S u a) s : ℝ) : ℂ) =
      thermal h (fieldDag S u ad s * field S u a s) := fun s => by
    rw [ht.dens_field, ← modeCorr_self, ← ht.corr1_field]; rfl
  rw [e, e, thermal_apply, thermal_apply, thermal_apply, thermalG2]
  simp only [Subalgebra.coe_mul, coe_field, coe_fieldDag]

/-- **Bosons bunch**: `g₂(r, r') = 1 + |g₁(r, r')|²` for a field `∑ u_p(r) a_p` in the thermal state on
the Fock space, with the Bose-Einstein occupations `n_p = x_p/(1 - x_p)` in `g₁`. -/
theorem g2_bose (h : IsBoltzmann x y) (S : Finset B) (u : B → X → ℂ) {r r' : X}
    (hr : 0 < modeDens S (IsThermal.occ 1 x) u r)
    (hr' : 0 < modeDens S (IsThermal.occ 1 x) u r') :
    thermalG2 x y (fieldDag S u raise) (field S u lower) r r' =
      ((1 + ‖modeG1 S (IsThermal.occ 1 x) u r r'‖ ^ 2 : ℝ) : ℂ) := by
  have := thermalG2_eq (B := B) (F := F) h (ε := 1) (by simpa using isThermal_bose h) S u hr hr'
  rwa [one_mul] at this

/-- **Fermions keep apart**: `g₂(r, r') = 1 - |g₁(r, r')|²`, with the Fermi-Dirac occupations
`n_k = y_k/(1 + y_k)`. -/
theorem g2_fermi (h : IsBoltzmann x y) (S : Finset F) (u : F → X → ℂ) {r r' : X}
    (hr : 0 < modeDens S (IsThermal.occ (-1) y) u r)
    (hr' : 0 < modeDens S (IsThermal.occ (-1) y) u r') :
    thermalG2 x y (fieldDag S u fill) (field S u empty) r r' =
      ((1 - ‖modeG1 S (IsThermal.occ (-1) y) u r r'‖ ^ 2 : ℝ) : ℂ) := by
  have := thermalG2_eq (B := B) (F := F) h (ε := -1) (by simpa using isThermal_fermi h) S u hr hr'
  rwa [neg_one_mul, ← sub_eq_add_neg] at this

omit [DecidableEq B] [LinearOrder F] in
lemma occ_bose_nonneg (h : IsBoltzmann x y) (p : B) : 0 ≤ IsThermal.occ 1 x p :=
  div_nonneg (h.bose_nonneg p) (by linarith [h.bose_lt_one p])

omit [DecidableEq B] [LinearOrder F] in
lemma occ_fermi_nonneg (h : IsBoltzmann x y) (k : F) : 0 ≤ IsThermal.occ (-1) y k :=
  div_nonneg (h.fermi_nonneg k) (by linarith [h.fermi_nonneg k])

/-- **Bunching with infinitely many modes**, as in a trap: as more and more modes are kept in the
field, `g₂(r, r')` tends to `1 + |g₁(r, r')|²` with `g₁` of all modes. -/
theorem tendsto_g2_bose (h : IsBoltzmann x y) (u : B → X → ℂ) {r r' : X}
    (h1 : Summable fun p => IsThermal.occ 1 x p * ‖u p r‖ ^ 2)
    (h2 : Summable fun p => IsThermal.occ 1 x p * ‖u p r'‖ ^ 2)
    (hr : 0 < modeDensInf (IsThermal.occ 1 x) u r)
    (hr' : 0 < modeDensInf (IsThermal.occ 1 x) u r') :
    Filter.Tendsto (fun S => thermalG2 x y (fieldDag S u raise) (field S u lower) r r')
      Filter.atTop (nhds ((1 + ‖modeG1Inf (IsThermal.occ 1 x) u r r'‖ ^ 2 : ℝ) : ℂ)) := by
  have h3 := tendsto_modeG1 (occ_bose_nonneg h) h1 h2 hr hr'
  refine ((Complex.continuous_ofReal.tendsto _).comp ((h3.norm.pow 2).const_add 1)).congr' ?_
  filter_upwards [eventually_modeDens_pos h1 hr, eventually_modeDens_pos h2 hr'] with S g1 g2
  exact (g2_bose h S u g1 g2).symm

/-- **The fermion dip with infinitely many modes**: `g₂(r, r') → 1 - |g₁(r, r')|²`. -/
theorem tendsto_g2_fermi (h : IsBoltzmann x y) (u : F → X → ℂ) {r r' : X}
    (h1 : Summable fun p => IsThermal.occ (-1) y p * ‖u p r‖ ^ 2)
    (h2 : Summable fun p => IsThermal.occ (-1) y p * ‖u p r'‖ ^ 2)
    (hr : 0 < modeDensInf (IsThermal.occ (-1) y) u r)
    (hr' : 0 < modeDensInf (IsThermal.occ (-1) y) u r') :
    Filter.Tendsto (fun S => thermalG2 x y (fieldDag S u fill) (field S u empty) r r')
      Filter.atTop (nhds ((1 - ‖modeG1Inf (IsThermal.occ (-1) y) u r r'‖ ^ 2 : ℝ) : ℂ)) := by
  have h3 := tendsto_modeG1 (occ_fermi_nonneg h) h1 h2 hr hr'
  refine ((Complex.continuous_ofReal.tendsto _).comp ((h3.norm.pow 2).const_sub 1)).congr' ?_
  filter_upwards [eventually_modeDens_pos h1 hr, eventually_modeDens_pos h2 hr'] with S g1 g2
  exact (g2_fermi h S u g1 g2).symm

end Fock

/-! ## E. The paired state -/

namespace IsPaired

variable {K : Type*} [DecidableEq K] {ε : ℝ} {a ad b bd : K → A} {t : K → ℂ} {ω : A →ₗ[ℂ] ℂ}
  {S : Finset K} {f h : K → X → ℂ}

/-- The number of particles `n_k = |t_k|²/(1 - ε|t_k|²)` in each mode of the pair `k`. -/
noncomputable def pairOcc (ε : ℝ) (t : K → ℂ) (k : K) : ℝ := ‖t k‖ ^ 2 / (1 - ε * ‖t k‖ ^ 2)

/-- The amplitude `m_k = t_k/(1 - ε|t_k|²)` of the pair `k`, `|m_k|² = n_k(1 + εn_k)`. -/
noncomputable def pairMean (ε : ℝ) (t : K → ℂ) (k : K) : ℂ := t k / ((1 - ε * ‖t k‖ ^ 2 : ℝ) : ℂ)

/-- The pair amplitude `M(r, r') = ∑ m_k f_k(r) h_k(r')`. -/
noncomputable def pairAmp (S : Finset K) (m : K → ℂ) (f h : K → X → ℂ) (r r' : X) : ℂ :=
  ∑ k ∈ S, m k * (f k r * h k r')

private lemma mul_conj_eq (z : ℂ) : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem normSq_pairMean (hp : IsPaired (ε : ℂ) a ad b bd t ω) (k : K) :
    ‖pairMean ε t k‖ ^ 2 = pairOcc ε t k * (1 + ε * pairOcc ε t k) := by
  have h0 : 1 - ε * ‖t k‖ ^ 2 ≠ 0 := fun h0 => hp.one_sub_ne k (by
    rw [mul_conj_eq]; exact_mod_cast h0)
  rw [pairMean, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, pairOcc,
    normSq_pair_mean h0]

/-- `G₁` of one side: as in a thermal state with the occupations `n_k`. -/
theorem corr1_A (hp : IsPaired (ε : ℂ) a ad b bd t ω) (r r' : X) :
    corr1 ω (fieldDag S f ad) (field S f a) r r' = modeCorr S (pairOcc ε t) f r r' := by
  rw [corr1, fieldDag, field, map_sum_mul_sum, modeCorr]
  refine Finset.sum_congr rfl fun p hp' => ?_
  rw [Finset.sum_eq_single p]
  · rw [hp.creA_annA, ite_eq_left rfl, mul_conj_eq, pairOcc]; push_cast; ring
  · intro q _ hq
    rw [hp.creA_annA, ite_eq_right (Ne.symm hq), mul_zero]
  · exact fun h' => absurd hp' h'

theorem corr1_B (hp : IsPaired (ε : ℂ) a ad b bd t ω) (r r' : X) :
    corr1 ω (fieldDag S h bd) (field S h b) r r' = modeCorr S (pairOcc ε t) h r r' := by
  rw [corr1, fieldDag, field, map_sum_mul_sum, modeCorr]
  refine Finset.sum_congr rfl fun p hp' => ?_
  rw [Finset.sum_eq_single p]
  · rw [hp.creB_annB, ite_eq_left rfl, mul_conj_eq, pairOcc]; push_cast; ring
  · intro q _ hq
    rw [hp.creB_annB, ite_eq_right (Ne.symm hq), mul_zero]
  · exact fun h' => absurd hp' h'

theorem dens_A (hp : IsPaired (ε : ℂ) a ad b bd t ω) (r : X) :
    dens ω (fieldDag S f ad) (field S f a) r = modeDens S (pairOcc ε t) f r := by
  rw [dens, hp.corr1_A, modeCorr_self, Complex.ofReal_re]

theorem dens_B (hp : IsPaired (ε : ℂ) a ad b bd t ω) (r : X) :
    dens ω (fieldDag S h bd) (field S h b) r = modeDens S (pairOcc ε t) h r := by
  rw [dens, hp.corr1_B, modeCorr_self, Complex.ofReal_re]

/-- `⟨ψ_B(r') ψ_A(r)⟩ = M(r, r')`. -/
theorem mean_BA (hp : IsPaired (ε : ℂ) a ad b bd t ω) (r r' : X) :
    ω (field S h b r' * field S f a r) = pairAmp S (pairMean ε t) f h r r' := by
  rw [field, field, map_sum_mul_sum, pairAmp]
  refine Finset.sum_congr rfl fun p hp' => ?_
  rw [Finset.sum_eq_single p]
  · rw [hp.annB_annA, ite_eq_left rfl, mul_conj_eq, pairMean]; push_cast; ring
  · intro q _ hq
    rw [hp.annB_annA, ite_eq_right (Ne.symm hq), mul_zero]
  · exact fun h' => absurd hp' h'

/-- `⟨ψ_A†(r) ψ_B†(r')⟩ = conj M(r, r')`. -/
theorem mean_AdBd (hp : IsPaired (ε : ℂ) a ad b bd t ω) (r r' : X) :
    ω (fieldDag S f ad r * fieldDag S h bd r') = conj (pairAmp S (pairMean ε t) f h r r') := by
  rw [fieldDag, fieldDag, map_sum_mul_sum, pairAmp, map_sum]
  refine Finset.sum_congr rfl fun p hp' => ?_
  rw [Finset.sum_eq_single p]
  · rw [hp.creA_creB, ite_eq_left rfl, mul_conj_eq, pairMean, map_mul, map_div₀, map_mul,
      Complex.conj_ofReal]
    push_cast; ring
  · intro q _ hq
    rw [hp.creA_creB, ite_eq_right (Ne.symm hq), mul_zero]
  · exact fun h' => absurd hp' h'

private lemma mem_quasi (hp : IsPaired (ε : ℂ) a ad b bd t ω) :
    (∀ k, a k ∈ Submodule.span ℂ (quasi (ε : ℂ) a ad b bd t)) ∧
    (∀ k, b k ∈ Submodule.span ℂ (quasi (ε : ℂ) a ad b bd t)) ∧
    (∀ k, ad k ∈ Submodule.span ℂ (quasi (ε : ℂ) a ad b bd t)) ∧
    ∀ k, bd k ∈ Submodule.span ℂ (quasi (ε : ℂ) a ad b bd t) :=
  ⟨fun k => hp.subset_span_quasi (Or.inl ⟨Sum.inl k, rfl⟩),
    fun k => hp.subset_span_quasi (Or.inl ⟨Sum.inr k, rfl⟩),
    fun k => hp.subset_span_quasi (Or.inr ⟨Sum.inl k, rfl⟩),
    fun k => hp.subset_span_quasi (Or.inr ⟨Sum.inr k, rfl⟩)⟩

/-- **The pair density between the two sides**: `ρ_A(r) ρ_B(r') + |M(r, r')|²`. The first term is the
chance of two unrelated particles, the second that of a true pair. -/
theorem pair_density_cross (hp : IsPaired (ε : ℂ) a ad b bd t ω) (r r' : X) :
    ω (fieldDag S f ad r * fieldDag S h bd r' * field S h b r' * field S f a r) =
      ((modeDens S (pairOcc ε t) f r * modeDens S (pairOcc ε t) h r' +
        ‖pairAmp S (pairMean ε t) f h r r'‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨m1, m2, m3, m4⟩ := hp.mem_quasi
  rw [hp.isWickState.pair_density (fieldDag_mem m3) (field_mem m1) (fieldDag_mem m4) (field_mem m2)]
  have e1 : ω (fieldDag S f ad r * field S f a r) = _ := hp.corr1_A r r
  have e2 : ω (fieldDag S h bd r' * field S h b r') = _ := hp.corr1_B r' r'
  have e3 : ω (fieldDag S f ad r * field S h b r') = 0 := by
    rw [fieldDag, field, map_sum_mul_sum]
    exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by rw [hp.creA_annB, mul_zero]
  rw [e1, e2, e3, hp.mean_BA, hp.mean_AdBd, modeCorr_self, modeCorr_self, mul_comm (conj _),
    mul_conj_eq]
  push_cast; ring

/-- **The peak between the two sides of a pair source**: `g₂ = 1 + |M(r, r')|²/(ρ_A(r) ρ_B(r'))`, for
bosons and for fermions. -/
theorem g2_cross (hp : IsPaired (ε : ℂ) a ad b bd t ω) {r r' : X}
    (hr : 0 < modeDens S (pairOcc ε t) f r) (hr' : 0 < modeDens S (pairOcc ε t) h r') :
    ManyParticles.g2 ω (fieldDag S f ad) (field S f a) (fieldDag S h bd) (field S h b) r r' =
      ((1 + ‖pairAmp S (pairMean ε t) f h r r'‖ ^ 2 /
        (modeDens S (pairOcc ε t) f r * modeDens S (pairOcc ε t) h r') : ℝ) : ℂ) := by
  rw [ManyParticles.g2, hp.pair_density_cross, hp.dens_A, hp.dens_B, ← Complex.ofReal_div, add_div,
    div_self (mul_pos hr hr').ne']

/-- **On one side the source looks thermal**: `g₂ = 1 + ε|g₁|²`. -/
theorem g2_sameA (hp : IsPaired (ε : ℂ) a ad b bd t ω) {r r' : X}
    (hr : 0 < modeDens S (pairOcc ε t) f r) (hr' : 0 < modeDens S (pairOcc ε t) f r') :
    ManyParticles.g2 ω (fieldDag S f ad) (field S f a) (fieldDag S f ad) (field S f a) r r' =
      ((1 + ε * ‖modeG1 S (pairOcc ε t) f r r'‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨m1, m2, m3, m4⟩ := hp.mem_quasi
  have e1 : ∀ s s', ω (field S f a s * field S f a s') = 0 := fun s s' => by
    rw [field, field, map_sum_mul_sum]
    exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by rw [hp.annA_annA, mul_zero]
  have e2 : ∀ s s', ω (fieldDag S f ad s * fieldDag S f ad s') = 0 := fun s s' => by
    rw [fieldDag, fieldDag, map_sum_mul_sum]
    exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by rw [hp.creA_creA, mul_zero]
  have h1 := hp.isWickState.g2_eq (ψd := fieldDag S f ad) (ψ := field S f a) (r := r) (r' := r')
    (fieldDag_mem m3) (field_mem m1)
    (fun s s' => by
      change corr1 ω _ _ s s' = conj (corr1 ω _ _ s' s)
      rw [hp.corr1_A, hp.corr1_A, modeCorr_conj])
    (fun s s' => by rw [e1, e2, map_zero])
    (by rwa [hp.dens_A]) (by rwa [hp.dens_A])
  rw [h1, e1, g1, hp.corr1_A, hp.dens_A, hp.dens_A, modeG1]
  push_cast
  simp

/-- The field of both sides together, for atoms that can't be told apart. -/
def whole (S : Finset K) (f h : K → X → ℂ) (a b : K → A) (r : X) : A := field S f a r + field S h b r

/-- The adjoint of the field of both sides. -/
def wholeDag (S : Finset K) (f h : K → X → ℂ) (ad bd : K → A) (r : X) : A :=
  fieldDag S f ad r + fieldDag S h bd r

theorem corr1_whole (hp : IsPaired (ε : ℂ) a ad b bd t ω) (r r' : X) :
    corr1 ω (wholeDag S f h ad bd) (whole S f h a b) r r' =
      modeCorr S (pairOcc ε t) f r r' + modeCorr S (pairOcc ε t) h r r' := by
  have e1 : ω (fieldDag S f ad r * field S h b r') = 0 := by
    rw [fieldDag, field, map_sum_mul_sum]
    exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by rw [hp.creA_annB, mul_zero]
  have e2 : ω (fieldDag S h bd r * field S f a r') = 0 := by
    rw [fieldDag, field, map_sum_mul_sum]
    exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by rw [hp.creB_annA, mul_zero]
  rw [corr1, wholeDag, whole, add_mul, mul_add, mul_add, map_add, map_add, map_add, e1, e2, add_zero,
    zero_add, ← hp.corr1_A, ← hp.corr1_B, corr1, corr1]

/-- `⟨ψ_A(r) ψ_B(r')⟩ = ε M(r, r')`. -/
theorem mean_AB (hp : IsPaired (ε : ℂ) a ad b bd t ω) (r r' : X) :
    ω (field S f a r * field S h b r') = ε * pairAmp S (pairMean ε t) f h r r' := by
  rw [field, field, map_sum_mul_sum, pairAmp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp' => ?_
  rw [Finset.sum_eq_single p]
  · rw [hp.annA_annB, ite_eq_left rfl, mul_conj_eq, pairMean]; push_cast; ring
  · intro q _ hq
    rw [hp.annA_annB, ite_eq_right (Ne.symm hq), mul_zero]
  · exact fun h' => absurd hp' h'

/-- `⟨ψ(r') ψ(r)⟩` for the field of both sides. -/
theorem mean_whole (hp : IsPaired (ε : ℂ) a ad b bd t ω) (r r' : X) :
    ω (whole S f h a b r' * whole S f h a b r) =
      pairAmp S (pairMean ε t) f h r r' + ε * pairAmp S (pairMean ε t) f h r' r := by
  have e1 : ω (field S f a r' * field S f a r) = 0 := by
    rw [field, field, map_sum_mul_sum]
    exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by rw [hp.annA_annA, mul_zero]
  have e2 : ω (field S h b r' * field S h b r) = 0 := by
    rw [field, field, map_sum_mul_sum]
    exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by rw [hp.annB_annB, mul_zero]
  rw [whole, whole, add_mul, mul_add, mul_add, map_add, map_add, map_add, e1, e2, hp.mean_AB,
    hp.mean_BA]
  ring

/-- **Both peaks at once**, for atoms that can't be told apart: with one field for both sides,
`g₂(r, r') = 1 + ε|g₁(r, r')|² + |⟨ψ(r')ψ(r)⟩|²/(ρ(r)ρ(r'))`. The second term is the peak between
neighbours, the third the peak between partners. -/
theorem g2_whole (hp : IsPaired (ε : ℂ) a ad b bd t ω) {r r' : X}
    (hr : 0 < modeDens S (pairOcc ε t) f r + modeDens S (pairOcc ε t) h r)
    (hr' : 0 < modeDens S (pairOcc ε t) f r' + modeDens S (pairOcc ε t) h r') :
    ManyParticles.g2 ω (wholeDag S f h ad bd) (whole S f h a b) (wholeDag S f h ad bd)
      (whole S f h a b) r r' =
      ((1 + ε * (‖modeCorr S (pairOcc ε t) f r r' + modeCorr S (pairOcc ε t) h r r'‖ ^ 2 /
          ((modeDens S (pairOcc ε t) f r + modeDens S (pairOcc ε t) h r) *
            (modeDens S (pairOcc ε t) f r' + modeDens S (pairOcc ε t) h r'))) +
        ‖pairAmp S (pairMean ε t) f h r r' + ε * pairAmp S (pairMean ε t) f h r' r‖ ^ 2 /
          ((modeDens S (pairOcc ε t) f r + modeDens S (pairOcc ε t) h r) *
            (modeDens S (pairOcc ε t) f r' + modeDens S (pairOcc ε t) h r')) : ℝ) : ℂ) := by
  obtain ⟨m1, m2, m3, m4⟩ := hp.mem_quasi
  have hd : ∀ s, dens ω (wholeDag S f h ad bd) (whole S f h a b) s =
      modeDens S (pairOcc ε t) f s + modeDens S (pairOcc ε t) h s := fun s => by
    rw [dens, hp.corr1_whole, modeCorr_self, modeCorr_self, ← Complex.ofReal_add, Complex.ofReal_re]
  have hcc : ∀ s s', ω (wholeDag S f h ad bd s * wholeDag S f h ad bd s') =
      conj (ω (whole S f h a b s' * whole S f h a b s)) := fun s s' => by
    have e1 : ω (fieldDag S f ad s * fieldDag S f ad s') = 0 := by
      rw [fieldDag, fieldDag, map_sum_mul_sum]
      exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by
        rw [hp.creA_creA, mul_zero]
    have e2 : ω (fieldDag S h bd s * fieldDag S h bd s') = 0 := by
      rw [fieldDag, fieldDag, map_sum_mul_sum]
      exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by
        rw [hp.creB_creB, mul_zero]
    have e3 : ω (fieldDag S h bd s * fieldDag S f ad s') =
        ε * conj (pairAmp S (pairMean ε t) f h s' s) := by
      have h1 : fieldDag S h bd s * fieldDag S f ad s' =
          (ε : ℂ) • (fieldDag S f ad s' * fieldDag S h bd s) := by
        rw [fieldDag, fieldDag, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        have h2 := hp.ladder.cre_cre (Sum.inr q) (Sum.inl p)
        simp only [Sum.elim_inl, Sum.elim_inr] at h2
        rw [smul_mul_smul_comm, smul_mul_smul_comm, h2, smul_smul, smul_smul]
        congr 1; ring
      rw [h1, map_smul, smul_eq_mul, hp.mean_AdBd]
    rw [hp.mean_whole, wholeDag, wholeDag, add_mul, mul_add, mul_add, map_add, map_add, map_add, e1,
      e2, e3, hp.mean_AdBd, map_add, map_mul, Complex.conj_ofReal]
    ring
  have h1 := hp.isWickState.g2_eq (ψd := wholeDag S f h ad bd) (ψ := whole S f h a b) (r := r)
    (r' := r') (fun s => add_mem (fieldDag_mem m3 s) (fieldDag_mem m4 s))
    (fun s => add_mem (field_mem m1 s) (field_mem m2 s))
    (fun s s' => by
      change corr1 ω _ _ s s' = conj (corr1 ω _ _ s' s)
      rw [hp.corr1_whole, hp.corr1_whole, map_add, ← modeCorr_conj, ← modeCorr_conj])
    hcc (by rwa [hd]) (by rwa [hd])
  rw [h1, hp.mean_whole, g1, hp.corr1_whole, hd, hd, norm_div, div_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (mul_pos hr hr').le]
  push_cast
  rfl

/-- The pair density on side `A` at one point: `(1 + ε) ρ²`. -/
theorem pair_density_A (hp : IsPaired (ε : ℂ) a ad b bd t ω) (r : X) :
    ω (fieldDag S f ad r * fieldDag S f ad r * field S f a r * field S f a r) =
      (((1 + ε) * modeDens S (pairOcc ε t) f r ^ 2 : ℝ) : ℂ) := by
  obtain ⟨m1, m2, m3, m4⟩ := hp.mem_quasi
  rw [hp.isWickState.pair_density (fieldDag_mem m3) (field_mem m1) (fieldDag_mem m3) (field_mem m1)]
  have e1 : ω (fieldDag S f ad r * field S f a r) = _ := hp.corr1_A r r
  have e2 : ω (field S f a r * field S f a r) = 0 := by
    rw [field, map_sum_mul_sum]
    exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by rw [hp.annA_annA, mul_zero]
  rw [e1, e2, modeCorr_self]
  push_cast; ring

/-- The pair density on side `B` at one point: `(1 + ε) ρ²`. -/
theorem pair_density_B (hp : IsPaired (ε : ℂ) a ad b bd t ω) (r : X) :
    ω (fieldDag S h bd r * fieldDag S h bd r * field S h b r * field S h b r) =
      (((1 + ε) * modeDens S (pairOcc ε t) h r ^ 2 : ℝ) : ℂ) := by
  obtain ⟨m1, m2, m3, m4⟩ := hp.mem_quasi
  rw [hp.isWickState.pair_density (fieldDag_mem m4) (field_mem m2) (fieldDag_mem m4) (field_mem m2)]
  have e1 : ω (fieldDag S h bd r * field S h b r) = _ := hp.corr1_B r r
  have e2 : ω (field S h b r * field S h b r) = 0 := by
    rw [field, map_sum_mul_sum]
    exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by rw [hp.annB_annB, mul_zero]
  rw [e1, e2, modeCorr_self]
  push_cast; ring

/-! ### Many pairs -/

/-- **The peak between the sides with infinitely many pairs of modes**: as more and more pairs are kept
in the fields, `g₂(r, r')` tends to `1 + |M(r, r')|²/(ρ_A(r) ρ_B(r'))` with the sums over all pairs. -/
theorem tendsto_g2_cross (hp : IsPaired (ε : ℂ) a ad b bd t ω) {r r' : X}
    (h1 : Summable fun k => pairOcc ε t k * ‖f k r‖ ^ 2)
    (h2 : Summable fun k => pairOcc ε t k * ‖h k r'‖ ^ 2)
    (h3 : Summable fun k => pairMean ε t k * (f k r * h k r'))
    (hr : 0 < modeDensInf (pairOcc ε t) f r) (hr' : 0 < modeDensInf (pairOcc ε t) h r') :
    Filter.Tendsto (fun S => ManyParticles.g2 ω (fieldDag S f ad) (field S f a) (fieldDag S h bd)
      (field S h b) r r') Filter.atTop
      (nhds ((1 + ‖∑' k, pairMean ε t k * (f k r * h k r')‖ ^ 2 /
        (modeDensInf (pairOcc ε t) f r * modeDensInf (pairOcc ε t) h r') : ℝ) : ℂ)) := by
  have e3 : Filter.Tendsto (fun S => pairAmp S (pairMean ε t) f h r r') Filter.atTop
      (nhds (∑' k, pairMean ε t k * (f k r * h k r'))) := h3.hasSum
  have e1 : Filter.Tendsto (fun S => modeDens S (pairOcc ε t) f r) Filter.atTop
      (nhds (modeDensInf (pairOcc ε t) f r)) := h1.hasSum
  have e2 : Filter.Tendsto (fun S => modeDens S (pairOcc ε t) h r') Filter.atTop
      (nhds (modeDensInf (pairOcc ε t) h r')) := h2.hasSum
  refine ((Complex.continuous_ofReal.tendsto _).comp
    (((e3.norm.pow 2).div (e1.mul e2) (mul_pos hr hr').ne').const_add 1)).congr' ?_
  filter_upwards [eventually_modeDens_pos h1 hr, eventually_modeDens_pos h2 hr'] with S g1 g2
  exact (hp.g2_cross g1 g2).symm

/-- **Neighbours with infinitely many pairs of modes**: on one side `g₂ → 1 + ε|g₁|²`. -/
theorem tendsto_g2_sameA (hp : IsPaired (ε : ℂ) a ad b bd t ω) (hn : ∀ k, 0 ≤ pairOcc ε t k)
    {r r' : X} (h1 : Summable fun k => pairOcc ε t k * ‖f k r‖ ^ 2)
    (h2 : Summable fun k => pairOcc ε t k * ‖f k r'‖ ^ 2)
    (hr : 0 < modeDensInf (pairOcc ε t) f r) (hr' : 0 < modeDensInf (pairOcc ε t) f r') :
    Filter.Tendsto (fun S => ManyParticles.g2 ω (fieldDag S f ad) (field S f a) (fieldDag S f ad)
      (field S f a) r r') Filter.atTop
      (nhds ((1 + ε * ‖modeG1Inf (pairOcc ε t) f r r'‖ ^ 2 : ℝ) : ℂ)) := by
  have h3 := tendsto_modeG1 hn h1 h2 hr hr'
  refine ((Complex.continuous_ofReal.tendsto _).comp
    (((h3.norm.pow 2).const_mul ε).const_add 1)).congr' ?_
  filter_upwards [eventually_modeDens_pos h1 hr, eventually_modeDens_pos h2 hr'] with S g1 g2
  exact (hp.g2_sameA g1 g2).symm

omit [DecidableEq K] in
/-- `|m_k| > n_k` for bosons: a pair of modes is correlated more strongly than its numbers. -/
lemma pairOcc_lt_norm_pairMean {k : K} (h0 : t k ≠ 0) (h1 : ‖t k‖ < 1) :
    pairOcc 1 t k < ‖pairMean 1 t k‖ := by
  have h2 := norm_pos_iff.2 h0
  have h3 : 0 < 1 - 1 * ‖t k‖ ^ 2 := by nlinarith
  rw [pairOcc, pairMean, norm_div, Complex.norm_real, Real.norm_of_nonneg h3.le]
  exact div_lt_div_of_pos_right (by nlinarith) h3

omit [DecidableEq K] in
/-- **Violation of the classical intensity bound at the partner's place.** For bosons at positive
density, assume matched waves `h_k(r') = conj f_k(r)` and a common phase `c` for all pairs with
`0 < |t_k| < 1` on the selected modes. Then `|M(r, r')|² > ρ_A(r) ρ_B(r')`, the criterion of
`cauchySchwarz_violated_iff`. -/
theorem dens_mul_dens_lt_partner {c : ℂ} (hc : ‖c‖ = 1) (h0 : ∀ k ∈ S, t k ≠ 0)
    (h1 : ∀ k ∈ S, ‖t k‖ < 1) (hph : ∀ k ∈ S, t k = c * ‖t k‖) {r r' : X}
    (hm : ∀ k ∈ S, h k r' = conj (f k r)) (hr : 0 < modeDens S (pairOcc 1 t) f r) :
    modeDens S (pairOcc 1 t) f r * modeDens S (pairOcc 1 t) h r' <
      ‖pairAmp S (pairMean 1 t) f h r r'‖ ^ 2 := by
  have e1 : modeDens S (pairOcc 1 t) h r' = modeDens S (pairOcc 1 t) f r :=
    Finset.sum_congr rfl fun k hk => by rw [hm k hk, RCLike.norm_conj]
  have e2 : pairAmp S (pairMean 1 t) f h r r' =
      c * ((∑ k ∈ S, ‖pairMean 1 t k‖ * ‖f k r‖ ^ 2 : ℝ) : ℂ) := by
    rw [pairAmp, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h3 : 0 < 1 - 1 * ‖t k‖ ^ 2 := by nlinarith [norm_nonneg (t k), h1 k hk]
    rw [hm k hk, Complex.mul_conj, Complex.normSq_eq_norm_sq, pairMean, norm_div, Complex.norm_real,
      Real.norm_of_nonneg h3.le]
    nth_rewrite 1 [hph k hk]
    push_cast; ring
  have h4 : modeDens S (pairOcc 1 t) f r < ∑ k ∈ S, ‖pairMean 1 t k‖ * ‖f k r‖ ^ 2 := by
    obtain ⟨k, hk, hk'⟩ : ∃ k ∈ S, 0 < pairOcc 1 t k * ‖f k r‖ ^ 2 :=
      Finset.exists_lt_of_sum_lt (by simpa [modeDens] using hr)
    refine Finset.sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_right
      (pairOcc_lt_norm_pairMean (h0 j hj) (h1 j hj)).le (sq_nonneg _)) ⟨k, hk, ?_⟩
    refine mul_lt_mul_of_pos_right (pairOcc_lt_norm_pairMean (h0 k hk) (h1 k hk)) ?_
    exact lt_of_le_of_ne (sq_nonneg _) fun h => by rw [← h, mul_zero] at hk'; exact lt_irrefl _ hk'
  rw [e1, e2, norm_mul, hc, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← pow_two]
  exact pow_lt_pow_left₀ h4 hr.le two_ne_zero

end IsPaired

/-! ## F. The Cauchy-Schwarz inequality for intensities -/

/-- **When a pair source breaks the classical bound** `⟨I_A I_B⟩² ≤ ⟨I_A²⟩⟨I_B²⟩`: with `ρ_A`, `ρ_B` the densities and `M` the pair
amplitude, the pair densities `ρ_Aρ_B + |M|²` between the sides and `2ρ²` on each side violate
`G_AB² ≤ G_AA G_BB` exactly when `|M|² > ρ_A ρ_B`. -/
theorem cauchySchwarz_violated_iff {ρA ρB s : ℝ} (hA : 0 ≤ ρA) (hB : 0 ≤ ρB) (hs : 0 ≤ s) :
    2 * ρA ^ 2 * (2 * ρB ^ 2) < (ρA * ρB + s) ^ 2 ↔ ρA * ρB < s := by
  have h0 := mul_nonneg hA hB
  constructor
  · intro h
    by_contra h1
    nlinarith [not_lt.1 h1]
  · intro h
    nlinarith

/-- **One pair of boson modes always breaks the bound**: `|M|² = n(1 + n)|f|²|h|²` against
`n²|f|²|h|²`. -/
theorem cauchySchwarz_one_pair {n c d : ℝ} (hn : 0 < n) (hc : 0 < c) (hd : 0 < d) :
    2 * (n * c) ^ 2 * (2 * (n * d) ^ 2) < (n * c * (n * d) + n * (1 + n) * (c * d)) ^ 2 := by
  rw [cauchySchwarz_violated_iff (by positivity) (by positivity) (by positivity)]
  nlinarith [mul_pos hn (mul_pos hc hd)]

end PhyslibQuantumMechanics.ManyParticles
