/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.ManyParticles.Modes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric

/-!
# A free relativistic field in a box, and why it needs both of its halves

## Overview

A relativistic field of spin 0 is `Φ(x) = Φ⁺(x) + Φ⁻(x)`. The first half removes a particle and the
second, its adjoint, adds one. This file keeps finitely many modes, as in a box with a cut-off.

Two measurements at the same time and at different places should not disturb each other. For a field
that means a vanishing commutator. The half that removes particles does not have this property. The
sum of the two halves does, already with a cut-off.

## Key results

* `commutator_realField` : `[Φ(x), Φ(y)] = D(x, y) - D(y, x)`, a number, with
  `D(x, y) = ∑ u_p(x) ū_p(y)`.
* `commutator_halves` : `[Φ⁺(x), Φ⁻(y)] = D(x, y)`.
* `equalTime_commute` : for plane waves `Φ(x, t)` and `Φ(y, t)` commute, for every `x` and `y`.
* `halves_not_local` : with two opposite momenta there are two places at the same time where the
  halves don't commute.
* `vacuum_correlation` : `⟨0|Φ(x) Φ(y)|0⟩ = D(x, y)`. Empty space has correlations.

## Hypotheses

There are finitely many modes. For the equal-time result every momentum `k` comes with `-k`, and
both have the same amplitude. A relativistic field has the amplitudes `1/√(2ω_p Ω)`, which fits.
A cut-off spoils commuting at other spacelike separations, because it is not the same for a moving
observer. `RelativisticCausality` has that result without a cut-off.
-/

namespace PhyslibQuantumMechanics.QuantumFields.Relativistic

open PhyslibQuantumMechanics.ManyParticles
open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {B E X : Type*} [DecidableEq B] [Fintype B] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E]

/-- The sum over modes `D(x, y) = ∑ u_p(x) ū_p(y)`. -/
def twoPoint (u : B → X → ℂ) (x y : X) : ℂ := ∑ p, u p x * conj (u p y)

variable (M : BosonModes B E)

/-- The half of the field that removes a particle. -/
def removing (u : B → X → ℂ) (x : X) : Module.End ℂ E := ∑ p, u p x • M.ann p

/-- The half of the field that adds a particle. -/
def adding (u : B → X → ℂ) (x : X) : Module.End ℂ E := ∑ p, conj (u p x) • M.cre p

/-- The relativistic field of spin 0. -/
def realField (u : B → X → ℂ) (x : X) : Module.End ℂ E := removing M u x + adding M u x

/-- The field is symmetric, so it can be measured. -/
theorem inner_realField (u : B → X → ℂ) (x : X) (a b : E) :
    ⟪realField M u x a, b⟫_ℂ = ⟪a, realField M u x b⟫_ℂ := by
  simp [realField, removing, adding, LinearMap.sum_apply, sum_inner, inner_sum, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, M.inner_cre, M.inner_ann, add_comm]

/-- **The two halves don't commute**: the commutator is the sum over modes. -/
theorem commutator_halves (u : B → X → ℂ) (x y : X) :
    removing M u x * adding M u y - adding M u y * removing M u x =
      twoPoint u x y • (1 : Module.End ℂ E) := by
  simp only [removing, adding, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
    M.ann_cre, smul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j i => (conj (u i y) * u j x) • (M.cre i * M.ann j))]
  simp [mul_comm, Finset.sum_smul, twoPoint]

lemma removing_comm (u : B → X → ℂ) (x y : X) :
    removing M u x * removing M u y = removing M u y * removing M u x := by
  simp only [removing, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
    rw [M.ann_ann, mul_comm]

lemma adding_comm (u : B → X → ℂ) (x y : X) :
    adding M u x * adding M u y = adding M u y * adding M u x := by
  simp only [adding, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
    rw [M.cre_cre, mul_comm]

/-- **The commutator of the whole field is a number**, the difference of two sums over modes. -/
theorem commutator_realField (u : B → X → ℂ) (x y : X) :
    realField M u x * realField M u y - realField M u y * realField M u x =
      (twoPoint u x y - twoPoint u y x) • (1 : Module.End ℂ E) := by
  rw [sub_smul, ← commutator_halves M u x y, ← commutator_halves M u y x]
  simp only [realField, add_mul, mul_add, removing_comm M u x y, adding_comm M u x y]
  abel

/-- **Empty space has correlations.** -/
theorem vacuum_correlation {Ω : E} (hΩ : ∀ p, M.ann p Ω = 0) (h1 : ‖Ω‖ = 1) (u : B → X → ℂ)
    (x y : X) : ⟪Ω, realField M u x (realField M u y Ω)⟫_ℂ = twoPoint u x y := by
  have h0 : ∀ z, removing M u z Ω = 0 := fun z => by simp [removing, LinearMap.sum_apply, hΩ]
  have h2 : ∀ a b, ⟪adding M u x a, b⟫_ℂ = ⟪a, removing M u x b⟫_ℂ := fun a b => by
    simp [removing, adding, LinearMap.sum_apply, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, M.inner_cre]
  have h3 := congrArg (fun T : Module.End ℂ E => T Ω) (commutator_halves M u x y)
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, h0, map_zero, sub_zero, LinearMap.smul_apply,
    one_apply_eq_self] at h3
  have h4 : ⟪Ω, adding M u x (adding M u y Ω)⟫_ℂ = 0 := by
    rw [← inner_conj_symm, h2, h0]; simp
  rw [realField, LinearMap.add_apply, realField, LinearMap.add_apply, h0, zero_add, inner_add_right,
    h3, h4, inner_smul_right, inner_self_eq_norm_sq_to_K, h1]
  simp

/-! ### Plane waves -/

variable {ι : Type*} [Fintype ι]

/-- The plane wave of momentum `k p` and frequency `ω p`, with amplitude `c p`. A point of `X` is a
place and a time. -/
def planeWave (c ω : B → ℝ) (k : B → ι → ℝ) (p : B) (x : (ι → ℝ) × ℝ) : ℂ :=
  c p * Complex.exp (((∑ i, k p i * x.1 i - ω p * x.2 : ℝ) : ℂ) * Complex.I)

omit [DecidableEq B] [Fintype B] in
lemma planeWave_mul_conj (c ω : B → ℝ) (k : B → ι → ℝ) (p : B) (x y : ι → ℝ) (t : ℝ) :
    planeWave c ω k p (x, t) * conj (planeWave c ω k p (y, t)) =
      (c p : ℂ) ^ 2 * Complex.exp (((∑ i, k p i * (x i - y i) : ℝ) : ℂ) * Complex.I) := by
  simp only [planeWave, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
  rw [mul_mul_mul_comm, ← Complex.exp_add, ← sq]
  congr 2
  simp only [mul_sub, Finset.sum_sub_distrib]
  push_cast
  ring

omit [DecidableEq B] in
/-- At equal times the sum over modes doesn't change when the two places are exchanged, because
every momentum comes with its opposite. -/
theorem twoPoint_symm {c ω : B → ℝ} {k : B → ι → ℝ} (σ : Equiv.Perm B) (hc : ∀ p, c (σ p) = c p)
    (hk : ∀ p, k (σ p) = -k p) (x y : ι → ℝ) (t : ℝ) :
    twoPoint (planeWave c ω k) (x, t) (y, t) = twoPoint (planeWave c ω k) (y, t) (x, t) := by
  simp only [twoPoint, planeWave_mul_conj]
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hc, hk]
  congr 4
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring

/-- **Measurements at the same time don't disturb each other**, wherever they are, with a cut-off on
the modes too. -/
theorem equalTime_commute {c ω : B → ℝ} {k : B → ι → ℝ} (σ : Equiv.Perm B)
    (hc : ∀ p, c (σ p) = c p) (hk : ∀ p, k (σ p) = -k p) (x y : ι → ℝ) (t : ℝ) :
    Commute (realField M (planeWave c ω k) (x, t)) (realField M (planeWave c ω k) (y, t)) := by
  have h := commutator_realField M (planeWave c ω k) (x, t) (y, t)
  rw [twoPoint_symm σ hc hk, sub_self, zero_smul, sub_eq_zero] at h
  exact h

/-- **The half that removes particles is not local.** With the two momenta `1` and `-1` on a line
the halves at the places `x` and `0` have the commutator `2 c² cos x`, which is not zero for
`x = 1`. -/
theorem halves_not_local {c : ℝ} (hc : c ≠ 0) (ω : Bool → ℝ) (t : ℝ) :
    let u := planeWave (ι := Unit) (fun _ : Bool => c) ω fun b _ => if b then 1 else -1
    (∀ x : ℝ, twoPoint u (fun _ => x, t) (fun _ => 0, t) = 2 * c ^ 2 * Real.cos x) ∧
      twoPoint u (fun _ => 1, t) (fun _ => 0, t) ≠ 0 := by
  intro u
  have h : ∀ x : ℝ, twoPoint u (fun _ => x, t) (fun _ => 0, t) = 2 * c ^ 2 * Real.cos x := by
    intro x
    simp only [twoPoint, u, planeWave_mul_conj, Fintype.sum_bool]
    simp only [Finset.univ_unique, Finset.sum_singleton, sub_zero, ite_true, one_mul,
      Bool.false_eq_true, ite_false, neg_mul, Complex.ofReal_neg, Complex.ofReal_cos, Complex.cos]
    ring
  refine ⟨h, ?_⟩
  rw [h]
  have h1 : Real.cos 1 ≠ 0 := Real.cos_one_pos.ne'
  have h2 : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have h3 : ((Real.cos 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1
  exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 h2)) h3

end

end PhyslibQuantumMechanics.QuantumFields.Relativistic
