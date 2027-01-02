/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.Activation

/-!
# Independent random phases of the two copies

The phases have finite distributions, independent of each other and
the settings. No phase label reaches the analysers. Only the product
of the mean phasors, with one conjugated, enters the observed law.
The analysers may compensate its argument by one fixed rotation.

The optimum and locality criterion concern the number-conserving tests
in `Activation.experiment`. In particular a fair random sign on either
copy destroys the violation, in contrast to any common phase.
-/

namespace PhyslibQuantumMechanics.Activation

open Bragg Real
open scoped ComplexConjugate

noncomputable section

/-- One copy's finite phase distribution. -/
structure PhaseLaw (ι : Type*) [Fintype ι] where
  mass : ι → ℝ
  phase : ι → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (X : PhaseLaw ι) (Y : PhaseLaw κ)

/-- First circular moment. -/
def PhaseLaw.mean : ℂ := ∑ i, (X.mass i : ℂ) * ph (X.phase i)

theorem PhaseLaw.bound : ‖X.mean‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ?_
  simpa [ph, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg (X.nonneg _)] using X.total.le

/-- The surviving coherence of the alternatives A₀,B₁ and A₁,B₀. -/
def coherence : ℂ := conj X.mean * Y.mean

theorem visibility : ‖coherence X Y‖ = ‖X.mean‖ * ‖Y.mean‖ := by
  simp [coherence]

private theorem bound : |‖coherence X Y‖| ≤ 1 := by
  rw [abs_norm, visibility]
  exact (mul_le_of_le_one_right (norm_nonneg _) Y.bound).trans X.bound

private theorem mean_cos (t : ℝ) :
    ∑ i, ∑ j, X.mass i * Y.mass j * cos (t + (Y.phase j - X.phase i)) =
      ‖coherence X Y‖ * cos (t + (coherence X Y).arg) := by
  have h : ph t * coherence X Y =
      ∑ i, ∑ j, ((X.mass i * Y.mass j : ℝ) : ℂ) * ph (t + (Y.phase j - X.phase i)) := by
    simp only [coherence, PhaseLaw.mean, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, Complex.conj_ofReal, conj_ph, sub_eq_add_neg, ph_add, ph_add, Complex.ofReal_mul]
    ring
  have harg : (‖coherence X Y‖ : ℂ) * ph (coherence X Y).arg = coherence X Y :=
    Complex.norm_mul_exp_arg_mul_I _
  have e : ph t * coherence X Y =
      (‖coherence X Y‖ : ℂ) * ph (t + (coherence X Y).arg) := by
    rw [ph_add, mul_left_comm, harg]
  rw [h] at e
  simpa only [Complex.re_sum, Complex.re_ofReal_mul, ph_re] using congrArg Complex.re e

/-- Average the full Born tables with independent, setting-independent
phase probabilities. -/
def noisy (s : Statistics) (p : ℝ) (θ φ η ψ : Bool → ℝ) : Fine.Table := fun x y a b =>
  ∑ i, ∑ j, X.mass i * Y.mass j *
    experiment s p (X.phase i) (Y.phase j) θ φ η ψ x y a b

/-- The surviving magnitude sets the visibility and the argument gives
a single setting-independent azimuth offset. -/
theorem noisy_eq (s : Statistics) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (θ φ η ψ : Bool → ℝ) :
    noisy X Y s p θ φ η ψ = table (weight p) ‖coherence X Y‖ θ φ η
      (fun y => ψ y + (coherence X Y).arg) := by
  funext x y a b
  let c := (1 - weight p) * fixed a b + weight p *
    ((1 + Circuit.sign a * Circuit.sign b * (cos (θ x) * cos (η y))) / 4)
  let d := weight p * (Circuit.sign a * Circuit.sign b * sin (θ x) * sin (η y) / 4)
  have affine (v z : ℝ) :
      table (weight p) v θ φ η (fun k => ψ k + z) x y a b =
      c + d * (v * cos ((φ x + ψ y) + z)) := by
    simp only [c, d, table, middle, fringe, add_assoc]
    ring
  simp only [noisy, experiment_eq s hp, affine, one_mul]
  rw [← mean_cos]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    mul_left_comm (_ * _) d, ← Finset.mul_sum, X.total, Y.total, one_mul, mul_one]

theorem noisy_valid (s : Statistics) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (θ φ η ψ : Bool → ℝ) :
    Fine.Valid (noisy X Y s p θ φ η ψ) ∧ Fine.NoSignalling (noisy X Y s p θ φ η ψ) := by
  rw [noisy_eq X Y s hp]
  exact ⟨valid (weight_bounds hp) (bound X Y) .., noSignalling ..⟩

private theorem tuned (s : Statistics) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    noisy X Y s p Circuit.alice 0 (tilt ‖coherence X Y‖) (fun _ => -(coherence X Y).arg) =
      table (weight p) ‖coherence X Y‖ Circuit.alice 0 (tilt ‖coherence X Y‖) 0 := by
  rw [noisy_eq X Y s hp]
  simp only [neg_add_cancel]
  rfl

/-- Exact all-trial optimum, also when a source is localised or the
mean phase vanishes. The angle correction uses only the distribution. -/
theorem noisy_maximum (s : Statistics) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    IsGreatest {r | ∃ θ φ η ψ, |Fine.score (noisy X Y s p θ φ η ψ) false false| = r}
      (2 * (1 - weight p) + 2 * weight p * √(1 + ‖coherence X Y‖ ^ 2)) := by
  constructor
  · refine ⟨Circuit.alice, 0, tilt ‖coherence X Y‖, fun _ => -(coherence X Y).arg, ?_⟩
    rw [tuned X Y s hp, tuned_score, abs_of_nonneg]
    have ha := (weight_bounds hp).1
    have hb := sub_nonneg.mpr (weight_bounds hp).2
    positivity
  · rintro r ⟨θ, φ, η, ψ, rfl⟩
    rw [noisy_eq X Y s hp]
    exact score_le (weight_bounds hp) (bound X Y) ..

/-- Within the specified readout family, a violation is possible
exactly when both paths are populated and both mean phasors survive. -/
theorem noisy_all_local_iff (s : Statistics) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    (∀ θ φ η ψ, noisy X Y s p θ φ η ψ ∈ Fine.localPolytope) ↔
      p = 0 ∨ p = 1 ∨ X.mean = 0 ∨ Y.mean = 0 := by
  have h : weight p * ‖coherence X Y‖ = 0 ↔ p = 0 ∨ p = 1 ∨ X.mean = 0 ∨ Y.mean = 0 := by
    rw [visibility]
    simp [weight, sub_eq_zero, or_assoc, show 1 = p ↔ p = 1 from eq_comm]
  rw [← h]
  constructor
  · intro hl
    by_contra hn
    have hv := (tuned_violation_iff (weight_bounds hp)).mpr hn
    have ht := hl Circuit.alice 0 (tilt ‖coherence X Y‖) (fun _ => -(coherence X Y).arg)
    rw [tuned X Y s hp] at ht
    exact hv.not_ge ((le_abs_self _).trans ((Fine.local_constraints ht).2.2 false false))
  · intro hz θ φ η ψ
    rw [noisy_eq X Y s hp]
    exact local_of_zero (weight_bounds hp) (bound X Y) hz θ φ η _

/-- Independent dephasing control: randomise one copy's phase by 0 or π. -/
def fairFlip : PhaseLaw Bool where
  mass _ := 1/2
  phase b := if b then π else 0
  nonneg _ := by norm_num
  total := by norm_num

theorem fairFlip_mean : fairFlip.mean = 0 := by
  norm_num [PhaseLaw.mean, fairFlip, ph, Complex.exp_pi_mul_I]

/-- One completely dephased copy suffices to give a local table. -/
theorem dephased_local (s : Statistics) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (θ φ η ψ : Bool → ℝ) :
    noisy fairFlip Y s p θ φ η ψ ∈ Fine.localPolytope :=
  (noisy_all_local_iff fairFlip Y s hp).mpr (Or.inr (Or.inr (Or.inl fairFlip_mean))) θ φ η ψ

end
end PhyslibQuantumMechanics.Activation
