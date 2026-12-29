/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.ActivationFock
import PhyslibQuantumMechanics.Nonlocality.ActivationScore

/-!
# A Bell violation from two copies of a delocalised particle

Both copies have probability p of occupying Alice's mode. In the
one-at-each-station sector, a fixed local phase correction removes
the exchange sign. The two alternatives differ by the relative
source phase. A common phase has no effect at any analyser settings.

The other two sectors contribute their full Born weights to (+1,+1).
For equal splitting and equal phases, the all-trial score is 1 + √2.
The optimisation is over all polar angles and azimuths of the local
one-particle analysers, with the stated assignment in the other sectors.
-/

namespace PhyslibQuantumMechanics.Activation

open Real Matrix Bragg
open scoped ComplexConjugate Kronecker

noncomputable section

/-- Probability of local numbers (1,1) for two equally split copies,
allowing a common bias p towards Alice. -/
def weight (p : ℝ) : ℝ := 2 * p * (1 - p)

theorem weight_bounds {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    weight p ∈ Set.Icc (0:ℝ) 1 := by
  unfold weight
  exact ⟨mul_nonneg (mul_nonneg (by norm_num) hp.1) (sub_nonneg.mpr hp.2),
    by nlinarith [sq_nonneg (2*p-1)]⟩

private theorem root (p : ℝ) (hp : 0 ≤ p) : Complex.normSq (√p : ℂ) = p := by
  rw [Complex.normSq_ofReal, Real.mul_self_sqrt hp]

/-- The coefficients of the incoming Fock state have total weight one. -/
theorem normalised (s : Statistics) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (α β : ℝ) :
    ∑ u, Complex.normSq (input s p α β u) = 1 := by
  have hs : Complex.normSq s.sign = 1 := by cases s <;> simp [Statistics.sign]
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_bool, Fin.sum_univ_two]
  simp [input, Complex.normSq_mul, root p hp.1, root _ (sub_nonneg.mpr hp.2),
    normSq_ph, hs, -Complex.ofReal_sub]
  ring

/-- Sum of the two indistinguishable alternatives in the (1,1) block.
The first term fills A₀,B₁ and the second fills A₁,B₀. -/
def paths (α β : ℝ) (U V : Circuit.Gate) (i j : Fin 2) : ℂ :=
  U i 0 * V j 0 * ph β + U i 1 * V j 1 * ph α

private def rotated (p α β : ℝ) (U V : Circuit.Gate) : Vector
  | (.inl true, .inl false) => (√p : ℂ) * (√p : ℂ)
  | (.inl false, .inl true) => ((√(1-p) : ℂ) * ph α) * ((√(1-p) : ℂ) * ph β)
  | (.inr i, .inr j) => (√p : ℂ) * (√(1-p) : ℂ) * paths α β U V i j
  | _ => 0

private theorem rotated_eq (s : Statistics) (p α β θ φ η ψ : ℝ) :
    output s p α β θ φ η ψ =
      rotated p α β (Circuit.analyser θ φ) (Circuit.analyser η ψ) := by
  funext ⟨i,j⟩
  simp only [output, Matrix.mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type,
    Fintype.sum_sum_type, Fintype.sum_bool, Fin.sum_univ_two]
  simp [input]
  rcases i with i|i <;> rcases j with j|j
  · cases i <;> cases j <;> simp [gate, rotated]
  · cases i <;> simp [gate, rotated]
  · cases j <;> simp [gate, rotated]
  · cases s <;> simp [gate, rotated, mul_diagonal, Statistics.sign, paths] <;> ring

private theorem interference (α β : ℝ) (U V : Circuit.Gate) (a b : Bool) :
    Complex.normSq (paths α β U V (Circuit.index a) (Circuit.index b)) =
      (Circuit.row U a).d₀ * (Circuit.row V b).d₀ +
      (Circuit.row U a).d₁ * (Circuit.row V b).d₁ +
      2 * ((Circuit.row U a).cross * (Circuit.row V b).cross * ph (β - α)).re := by
  rw [paths, Complex.normSq_add]
  simp only [Circuit.row, normSq_ph, mul_one, map_mul,
    conj_ph, sub_eq_add_neg, ph_add]
  congr 3
  ring

/-- Full cell law in the (1,1) block, before any normalisation. -/
theorem one_each (s : Statistics) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (α β θ φ η ψ : ℝ) (a b : Bool) :
    Complex.normSq (output s p α β θ φ η ψ
      (.inr (Circuit.index a), .inr (Circuit.index b))) =
      weight p * middle 1 θ φ η (ψ + (β - α)) a b := by
  rw [rotated_eq, rotated, Complex.normSq_mul, Complex.normSq_mul,
    root p hp.1, root _ (sub_nonneg.mpr hp.2), interference,
    Circuit.row_analyser, Circuit.row_analyser]
  dsimp only
  rw [mul_mul_mul_comm _ (ph φ), ← ph_add, ← Complex.ofReal_mul, mul_assoc _ (ph (φ + ψ)),
    ← ph_add, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, ph_re]
  unfold weight middle fringe
  rw [add_assoc φ ψ]
  ring

/-- The outer sectors have unchanged probabilities for all settings. -/
theorem extremes (s : Statistics) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (α β θ φ η ψ : ℝ) :
    Complex.normSq (output s p α β θ φ η ψ (.inl true, .inl false)) = p ^ 2 ∧
    Complex.normSq (output s p α β θ φ η ψ (.inl false, .inl true)) = (1-p) ^ 2 := by
  rw [rotated_eq]
  simp only [rotated, Complex.normSq_mul, root p hp.1, root _ (sub_nonneg.mpr hp.2),
    normSq_ph, mul_one, sq, and_self]

/-- At equal phases the middle contribution is precisely the weight
of that sector times each cell of the ideal circuit. -/
theorem one_each_ideal (s : Statistics) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (α : ℝ) (x y a b : Bool) :
    Complex.normSq (output s p α α (Circuit.alice x) 0 (Circuit.bob y) 0
      (.inr (Circuit.index a), .inr (Circuit.index b))) =
      weight p * Circuit.ideal x y a b := by
  rw [one_each s hp, sub_self, add_zero, middle_ideal]

private theorem add_sectors (s : Statistics) (p α β θ φ η ψ : ℝ) (a b : Bool) :
    let v := output s p α β θ φ η ψ
    record v a b =
      (Complex.normSq (v (.inl true, .inl false)) +
        Complex.normSq (v (.inl false, .inl true))) * fixed a b +
      Complex.normSq (v (.inr (Circuit.index a), .inr (Circuit.index b))) := by
  dsimp only
  rw [rotated_eq]
  cases a <;> cases b <;>
    simp [record, Fintype.sum_prod_type, Fintype.sum_sum_type, Fin.sum_univ_two,
      bit, fixed, Circuit.index, rotated]

/-- The unconditional table is the trace of the two local effects. -/
def experiment (s : Statistics) (p α β : ℝ) (θ φ η ψ : Bool → ℝ) : Fine.Table :=
  NumberSSR.table (vecMulVec (input s p α β) (star (input s p α β)))
    (test .bose θ φ) (test s η ψ)

/-- The phase difference is an azimuth offset. This expression includes
every record and is valid even when the (1,1) sector has zero weight. -/
theorem experiment_eq (s : Statistics) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (α β : ℝ) (θ φ η ψ : Bool → ℝ) :
    experiment s p α β θ φ η ψ =
      table (weight p) 1 θ φ η (fun y => ψ y + (β - α)) := by
  funext x y a b
  rw [experiment, born, add_sectors]
  rw [(extremes s hp ..).1, (extremes s hp ..).2, one_each s hp, table]
  unfold weight
  ring

/-- A shared phase, even if unknown, cancels before averaging. -/
theorem common_phase (s : Statistics) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (α : ℝ) (θ φ η ψ : Bool → ℝ) :
    experiment s p α α θ φ η ψ = table (weight p) 1 θ φ η ψ := by
  simp [experiment_eq s hp]

/-- Balanced inputs and bisectors give a strict all-trial violation. -/
theorem balanced (s : Statistics) (α : ℝ) :
    Fine.score (experiment s (1/2) α α Circuit.alice 0 Circuit.bob 0) false false = 1 + √2 ∧
      2 < 1 + √2 := by
  have ht : tilt 1 = Circuit.bob := by funext y; simp [tilt, Circuit.bob, arctan_one]
  rw [common_phase s (by norm_num), ← ht, tuned_score, weight]
  have hs : 1 < √2 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  constructor
  · norm_num
  · linarith

/-- No other polar angles or azimuths improve the balanced result
under this local readout rule. -/
theorem balanced_maximum (s : Statistics) (α : ℝ) :
    IsGreatest {r | ∃ θ φ η ψ, |Fine.score (experiment s (1/2) α α θ φ η ψ) false false| = r}
      (1 + √2) := by
  constructor
  · exact ⟨Circuit.alice, 0, Circuit.bob, 0, by rw [(balanced s α).1, abs_of_pos (by positivity)]⟩
  · rintro r ⟨θ, φ, η, ψ, rfl⟩
    rw [common_phase s (by norm_num)]
    apply (score_le (weight_bounds (by norm_num)) (by norm_num) ..).trans
    norm_num [weight]

end
end PhyslibQuantumMechanics.Activation
