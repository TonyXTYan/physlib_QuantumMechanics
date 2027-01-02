/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.MultipartiteFringe
import PhyslibQuantumMechanics.Nonlocality.BellPulses

/-!
# Greenberger–Horne–Zeilinger predictions from three local analysers

The state is (|000⟩ + |111⟩)/√2. At angle θ a station measures the
equatorial spin with off-diagonal entries exp(−iθ) and exp(iθ).
The analyser rows are its two eigenbras. The tensor product of the three
analysers gives the entire table of joint probabilities by Born's rule.

* `born_eq` gives the probability (1 + abc cos(α + β + γ))/8
  for the three output signs a, b and c.
* `experiment_eq` specialises to quadrature settings with a common
  phase offset on Charlie's side and a possible admixture of white noise.
* `ghz_parity` and `ghz_paradox` give four perfect product constraints
  at unit visibility and the contradiction for any local instructions.

The first setting is X and the second Y at zero phase offset.
All measurements are ideal and every trial gives three signs.
-/

namespace PhyslibQuantumMechanics.Multipartite

open PhyslibQuantumMechanics.Bragg Complex Matrix
open scoped Kronecker ComplexConjugate

noncomputable section

/-- Common amplitude of the two computational basis components. -/
def coeff : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)

/-- Each GHZ branch has weight one half. -/
theorem coeff_sq : coeff * coeff = 1 / 2 := by
  unfold coeff
  rw [← Complex.ofReal_mul, Bell.half_sq]
  norm_num

/-- The chosen amplitudes are real. -/
theorem conj_coeff : conj coeff = coeff := Complex.conj_ofReal _

/-- Three-qubit computational basis amplitudes of the GHZ state. -/
def ghz (ijk : Bool × Bool × Bool) : ℂ :=
  if ijk.1 = ijk.2.1 ∧ ijk.2.1 = ijk.2.2 then coeff else 0

/-- The GHZ state is normalised. -/
theorem ghz_total : ∑ ijk, normSq (ghz ijk) = 1 := by
  have h : normSq coeff = 1 / 2 := by
    rw [coeff, Complex.normSq_ofReal, Bell.half_sq]
  simp [ghz, Fintype.sum_prod_type, h]
  norm_num

/-- Equatorial spin at angle θ. Its axes at zero and π/2 are X and Y. -/
def spin (θ : ℝ) : Matrix Bool Bool ℂ := Matrix.of fun i j =>
  if i = j then 0 else if i then ph θ else ph (-θ)

/-- The analyser sends the positive eigenstate to false and the negative
one to true. Each output row is a bra. -/
def analyser (θ : ℝ) : Matrix Bool Bool ℂ := Matrix.of fun a i =>
  if i then coeff * (sign a : ℂ) * ph (-θ) else coeff

/-- The measured spin is Hermitian and squares to the identity. -/
theorem spin_binary (θ : ℝ) : IsSelfAdjoint (spin θ) ∧ spin θ * spin θ = 1 := by
  constructor
  · rw [IsSelfAdjoint]
    ext i j
    cases i <;> cases j <;> simp [Matrix.star_apply, spin, conj_ph]
  · ext i j
    cases i <;> cases j <;> simp [Matrix.mul_apply, spin, ph_mul_neg,
      ph_neg_mul]

/-- The analyser is a unitary basis change. -/
theorem analyser_unitary (θ : ℝ) : analyser θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_bool]
  cases i <;> cases j <;>
    simp [analyser, Matrix.star_apply, sign, conj_ph, conj_coeff]
  all_goals
    first
    | linear_combination 2 * coeff_sq + coeff ^ 2 * (ph_neg_mul θ)
    | linear_combination -(coeff ^ 2) * (ph_neg_mul θ)

/-- Each bra projects onto its labelled sign, at every angle. -/
theorem analyser_eigen (θ : ℝ) (a i : Bool) :
    (analyser θ * spin θ) a i = (sign a : ℂ) * analyser θ a i := by
  rw [Matrix.mul_apply, Fintype.sum_bool]
  cases a <;> cases i <;> simp [spin, analyser, sign, mul_assoc, ph_neg_mul]

/-- Joint amplitude after the tensor product of the three basis changes. -/
def amplitude (α β γ : ℝ) (a b c : Bool) : ℂ :=
  ((analyser α ⊗ₖ (analyser β ⊗ₖ analyser γ)) *ᵥ ghz) (a, b, c)

/-- Interference between the all-zero and all-one branches. -/
theorem amplitude_eq (α β γ : ℝ) (a b c : Bool) :
    amplitude α β γ a b c =
      (1 / 4 : ℂ) * (1 + (parity a b c : ℂ) * ph (-(α + β + γ))) := by
  have hφ : ph (-(α + β + γ)) = ph (-α) * ph (-β) * ph (-γ) := by
    rw [← ph_add, ← ph_add]
    congr 1
    ring
  have hs : coeff ^ 4 = 1 / 4 := by
    rw [show coeff ^ 4 = (coeff * coeff) * (coeff * coeff) by ring, coeff_sq]
    norm_num
  rw [hφ]
  simp [amplitude, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ghz,
    Matrix.kroneckerMap_apply, analyser, parity]
  linear_combination (1 + (sign a : ℂ) * (sign b : ℂ) * (sign c : ℂ) *
    ph (-α) * ph (-β) * ph (-γ)) * hs

/-- Joint probability by Born's rule. -/
def born (α β γ : ℝ) (a b c : Bool) : ℝ := normSq (amplitude α β γ a b c)

/-- All eight probabilities have the same fringe up to the output parity. -/
theorem born_eq (α β γ : ℝ) (a b c : Bool) :
    born α β γ a b c = (1 + parity a b c * Real.cos (α + β + γ)) / 8 := by
  rw [born, amplitude_eq, Complex.normSq_mul]
  have hm : normSq (1 / 4) = 1 / 16 := by norm_num [Complex.normSq_apply]
  rw [hm]
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (abs_parity a b c) with h | h
  · rw [h, Complex.ofReal_one, one_mul, Bell.normSq_one_add_ph, Real.cos_neg]
    ring
  · rw [h, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg,
      Bell.normSq_one_sub_ph, Real.cos_neg]
    ring

/-- Each second setting adds a quarter turn. -/
def turn (x : Bool) : ℝ := if x then Real.pi / 2 else 0

/-- The pure experiment has weight V. With probability 1 − V all
eight outcomes are equally likely, independently of settings. -/
def experiment (V φ : ℝ) : Table := fun x y z a b c =>
  V * born (turn x) (turn y) (φ + turn z) a b c + (1 - V) / 8

/-- The complete noisy table at all eight setting triples. -/
theorem experiment_eq (V φ : ℝ) :
    experiment V φ = balanced (fringe (V * Real.cos φ) (-V * Real.sin φ)) := by
  funext x y z a b c
  unfold experiment
  rw [born_eq]
  cases x <;> cases y <;> cases z <;>
    simp [turn, balanced, fringe, Real.cos_add, Real.sin_add] <;> ring

/-- The sign correlations are the two phase quadratures with visibility V. -/
theorem experiment_corr (V φ : ℝ) :
    corr (experiment V φ) = fringe (V * Real.cos φ) (-V * Real.sin φ) := by
  rw [experiment_eq, corr_balanced]

/-- Every outcome has nonnegative probability and the probabilities
sum to one, including the two endpoints of the noise range. -/
theorem experiment_valid {V : ℝ} (hV : V ∈ Set.Icc (0 : ℝ) 1) (φ : ℝ) (x y z : Bool) :
    (∀ a b c, 0 ≤ experiment V φ x y z a b c) ∧
      (∑ a, ∑ b, ∑ c, experiment V φ x y z a b c) = 1 := by
  constructor
  · intro a b c
    exact add_nonneg (mul_nonneg hV.1 (Complex.normSq_nonneg _))
      (div_nonneg (sub_nonneg.mpr hV.2) (by norm_num))
  · rw [experiment_eq, balanced_total]

/-- Every pair of stations has independent, fair outputs for all settings.
In particular its marginal cannot depend on the third setting. -/
theorem experiment_pairs (V φ : ℝ) (x y z a b c : Bool) :
    (∑ i, experiment V φ x y z i b c) = 1 / 4 ∧
    (∑ j, experiment V φ x y z a j c) = 1 / 4 ∧
    (∑ k, experiment V φ x y z a b k) = 1 / 4 := by
  rw [experiment_eq]
  exact balanced_pairs ..

/-- The four GHZ settings have an even number of Y measurements. -/
def promised (x y z : Bool) : Prop := (x ^^ y ^^ z) = false

/-- For XXX the product must be positive. For XYY, YXY and YYX it
must be negative. -/
def target (x y z : Bool) : ℝ := if x || y || z then -1 else 1

/-- On each promised setting triple the four outputs with the required
parity all have probability 1/4. Every other output has probability zero. -/
theorem ghz_parity {x y z : Bool} (h : promised x y z) (a b c : Bool) :
    experiment 1 0 x y z a b c =
      if parity a b c = target x y z then 1 / 4 else 0 := by
  have ht : fringe 1 0 x y z = target x y z := by
    cases x <;> cases y <;> cases z <;> simp [promised, fringe, target] at h ⊢
  rw [experiment_eq]
  simp only [balanced, Real.cos_zero, Real.sin_zero, mul_zero, mul_one, ht]
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (abs_parity a b c) with hp | hp <;>
    rw [hp] <;> unfold target <;> split <;> norm_num

/-- No real local instructions can satisfy the four GHZ product equations.
Their product would make a real square equal to −1. -/
theorem inconsistent (f g h : Bool → ℝ)
    (h₀ : f false * g false * h false = 1)
    (h₁ : f false * g true * h true = -1)
    (h₂ : f true * g false * h true = -1)
    (h₃ : f true * g true * h false = -1) : False := by
  have he : (f false * f true * g false * g true * h false * h true) ^ 2 = -1 := by
    calc
      _ = (f false * g false * h false) * (f false * g true * h true) *
          (f true * g false * h true) * (f true * g true * h false) := by ring
      _ = -1 := by rw [h₀, h₁, h₂, h₃]; norm_num
  exact (show (0 : ℝ) ≤ -1 by rw [← he]; exact sq_nonneg _).not_gt (by norm_num)

/-- Every deterministic set of local instructions predicts a zero-probability
output for at least one of the four promised measurements on the GHZ state. -/
theorem ghz_paradox (A B C : Bool → Bool) :
    ∃ x y z, promised x y z ∧ experiment 1 0 x y z (A x) (B y) (C z) = 0 := by
  by_contra! h
  have ht (x y z : Bool) (hp : promised x y z) :
      parity (A x) (B y) (C z) = target x y z := by
    have hn := h x y z hp
    rw [ghz_parity hp] at hn
    by_contra hh
    simp [hh] at hn
  exact inconsistent (sign ∘ A) (sign ∘ B) (sign ∘ C)
    (ht false false false rfl) (ht false true true rfl)
    (ht true false true rfl) (ht true true false rfl)

end
end PhyslibQuantumMechanics.Multipartite
