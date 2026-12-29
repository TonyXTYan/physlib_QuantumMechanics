/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.CHSH

/-!
# A Bell inequality for two independent sources

Alice and Charlie choose settings `x,z` and return bits `a,c`. The middle
station receives one system from each source and returns a *single* pair
of bits `b`, with no setting. For each of the middle bits form a three-party
correlation, scoring bit zero as +1. Average the first over all settings to
get `I`. Alternate signs on the second to get `J`.

With independent source variables and local response laws,
`√|I| + √|J| ≤ 1`. The argument factors the two independent averages after
bounding the central response by one. All hidden spaces are finite with
arbitrary probability weights. The responses may be stochastic, including
any correlation between the two middle bits. The same source weights apply
at each pair of settings and every trial returns all four bits.

The normalisation follows Branciard, Rosset, Gisin and Pironio,
*Bilocal versus nonbilocal correlations in entanglement-swapping
experiments*, Phys. Rev. A 85, 032119 (2012), scenario with four
possible results at the middle station.
-/

namespace PhyslibQuantumMechanics.Network

noncomputable section
open Real

/-- A binary setting or outcome. -/
abbrev Bit := Fin 2

/-- Two bits reported together. -/
abbrev Bits := Bit × Bit

/-- Tables indexed by settings `x,z` and outcomes `a,b,c`, in that order. -/
abbrev Table := Bit → Bit → Bit → Bits → Bit → ℝ

/-- Assign +1 to zero and −1 to one. -/
def sign (a : Bit) : ℝ := if a = 0 then 1 else -1

/-- Bit zero has positive sign. -/
@[simp] theorem sign_zero : sign 0 = 1 := rfl

/-- Bit one has negative sign. -/
@[simp] theorem sign_one : sign 1 = -1 := by simp [sign]

/-- Both binary values have magnitude one. -/
@[simp] theorem abs_sign (a : Bit) : |sign a| = 1 := by unfold sign; split <;> simp

/-- Squaring removes the sign. -/
@[simp] theorem sign_sq (a : Bit) : sign a ^ 2 = 1 := by rw [← sq_abs, abs_sign, one_pow]

/-- Select one of the two bits in the middle record. -/
def middle (b : Bits) (k : Bit) : Bit := if k = 0 then b.1 else b.2

/-- Each setting pair has a normalised nonnegative outcome table. -/
def IsLaw (P : Table) : Prop :=
  (∀ x z a b c, 0 ≤ P x z a b c) ∧ ∀ x z, ∑ a, ∑ b, ∑ c, P x z a b c = 1

/-- Neither edge setting affects the remote joint marginal. There is no
setting at the middle station. -/
def NoSignalling (P : Table) : Prop :=
  (∀ x z z' a b, ∑ c, P x z a b c = ∑ c, P x z' a b c) ∧
  (∀ x x' z b c, ∑ a, P x z a b c = ∑ a, P x' z a b c)

/-- Three-party correlator formed with middle bit `k`. -/
def corr (P : Table) (k x z : Bit) : ℝ :=
  ∑ a, ∑ b, ∑ c, P x z a b c * (sign a * sign (middle b k) * sign c)

/-- One of the two signed averages of three-party correlations. -/
def score (P : Table) (k : Bit) : ℝ :=
  (corr P k 0 0 + sign k * corr P k 0 1 + sign k * corr P k 1 0 + corr P k 1 1) / 4

/-- The nonlinear bilocality witness `√|I| + √|J|`. -/
def witness (P : Table) : ℝ := √|score P 0| + √|score P 1|

/-- A finite probability law, allowing zero weights. -/
structure Weights (ι : Type*) [Fintype ι] where
  /-- Probability of an elementary result. -/
  mass : ι → ℝ
  /-- Every weight is nonnegative. -/
  nonneg : ∀ i, 0 ≤ mass i
  /-- The weights add to one. -/
  total : ∑ i, mass i = 1

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

namespace Weights
variable (w : Weights ι)

/-- Average over the given weights. -/
def mean (f : ι → ℝ) : ℝ := ∑ i, w.mass i * f i

/-- The expectation of a constant. -/
theorem mean_const (r : ℝ) : w.mean (fun _ => r) = r := by
  rw [mean, ← Finset.sum_mul, w.total, one_mul]

/-- Monotonicity of the finite average. -/
theorem mean_mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : w.mean f ≤ w.mean g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (w.nonneg i)

/-- The absolute mean is at most the mean absolute value. -/
theorem abs_mean_le (f : ι → ℝ) : |w.mean f| ≤ w.mean (fun i => |f i|) := by
  unfold mean
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun i _ => by rw [abs_mul, abs_of_nonneg (w.nonneg i)]

/-- A stochastic response with scores ±1 has a mean in [−1,1]. -/
theorem abs_mean_sign (f : ι → Bit) : |w.mean (fun i => sign (f i))| ≤ 1 := by
  simpa only [abs_sign, mean_const] using w.abs_mean_le (fun i => sign (f i))

/-- Finite sums of observables commute with a weighted mean. -/
theorem mean_sum {T : Type*} [Fintype T] (f : T → ι → ℝ) :
    ∑ t, w.mean (f t) = w.mean (fun i => ∑ t, f t i) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- A constant right factor may be brought inside a weighted mean. -/
theorem mean_mul (f : ι → ℝ) (r : ℝ) :
    w.mean f * r = w.mean (fun i => f i * r) := by
  simp only [mean, Finset.sum_mul, mul_assoc]

/-- A constant left factor may be brought inside a weighted mean. -/
theorem mul_mean (r : ℝ) (f : ι → ℝ) :
    r * w.mean f = w.mean (fun i => r * f i) := by
  simp only [mean, Finset.mul_sum, mul_left_comm r]

/-- Weighted means are additive. -/
theorem mean_add (f g : ι → ℝ) :
    w.mean f + w.mean g = w.mean (fun i => f i + g i) := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

end Weights

/-- Two independent hidden variables and the three conditional response laws.
The middle station may use *both* variables to generate its pair of bits. -/
structure Model (ι κ : Type*) [Fintype ι] [Fintype κ] where
  /-- Law of the left source. -/
  left : Weights ι
  /-- Law of the right source. -/
  right : Weights κ
  /-- Alice sees only her setting and the left variable. -/
  alice : Bit → ι → Weights Bit
  /-- The central response is a joint law of two bits. -/
  bob : ι → κ → Weights Bits
  /-- Charlie sees only his setting and the right variable. -/
  charlie : Bit → κ → Weights Bit

namespace Model
open Weights
variable (M : Model ι κ)

/-- Conditional independence of station responses and independent source weights. -/
def table : Table := fun x z a b c =>
  M.left.mean fun i => M.right.mean fun j =>
    (M.alice x i).mass a * (M.bob i j).mass b * (M.charlie z j).mass c

/-- The hidden-variable construction gives a probability distribution at each setting. -/
theorem isLaw : IsLaw M.table := by
  constructor
  · intro x z a b c
    exact Finset.sum_nonneg fun i _ => mul_nonneg (M.left.nonneg i) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (M.right.nonneg j) (mul_nonneg (mul_nonneg ((M.alice x i).nonneg a)
        ((M.bob i j).nonneg b)) ((M.charlie z j).nonneg c)))
  · intro x z
    simp only [table, mean_sum, ← Finset.mul_sum, total, mul_one, mean_const]

/-- The same construction respects no-signalling. -/
theorem noSignalling : NoSignalling M.table := by
  constructor
  · intro x z z' a b
    simp only [table, mean_sum, ← Finset.mul_sum, total, mul_one]
  · intro x x' z b c
    simp only [table, mean_sum, ← Finset.sum_mul, total, one_mul]

/-- For fixed source values the three local responses factorise. -/
theorem corr_fixed (A : Weights Bit) (B : Weights Bits) (C : Weights Bit) (k : Bit) :
    ∑ a, ∑ b, ∑ c, A.mass a * B.mass b * C.mass c * (sign a * sign (middle b k) * sign c) =
      A.mean sign * B.mean (fun b => sign (middle b k)) * C.mean sign := by
  simp only [mean, mul_assoc, Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- Condition on both sources. The three local signed means then multiply. -/
theorem corr_eq (k x z : Bit) :
    corr M.table k x z = M.left.mean fun i => M.right.mean fun j =>
      (M.alice x i).mean sign * (M.bob i j).mean (fun b => sign (middle b k)) *
        (M.charlie z j).mean sign := by
  simp only [corr, table, mean_mul, mean_sum, corr_fixed]


/-- Half-sum (k = 0) or half-difference (k = 1) of the two local means. -/
def split (A : Bit → Weights Bit) (k : Bit) : ℝ :=
  ((A 0).mean sign + sign k * (A 1).mean sign) / 2

/-- The two absolute half-combinations of a local response sum to at most one. -/
theorem split_le (A : Bit → Weights Bit) : |split A 0| + |split A 1| ≤ 1 := by
  have ha := abs_le.mp ((A 0).abs_mean_sign id)
  have hb := abs_le.mp ((A 1).abs_mean_sign id)
  change -1 ≤ (A 0).mean sign ∧ (A 0).mean sign ≤ 1 at ha
  change -1 ≤ (A 1).mean sign ∧ (A 1).mean sign ≤ 1 at hb
  rcases le_total 0 (split A 0) with h|h <;> rcases le_total 0 (split A 1) with k|k <;>
    simp only [abs_of_nonneg, abs_of_nonpos, h, k] <;>
    simp [split, sign] at h k ⊢ <;> linarith only [ha, hb]

private lemma score_eq (k : Bit) :
    score M.table k = M.left.mean fun i => M.right.mean fun j =>
      split (fun x => M.alice x i) k * (M.bob i j).mean (fun b => sign (middle b k)) *
        split (fun z => M.charlie z j) k := by
  simp only [score, corr_eq, div_eq_mul_inv, M.left.mean_add, M.right.mean_add,
    M.left.mul_mean, M.right.mul_mean, M.left.mean_mul, M.right.mean_mul]
  congr 1
  funext i
  congr 1
  funext j
  unfold split
  linear_combination -((M.alice 1 i).mean sign *
    (M.bob i j).mean (fun b => sign (middle b k)) * (M.charlie 1 j).mean sign / 4) * sign_sq k

private lemma factor_bound (L : ι → ℝ) (B : ι → κ → ℝ) (R : κ → ℝ)
    (hb : ∀ i j, |B i j| ≤ 1) :
    |M.left.mean (fun i => M.right.mean fun j => L i * B i j * R j)| ≤
      M.left.mean (fun i => |L i|) * M.right.mean (fun j => |R j|) := by
  rw [M.left.mean_mul]
  apply (M.left.abs_mean_le _).trans
  apply M.left.mean_mono
  intro i
  rw [M.right.mul_mean]
  apply (M.right.abs_mean_le _).trans
  apply M.right.mean_mono
  intro j
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (abs_nonneg _) (hb i j)) (abs_nonneg _)

private lemma abs_nonneg_mean {α : Type*} [Fintype α] (w : Weights α) (f : α → ℝ) :
    0 ≤ w.mean (fun i => |f i|) :=
  Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) (abs_nonneg _)

private lemma root_bound (k : Bit) :
    √|score M.table k| ≤ (M.left.mean (fun i => |split (fun x => M.alice x i) k|) +
      M.right.mean (fun j => |split (fun z => M.charlie z j) k|)) / 2 := by
  rw [M.score_eq]
  apply (sqrt_le_left (div_nonneg
    (add_nonneg (abs_nonneg_mean M.left _) (abs_nonneg_mean M.right _)) (by norm_num))).mpr
  apply (M.factor_bound (fun i => split (fun x => M.alice x i) k)
    (fun i j => (M.bob i j).mean (fun b => sign (middle b k)))
    (fun j => split (fun z => M.charlie z j) k)
    (fun i j => (M.bob i j).abs_mean_sign _)).trans
  have h (x y : ℝ) : x * y ≤ ((x + y) / 2) ^ 2 := by nlinarith only [sq_nonneg (x - y)]
  exact h _ _

/-- The split bound also holds after averaging over a source. -/
theorem split_mean_le {α : Type*} [Fintype α] (w : Weights α)
    (A : Bit → α → Weights Bit) :
    w.mean (fun i => |split (fun x => A x i) 0|) +
    w.mean (fun i => |split (fun x => A x i) 1|) ≤ 1 := by
  rw [w.mean_add]
  exact (w.mean_mono fun i => split_le (fun x => A x i)).trans_eq (w.mean_const _)

/-- **Bilocal inequality.** The two square roots add to at most one.
Independence of the source variables is used when bounding the central
response by one and separating the two remaining averages. -/
theorem bilocal : witness M.table ≤ 1 := by
  unfold witness
  linarith only [M.root_bound 0, M.root_bound 1,
    split_mean_le M.left M.alice, split_mean_le M.right M.charlie]

end Model

/-- A finite bilocal model exists, with no specified bound on the two
numbers of hidden states. -/
def IsBilocal (P : Table) : Prop :=
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (M : Model ι κ), M.table = P

/-- Exceeding the threshold rules out *every* finite independent-source model. -/
theorem IsBilocal.witness_le {P : Table} (h : IsBilocal P) : witness P ≤ 1 := by
  obtain ⟨_, _, _, _, M, rfl⟩ := h
  exact M.bilocal

end
end PhyslibQuantumMechanics.Network
