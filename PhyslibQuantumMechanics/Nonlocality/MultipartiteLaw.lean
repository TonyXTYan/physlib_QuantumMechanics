/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.MultipartiteLocal

/-!
# From three-party probabilities to full correlations

Each of the eight setting triples has eight outcome probabilities.
A local law mixes products of three binary laws. A hybrid law mixes
products between a single station and a joint pair. The joint distribution
of the pair may depend arbitrarily on its two settings.

* `LocalLaw.local_corr` and `HybridLaw.hybrid_corr` transfer the two
  models to full correlations by linearity.
* `balanced` fills out a correlation table with uniform pair marginals.
  For a finite uniform model, `local_balanced` and `hybrid_balanced`
  recover the entire outcome law by shared random sign flips whose
  product is one.

No loss or selection is modelled here. Misses would need a local
assignment to one of the two output signs before using these results.
-/

namespace PhyslibQuantumMechanics.Multipartite

noncomputable section

/-- Three settings followed by three outcomes. -/
abbrev Table := Bool → Bool → Bool → Bool → Bool → Bool → ℝ

/-- False encodes +1 and true encodes −1. -/
def sign (a : Bool) : ℝ := if a then -1 else 1

private theorem sign_false : sign false = 1 := rfl
private theorem sign_true : sign true = -1 := rfl

/-- Product of three reported signs. -/
def parity (a b c : Bool) : ℝ := sign a * sign b * sign c

/-- The triple sign has unit magnitude. -/
theorem abs_parity (a b c : Bool) : |parity a b c| = 1 := by
  cases a <;> cases b <;> cases c <;> norm_num [parity, sign]

/-- The law of one sign with mean m. -/
def binary (m : ℝ) (a : Bool) : ℝ := (1 + m * sign a) / 2

/-- A valid binary response for every mean between −1 and 1. -/
theorem binary_valid {m : ℝ} (h : |m| ≤ 1) :
    (∀ a, 0 ≤ binary m a) ∧ ∑ a, binary m a = 1 := by
  constructor
  · intro a
    rw [abs_le] at h
    cases a <;> simp [binary, sign] <;> linarith
  · simp [binary, sign]
    ring

/-- The product law for three stations with given conditional means. -/
def productLaw (f g h : Bool → ℝ) : Table := fun x y z a b c =>
  binary (f x) a * binary (g y) b * binary (h z) c

/-- A conditionally independent law with each response depending
only on its own setting. -/
def Independent (P : Table) : Prop :=
  ∃ f g h : Bool → ℝ, (∀ x, |f x| ≤ 1) ∧ (∀ y, |g y| ≤ 1) ∧
    (∀ z, |h z| ≤ 1) ∧ P = productLaw f g h

/-- Full outcome laws admitting a fully local model. -/
def LocalLaw (P : Table) : Prop := Mixture Independent P

/-- A joint distribution of two outputs at each setting pair.
Within the pair no independence or no-signalling condition is imposed. -/
def Joint (d : Bool → Bool → Bool → Bool → ℝ) : Prop :=
  (∀ x y a b, 0 ≤ d x y a b) ∧ ∀ x y, ∑ a, ∑ b, d x y a b = 1

/-- The isolated sign has mean f and the two other signs have joint law d. -/
def Cut.law (k : Cut) (f : Bool → ℝ) (d : Bool → Bool → Bool → Bool → ℝ) : Table :=
  match k with
  | .alice => fun x y z a b c => binary (f x) a * d y z b c
  | .bob => fun x y z a b c => binary (f y) b * d x z a c
  | .charlie => fun x y z a b c => binary (f z) c * d x y a b

/-- The three-outcome law factors across one of the three cuts. -/
def Separated (P : Table) : Prop :=
  ∃ (k : Cut) (f : Bool → ℝ) (d : Bool → Bool → Bool → Bool → ℝ),
    (∀ x, |f x| ≤ 1) ∧ Joint d ∧ P = k.law f d

/-- Mixture over the possible cuts, with one common hidden-state law. -/
def HybridLaw (P : Table) : Prop := Mixture Separated P

/-- Averaging the product of the three signs is linear in the table. -/
def corr : Table →L[ℝ] Corr :=
  { toFun := fun P x y z => ∑ a, ∑ b, ∑ c, parity a b c * P x y z a b c
    map_add' := by
      intro P Q
      funext x y z
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro r P
      funext x y z
      simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
    cont := by fun_prop }

/-- The eight-term formula for a single setting triple. -/
theorem corr_eq (P : Table) (x y z : Bool) :
    corr P x y z = ∑ a, ∑ b, ∑ c, parity a b c * P x y z a b c := rfl

/-- A fully local model for all the outputs gives a local model for
the eight product expectations. -/
theorem LocalLaw.local_corr {P : Table} (hp : LocalLaw P) : Local (corr P) := by
  refine Mixture.map hp corr ?_
  intro Q hQ
  obtain ⟨f, g, h, hf, hg, hh, rfl⟩ := hQ
  refine ⟨f, g, h, hf, hg, hh, fun x y z => ?_⟩
  simp [corr_eq, parity, sign, productLaw, binary]
  ring

/-- A joint binary distribution gives a bounded product expectation. -/
theorem Joint.bound {d : Bool → Bool → Bool → Bool → ℝ} (h : Joint d) (x y : Bool) :
    |∑ a, ∑ b, sign a * sign b * d x y a b| ≤ 1 := by
  have ht := h.2 x y
  simp only [Fintype.sum_bool] at ht
  rw [abs_le]
  simp [sign]
  constructor <;> linarith [h.1 x y false false, h.1 x y false true,
    h.1 x y true false, h.1 x y true true]

/-- A hidden-state law over possibly different cuts also yields a
hybrid model for the full correlations. -/
theorem HybridLaw.hybrid_corr {P : Table} (hp : HybridLaw P) : Hybrid (corr P) := by
  refine Mixture.map hp corr ?_
  intro Q hQ
  obtain ⟨k, f, d, hf, hd, rfl⟩ := hQ
  refine ⟨k, f, fun x y => ∑ a, ∑ b, sign a * sign b * d x y a b,
    hf, hd.bound, ?_⟩
  funext x y z
  cases k <;> simp [corr_eq, Cut.law, Cut.response, parity, sign, binary] <;> ring

/-- The outcome table with full correlations E and uniform pair marginals. -/
def balanced (E : Corr) : Table := fun x y z a b c => (1 + parity a b c * E x y z) / 8

/-- Every entry is nonnegative when the correlations are in range. -/
theorem balanced_nonneg {E : Corr} (h : ∀ x y z, |E x y z| ≤ 1) (x y z a b c : Bool) :
    0 ≤ balanced E x y z a b c := by
  have ha : |parity a b c * E x y z| ≤ 1 := by rw [abs_mul, abs_parity, one_mul]; exact h x y z
  unfold balanced
  linarith [(abs_le.mp ha).1]

/-- The three pair marginals are uniform at every setting triple. -/
theorem balanced_pairs (E : Corr) (x y z a b c : Bool) :
    (∑ i, balanced E x y z i b c) = 1 / 4 ∧
    (∑ j, balanced E x y z a j c) = 1 / 4 ∧
    (∑ k, balanced E x y z a b k) = 1 / 4 := by
  simp only [Fintype.sum_bool, balanced, parity, sign_false, sign_true]
  constructor
  · ring
  · constructor <;> ring

/-- The eight output probabilities at each setting triple sum to one. -/
theorem balanced_total (E : Corr) (x y z : Bool) :
    ∑ a, ∑ b, ∑ c, balanced E x y z a b c = 1 := by
  simp_rw [fun a b => (balanced_pairs E x y z a b false).2.2]
  norm_num

/-- Computing the full correlations recovers the original table of means. -/
theorem corr_balanced (E : Corr) : corr (balanced E) = E := by
  funext x y z
  simp [corr_eq, balanced, parity, sign]
  ring

/-! ## Lifting finite correlation models to all the outcomes -/

/-- Uniform average of a finite list of tables indexed by a finite type. -/
def average {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ι : Type} [Fintype ι] (P : ι → X) : X :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i, P i

private theorem flatten {ι κ : Type} [Fintype ι] [Fintype κ] (T : ι → κ → Table) :
    average (fun i => average (T i)) = average (fun p : ι × κ => T p.1 p.2) := by
  simp only [average, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, ← Finset.smul_sum,
    smul_smul, mul_inv]

private theorem balanced_average {ι : Type} [Fintype ι] [Nonempty ι] (T : ι → Corr) :
    balanced (average T) = average (fun i => balanced (T i)) := by
  funext x y z a b c
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [average, balanced, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum]
  field_simp

private def masked (f g h : Bool → ℝ) (p : Bool × Bool) : Table :=
  productLaw (fun x => sign p.1 * f x) (fun y => sign p.2 * g y)
    (fun z => sign p.1 * sign p.2 * h z)

private theorem abs_sign (i : Bool) : |sign i| = 1 := by cases i <;> norm_num [sign]

private theorem masked_independent {f g h : Bool → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (hg : ∀ y, |g y| ≤ 1) (hh : ∀ z, |h z| ≤ 1) (p : Bool × Bool) :
    Independent (masked f g h p) := by
  refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
  · simpa only [abs_mul, abs_sign, one_mul] using hf
  · simpa only [abs_mul, abs_sign, one_mul] using hg
  · simpa only [abs_mul, abs_sign, one_mul] using hh

private theorem mask_identity (f g h : Bool → ℝ) :
    balanced (fun x y z => f x * g y * h z) = average (masked f g h) := by
  funext x y z a b c
  simp only [average, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat,
    Fintype.sum_prod_type, Fintype.sum_bool, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    masked, productLaw, binary, balanced, parity, sign_false, sign_true]
  ring

/-- Two shared mask bits reproduce all eight output probabilities
from any finite uniform mixture of local correlation tables. -/
theorem local_balanced {ι : Type} [Fintype ι] [Nonempty ι]
    (T : ι → Corr) (ht : ∀ i, Product (T i)) : LocalLaw (balanced (average T)) := by
  unfold Product at ht
  choose f g h he using ht
  have eq (i : ι) : balanced (T i) = average (masked (f i) (g i) (h i)) := by
    rw [← mask_identity]
    exact congrArg balanced (funext fun x => funext fun y => funext ((he i).2.2.2 x y))
  rw [balanced_average]
  simp_rw [eq]
  rw [flatten (fun i => masked (f i) (g i) (h i))]
  exact Mixture.uniform _ fun p =>
    masked_independent (he p.1).1 (he p.1).2.1 (he p.1).2.2.1 p.2

private def pair (d : Bool → Bool → ℝ) (x y a b : Bool) : ℝ :=
  (1 + sign a * sign b * d x y) / 4

private theorem pair_joint {d : Bool → Bool → ℝ} (hd : ∀ x y, |d x y| ≤ 1) : Joint (pair d) := by
  constructor
  · intro x y a b
    have h : |sign a * sign b * d x y| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_sign, abs_sign, one_mul, one_mul]
      exact hd x y
    unfold pair
    linarith [(abs_le.mp h).1]
  · intro x y
    simp [pair, sign]
    ring

private def pairedMask (k : Cut) (f : Bool → ℝ) (d : Bool → Bool → ℝ) (i : Bool) : Table :=
  k.law (fun x => sign i * f x) (pair fun y z => sign i * d y z)

private theorem paired_separated (k : Cut) {f : Bool → ℝ} {d : Bool → Bool → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (hd : ∀ y z, |d y z| ≤ 1) (i : Bool) :
    Separated (pairedMask k f d i) := by
  refine ⟨k, _, _, ?_, pair_joint ?_, rfl⟩
  · simpa only [abs_mul, abs_sign, one_mul] using hf
  · simpa only [abs_mul, abs_sign, one_mul] using hd

private theorem paired_identity (k : Cut) (f : Bool → ℝ) (d : Bool → Bool → ℝ) :
    balanced (k.response f d) = average (pairedMask k f d) := by
  funext x y z a b c
  cases k <;>
    simp only [average, Fintype.card_bool, Nat.cast_ofNat, Fintype.sum_bool,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, pairedMask, Cut.law, Cut.response, binary,
      pair, balanced, parity, sign_false, sign_true] <;> ring

/-- One shared mask bit between the isolated station and the joint
pair suffices for a finite uniform hybrid mixture. -/
theorem hybrid_balanced {ι : Type} [Fintype ι] [Nonempty ι]
    (T : ι → Corr) (ht : ∀ i, Split (T i)) : HybridLaw (balanced (average T)) := by
  unfold Split at ht
  choose k f d he using ht
  have eq (i : ι) : balanced (T i) = average (pairedMask (k i) (f i) (d i)) := by
    rw [(he i).2.2, paired_identity]
  rw [balanced_average]
  simp_rw [eq]
  rw [flatten (fun i => pairedMask (k i) (f i) (d i))]
  exact Mixture.uniform _ fun p =>
    paired_separated (k p.1) (he p.1).1 (he p.1).2.1 p.2

end
end PhyslibQuantumMechanics.Multipartite
