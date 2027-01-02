/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.ManyParticles.Bunching
import PhyslibQuantumMechanics.ManyParticles.FockSpace

/-!
# Normal ordering of boson operators

When an annihilation operator passes a creation operator there are two terms. The operators
either exchange places or disappear as a pair, leaving their scalar commutator. In a product
`xᵐ yⁿ` there are `choose(m,k) choose(n,k) k!` ways to remove `k` pairs. This counts the choices
of the two sets of positions and the bijection between them.

`normal_order_powers` gives the operator identity in any algebra with `xy = yx + c • 1`.
It requires no state. All sums are finite. The descending factorial `n.descFactorial k`
equals `choose(n,k) k!` and vanishes for `k > n`.

## Applications

* `normal_order_product` multiplies two monomials already in normal order.
* `BosonModes.ann_pow_mul_cre_pow` uses a single mode and
  `BosonModes.superpose_pow_mul_superposeCre_pow` uses any finite superposition.
* `BosonModes.number_pow` puts powers of `N = a†a` in normal order, for example
  `N² = (a†)²a² + N`. The coefficients are Stirling numbers of the second kind.
  `BosonModes.inner_number_pow` gives every number moment in terms of `‖aᵏ v‖²`.
* `Fock.lower_pow_raise_pow_vacuum` evaluates the product on the vacuum in the Fock space
  of finite combinations of number states.
-/

namespace PhyslibQuantumMechanics.ManyParticles

open Finset

section Algebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] {x y : A} {c : R}

/-- Moving `x` past `n` copies of `y` when their commutator is the scalar `c`. -/
lemma mul_pow_of_scalar_commutator (h : x * y = y * x + c • (1 : A)) (n : ℕ) :
    x * y ^ n = y ^ n * x + n • (c • y ^ (n - 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mul_assoc, h, add_mul, smul_mul_assoc, one_mul, mul_assoc, ih, mul_add,
      ← mul_assoc y, mul_smul_comm, mul_smul_comm, Nat.succ_sub_one, succ_nsmul, ← add_assoc]
    cases n with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one, ← pow_succ' y n]

/-- **Normal ordering of two powers** when `xy = yx + c • 1`. The term with index `k` removes
`k` pairs, each giving a factor `c`. Terms beyond `min m n` vanish. -/
theorem normal_order_powers (h : x * y = y * x + c • (1 : A)) (m n : ℕ) :
    x ^ m * y ^ n = ∑ k ∈ range (m + 1),
      (m.choose k * n.descFactorial k) • (c ^ k • (y ^ (n - k) * x ^ (m - k))) := by
  -- Separate the choice of pairs among the annihilators from their action on the creators.
  let f (k j : ℕ) := n.descFactorial k • (c ^ k • (y ^ (n - k) * x ^ j))
  have step (k j : ℕ) : x * f k j = f k (j + 1) + f (k + 1) j := by
    dsimp only [f]
    rw [mul_smul_comm, mul_smul_comm, ← mul_assoc, mul_pow_of_scalar_commutator h, add_mul,
      mul_assoc, ← pow_succ', smul_mul_assoc, smul_mul_assoc, smul_add, smul_add,
      smul_comm (c ^ k) (n - k), smul_smul (c ^ k) c, ← pow_succ, Nat.sub_sub,
      Nat.descFactorial_succ, Nat.mul_comm (n - k), mul_smul]
  simp only [mul_smul]
  change x ^ m * y ^ n = ∑ k ∈ range (m + 1), m.choose k • f k (m - k)
  induction m with
  | zero => simp [f]
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, mul_sum, sum_choose_succ_nsmul f m, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hkm := mem_range.mp hk
    rw [mul_smul_comm, step, smul_add, show m - k + 1 = m + 1 - k by omega]

/-- Multiplication of two normally ordered monomials, assuming only `xy = yx + c • 1`. -/
theorem normal_order_product (h : x * y = y * x + c • (1 : A)) (r m n s : ℕ) :
    y ^ r * x ^ m * (y ^ n * x ^ s) = ∑ k ∈ range (m + 1),
      (m.choose k * n.descFactorial k) • (c ^ k • (y ^ (r + (n - k)) * x ^ (m - k + s))) := by
  rw [mul_assoc, ← mul_assoc (x ^ m), normal_order_powers h, sum_mul, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, pow_add, pow_add]
  simp only [mul_assoc]

end Algebra

/-- Given `xy = yx + c • 1` and `x v = 0`, only the term with `k = m` can contribute.
For `m > n` even this term vanishes. -/
theorem normal_order_powers_apply {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    {x y : Module.End R V} {c : R} (h : x * y = y * x + c • (1 : Module.End R V))
    {v : V} (hv : x v = 0) (m n : ℕ) :
    (x ^ m * y ^ n) v = n.descFactorial m • (c ^ m • (y ^ (n - m)) v) := by
  rw [normal_order_powers h, LinearMap.sum_apply,
    sum_eq_single_of_mem m (mem_range.mpr m.lt_succ_self)]
  · simp [smul_comm (c ^ m) (n.descFactorial m)]
  · intro k hk hne
    have hk' := mem_range.mp hk
    have hz : (x ^ (m - k)) v = 0 :=
      Module.End.pow_map_zero_of_le (k := 1) (by omega) (by simpa using hv)
    simp [hz]

namespace BosonModes

variable {B E : Type*} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : BosonModes B E)

private lemma ann_cre_self (p : B) :
    M.ann p * M.cre p = M.cre p * M.ann p + (1 : ℂ) • 1 := by
  rw [M.ann_cre, ite_eq_left rfl, one_smul]

/-- In one boson mode the scalar commutator is one. No assumption on the state is needed. -/
theorem ann_pow_mul_cre_pow (p : B) (m n : ℕ) :
    M.ann p ^ m * M.cre p ^ n = ∑ k ∈ range (m + 1),
      (m.choose k * n.descFactorial k) • (M.cre p ^ (n - k) * M.ann p ^ (m - k)) := by
  simpa only [one_pow, one_smul] using normal_order_powers (M.ann_cre_self p) m n

/-- Normal ordering in a finite superposition of modes. The weights need not be normalised.
Each removed pair contributes the sum of their squared moduli. -/
theorem superpose_pow_mul_superposeCre_pow (S : Finset B) (u : B → ℂ) (m n : ℕ) :
    M.superpose S u ^ m * M.superposeCre S u ^ n = ∑ k ∈ range (m + 1),
      (m.choose k * n.descFactorial k) •
        (((∑ i ∈ S, ‖u i‖ ^ 2 : ℝ) : ℂ) ^ k •
          (M.superposeCre S u ^ (n - k) * M.superpose S u ^ (m - k))) :=
  normal_order_powers (M.superpose_mul_superposeCre S u) m n

/-- **Powers of the number operator** in normal order. The coefficient of `(a†)ᵏ aᵏ` in `Nᵐ`
is a Stirling number of the second kind. This is an identity on the whole mode space. -/
theorem number_pow (p : B) (m : ℕ) :
    (M.cre p * M.ann p) ^ m = ∑ k ∈ range (m + 1),
      Nat.stirlingSecond m k • (M.cre p ^ k * M.ann p ^ k) := by
  let f (k : ℕ) := M.cre p ^ k * M.ann p ^ k
  have step (k : ℕ) : M.cre p * M.ann p * f k = k • f k + f (k + 1) := by
    dsimp only [f]
    rw [mul_assoc, ← mul_assoc (M.ann p), mul_pow_of_scalar_commutator (M.ann_cre_self p),
      one_smul, add_mul, mul_add, add_comm, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
      mul_assoc (M.cre p ^ k), ← mul_assoc (M.cre p) (M.cre p ^ k), ← pow_succ' (M.cre p) k,
      ← pow_succ' (M.ann p) k]
    cases k with
    | zero => simp
    | succ k => rw [Nat.succ_sub_one, ← pow_succ' (M.cre p) k]
  change (M.cre p * M.ann p) ^ m = ∑ k ∈ range (m + 1), Nat.stirlingSecond m k • f k
  induction m with
  | zero => simp [f]
  | succ m ih =>
    -- Both end terms in the shift vanish, one by the factor k and one by S(m,m+1) = 0.
    have shift : (∑ k ∈ range (m + 1), Nat.stirlingSecond m k • k • f k) =
        ∑ k ∈ range (m + 1), Nat.stirlingSecond m (k + 1) • (k + 1) • f (k + 1) := by
      rw [sum_range_succ' _ m, sum_range_succ _ m]
      simp only [zero_smul, smul_zero, Nat.stirlingSecond_eq_zero_of_lt m.lt_succ_self]
    rw [pow_succ', ih, mul_sum]
    simp_rw [mul_smul_comm, step, smul_add]
    rw [sum_add_distrib, shift, ← sum_add_distrib, sum_range_succ' _ (m + 1),
      Nat.stirlingSecond_succ_zero, zero_smul, add_zero]
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.stirlingSecond_succ_succ, add_smul _ (m.stirlingSecond k), Nat.mul_comm, mul_smul]

open scoped InnerProductSpace

/-- Moving a power of the annihilation operator across the inner product. -/
lemma inner_ann_pow (p : B) (k : ℕ) (v w : E) :
    ⟪(M.ann p ^ k) v, w⟫_ℂ = ⟪v, (M.cre p ^ k) w⟫_ℂ := by
  induction k generalizing w with
  | zero => simp
  | succ k ih => rw [pow_succ_apply, M.inner_ann, ih, pow_succ (M.cre p), mul_apply_eq_comp]

/-- Every ordinary number moment is a sum of factorial moments. The vector `v` need not be a
number state or have unit norm. -/
theorem inner_number_pow (p : B) (m : ℕ) (v : E) :
    ⟪v, ((M.cre p * M.ann p) ^ m) v⟫_ℂ =
      ∑ k ∈ range (m + 1), (Nat.stirlingSecond m k : ℂ) * ((‖(M.ann p ^ k) v‖ ^ 2 : ℝ) : ℂ) := by
  rw [M.number_pow, LinearMap.sum_apply, inner_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℂ, inner_smul_right, mul_apply_eq_comp,
    ← M.inner_ann_pow, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

end BosonModes

/-- On the Fock vacuum, `m` annihilations after `n` creations give the falling factorial
`n(n-1)⋯(n-m+1)` times the state with `n-m` creations. -/
theorem Fock.lower_pow_raise_pow_vacuum {B F : Type*} [DecidableEq B] (p : B) (m n : ℕ) :
    (Fock.lower p ^ m * Fock.raise p ^ n : Module.End ℂ (Fock B F)) (Fock.ket (∅, 0)) =
      n.descFactorial m • (Fock.raise (F := F) p ^ (n - m)) (Fock.ket (∅, 0)) := by
  have h : (Fock.lower p * Fock.raise p : Module.End ℂ (Fock B F)) =
      Fock.raise p * Fock.lower p + (1 : ℂ) • 1 := by
    rw [Fock.ccr, ite_eq_left rfl, one_smul]
  have hv : Fock.lower p (Fock.ket ((∅, 0) : Label B F)) = 0 := by simp [Fock.lower]
  simpa only [one_pow, one_smul] using normal_order_powers_apply h hv m n

end PhyslibQuantumMechanics.ManyParticles
