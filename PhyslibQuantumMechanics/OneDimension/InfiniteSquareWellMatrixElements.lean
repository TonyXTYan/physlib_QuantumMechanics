/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.OneDimension.InfiniteSquareWell
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Position and momentum in the infinite square well

## Overview

Averages, spreads and matrix elements of `x` and `p = -iħ d/dx` between the levels
`ψₙ(x) = √(2/L) sin(nπx/L)` of the well `0 ≤ x ≤ L`.

## Key results

* `eigenfunction_reflect` : `ψₙ(L - x) = (-1)ⁿ⁺¹ ψₙ(x)`.
* `nodes_eq`, `ncard_nodes` : the interior zeros are `jL/n`, and there are `n - 1` of them.
* `integral_x_sq_eigenfunction`, `variance_x` : `⟨x⟩ = L/2`, `⟨x²⟩ = L²(1/3 - 1/(2n²π²))`.
* `momentumElement_self`, `integral_deriv_sq` : `⟨p⟩ = 0` and `⟨p²⟩ = (nπħ/L)²`.
* `variance_x_mul_p`, `uncertainty`, `uncertainty_ground` : `Δx Δp = ħ √(n²π²/12 - 1/2) ≥ ħ/2`,
  and it lies between `0.567 ħ` and `0.568 ħ` for `n = 1`.
* `positionElement_of_odd`, `positionElement_of_even` : `⟨m|x|n⟩ = -8mnL/(π²(m² - n²)²)` when
  `m + n` is odd and `0` when `m ≠ n` have equal parity.
* `momentumElement_of_odd`, `momentumElement_of_even` : `⟨m|p|n⟩ = -4iħmn/(L(m² - n²))` or `0`.
* `momentumElement_eq_position` : `⟨m|p|n⟩ = i M (Eₘ - Eₙ) ⟨m|x|n⟩ / ħ`.
* `integral_overlap_upTo`, `integral_sq_upTo` : overlaps and probabilities on `[0, c]`.
* `energy_add_floor` : raising the floor of the well by `V₀` raises every level by `V₀`.

## Hypotheses

`L > 0` and level numbers `n ≥ 1`. The momentum is the differential expression `-iħ d/dx` applied
to the smooth functions `ψₙ`; no operator domain is used.
-/

namespace PhyslibQuantumMechanics.InfiniteSquareWell

open Real Set intervalIntegral MeasureTheory

variable {ħ L : ℝ}

/-! ## A. Integrals of `x cos`, `x² cos` and `sin` -/

lemma hasDerivAt_const_mul' (a x : ℝ) : HasDerivAt (fun y => a * y) a x := by
  simpa using (hasDerivAt_id x).const_mul a

/-- `∫₀ᴸ x cos(ax) dx = (cos(aL) - 1)/a²` when `sin(aL) = 0`. -/
lemma integral_x_mul_cos {a : ℝ} (ha : a ≠ 0) (hs : sin (a * L) = 0) :
    ∫ x in (0 : ℝ)..L, x * cos (a * x) = (cos (a * L) - 1) / a ^ 2 := by
  have h : ∀ x ∈ uIcc 0 L, HasDerivAt (fun x => x * sin (a * x) / a + cos (a * x) / a ^ 2)
      (x * cos (a * x)) x := fun x _ => by
    have h1 := hasDerivAt_const_mul' a x
    refine ((((hasDerivAt_id' x).mul h1.sin).div_const a).add
      (h1.cos.div_const (a ^ 2))).congr_deriv ?_
    field_simp; ring
  rw [integral_eq_sub_of_hasDerivAt h
    ((by fun_prop : Continuous fun x => x * cos (a * x)).intervalIntegrable _ _), hs]
  simp; ring

/-- `∫₀ᴸ x² cos(ax) dx = 2L cos(aL)/a²` when `sin(aL) = 0`. -/
lemma integral_x_sq_mul_cos {a : ℝ} (ha : a ≠ 0) (hs : sin (a * L) = 0) :
    ∫ x in (0 : ℝ)..L, x ^ 2 * cos (a * x) = 2 * L * cos (a * L) / a ^ 2 := by
  have h : ∀ x ∈ uIcc 0 L, HasDerivAt
      (fun x => x ^ 2 * sin (a * x) / a + 2 * (x * cos (a * x)) / a ^ 2 - 2 * sin (a * x) / a ^ 3)
      (x ^ 2 * cos (a * x)) x := fun x _ => by
    have h1 := hasDerivAt_const_mul' a x
    refine ((((((hasDerivAt_pow 2 x).mul h1.sin).div_const a).add
      ((((hasDerivAt_id' x).mul h1.cos).const_mul 2).div_const (a ^ 2))).sub
      ((h1.sin.const_mul 2).div_const (a ^ 3)))).congr_deriv ?_
    field_simp; push_cast; ring
  rw [integral_eq_sub_of_hasDerivAt h
    ((by fun_prop : Continuous fun x => x ^ 2 * cos (a * x)).intervalIntegrable _ _), hs]
  simp; ring

/-- `∫₀ᶜ sin(ax) dx = (1 - cos(ac))/a`. -/
lemma integral_sin_mul {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
    ∫ x in (0 : ℝ)..c, sin (a * x) = (1 - cos (a * c)) / a := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => sin x) ha, integral_sin]
  simp; ring

/-- `∫₀ᶜ cos(ax) dx = sin(ac)/a`. -/
lemma integral_cos_mul {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
    ∫ x in (0 : ℝ)..c, cos (a * x) = sin (a * c) / a := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) ha, integral_cos]
  simp; ring

lemma cos_int_wave (hL : L ≠ 0) (k : ℤ) : cos (k * π / L * L) = (-1) ^ k := by
  rw [div_mul_cancel₀ _ hL, cos_int_mul_pi]

lemma sin_int_wave (hL : L ≠ 0) (k : ℤ) : sin (k * π / L * L) = 0 := by
  rw [div_mul_cancel₀ _ hL, sin_int_mul_pi]

lemma int_wave_ne_zero (hL : L ≠ 0) {k : ℤ} (hk : k ≠ 0) : (k : ℝ) * π / L ≠ 0 := by
  have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have := pi_ne_zero
  positivity

/-- Product of two levels as a difference of cosines. -/
lemma eigenfunction_mul_eq (hL : 0 < L) (m n : ℕ) (x : ℝ) :
    eigenfunction L m x * eigenfunction L n x =
      1 / L * (cos (((m : ℤ) - n : ℤ) * π / L * x) - cos (((m : ℤ) + n : ℤ) * π / L * x)) := by
  have h2 : √(2 / L) * √(2 / L) = 2 / L := mul_self_sqrt (by positivity)
  simp only [eigenfunction, wavenumber, Int.cast_sub, Int.cast_add, Int.cast_natCast]
  rw [show ((m : ℝ) - n) * π / L * x = m * π / L * x - n * π / L * x by ring,
    show ((m : ℝ) + n) * π / L * x = m * π / L * x + n * π / L * x by ring, cos_sub, cos_add]
  linear_combination (sin (m * π / L * x) * sin (n * π / L * x)) * h2

/-- The square of one level. -/
lemma eigenfunction_sq_eq (hL : 0 < L) (n : ℕ) (x : ℝ) :
    eigenfunction L n x ^ 2 = 1 / L * (1 - cos ((2 * n : ℤ) * π / L * x)) := by
  rw [sq, eigenfunction_mul_eq hL]
  simp only [sub_self, Int.cast_zero, zero_mul, zero_div, cos_zero]
  congr 4; push_cast; ring

@[fun_prop] lemma continuous_eigenfunction (n : ℕ) : Continuous (eigenfunction L n) := by
  unfold eigenfunction; fun_prop

/-- The derivative `ψₙ'(x) = √(2/L) kₙ cos(kₙx)`. -/
noncomputable def eigenfunctionDeriv (L : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  √(2 / L) * (wavenumber L n * cos (wavenumber L n * x))

@[fun_prop] lemma continuous_eigenfunctionDeriv (n : ℕ) : Continuous (eigenfunctionDeriv L n) := by
  unfold eigenfunctionDeriv; fun_prop

lemma hasDerivAt_eigenfunction' (n : ℕ) (x : ℝ) :
    HasDerivAt (eigenfunction L n) (eigenfunctionDeriv L n x) x := hasDerivAt_eigenfunction n x

/-! ## B. Reflection and nodes -/

/-- **Reflection about the centre.** `ψₙ(L - x) = (-1)ⁿ⁺¹ ψₙ(x)`: odd levels are even about the
centre and even levels are odd. -/
theorem eigenfunction_reflect (hL : L ≠ 0) (n : ℕ) (x : ℝ) :
    eigenfunction L n (L - x) = (-1) ^ (n + 1) * eigenfunction L n x := by
  have h : wavenumber L n * (L - x) = n * π - wavenumber L n * x := by
    unfold wavenumber; field_simp
  simp only [eigenfunction]
  rw [h, sin_sub, sin_nat_mul_pi, cos_nat_mul_pi]
  ring

/-- The interior zeros of `ψₙ` are the points `jL/n` with `0 < j < n`. -/
theorem nodes_eq (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) :
    {x ∈ Ioo 0 L | eigenfunction L n x = 0} = (fun j : ℕ => j * L / n) '' Ioo 0 n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  ext x
  simp only [mem_ofPred_eq, mem_image, mem_Ioo]
  constructor
  · rintro ⟨⟨h0, h1⟩, hx⟩
    have hs : sin (wavenumber L n * x) = 0 := by
      have : √(2 / L) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
      exact (mul_eq_zero.mp hx).resolve_left this
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp hs
    have hkx : (k : ℝ) = n * x / L := by
      have := pi_ne_zero
      unfold wavenumber at hk
      have h2 : (k : ℝ) * π = (n * x / L) * π := by rw [hk]; ring
      exact mul_right_cancel₀ this h2
    have hk0 : 0 < k := by
      have : (0 : ℝ) < k := by rw [hkx]; positivity
      exact_mod_cast this
    have hkn : k < n := by
      have : (k : ℝ) < n := by
        rw [hkx, div_lt_iff₀ hL]; exact mul_lt_mul_of_pos_left h1 hn'
      exact_mod_cast this
    refine ⟨k.toNat, ⟨by omega, by omega⟩, ?_⟩
    have : ((k.toNat : ℕ) : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk0.le
    rw [this, hkx]; field_simp
  · rintro ⟨j, ⟨hj0, hjn⟩, rfl⟩
    have hj0' : (0 : ℝ) < j := by exact_mod_cast hj0
    have hjn' : (j : ℝ) < n := by exact_mod_cast hjn
    refine ⟨⟨by positivity, ?_⟩, ?_⟩
    · rw [div_lt_iff₀ hn', mul_comm]; exact mul_lt_mul_of_pos_left hjn' hL
    · have : wavenumber L n * (j * L / n) = j * π := by unfold wavenumber; field_simp
      simp only [eigenfunction]
      rw [this, sin_nat_mul_pi, mul_zero]

/-- **Node count.** `ψₙ` has `n - 1` zeros strictly inside the well. -/
theorem ncard_nodes (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) :
    {x ∈ Ioo 0 L | eigenfunction L n x = 0}.ncard = n - 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [nodes_eq hL hn, ncard_image_of_injective]
  · rw [← Finset.coe_Ioo, ncard_coe_finset, Nat.card_Ioo]; omega
  · intro i j hij
    have h : (i : ℝ) * L / n = j * L / n := hij
    have h' : (i : ℝ) = j := by field_simp at h; exact h
    exact_mod_cast h'

/-! ## C. Position in one level -/

/-- The matrix element `⟨m|x|n⟩ = ∫₀ᴸ ψₘ(x) x ψₙ(x) dx`. -/
noncomputable def positionElement (L : ℝ) (m n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..L, eigenfunction L m x * (x * eigenfunction L n x)

lemma positionElement_comm (m n : ℕ) : positionElement L m n = positionElement L n m := by
  unfold positionElement
  refine intervalIntegral.integral_congr fun x _ => ?_
  ring

/-- `⟨x⟩ = L/2` in every level. -/
theorem positionElement_self (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) :
    positionElement L n n = L / 2 := by
  have hk : (2 * n : ℤ) ≠ 0 := by omega
  have h : ∀ x, eigenfunction L n x * (x * eigenfunction L n x) =
      1 / L * (x - x * cos ((2 * n : ℤ) * π / L * x)) := fun x => by
    rw [show eigenfunction L n x * (x * eigenfunction L n x) = x * eigenfunction L n x ^ 2 by ring,
      eigenfunction_sq_eq hL]; ring
  unfold positionElement
  simp_rw [h]
  have i1 : IntervalIntegrable (fun x : ℝ => x) volume 0 L := continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub i1
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_x_mul_cos (int_wave_ne_zero hL.ne' hk) (sin_int_wave hL.ne' _), cos_int_wave hL.ne',
    integral_id, Even.neg_one_zpow ⟨n, by ring⟩]
  field_simp; ring

/-- `⟨x²⟩ = L² (1/3 - 1/(2n²π²))`. -/
theorem integral_x_sq_eigenfunction (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..L, x ^ 2 * eigenfunction L n x ^ 2 =
      L ^ 2 * (1 / 3 - 1 / (2 * n ^ 2 * π ^ 2)) := by
  have hk : (2 * n : ℤ) ≠ 0 := by omega
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h : ∀ x, x ^ 2 * eigenfunction L n x ^ 2 =
      1 / L * (x ^ 2 - x ^ 2 * cos ((2 * n : ℤ) * π / L * x)) := fun x => by
    rw [eigenfunction_sq_eq hL]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      ((continuous_pow 2).intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_x_sq_mul_cos (int_wave_ne_zero hL.ne' hk) (sin_int_wave hL.ne' _),
    cos_int_wave hL.ne', integral_pow, Even.neg_one_zpow ⟨n, by ring⟩]
  push_cast
  have := pi_ne_zero
  field_simp; ring

/-- `(Δx)² = L² (1/12 - 1/(2n²π²))`. -/
theorem variance_x (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) :
    (∫ x in (0 : ℝ)..L, x ^ 2 * eigenfunction L n x ^ 2) - positionElement L n n ^ 2 =
      L ^ 2 * (1 / 12 - 1 / (2 * n ^ 2 * π ^ 2)) := by
  rw [integral_x_sq_eigenfunction hL hn, positionElement_self hL hn]; ring

/-! ## D. Position between two levels -/

lemma positionElement_of_ne (hL : 0 < L) {m n : ℕ} (hn : 1 ≤ n) (hmn : m ≠ n) :
    positionElement L m n = L / π ^ 2 * ((-1) ^ ((m : ℤ) + n) - 1) *
      (1 / ((m : ℝ) - n) ^ 2 - 1 / ((m : ℝ) + n) ^ 2) := by
  have hd : ((m : ℤ) - n) ≠ 0 := by omega
  have hs : ((m : ℤ) + n) ≠ 0 := by omega
  have h : ∀ x, eigenfunction L m x * (x * eigenfunction L n x) =
      1 / L * (x * cos (((m : ℤ) - n : ℤ) * π / L * x) -
        x * cos (((m : ℤ) + n : ℤ) * π / L * x)) := fun x => by
    rw [show eigenfunction L m x * (x * eigenfunction L n x) =
      x * (eigenfunction L m x * eigenfunction L n x) by ring, eigenfunction_mul_eq hL]; ring
  unfold positionElement
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_x_mul_cos (int_wave_ne_zero hL.ne' hd) (sin_int_wave hL.ne' _),
    integral_x_mul_cos (int_wave_ne_zero hL.ne' hs) (sin_int_wave hL.ne' _),
    cos_int_wave hL.ne', cos_int_wave hL.ne']
  have hpar : ((-1 : ℝ)) ^ ((m : ℤ) - n) = (-1) ^ ((m : ℤ) + n) := by
    rw [show ((m : ℤ) + n) = (m - n) + 2 * n by ring, zpow_add₀ (by norm_num), zpow_mul]
    norm_num
  have hd' : ((m : ℝ) - n) ≠ 0 := by exact_mod_cast hd
  have hs' : ((m : ℝ) + n) ≠ 0 := by exact_mod_cast hs
  have := pi_ne_zero
  rw [hpar]
  push_cast
  field_simp

/-- **Equal parity.** `⟨m|x|n⟩ = 0` when `m ≠ n` and `m + n` is even. -/
theorem positionElement_of_even (hL : 0 < L) {m n : ℕ} (hn : 1 ≤ n) (hmn : m ≠ n)
    (h : Even (m + n)) : positionElement L m n = 0 := by
  rw [positionElement_of_ne hL hn hmn, Even.neg_one_zpow (by exact_mod_cast h)]
  simp

/-- **Opposite parity.** `⟨m|x|n⟩ = -8mnL/(π²(m² - n²)²)` when `m + n` is odd. -/
theorem positionElement_of_odd (hL : 0 < L) {m n : ℕ} (hn : 1 ≤ n) (h : Odd (m + n)) :
    positionElement L m n = -(8 * m * n * L) / (π ^ 2 * ((m : ℝ) ^ 2 - n ^ 2) ^ 2) := by
  have hmn : m ≠ n := by rintro rfl; exact (Nat.not_odd_iff_even.mpr ⟨m, rfl⟩) h
  rw [positionElement_of_ne hL hn hmn, Odd.neg_one_zpow (by exact_mod_cast h)]
  have hd' : ((m : ℝ) - n) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn)
  have hs' : ((m : ℝ) + n) ≠ 0 := by positivity
  have := pi_ne_zero
  rw [show (m : ℝ) ^ 2 - n ^ 2 = (m - n) * (m + n) by ring]
  field_simp; ring

/-- `⟨1|x|2⟩ = -16L/(9π²)`. -/
theorem positionElement_one_two (hL : 0 < L) :
    positionElement L 1 2 = -(16 * L) / (9 * π ^ 2) := by
  rw [positionElement_of_odd hL (by norm_num) (by decide)]
  have := pi_ne_zero
  push_cast; field_simp; norm_num

/-! ## E. Momentum -/

/-- `∫₀ᴸ ψₘ ψₙ' dx`. -/
noncomputable def derivElement (L : ℝ) (m n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..L, eigenfunction L m x * eigenfunctionDeriv L n x

/-- The matrix element `⟨m|p|n⟩ = ∫₀ᴸ ψₘ (-iħ ψₙ') dx`. -/
noncomputable def momentumElement (ħ L : ℝ) (m n : ℕ) : ℂ :=
  ∫ x in (0 : ℝ)..L, (eigenfunction L m x : ℂ) *
    (-(Complex.I * ħ) * (eigenfunctionDeriv L n x : ℂ))

lemma momentumElement_eq (ħ L : ℝ) (m n : ℕ) :
    momentumElement ħ L m n = -(Complex.I * ħ) * (derivElement L m n : ℂ) := by
  unfold momentumElement derivElement
  rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
  congr 1; funext x; push_cast; ring

lemma derivElement_self (hL : L ≠ 0) (n : ℕ) : derivElement L n n = 0 := by
  have h : ∀ x ∈ uIcc 0 L, HasDerivAt (fun x => eigenfunction L n x ^ 2 / 2)
      (eigenfunction L n x * eigenfunctionDeriv L n x) x := fun x _ => by
    convert ((hasDerivAt_eigenfunction' n x).pow 2).div_const 2 using 1
    push_cast; ring
  unfold derivElement
  rw [integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by fun_prop) _ _),
    eigenfunction_zero, eigenfunction_L hL]
  simp

lemma derivElement_of_ne (hL : 0 < L) {m n : ℕ} (hn : 1 ≤ n) (hmn : m ≠ n) :
    derivElement L m n = n / L * (1 - (-1) ^ ((m : ℤ) + n)) *
      (1 / ((m : ℝ) + n) + 1 / ((m : ℝ) - n)) := by
  have hd : ((m : ℤ) - n) ≠ 0 := by omega
  have hs : ((m : ℤ) + n) ≠ 0 := by omega
  have h2 : √(2 / L) * √(2 / L) = 2 / L := mul_self_sqrt (by positivity)
  have h : ∀ x, eigenfunction L m x * eigenfunctionDeriv L n x =
      n * π / L ^ 2 * (sin (((m : ℤ) + n : ℤ) * π / L * x) +
        sin (((m : ℤ) - n : ℤ) * π / L * x)) := fun x => by
    simp only [eigenfunction, eigenfunctionDeriv, wavenumber, Int.cast_sub, Int.cast_add,
      Int.cast_natCast]
    rw [show ((m : ℝ) - n) * π / L * x = m * π / L * x - n * π / L * x by ring,
      show ((m : ℝ) + n) * π / L * x = m * π / L * x + n * π / L * x by ring, sin_sub, sin_add]
    linear_combination (sin (m * π / L * x) * (n * π / L * cos (n * π / L * x))) * h2
  unfold derivElement
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_sin_mul (int_wave_ne_zero hL.ne' hd), integral_sin_mul (int_wave_ne_zero hL.ne' hs),
    cos_int_wave hL.ne', cos_int_wave hL.ne']
  have hpar : ((-1 : ℝ)) ^ ((m : ℤ) - n) = (-1) ^ ((m : ℤ) + n) := by
    rw [show ((m : ℤ) + n) = (m - n) + 2 * n by ring, zpow_add₀ (by norm_num), zpow_mul]
    norm_num
  have hd' : ((m : ℝ) - n) ≠ 0 := by exact_mod_cast hd
  have hs' : ((m : ℝ) + n) ≠ 0 := by exact_mod_cast hs
  have := pi_ne_zero
  rw [hpar]
  push_cast
  field_simp

lemma derivElement_of_even (hL : 0 < L) {m n : ℕ} (hn : 1 ≤ n) (h : Even (m + n)) :
    derivElement L m n = 0 := by
  by_cases hmn : m = n
  · rw [hmn, derivElement_self hL.ne']
  · rw [derivElement_of_ne hL hn hmn, Even.neg_one_zpow (by exact_mod_cast h)]
    simp

lemma derivElement_of_odd (hL : 0 < L) {m n : ℕ} (hn : 1 ≤ n) (h : Odd (m + n)) :
    derivElement L m n = 4 * m * n / (L * ((m : ℝ) ^ 2 - n ^ 2)) := by
  have hmn : m ≠ n := by rintro rfl; exact (Nat.not_odd_iff_even.mpr ⟨m, rfl⟩) h
  rw [derivElement_of_ne hL hn hmn, Odd.neg_one_zpow (by exact_mod_cast h)]
  have hd' : ((m : ℝ) - n) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn)
  have hs' : ((m : ℝ) + n) ≠ 0 := by positivity
  rw [show (m : ℝ) ^ 2 - n ^ 2 = (m - n) * (m + n) by ring]
  field_simp; ring

/-- `⟨p⟩ = 0` in every level. -/
theorem momentumElement_self (hL : L ≠ 0) (ħ : ℝ) (n : ℕ) : momentumElement ħ L n n = 0 := by
  rw [momentumElement_eq, derivElement_self hL]; simp

/-- `⟨m|p|n⟩ = 0` when `m + n` is even. -/
theorem momentumElement_of_even (hL : 0 < L) (ħ : ℝ) {m n : ℕ} (hn : 1 ≤ n) (h : Even (m + n)) :
    momentumElement ħ L m n = 0 := by
  rw [momentumElement_eq, derivElement_of_even hL hn h]; simp

/-- `⟨m|p|n⟩ = -4iħmn/(L(m² - n²))` when `m + n` is odd. -/
theorem momentumElement_of_odd (hL : 0 < L) (ħ : ℝ) {m n : ℕ} (hn : 1 ≤ n) (h : Odd (m + n)) :
    momentumElement ħ L m n =
      -(4 * Complex.I * ħ * m * n) / (L * ((m : ℂ) ^ 2 - (n : ℂ) ^ 2)) := by
  rw [momentumElement_eq, derivElement_of_odd hL hn h]
  push_cast; ring

/-- **Momentum from position.** `⟨m|p|n⟩ = i M (Eₘ - Eₙ) ⟨m|x|n⟩ / ħ` for every pair of levels. -/
theorem momentumElement_eq_position (hL : 0 < L) (hħ : ħ ≠ 0) {M : ℝ} (hM : M ≠ 0) {m n : ℕ}
    (hn : 1 ≤ n) :
    momentumElement ħ L m n = Complex.I * M * ((energy ħ M L m - energy ħ M L n : ℝ) : ℂ) *
      (positionElement L m n : ℂ) / ħ := by
  have key : -ħ * derivElement L m n =
      M * (energy ħ M L m - energy ħ M L n) * positionElement L m n / ħ := by
    by_cases hmn : m = n
    · subst hmn; simp [derivElement_self hL.ne']
    rcases Nat.even_or_odd (m + n) with h | h
    · rw [derivElement_of_even hL hn h, positionElement_of_even hL hn hmn h]; simp
    · rw [derivElement_of_odd hL hn h, positionElement_of_odd hL hn h]
      have hd' : ((m : ℝ) - n) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn)
      have hs' : ((m : ℝ) + n) ≠ 0 := by positivity
      have h3 : (m : ℝ) ^ 2 - n ^ 2 ≠ 0 := by
        rw [show (m : ℝ) ^ 2 - n ^ 2 = (m - n) * (m + n) by ring]; exact mul_ne_zero hd' hs'
      have := pi_ne_zero
      unfold energy wavenumber
      field_simp
      ring
  rw [momentumElement_eq]
  have key' := congrArg (fun r : ℝ => (r : ℂ)) key
  push_cast at key' ⊢
  linear_combination Complex.I * key'

/-- `⟨p²⟩ = ħ² ∫ |ψₙ'|² = (nπħ/L)²`: here `∫₀ᴸ (ψₙ')² = (nπ/L)²`. -/
theorem integral_deriv_sq (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..L, eigenfunctionDeriv L n x ^ 2 = wavenumber L n ^ 2 := by
  have h2 : √(2 / L) ^ 2 = 2 / L := sq_sqrt (by positivity)
  have hk : (2 * n : ℤ) ≠ 0 := by omega
  have h : ∀ x, eigenfunctionDeriv L n x ^ 2 =
      wavenumber L n ^ 2 / L * (1 + cos ((2 * n : ℤ) * π / L * x)) := fun x => by
    have hc : cos ((2 * n : ℤ) * π / L * x) = 2 * cos (wavenumber L n * x) ^ 2 - 1 := by
      rw [← cos_two_mul]; congr 1; unfold wavenumber; push_cast; ring
    rw [hc]; unfold eigenfunctionDeriv
    linear_combination (wavenumber L n * cos (wavenumber L n * x)) ^ 2 * h2
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (continuous_const.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_cos_mul (int_wave_ne_zero hL.ne' hk), sin_int_wave hL.ne']
  simp; field_simp

/-- `⟨p²⟩` computed with the second derivative, `∫₀ᴸ ψₙ (-ħ² ψₙ'') dx = (nπħ/L)²`. -/
theorem integral_eigenfunction_p_sq (hL : 0 < L) (ħ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..L, eigenfunction L n x *
      (-ħ ^ 2 * (-(wavenumber L n ^ 2) * eigenfunction L n x)) = (n * π * ħ / L) ^ 2 := by
  have h : ∀ x, eigenfunction L n x * (-ħ ^ 2 * (-(wavenumber L n ^ 2) * eigenfunction L n x)) =
      (ħ * wavenumber L n) ^ 2 * (eigenfunction L n x * eigenfunction L n x) := fun x => by ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, integral_eigenfunction_mul hL hn hn, ite_eq_left rfl]
  unfold wavenumber; ring

/-! ## F. The uncertainty product -/

/-- `(Δx)² (Δp)² = ħ² (n²π²/12 - 1/2)`, with `(Δp)² = ⟨p²⟩ = (nπħ/L)²`. -/
theorem variance_x_mul_p (hL : 0 < L) (ħ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ((∫ x in (0 : ℝ)..L, x ^ 2 * eigenfunction L n x ^ 2) - positionElement L n n ^ 2) *
        (n * π * ħ / L) ^ 2 = ħ ^ 2 * (n ^ 2 * π ^ 2 / 12 - 1 / 2) := by
  rw [variance_x hL hn]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have := pi_ne_zero
  field_simp

/-- The product is above the minimum `ħ²/4` for every level. -/
theorem uncertainty (hL : 0 < L) (ħ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ħ ^ 2 / 4 ≤
      ((∫ x in (0 : ℝ)..L, x ^ 2 * eigenfunction L n x ^ 2) - positionElement L n n ^ 2) *
        (n * π * ħ / L) ^ 2 := by
  rw [variance_x_mul_p hL ħ hn]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (9 : ℝ) ≤ π ^ 2 := by nlinarith [pi_gt_three]
  have h2 : (1 : ℝ) ≤ n ^ 2 := by nlinarith
  have h3 : (9 : ℝ) ≤ n ^ 2 * π ^ 2 := by nlinarith
  nlinarith [sq_nonneg ħ]

/-- For `n = 1`, `Δx Δp / ħ` lies between `0.567` and `0.568`. -/
theorem uncertainty_ground :
    0.567 < √((1 : ℕ) ^ 2 * π ^ 2 / 12 - 1 / 2) ∧ √((1 : ℕ) ^ 2 * π ^ 2 / 12 - 1 / 2) < 0.568 := by
  have h1 := pi_gt_d4
  have h2 := pi_lt_d4
  constructor
  · apply lt_sqrt_of_sq_lt; push_cast; nlinarith
  · rw [sqrt_lt' (by norm_num)]; push_cast; nlinarith

/-- For `n = 2`, `Δx Δp / ħ` lies between `1.670` and `1.671`. -/
theorem uncertainty_second :
    1.670 < √((2 : ℕ) ^ 2 * π ^ 2 / 12 - 1 / 2) ∧ √((2 : ℕ) ^ 2 * π ^ 2 / 12 - 1 / 2) < 1.671 := by
  have h1 := pi_gt_d4
  have h2 := pi_lt_d4
  constructor
  · apply lt_sqrt_of_sq_lt; push_cast; nlinarith
  · rw [sqrt_lt' (by norm_num)]; push_cast; nlinarith

/-! ## G. Part of the well -/

/-- **Partial overlap.** For `m ≠ n`,
`∫₀ᶜ ψₘψₙ = sin((m-n)πc/L)/((m-n)π) - sin((m+n)πc/L)/((m+n)π)`. -/
theorem integral_overlap_upTo (hL : 0 < L) {m n : ℕ} (hn : 1 ≤ n) (hmn : m ≠ n) (c : ℝ) :
    ∫ x in (0 : ℝ)..c, eigenfunction L m x * eigenfunction L n x =
      sin (((m : ℝ) - n) * π / L * c) / (((m : ℝ) - n) * π) -
        sin (((m : ℝ) + n) * π / L * c) / (((m : ℝ) + n) * π) := by
  have hd : ((m : ℤ) - n) ≠ 0 := by omega
  have hs : ((m : ℤ) + n) ≠ 0 := by omega
  simp_rw [eigenfunction_mul_eq hL]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_cos_mul (int_wave_ne_zero hL.ne' hd), integral_cos_mul (int_wave_ne_zero hL.ne' hs)]
  have hd' : ((m : ℝ) - n) ≠ 0 := by exact_mod_cast hd
  have hs' : ((m : ℝ) + n) ≠ 0 := by exact_mod_cast hs
  have := pi_ne_zero
  push_cast
  field_simp

/-- `∫₀ᶜ ψₙ² = c/L - sin(2nπc/L)/(2nπ)`. -/
theorem integral_sq_upTo (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    ∫ x in (0 : ℝ)..c, eigenfunction L n x ^ 2 =
      c / L - sin (2 * n * π / L * c) / (2 * n * π) := by
  have hk : (2 * n : ℤ) ≠ 0 := by omega
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp_rw [eigenfunction_sq_eq hL]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (continuous_const.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_cos_mul (int_wave_ne_zero hL.ne' hk)]
  have := pi_ne_zero
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  push_cast
  field_simp

/-- Each level has probability one half in the left half of the well. -/
theorem integral_sq_left_half (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..(L / 2), eigenfunction L n x ^ 2 = 1 / 2 := by
  rw [integral_sq_upTo hL hn, show 2 * (n : ℝ) * π / L * (L / 2) = n * π by field_simp,
    sin_nat_mul_pi]
  field_simp; simp

/-- Levels 1 and 2 overlap by `4/(3π)` on the left half of the well. -/
theorem integral_overlap_left_half (hL : 0 < L) :
    ∫ x in (0 : ℝ)..(L / 2), eigenfunction L 1 x * eigenfunction L 2 x = 4 / (3 * π) := by
  rw [integral_overlap_upTo hL (by norm_num) (by norm_num)]
  have h1 : (((1 : ℕ) : ℝ) - (2 : ℕ)) * π / L * (L / 2) = -(π / 2) := by push_cast; field_simp; ring
  have h2 : (((1 : ℕ) : ℝ) + (2 : ℕ)) * π / L * (L / 2) = π / 2 + π := by
    push_cast; field_simp
  rw [h1, h2, sin_neg, sin_add_pi, sin_pi_div_two]
  have := pi_ne_zero
  push_cast; field_simp; norm_num

/-- In the ground state the middle third holds probability `1/3 + √3/(2π)`. -/
theorem integral_sq_middle_third (hL : 0 < L) :
    ∫ x in (L / 3)..(2 * L / 3), eigenfunction L 1 x ^ 2 = 1 / 3 + √3 / (2 * π) := by
  have hi : ∀ a b, IntervalIntegrable (fun x => eigenfunction L 1 x ^ 2) volume a b := fun a b =>
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← intervalIntegral.integral_interval_sub_left (hi 0 _) (hi 0 _),
    integral_sq_upTo hL le_rfl, integral_sq_upTo hL le_rfl]
  have h1 : 2 * ((1 : ℕ) : ℝ) * π / L * (2 * L / 3) = π / 3 + π := by push_cast; field_simp; ring
  have h2 : 2 * ((1 : ℕ) : ℝ) * π / L * (L / 3) = π - π / 3 := by push_cast; field_simp; ring
  rw [h1, h2, sin_add_pi, sin_pi_sub, sin_pi_div_three]
  have := pi_ne_zero
  push_cast; field_simp; ring

/-! ## H. Raising the floor -/

/-- With a constant potential `V₀` inside the well, `ψₙ` has energy `Eₙ + V₀`. -/
theorem eigenfunction_tise_floor {m : ℝ} (hm : m ≠ 0) (V₀ : ℝ) (n : ℕ) (x : ℝ) :
    -(ħ ^ 2 / (2 * m)) * (-(wavenumber L n ^ 2) * eigenfunction L n x) +
      V₀ * eigenfunction L n x = (energy ħ m L n + V₀) * eigenfunction L n x := by
  rw [eigenfunction_tise hm]; ring

/-- **Raising the floor.** If the potential inside the well is the constant `V₀`, the only
energies are `Eₙ + V₀`. All gaps are those of the well with zero floor. -/
theorem energy_add_floor {m : ℝ} (hħ : ħ ≠ 0) (hm : 0 < m) (hL : 0 < L) {V₀ E : ℝ}
    {ψ ψ' ψ'' : ℝ → ℝ}
    (cψ : ContinuousOn ψ (Icc 0 L)) (cψ' : ContinuousOn ψ' (Icc 0 L))
    (dψ : ∀ x ∈ Ioo 0 L, HasDerivAt ψ (ψ' x) x) (dψ' : ∀ x ∈ Ioo 0 L, HasDerivAt ψ' (ψ'' x) x)
    (tise : ∀ x ∈ Ioo 0 L, -(ħ ^ 2 / (2 * m)) * ψ'' x + V₀ * ψ x = E * ψ x)
    (h0 : ψ 0 = 0) (hL0 : ψ L = 0) (hne : ∃ x ∈ Icc 0 L, ψ x ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧ E = energy ħ m L n + V₀ := by
  obtain ⟨n, hn, hE, -⟩ := quantisation (E := E - V₀) hħ hm hL cψ cψ' dψ dψ'
    (fun x hx => by have := tise x hx; linarith) h0 hL0 hne
  exact ⟨n, hn, by linarith⟩

end PhyslibQuantumMechanics.InfiniteSquareWell
