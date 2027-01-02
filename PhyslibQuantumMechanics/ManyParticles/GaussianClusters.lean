/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Algebra.InfiniteSum.Real
import PhyslibQuantumMechanics.OneDimension.MehlerKernel

/-!
# Sums over oscillator levels as Gaussian clusters

## Overview

Take the product waves `W_n(x) = ∏ ψ_{nᵢ}(xᵢ)` of oscillators along `d` axes and weights that depend on
`z ∏ τᵢ^{nᵢ}` only, such as the Bose-Einstein occupations `zq/(1 - zq)` with `q = ∏ τᵢ^{nᵢ}`. Expanding the
weight in powers of `z` turns the sum over all levels into a sum of Gaussians, one for each power:

  `∑ₙ (∑ₗ (z qₙ)^{eₗ}) Wₙ(x) Wₙ(y) = ∑ₗ z^{eₗ} K_{τ^{eₗ}}(x, y)`,

with Mehler's kernel `K`. For a trapped Bose gas the term with `z^l` belongs to clusters of `l` atoms
that swap places; for a pair source with a Gaussian pair amplitude the powers count the orders of the
gain. The formula assumes positive oscillator lengths, `0 ≤ τᵢ < 1`, positive integer exponents
and summability of `|z|^{eₗ}`. For `eₗ = a·l + b` with positive integers `a, b`, the sum converges
for `|z| < 1` and its leading term is the first Gaussian.

## Key results

* `hasSum_waveD` : Mehler's formula for `d` axes.
* `hasSum_clusters` : the formula above.
* `abs_clusters_sub_le`, `tendsto_clusters` : the leading term for the arithmetic progression above.
* `mehlerD_ratio` : `K(x, y)/√(K(x, x)K(y, y)) = exp(-∑ᵢ τᵢ/(1-τᵢ²) (xᵢ-yᵢ)²/ξᵢ²)`.
-/

namespace PhyslibQuantumMechanics.Oscillator

open Filter Topology

variable {d : ℕ}

/-! ## A. Several axes -/

private lemma hasSum_of_eq {ι : Type*} {f g : ι → ℝ} {a : ℝ} (h : HasSum f a) (e : ∀ i, f i = g i) :
    HasSum g a := funext e ▸ h

private lemma hasSum_mul_pair {ι κ : Type*} {f : ι → ℝ} {g : κ → ℝ} {a b : ℝ} (hf : HasSum f a)
    (hg : HasSum g b) : HasSum (fun p : ι × κ => f p.1 * g p.2) (a * b) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

/-- A product of sums is the sum of the products over all choices. -/
theorem hasSum_prod_axes {f : Fin d → ℕ → ℝ} {a : Fin d → ℝ} (h : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun n : Fin d → ℕ => ∏ i, f i (n i)) (∏ i, a i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih fun i : Fin d => h i.succ
    have h2 := hasSum_mul_pair (h 0) h1
    rw [Fin.prod_univ_succ, ← (Fin.consEquiv fun _ => ℕ).hasSum_iff]
    refine hasSum_of_eq h2 fun p => ?_
    rw [Function.comp_apply, Fin.prod_univ_succ]
    rfl

/-- The product wave with `nᵢ` quanta along axis `i`, with lengths `ξᵢ`. -/
noncomputable def waveD (ξ : Fin d → ℝ) (n : Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ i, hermiteWave (ξ i) (n i) (x i)

/-- The weight `∏ τᵢ^{nᵢ}`. -/
def boltzD (τ : Fin d → ℝ) (n : Fin d → ℕ) : ℝ := ∏ i, τ i ^ n i

/-- Mehler's kernel for `d` axes. -/
noncomputable def mehlerD (ξ τ x y : Fin d → ℝ) : ℝ := ∏ i, mehler (ξ i) (τ i) (x i) (y i)

variable {ξ τ : Fin d → ℝ}

lemma boltzD_pow (τ : Fin d → ℝ) (n : Fin d → ℕ) (k : ℕ) :
    boltzD τ n ^ k = boltzD (fun i => τ i ^ k) n := by
  rw [boltzD, boltzD, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, ← pow_mul, mul_comm]

lemma boltzD_nonneg (h : ∀ i, 0 ≤ τ i) (n : Fin d → ℕ) : 0 ≤ boltzD τ n :=
  Finset.prod_nonneg fun i _ => pow_nonneg (h i) _

lemma boltzD_le_one (h : ∀ i, 0 ≤ τ i) (h1 : ∀ i, τ i < 1) (n : Fin d → ℕ) : boltzD τ n ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => pow_nonneg (h i) _) fun i _ => pow_le_one₀ (h i) (h1 i).le

/-- **Mehler's formula for `d` axes.** -/
theorem hasSum_waveD (hξ : ∀ i, 0 < ξ i) (h : ∀ i, |τ i| < 1) (x y : Fin d → ℝ) :
    HasSum (fun n => boltzD τ n * (waveD ξ n x * waveD ξ n y)) (mehlerD ξ τ x y) := by
  refine hasSum_of_eq
    (hasSum_prod_axes fun i => hasSum_hermiteWave (hξ i) (h i) (x i) (y i)) fun n => ?_
  rw [boltzD, waveD, waveD, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

lemma mehlerD_pos (hξ : ∀ i, 0 < ξ i) (h : ∀ i, |τ i| < 1) (x y : Fin d → ℝ) :
    0 < mehlerD ξ τ x y := Finset.prod_pos fun i _ => mehler_pos (hξ i) (h i) _ _

/-- **Coherence for `d` axes**: it depends only on the distance along each axis. -/
theorem mehlerD_ratio (hξ : ∀ i, 0 < ξ i) (h : ∀ i, |τ i| < 1) (x y : Fin d → ℝ) :
    mehlerD ξ τ x y / √(mehlerD ξ τ x x * mehlerD ξ τ y y) =
      Real.exp (-∑ i, τ i / (1 - τ i ^ 2) * (x i - y i) ^ 2 / ξ i ^ 2) := by
  have e : √(mehlerD ξ τ x x * mehlerD ξ τ y y) =
      ∏ i, √(mehler (ξ i) (τ i) (x i) (x i) * mehler (ξ i) (τ i) (y i) (y i)) := by
    rw [mehlerD, mehlerD, ← Finset.prod_mul_distrib, Real.sqrt_eq_iff_mul_self_eq
      (Finset.prod_nonneg fun i _ => (mul_pos (mehler_pos (hξ i) (h i) _ _)
        (mehler_pos (hξ i) (h i) _ _)).le) (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (Real.mul_self_sqrt (mul_pos (mehler_pos (hξ i) (h i) _ _)
        (mehler_pos (hξ i) (h i) _ _)).le).symm
  rw [e, mehlerD, ← Finset.prod_div_distrib, ← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => by rw [mehler_ratio (hξ i) (h i), neg_div]

/-! ## B. Clusters -/

lemma abs_pow_lt_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) {k : ℕ} (hk : 1 ≤ k) : |t ^ k| < 1 := by
  rw [abs_of_nonneg (pow_nonneg h0 k)]
  exact pow_lt_one₀ h0 h1 (by omega)

/-- The sum `S(x, y) = ∑ₙ qₙ |Wₙ(x) Wₙ(y)|` that bounds every cluster. -/
noncomputable def clusterBound (ξ τ x y : Fin d → ℝ) : ℝ :=
  ∑' n, boltzD τ n * |waveD ξ n x * waveD ξ n y|

variable {z : ℝ} {e : ℕ → ℕ}

lemma summable_bound (hξ : ∀ i, 0 < ξ i) (h0 : ∀ i, 0 ≤ τ i) (h1 : ∀ i, τ i < 1)
    (x y : Fin d → ℝ) : Summable fun n => boltzD τ n * |waveD ξ n x * waveD ξ n y| := by
  refine (hasSum_waveD hξ (fun i => by rw [abs_of_nonneg (h0 i)]; exact h1 i) x y).summable.abs.congr
    fun n => ?_
  rw [abs_mul, abs_of_nonneg (boltzD_nonneg h0 n)]

private lemma norm_term_le (h0 : ∀ i, 0 ≤ τ i) (h1 : ∀ i, τ i < 1) {k : ℕ} (hk : 1 ≤ k)
    (n : Fin d → ℕ) (w : ℝ) : |(z * boltzD τ n) ^ k * w| ≤ |z| ^ k * (boltzD τ n * |w|) := by
  have h2 := boltzD_nonneg h0 n
  have h3 : boltzD τ n ^ k ≤ boltzD τ n :=
    pow_le_of_le_one h2 (boltzD_le_one h0 h1 n) (by omega)
  rw [abs_mul, abs_pow, abs_mul, abs_of_nonneg h2, mul_pow, mul_assoc]
  gcongr

/-- Every cluster is at most `S(x, y)`. -/
lemma abs_mehlerD_pow_le (hξ : ∀ i, 0 < ξ i) (h0 : ∀ i, 0 ≤ τ i) (h1 : ∀ i, τ i < 1)
    (x y : Fin d → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    |mehlerD ξ (fun i => τ i ^ k) x y| ≤ clusterBound ξ τ x y := by
  have h := hasSum_waveD hξ (fun i => abs_pow_lt_one (h0 i) (h1 i) hk) x y
  have hb := summable_bound hξ h0 h1 x y
  rw [← h.tsum_eq, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hb.hasSum fun n => ?_
  have h2 := norm_term_le (z := 1) h0 h1 hk n (waveD ξ n x * waveD ξ n y)
  simpa [boltzD_pow] using h2

/-- **The sum over levels as a sum over clusters.** -/
theorem hasSum_clusters (hξ : ∀ i, 0 < ξ i) (h0 : ∀ i, 0 ≤ τ i) (h1 : ∀ i, τ i < 1)
    (he : ∀ l, 1 ≤ e l) (hz : Summable fun l => |z| ^ e l) (x y : Fin d → ℝ) :
    HasSum (fun n => (∑' l, (z * boltzD τ n) ^ e l) * (waveD ξ n x * waveD ξ n y))
      (∑' l, z ^ e l * mehlerD ξ (fun i => τ i ^ e l) x y) := by
  have hb := summable_bound hξ h0 h1 x y
  set F : (Fin d → ℕ) × ℕ → ℝ := fun p =>
    (z * boltzD τ p.1) ^ e p.2 * (waveD ξ p.1 x * waveD ξ p.1 y) with hF
  have hs : Summable F := by
    refine Summable.of_norm_bounded (hb.mul_of_nonneg hz (fun n => mul_nonneg (boltzD_nonneg h0 n)
      (abs_nonneg _)) fun l => by positivity) fun p => ?_
    rw [Real.norm_eq_abs, mul_comm]
    exact norm_term_le h0 h1 (he p.2) p.1 _
  have h2 : ∀ n, HasSum (fun l => F (n, l))
      ((∑' l, (z * boltzD τ n) ^ e l) * (waveD ξ n x * waveD ξ n y)) := fun n => by
    refine Summable.hasSum ?_ |>.mul_right _
    refine Summable.of_norm_bounded hz fun l => ?_
    have h3 := norm_term_le (z := z) h0 h1 (he l) n 1
    rw [mul_one, abs_one, mul_one] at h3
    exact h3.trans (mul_le_of_le_one_right (by positivity) (boltzD_le_one h0 h1 n))
  have h4 : ∀ l, HasSum (fun n => F (n, l)) (z ^ e l * mehlerD ξ (fun i => τ i ^ e l) x y) :=
    fun l => by
      refine hasSum_of_eq ((hasSum_waveD hξ (fun i => abs_pow_lt_one (h0 i) (h1 i) (he l))
        x y).mul_left (z ^ e l)) fun n => ?_
      rw [hF]
      simp only
      rw [mul_pow, boltzD_pow]; ring
  have h5 := hs.hasSum.prod_fiberwise h2
  have h6 := ((Equiv.prodComm _ _).hasSum_iff.2 hs.hasSum).prod_fiberwise h4
  rw [h6.tsum_eq]
  exact h5

/-- **Only the first cluster is left for small `z`**: the others add at most `S ∑_{l ≥ 1} |z|^{eₗ}`. -/
theorem abs_clusters_sub_le (hξ : ∀ i, 0 < ξ i) (h0 : ∀ i, 0 ≤ τ i) (h1 : ∀ i, τ i < 1)
    (he : ∀ l, 1 ≤ e l) (hz : Summable fun l => |z| ^ e l) (x y : Fin d → ℝ) :
    |∑' l, z ^ e l * mehlerD ξ (fun i => τ i ^ e l) x y -
      z ^ e 0 * mehlerD ξ (fun i => τ i ^ e 0) x y| ≤
        clusterBound ξ τ x y * ∑' l, |z| ^ e (l + 1) := by
  have hb : ∀ l, ‖z ^ e l * mehlerD ξ (fun i => τ i ^ e l) x y‖ ≤
      clusterBound ξ τ x y * |z| ^ e l := fun l => by
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_mehlerD_pow_le hξ h0 h1 x y (he l)) (by positivity)
  have hs : Summable fun l => z ^ e l * mehlerD ξ (fun i => τ i ^ e l) x y :=
    Summable.of_norm_bounded (hz.mul_left _) hb
  rw [hs.tsum_eq_zero_add, add_sub_cancel_left, ← Real.norm_eq_abs, ← tsum_mul_left]
  exact tsum_of_norm_bounded (((summable_nat_add_iff 1).2 hz).mul_left _).hasSum fun l => hb (l + 1)

/-- **The limit of small `z`**, of either sign, for the exponents `eₗ = a l + b`. -/
theorem tendsto_clusters (hξ : ∀ i, 0 < ξ i) (h0 : ∀ i, 0 ≤ τ i) (h1 : ∀ i, τ i < 1) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (x y : Fin d → ℝ) :
    Tendsto (fun z : ℝ => (∑' l, z ^ (a * l + b) * mehlerD ξ (fun i => τ i ^ (a * l + b)) x y) / z ^ b)
      (𝓝[≠] 0) (𝓝 (mehlerD ξ (fun i => τ i ^ b) x y)) := by
  set S := clusterBound ξ τ x y
  have hS : 0 ≤ S := tsum_nonneg fun n => mul_nonneg (boltzD_nonneg h0 n) (abs_nonneg _)
  have hgeo : ∀ z : ℝ, |z| < 1 → HasSum (fun l : ℕ => |z| ^ (a * l + b))
      (|z| ^ b * (1 - |z| ^ a)⁻¹) := fun z hz1 => by
    refine hasSum_of_eq ((hasSum_geometric_of_lt_one (pow_nonneg (abs_nonneg z) a)
      (pow_lt_one₀ (abs_nonneg z) hz1 (by omega))).mul_left (|z| ^ b)) fun l => ?_
    rw [pow_add, pow_mul, mul_comm]
  have h2 : ∀ᶠ z : ℝ in 𝓝[≠] 0, ‖(∑' l, z ^ (a * l + b) *
      mehlerD ξ (fun i => τ i ^ (a * l + b)) x y) / z ^ b - mehlerD ξ (fun i => τ i ^ b) x y‖ ≤
        S * ((1 - |z| ^ a)⁻¹ - 1) := by
    have h3 : ∀ᶠ z : ℝ in 𝓝[≠] 0, |z| < 1 := mem_nhdsWithin_of_mem_nhds
      ((continuous_abs.tendsto' 0 0 abs_zero).eventually (Iio_mem_nhds one_pos))
    filter_upwards [self_mem_nhdsWithin, h3] with z hz hz1
    have hz0 : z ≠ 0 := hz
    have hg := hgeo z hz1
    have h4 := abs_clusters_sub_le (z := z) (e := fun l => a * l + b) hξ h0 h1 (fun l => by omega)
      hg.summable x y
    simp only [mul_zero, zero_add] at h4
    have h5 : ∑' l, |z| ^ (a * (l + 1) + b) = |z| ^ b * (1 - |z| ^ a)⁻¹ - |z| ^ b := by
      have := hg.summable.tsum_eq_zero_add
      rw [hg.tsum_eq, mul_zero, zero_add] at this
      linarith
    rw [h5] at h4
    have hzb : 0 < |z| ^ b := pow_pos (abs_pos.2 hz0) b
    rw [Real.norm_eq_abs, div_sub' (pow_ne_zero b hz0), abs_div, abs_pow, div_le_iff₀ hzb]
    calc _ ≤ S * (|z| ^ b * (1 - |z| ^ a)⁻¹ - |z| ^ b) := h4
      _ = _ := by ring
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
    norm_nonneg _) h2 ?_)
  have h6 : Tendsto (fun z : ℝ => S * ((1 - |z| ^ a)⁻¹ - 1)) (𝓝 0)
      (𝓝 (S * ((1 - |0| ^ a)⁻¹ - 1))) := by
    have h7 : ContinuousAt (fun z : ℝ => 1 - |z| ^ a) 0 := by fun_prop
    have h8 : (1 : ℝ) - |0| ^ a ≠ 0 := by rw [abs_zero, zero_pow (by omega)]; norm_num
    exact continuousAt_const.mul ((h7.inv₀ h8).sub continuousAt_const)
  rw [abs_zero, zero_pow (by omega), sub_zero, inv_one, sub_self, mul_zero] at h6
  exact h6.mono_left nhdsWithin_le_nhds

end PhyslibQuantumMechanics.Oscillator
