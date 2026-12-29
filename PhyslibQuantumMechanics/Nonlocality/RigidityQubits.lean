/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.RigidityDeficit
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Module

/-!
# The two extracted qubits

The four amplitudes of the two output qubits are vectors in an auxiliary
space. This is the Hilbert direct sum, written in the computational basis.
Alice reads `Z` and `X`. A fixed change of basis on Bob's qubit gives
`(Z + X) / √2` and `(Z − X) / √2`.

The only states agreeing in both the `Z` and `X` bases are Bell pairs
with an auxiliary state. The projection onto this subspace averages the
two diagonal amplitudes and sets the other two to zero.
-/

namespace PhyslibQuantumMechanics.CHSH.Rigidity

noncomputable section
open Real

variable {E F : Type*}

/-- Two qubits with an auxiliary space, in the order 00, 01, 10, 11. -/
abbrev Output (E : Type*) := PiLp 2 (fun _ : Q2 => E)

/-- Assemble four amplitudes into the two-qubit output space. -/
def quad (a b c d : E) : Output E := WithLp.toLp 2 fun i =>
  ![![a, b], ![c, d]] i.1 i.2

/-- Amplitude for output 00. -/
@[simp] lemma quad00 (a b c d : E) : quad a b c d (0, 0) = a := rfl

/-- Amplitude for output 01. -/
@[simp] lemma quad01 (a b c d : E) : quad a b c d (0, 1) = b := rfl

/-- Amplitude for output 10. -/
@[simp] lemma quad10 (a b c d : E) : quad a b c d (1, 0) = c := rfl

/-- Amplitude for output 11. -/
@[simp] lemma quad11 (a b c d : E) : quad a b c d (1, 1) = d := rfl

/-- The four amplitudes determine an output vector. -/
lemma output_ext {u v : Output E} (h₀ : u (0, 0) = v (0, 0)) (h₁ : u (0, 1) = v (0, 1))
    (h₂ : u (1, 0) = v (1, 0)) (h₃ : u (1, 1) = v (1, 1)) : u = v := by
  apply PiLp.ext
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> assumption

variable [NormedAddCommGroup E]

/-- Squared norms add across the four outputs. -/
lemma output_sq (u : Output E) : ‖u‖ ^ 2 =
    ‖u (0, 0)‖ ^ 2 + ‖u (0, 1)‖ ^ 2 + (‖u (1, 0)‖ ^ 2 + ‖u (1, 1)‖ ^ 2) := by
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- The squared norm of a freshly assembled output. -/
lemma quad_sq (a b c d : E) : ‖quad a b c d‖ ^ 2 =
    ‖a‖ ^ 2 + ‖b‖ ^ 2 + (‖c‖ ^ 2 + ‖d‖ ^ 2) := output_sq _

variable [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- A complex linear isometry preserves multiplication by real scalars. -/
lemma map_real (A : E →ₗᵢ[ℂ] F) (r : ℝ) (u : E) : A (r • u) = r • A u :=
  A.toLinearMap.map_smul_of_tower r u

/-- Alice's Pauli Z. -/
def za : Output E →ₗᵢ[ℂ] Output E where
  toFun v := quad (v (0, 0)) (v (0, 1)) (-v (1, 0)) (-v (1, 1))
  map_add' u v := by apply output_ext <;> simp [add_comm]
  map_smul' r v := by apply output_ext <;> simp
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [output_sq]

/-- Alice's Pauli X. -/
def xa : Output E →ₗᵢ[ℂ] Output E where
  toFun v := quad (v (1, 0)) (v (1, 1)) (v (0, 0)) (v (0, 1))
  map_add' u v := by apply output_ext <;> simp
  map_smul' r v := by apply output_ext <;> simp
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [output_sq, add_comm]

/-- Bob's Pauli Z. -/
def zb : Output E →ₗᵢ[ℂ] Output E where
  toFun v := quad (v (0, 0)) (-v (0, 1)) (v (1, 0)) (-v (1, 1))
  map_add' u v := by apply output_ext <;> simp [add_comm]
  map_smul' r v := by apply output_ext <;> simp
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [output_sq]

/-- Bob's Pauli X. -/
def xb : Output E →ₗᵢ[ℂ] Output E where
  toFun v := quad (v (0, 1)) (v (0, 0)) (v (1, 1)) (v (1, 0))
  map_add' u v := by apply output_ext <;> simp
  map_smul' r v := by apply output_ext <;> simp
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [output_sq, add_comm]

/-- Alice’s Z changes the signs in the second row. -/
lemma za_apply (v : Output E) :
    za v = quad (v (0, 0)) (v (0, 1)) (-v (1, 0)) (-v (1, 1)) := rfl

/-- Alice’s X interchanges the two rows. -/
lemma xa_apply (v : Output E) :
    xa v = quad (v (1, 0)) (v (1, 1)) (v (0, 0)) (v (0, 1)) := rfl

/-- Bob’s Z changes the signs in the second column. -/
lemma zb_apply (v : Output E) :
    zb v = quad (v (0, 0)) (-v (0, 1)) (v (1, 0)) (-v (1, 1)) := rfl

/-- Bob’s X interchanges the two columns. -/
lemma xb_apply (v : Output E) :
    xb v = quad (v (0, 1)) (v (0, 0)) (v (1, 1)) (v (1, 0)) := rfl

private def c : ℝ := √((1+s) / 2)
private def d : ℝ := (2*s - 1) * c

private lemma coeff : c ^ 2 + d ^ 2 = 1 := by
  have hs : 0 ≤ s := by unfold s; positivity
  have h : c ^ 2 = (1+s) / 2 := Real.sq_sqrt (by positivity)
  rw [d, mul_pow, h]
  linear_combination (2 * s) * s_sq

private theorem rotation_norm (u v : E) :
    ‖c • u + d • v‖ ^ 2 + ‖d • u - c • v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  rw [norm_add_sq_real, norm_sub_sq_real]
  simp only [real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  linear_combination (‖u‖ ^ 2 + ‖v‖ ^ 2) * coeff

/-- Change basis on Bob's qubit only, with rows (c,d) and (d,−c)
where c = cos(π/8), d = sin(π/8). -/
def rotate : Output E →ₗᵢ[ℂ] Output E where
  toFun v := quad (c • v (0, 0) + d • v (0, 1)) (d • v (0, 0) - c • v (0, 1))
    (c • v (1, 0) + d • v (1, 1)) (d • v (1, 0) - c • v (1, 1))
  map_add' u v := by apply output_ext <;> simp [smul_add] <;> abel
  map_smul' r v := by
    apply output_ext <;> simp [smul_add, smul_sub, smul_comm r c, smul_comm r d]
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [output_sq, rotation_norm]

private lemma rotate_apply (v : Output E) :
    rotate v = quad (c • v (0, 0) + d • v (0, 1)) (d • v (0, 0) - c • v (0, 1))
      (c • v (1, 0) + d • v (1, 1)) (d • v (1, 0) - c • v (1, 1)) := rfl

/-- Bob’s change of basis commutes with Alice’s Z. -/
lemma rotate_za (v : Output E) : rotate (za v) = za (rotate v) := by
  apply output_ext <;> simp [za_apply, rotate_apply] <;> abel

/-- Bob’s change of basis commutes with Alice’s X. -/
lemma rotate_xa (v : Output E) : rotate (xa v) = xa (rotate v) := rfl

/-- The chosen change of basis is an involution. -/
lemma rotate_sq (v : Output E) : rotate (rotate v) = v := by
  have h (u w : E) : c • (c • u + d • w) + d • (d • u - c • w) = u := by
    calc
      _ = (c ^ 2 + d ^ 2) • u := by module
      _ = u := by rw [coeff, one_smul]
  have k (u w : E) : d • (c • u + d • w) - c • (d • u - c • w) = w := by
    calc
      _ = (c ^ 2 + d ^ 2) • w := by module
      _ = w := by rw [coeff, one_smul]
  apply output_ext <;> simp only [rotate_apply, quad00, quad01, quad10, quad11, h, k]

/-- Bob's first ideal measurement on the output. -/
def plus : Output E →ₗᵢ[ℂ] Output E := rotate.comp (zb.comp rotate)

/-- Bob's second ideal measurement on the output. -/
def minus : Output E →ₗᵢ[ℂ] Output E := rotate.comp (xb.comp rotate)

/-- Conjugating Z by the change of basis gives the first tilt. -/
lemma rotate_zb (v : Output E) : rotate (zb v) = plus (rotate v) := by
  change _ = rotate (zb (rotate (rotate v)))
  rw [rotate_sq]

/-- Conjugating X by the change of basis gives the second tilt. -/
lemma rotate_xb (v : Output E) : rotate (xb v) = minus (rotate v) := by
  change _ = rotate (xb (rotate (rotate v)))
  rw [rotate_sq]

private lemma sc : s * c = (c + d) / 2 := by rw [d]; ring
private lemma sd : s * d = (c - d) / 2 := by
  rw [d]
  linear_combination (2*c) * s_sq

/-- The first tilted measurement is (Z + X)/√2. -/
theorem plus_apply (v : Output E) : plus v = s • (zb v + xb v) := by
  have h (u : Output E) : rotate (zb u) = s • (zb (rotate u) + xb (rotate u)) := by
    apply output_ext <;>
      simp only [zb_apply, xb_apply, rotate_apply, PiLp.smul_apply, PiLp.add_apply,
        quad00, quad01, quad10, quad11, smul_neg, smul_add, smul_sub, smul_smul, sc, sd] <;>
      module
  simpa only [rotate_zb, rotate_sq] using h (rotate v)

/-- The second tilted measurement is (Z − X)/√2. -/
theorem minus_apply (v : Output E) : minus v = s • (zb v - xb v) := by
  have h (u : Output E) : rotate (xb u) = s • (zb (rotate u) - xb (rotate u)) := by
    apply output_ext <;>
      simp only [zb_apply, xb_apply, rotate_apply, PiLp.smul_apply, PiLp.sub_apply,
        quad00, quad01, quad10, quad11, smul_neg, smul_add, smul_sub, smul_smul, sc, sd] <;>
      module
  simpa only [rotate_xb, rotate_sq] using h (rotate v)

/-- The normalised sum of the two tilts gives Bob’s Z. -/
lemma recover_zb (v : Output E) : s • (plus v + minus v) = zb v := by
  rw [plus_apply, minus_apply, ← smul_add, smul_smul, s_sq]
  module

/-- The normalised difference of the two tilts gives Bob’s X. -/
lemma recover_xb (v : Output E) : s • (plus v - minus v) = xb v := by
  rw [plus_apply, minus_apply, ← smul_sub, smul_smul, s_sq]
  module

private lemma plus_sq (v : Output E) : plus (plus v) = v := by
  change rotate (zb (rotate (rotate (zb (rotate v))))) = _
  have h (w : Output E) : zb (zb w) = w := by apply output_ext <;> simp [zb_apply]
  rw [rotate_sq, h, rotate_sq]

private lemma minus_sq (v : Output E) : minus (minus v) = v := by
  change rotate (xb (rotate (rotate (xb (rotate v))))) = _
  have h (w : Output E) : xb (xb w) = w := by apply output_ext <;> rfl
  rw [rotate_sq, h, rotate_sq]

/-- Standard qubit CHSH experiment, acting trivially on the auxiliary space. -/
def ideal : Test (Output E) where
  a := ⟨za, xa, fun _ => by apply output_ext <;> simp [za_apply],
    fun _ => by apply output_ext <;> rfl⟩
  b := ⟨plus, minus, plus_sq, minus_sq⟩
  ff v := by rw [plus_apply, plus_apply, map_real, map_add]; rfl
  fs v := by rw [minus_apply, minus_apply, map_real, map_sub]; rfl
  sf v := by rw [plus_apply, plus_apply, map_real, map_add]; rfl
  ss v := by rw [minus_apply, minus_apply, map_real, map_sub]; rfl

/-- A Bell pair tensor the auxiliary vector. -/
def target : E →ₗᵢ[ℂ] Output E where
  toFun u := quad (s • u) 0 0 (s • u)
  map_add' u v := by apply output_ext <;> simp
  map_smul' z u := by apply output_ext <;> simp [smul_comm z s]
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [output_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      show s^2 = 1 / 2 by rw [sq, s_sq]]
    ring

/-- The target has equal diagonal amplitudes and zero off the diagonal. -/
lemma target_apply (u : E) : target u = quad (s • u) 0 0 (s • u) := rfl

/-- With an arbitrary unit auxiliary vector the ideal experiment saturates CHSH. -/
theorem ideal_score {u : E} (hu : ‖u‖ = 1) : ideal.score (target u) = 2 * √2 := by
  have hz : za (target u) = zb (target u) := by
    apply output_ext <;> simp [za_apply, zb_apply, target_apply]
  have hx : xa (target u) = xb (target u) := by
    apply output_ext <;> simp [xa_apply, xb_apply, target_apply]
  have h := ideal.alignment (target u)
  change ‖za (target u) - s • (plus (target u) + minus (target u))‖ ^ 2 +
    ‖xa (target u) - s • (plus (target u) - minus (target u))‖ ^ 2 = _ at h
  rw [recover_zb, recover_xb, hz, hx, sub_self, sub_self, LinearIsometry.norm_map, hu] at h
  have hs : 0 < √2 := by positivity
  have hh : 0 = √2 * (2 * √2 - ideal.score (target u)) := by simpa using h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left hs.ne')).symm

/-- Four complex amplitudes alone suffice to realise the hypotheses. -/
theorem example_score :
    ‖target (1 : ℂ)‖ = 1 ∧ ideal.score (target (1 : ℂ)) = 2 * √2 :=
  ⟨by simp, ideal_score (by simp)⟩

/-- The amplitude along the Bell state. -/
def auxiliary (v : Output E) : E := s • (v (0, 0) + v (1, 1))

private lemma target_distance (v : Output E) (u : E) :
    ‖v - target u‖ ^ 2 = ‖v‖ ^ 2 - ‖auxiliary v‖ ^ 2 + ‖auxiliary v - u‖ ^ 2 := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  rw [output_sq, output_sq v]
  simp only [target_apply, PiLp.sub_apply, quad00, quad01, quad10, quad11, sub_zero,
    norm_sub_sq_real, auxiliary, real_inner_smul_right, real_inner_smul_left, inner_add_left,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, show s ^ 2 = 1 / 2 by rw [sq, s_sq]]
  ring

/-- The sum of the two squared discrepancies controls the squared distance
to the Bell subspace. The extra term is due to the antisymmetric state. -/
theorem stabiliser_gap (v : Output E) :
    ‖za v - zb v‖ ^ 2 + ‖xa v - xb v‖ ^ 2 =
      4 * (‖v‖ ^ 2 - ‖auxiliary v‖ ^ 2) + 2 * ‖v (0, 1) - v (1, 0)‖ ^ 2 := by
  have h₁ (w : E) : ‖w - -w‖ ^ 2 = 4 * ‖w‖ ^ 2 := by
    rw [show w - -w = (2 : ℝ) • w by module, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    norm_num
  have h₂ (w : E) : ‖-w - w‖ ^ 2 = 4 * ‖w‖ ^ 2 := by rw [norm_sub_rev, h₁]
  rw [output_sq, output_sq (xa v - xb v), output_sq v]
  simp only [za_apply, xa_apply, zb_apply, xb_apply, PiLp.sub_apply, quad00, quad01, quad10,
    quad11, sub_self, norm_zero, h₁, h₂, auxiliary, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, show s ^ 2 = 1 / 2 by rw [sq, s_sq]]
  rw [norm_sub_rev (v (1, 0)), norm_sub_rev (v (1, 1))]
  linear_combination 2 * parallelogram_law_with_norm ℂ (v (0, 0)) (v (1, 1))

private lemma unit_direction (u w : E) (hu : ‖u‖ = 1) :
    ∃ e : E, ‖e‖ = 1 ∧ w = ‖w‖ • e := by
  by_cases h : w = 0
  · exact ⟨u, hu, by simp [h]⟩
  have hn := norm_ne_zero_iff.mpr h
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ hn]
  · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- Extract a *unit* auxiliary vector even if the Bell projection vanishes.
A given unit vector supplies a direction in that degenerate case. -/
theorem near_target {u : E} (hu : ‖u‖ = 1) {v : Output E} (hv : ‖v‖ = 1) :
    ∃ e : E, ‖e‖ = 1 ∧ 2 * ‖v - target e‖ ^ 2 ≤
      ‖za v - zb v‖ ^ 2 + ‖xa v - xb v‖ ^ 2 := by
  obtain ⟨e, he, hw⟩ := unit_direction u (auxiliary v) hu
  have h : ‖auxiliary v‖ ≤ 1 := by
    have h₀ := target_distance v (auxiliary v)
    rw [hv, sub_self, norm_zero] at h₀
    nlinarith only [h₀, sq_nonneg ‖v - target (auxiliary v)‖, sq_nonneg (‖auxiliary v‖ - 1)]
  have hh : ‖auxiliary v - e‖ ^ 2 = (‖auxiliary v‖ - 1) ^ 2 := by
    rw [show auxiliary v - e = (‖auxiliary v‖ - 1) • e by
      rw [sub_smul, one_smul, ← hw], norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  refine ⟨e, he, ?_⟩
  rw [stabiliser_gap, target_distance, hv, hh]
  nlinarith only [mul_nonneg (norm_nonneg (auxiliary v)) (sub_nonneg.mpr h),
    sq_nonneg ‖v (0, 1) - v (1, 0)‖]

end
end PhyslibQuantumMechanics.CHSH.Rigidity
