/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.RigiditySwap

/-!
# CHSH self-testing with quantitative state and observable bounds

Let a unit vector give signed CHSH score at least `2√2 − ε`. With
`δ = √(√2 ε)`, one fixed local isometry sends the state to within `3δ` of
a Bell pair tensor a unit auxiliary vector. With the same isometry and
auxiliary vector, applying either measured observable, or a product of one
per arm, gives error at most `6δ` from the corresponding ideal vectors.
The two errors vanish at saturation.

The assumptions are commuting binary projective measurements on a complex
inner product space. Locality here means that each station appends a qubit
using its own operators, with commuting branches. No dimension bound or
tensor decomposition of the original space is required. The conclusions
concern actions on the tested state. They place no operator norm constraint
on a subspace outside its support. Experimental data still require a
statistical lower bound on the population score.
-/

namespace PhyslibQuantumMechanics.CHSH.Rigidity

noncomputable section
open Real
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The two measurements indexed by `false` and `true`, with `none` for the identity. -/
def Arm.op (A : Arm E) : Option Bool → E →ₗᵢ[ℂ] E
  | none => LinearIsometry.id
  | some false => A.first
  | some true => A.second

namespace Test

omit [InnerProductSpace ℂ E] in
private lemma add_bound (u v : E) :
    ‖u + v‖ ^ 2 ≤ 4 * ‖u‖ ^ 2 + 4 / 3 * ‖v‖ ^ 2 := by
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2,
    sq_nonneg (3 * ‖u‖ - ‖v‖)]

private lemma residual_bound (z x a b : E) :
    ‖z + s • b‖ ^ 2 + ‖x - a - s • b‖ ^ 2 ≤
      4 * (‖z‖ ^ 2 + ‖x‖ ^ 2) + 8 / 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h := add_bound x (-(a + s • b))
  rw [← sub_eq_add_neg, ← sub_sub, norm_neg] at h
  have k := add_bound z (s • b)
  have bnd : ‖a + s • b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖s • b‖ ^ 2) := by
    linarith only [parallelogram_law_with_norm ℂ a (s • b), sq_nonneg ‖a - s • b‖]
  have eq : ‖s • b‖ ^ 2 = ‖b‖ ^ 2 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sq s, s_sq]
    ring
  linarith only [h, k, bnd, eq, sq_nonneg ‖b‖]

variable (D : Test E)

/-- Alignment of the output qubits in the two Pauli bases. -/
theorem stabiliser_bound (u : E) :
    ‖za (D.extract u) - zb (D.extract u)‖ ^ 2 +
    ‖xa (D.extract u) - xb (D.extract u)‖ ^ 2 ≤
      44 / 3 * (√2 * (2 * √2 * ‖u‖ ^ 2 - D.score u)) := by
  let z := D.extract (D.a.first u - s • (D.b.first u + D.b.second u))
  let x := D.extract (D.a.second u - s • (D.b.first u - D.b.second u))
  let a := D.extract (D.a.second u) - xa (D.extract u)
  let b := D.extract (D.b.second u) - minus (D.extract u)
  have hz : za (D.extract u) - zb (D.extract u) = z + s • b := by
    unfold z b
    rw [map_sub, map_real, map_add, extract_first_a, extract_first_b, ← recover_zb (D.extract u)]
    module
  have hx : xa (D.extract u) - xb (D.extract u) = x - a - s • b := by
    unfold x a b
    rw [map_sub, map_real, map_sub, extract_first_b, ← recover_xb (D.extract u)]
    module
  rw [hz, hx]
  refine (residual_bound z x a b).trans ?_
  unfold z x a b
  rw [LinearIsometry.norm_map, LinearIsometry.norm_map, D.alignment, extract_second_a,
    extract_second_b]
  linarith only [D.anti_bound u]

/-- Apply at most one observable at each station. -/
def act (i j : Option Bool) : E →ₗᵢ[ℂ] E := (D.a.op i).comp (D.b.op j)

private lemma left_error (i : Option Bool) (u : E) :
    ‖D.extract (D.a.op i u) - ideal.a.op i (D.extract u)‖ ^ 2 ≤ ‖D.a.anti u‖ ^ 2 / 2 := by
  rcases i with _ | (_ | _)
  · change ‖D.extract u - D.extract u‖ ^ 2 ≤ _
    rw [sub_self, norm_zero]
    norm_num
    positivity
  · change ‖D.extract (D.a.first u) - za (D.extract u)‖ ^ 2 ≤ _
    rw [D.extract_first_a, sub_self, norm_zero]
    norm_num
    positivity
  · exact (D.extract_second_a u).le

private lemma right_error (j : Option Bool) (u : E) :
    ‖D.extract (D.b.op j u) - ideal.b.op j (D.extract u)‖ ^ 2 ≤ ‖D.b.anti u‖ ^ 2 / 2 := by
  rcases j with _ | (_ | _)
  · change ‖D.extract u - D.extract u‖ ^ 2 ≤ _
    rw [sub_self, norm_zero]
    norm_num
    positivity
  · change ‖D.extract (D.b.first u) - plus (D.extract u)‖ ^ 2 ≤ _
    rw [D.extract_first_b, sub_self, norm_zero]
    norm_num
    positivity
  · exact (D.extract_second_b u).le

private lemma anti_remote (j : Option Bool) (u : E) :
    D.a.anti (D.b.op j u) = D.b.op j (D.a.anti u) := by
  rcases j with _ | (_ | _)
  · rfl
  · simp only [Arm.op, Arm.anti, map_add, D.ff, D.sf]
  · simp only [Arm.op, Arm.anti, map_add, D.fs, D.ss]

/-- Error from moving either or both local operations across the extraction. -/
theorem act_bound (i j : Option Bool) (u : E) :
    ‖D.extract (D.act i j u) - ideal.act i j (D.extract u)‖ ^ 2 ≤
      8 * (√2 * (2 * √2 * ‖u‖ ^ 2 - D.score u)) := by
  have ha := D.left_error i (D.b.op j u)
  rw [D.anti_remote, LinearIsometry.norm_map] at ha
  have h := norm_sub_le_norm_sub_add_norm_sub (D.extract (D.a.op i (D.b.op j u)))
    (ideal.a.op i (D.extract (D.b.op j u))) (ideal.a.op i (ideal.b.op j (D.extract u)))
  rw [← (ideal.a.op i).map_sub, LinearIsometry.norm_map] at h
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) h 2) ?_
  refine le_trans ?_ (D.anti_bound u)
  nlinarith only [ha, D.right_error j u, sq_nonneg
    (‖D.extract (D.a.op i (D.b.op j u)) - ideal.a.op i (D.extract (D.b.op j u))‖ -
      ‖D.extract (D.b.op j u) - ideal.b.op j (D.extract u)‖)]

/-- **Robust CHSH self-test.** A single local isometry and unit auxiliary
vector work for the input, the four observable actions and all four
two-station products. The bounds are in vector norm. -/
theorem selfTest {u : E} (hu : ‖u‖ = 1) {ε : ℝ} (h : 2 * √2 - ε ≤ D.score u) :
    ∃ e : E, ‖e‖ = 1 ∧ ‖D.extract u - target e‖ ≤ 3 * √(√2 * ε) ∧
      ∀ i j, ‖D.extract (D.act i j u) - ideal.act i j (target e)‖ ≤ 6 * √(√2 * ε) := by
  have hδ : √2 * (2 * √2 * ‖u‖ ^ 2 - D.score u) ≤ (√(√2 * ε)) ^ 2 := by
    rw [Real.sq_sqrt', hu, one_pow, mul_one]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [h]) (sqrt_nonneg _))
      (le_max_left _ _)
  obtain ⟨e, he, hp⟩ := near_target hu ((D.extract.norm_map u).trans hu)
  have hs : ‖D.extract u - target e‖ ≤ 3 * √(√2 * ε) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    linarith only [hp, D.stabiliser_bound u, hδ, sq_nonneg (√(√2 * ε))]
  refine ⟨e, he, hs, fun i j => ?_⟩
  have ha : ‖D.extract (D.act i j u) - ideal.act i j (D.extract u)‖ ≤ 3 * √(√2 * ε) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    linarith only [D.act_bound i j u, hδ, sq_nonneg (√(√2 * ε))]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ideal.act i j (D.extract u)) _).trans ?_
  rw [← (ideal.act i j).map_sub, LinearIsometry.norm_map]
  linarith only [ha, hs]

/-- **Exact rigidity.** At the positive Tsirelson bound the extracted state
is a Bell pair up to a unit auxiliary vector. The same equality holds
after applying any of the nine choices of local operations. -/
theorem exact_selfTest {u : E} (hu : ‖u‖ = 1) (h : D.score u = 2 * √2) :
    ∃ e : E, ‖e‖ = 1 ∧ D.extract u = target e ∧
      ∀ i j, D.extract (D.act i j u) = ideal.act i j (target e) := by
  simpa only [mul_zero, sqrt_zero, norm_le_zero_iff, sub_eq_zero] using
    D.selfTest hu (ε := 0) (by rw [h, sub_zero])



/-- Conversely, the isometric image of the state and its four products
determines the score. This direction works for any linear isometry. -/
theorem score_of_image {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (V : E →ₗᵢ[ℂ] Output F) {e : F} (he : ‖e‖ = 1) {u : E} (hu : V u = target e)
    (hh : ∀ i j, V (D.act (some i) (some j) u) = ideal.act (some i) (some j) (target e)) :
    D.score u = 2 * √2 := by
  have hc : V (D.C u) = ideal.C (target e) := by
    rw [C_apply, map_sub, map_add, map_add, C_apply]
    exact congrArg₂ (· - ·)
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) (hh false false) (hh false true)) (hh true false))
      (hh true true)
  rw [score, ← V.inner_map_map, hu, hc]
  exact ideal_score he

/-- Saturation is equivalent to matching the Bell state and local actions
under the explicit isometry, with the same auxiliary state in all nine cases. -/
theorem score_eq_iff {u : E} (hu : ‖u‖ = 1) :
    D.score u = 2 * √2 ↔ ∃ e : E, ‖e‖ = 1 ∧ D.extract u = target e ∧
      ∀ i j, D.extract (D.act i j u) = ideal.act i j (target e) := by
  refine ⟨D.exact_selfTest hu, ?_⟩
  rintro ⟨e, he, hs, hm⟩
  exact D.score_of_image D.extract he hs (fun i j => hm (some i) (some j))

private def reverse (A : E →ₗᵢ[ℂ] E) : E →ₗᵢ[ℂ] E where
  toLinearMap := -A.toLinearMap
  norm_map' u := by change ‖-A u‖ = ‖u‖; rw [norm_neg, A.norm_map]

/-- Swapping Alice’s binary outcome labels at both settings. -/
def relabel : Test E where
  a := ⟨reverse D.a.first, reverse D.a.second, fun u => by
    change -D.a.first (-D.a.first u) = _
    rw [map_neg, neg_neg, D.a.first_sq], fun u => by
    change -D.a.second (-D.a.second u) = _
    rw [map_neg, neg_neg, D.a.second_sq]⟩
  b := D.b
  ff u := by change -D.a.first (D.b.first u) = D.b.first (-D.a.first u); rw [map_neg, D.ff]
  fs u := by change -D.a.first (D.b.second u) = D.b.second (-D.a.first u); rw [map_neg, D.fs]
  sf u := by change -D.a.second (D.b.first u) = D.b.first (-D.a.second u); rw [map_neg, D.sf]
  ss u := by change -D.a.second (D.b.second u) = D.b.second (-D.a.second u); rw [map_neg, D.ss]

/-- A large negative score becomes a large positive score by a local relabelling.
Consequently the same self-test applies to the other extremum. -/
theorem relabel_score (u : E) : D.relabel.score u = -D.score u := by
  have h : D.relabel.C u = -D.C u := by
    change -D.a.first (D.b.first u) + -D.a.first (D.b.second u) +
      -D.a.second (D.b.first u) - -D.a.second (D.b.second u) = _
    rw [C_apply]
    abel
  rw [score, score, h, inner_neg_right, Complex.neg_re]

end Test
end
end PhyslibQuantumMechanics.CHSH.Rigidity
