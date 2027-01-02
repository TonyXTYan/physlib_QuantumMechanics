/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.FullMotion
import PhyslibQuantumMechanics.Dynamics.WeakReturn

/-!
# After a collision, whatever isn't bound flies apart

## Overview

A strong force can hold particles together. This file shows that nothing else can happen: a state at
right angles to all bound states ends as a free motion, and began as one. The proof is Enss's. Wait
until the particles are far apart. Then split the state into a part that moves out and a part that
moves in. The force can hardly change the part that moves out, so it moves on freely. The part that
moves in would have been far out and moving in even earlier, where the state never was.

## Key results

* `HasOutgoing`, `HasOutgoing.existsUnique_tendsto` : if waves that only move out are dense, every
  free motion is the end of exactly one collision.
* `Band`, `IsSplit` : what the argument needs to know about the free motion and the force.
* `IsSplit.exists_tendsto` : **a state with no bound part flies apart freely.**
* `IsSplit.orthogonal_of_tendsto` : a state that flies apart has no bound part.
* `IsSplit.exists_scattering` : **every free motion before the collision ends as one free motion
  after it, and all of them are reached.** So nothing is captured.
* `IsSplit.exists_add` : every state is the sum of a bound part and one that flies apart.

## Hypotheses

A bounded force of any strength and a separable space. `IsSplit` asks that the free motion takes
every state away from every other one, that it can be split into parts that move in and out, and
that the force reaches only finitely far for a limited energy. `StrongForce` checks all this for a
potential that falls off at least like `1/r²`.
-/

namespace PhyslibQuantumMechanics.Dynamics

open Filter MeasureTheory Set Complex
open scoped InnerProductSpace Topology ComplexConjugate

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A bounded sequence of states whose overlap with every fixed state goes to zero. -/
structure IsFading (x : ℕ → H) : Prop where
  bounded : ∃ R, ∀ j, ‖x j‖ ≤ R
  fade : ∀ f, Tendsto (fun j => ⟪f, x j⟫_ℂ) atTop (𝓝 0)

/-- A map after which fading states are small. Compact maps do this. -/
def IsLocal (A : H → H) : Prop := ∀ x : ℕ → H, IsFading x → Tendsto (fun j => A (x j)) atTop (𝓝 0)

/-- A bounded map keeps a sequence fading. -/
lemma IsFading.map [CompleteSpace H] {x : ℕ → H} (h : IsFading x) (A : H →L[ℂ] H) :
    IsFading fun j => A (x j) where
  bounded := by
    obtain ⟨R, hR⟩ := h.bounded
    exact ⟨‖A‖ * R, fun j => (A.le_opNorm _).trans (by gcongr; exact hR j)⟩
  fade f := by
    refine (h.fade (ContinuousLinearMap.adjoint A f)).congr fun j => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]

namespace Collision

variable (C : Collision H)

/-- **Parts of a wave that move out and in**, for a limited band of energies. The force has a
limited
effect on the part `out` from now on, and on the part `inn` up to now. -/
structure Band where
  /-- the part that moves out -/
  out : H →L[ℂ] H
  /-- the part that moves in -/
  inn : H →L[ℂ] H
  /-- the part that moves out is a real quantity -/
  inner_out : ∀ x y, ⟪out x, y⟫_ℂ = ⟪x, out y⟫_ℂ
  /-- so is the part that moves in -/
  inner_inn : ∀ x y, ⟪inn x, y⟫_ℂ = ⟪x, inn y⟫_ℂ
  /-- a bound for the effect of the force after the time `t` -/
  k : ℝ → ℝ
  /-- it has a finite sum -/
  integrable : IntegrableOn k (Ioi 0)
  /-- the force on the part that moves out, later -/
  out_le : ∀ t, 0 < t → ∀ x, ‖C.force (C.free t (out x))‖ ≤ k t * ‖x‖
  /-- the force on the part that moves in, earlier -/
  inn_le : ∀ t, 0 < t → ∀ x, ‖C.force (C.free (-t) (inn x))‖ ≤ k t * ‖x‖
  /-- it reaches only finitely far -/
  out_local : ∀ t, 0 < t → IsLocal fun x => C.force (C.free t (out x))
  /-- in both directions of time -/
  inn_local : ∀ t, 0 < t → IsLocal fun x => C.force (C.free (-t) (inn x))
  /-- after a long time nothing moves in -/
  inn_leaves : ∀ x, Tendsto (fun t => inn (C.free t x)) atTop (𝓝 0)
  /-- a long time ago nothing moved out -/
  out_leaves : ∀ x, Tendsto (fun t => out (C.free (-t) x)) atTop (𝓝 0)

/-- **What the argument needs to know.** The free motion leaves every state behind. For a limited
energy the force reaches only finitely far. And all but the lowest and highest energies can be split
into a part that moves out and one that moves in. -/
structure IsSplit : Prop where
  /-- the free motion leaves every state behind -/
  leaves : ∀ x y, Tendsto (fun t => ⟪x, C.free t y⟫_ℂ) atTop (𝓝 0)
  /-- the force reaches only finitely far -/
  isLocal : ∀ δ : ℝ, δ ≠ 0 → IsLocal fun x => C.force (blur C.free δ x)
  /-- parts that move out and in -/
  exists_band : ∀ δ Δ : ℝ, δ ≠ 0 → Δ ≠ 0 → ∃ B : C.Band, ∀ x,
    ‖x - B.out x - B.inn x‖ ≤ 2 * ‖x - blur C.free δ x‖ + 2 * ‖blur C.free Δ x‖

variable {C}

lemma reverse_force (x : H) : C.reverse.force x = -C.force x := by
  simp [force, reverse]

/-- A band seen backwards in time. -/
def Band.reverse (B : C.Band) : C.reverse.Band where
  out := B.inn
  inn := B.out
  inner_out := B.inner_inn
  inner_inn := B.inner_out
  k := B.k
  integrable := B.integrable
  out_le t ht x := by rw [reverse_force, norm_neg]; exact B.inn_le t ht x
  inn_le t ht x := by
    rw [reverse_force, norm_neg]
    change ‖C.force (C.free (- -t) (B.out x))‖ ≤ _
    rw [neg_neg]; exact B.out_le t ht x
  out_local t ht x hx := by
    have := (B.inn_local t ht x hx).neg
    rw [neg_zero] at this
    exact this.congr fun j => (reverse_force _).symm
  inn_local t ht x hx := by
    have := (B.out_local t ht x hx).neg
    rw [neg_zero] at this
    refine this.congr fun j => ?_
    change _ = C.reverse.force (C.free (- -t) (B.out (x j)))
    rw [reverse_force, neg_neg]
  inn_leaves := B.out_leaves
  out_leaves x := by
    refine (B.inn_leaves x).congr fun t => ?_
    change _ = B.inn (C.free (- -t) x)
    rw [neg_neg]

lemma blur_reverse (δ : ℝ) (x : H) : blur C.reverse.free δ x = blur C.free (-δ) x := by
  simp only [blur, reverse, neg_mul]

lemma IsSplit.reverse (h : C.IsSplit) : C.reverse.IsSplit where
  leaves x y := by
    have h1 := (Complex.continuous_conj.tendsto _).comp (h.leaves y x)
    rw [map_zero] at h1
    refine h1.congr fun t => ?_
    change conj ⟪y, C.free t x⟫_ℂ = ⟪x, C.free (-t) y⟫_ℂ
    rw [inner_conj_symm, ← (C.free t).inner_map_map x, C.free_free_neg]
  isLocal δ hδ x hx := by
    have := (h.isLocal (-δ) (neg_ne_zero.2 hδ) x hx).neg
    rw [neg_zero] at this
    refine this.congr fun j => ?_
    change -C.force (blur C.free (-δ) (x j)) = C.reverse.force (blur C.reverse.free δ (x j))
    rw [reverse_force, blur_reverse]
  exists_band δ Δ hδ hΔ := by
    obtain ⟨B, hB⟩ := h.exists_band (-δ) (-Δ) (neg_ne_zero.2 hδ) (neg_ne_zero.2 hΔ)
    refine ⟨B.reverse, fun x => ?_⟩
    rw [blur_reverse, blur_reverse]
    refine le_trans (le_of_eq ?_) (hB x)
    change ‖x - B.inn x - B.out x‖ = _
    congr 1
    abel

/-! ### Free motions before and after -/

lemma norm_rate (t : ℝ) (x : H) : ‖C.rate t x‖ = ‖C.force (C.free t x)‖ := by
  rw [rate_apply, norm_smul, norm_neg, Complex.norm_I, one_mul, LinearIsometryEquiv.norm_map]

/-- The force has a limited effect on a wave that moves out. -/
lemma Band.integrable_strength (B : C.Band) (x : H) :
    IntegrableOn (C.strength (B.out x)) (Ioi 0) := by
  refine (B.integrable.mul_const ‖x‖).mono' (C.continuous_strength _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [strength, norm_norm, norm_rate]
  exact B.out_le t ht x

/-- The same when the wave is followed from an earlier time on. -/
lemma Band.integrable_strength_shift (B : C.Band) (x : H) {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (C.strength (C.free (-T) (B.out x))) (Ioi 0) := by
  have hc := C.continuous_strength (C.free (-T) (B.out x))
  have h1 : IntegrableOn (C.strength (C.free (-T) (B.out x))) (Ioi T) := by
    have h2 := B.integrable_strength x
    have h3 : IntegrableOn (fun t => C.strength (B.out x) (t - T)) (Ioi T) := by
      have h4 := ((measurePreserving_add_right (volume : Measure ℝ) (-T)).integrableOn_comp_preimage
        (measurableEmbedding_addRight (-T))).2 h2
      rw [preimage_add_const_Ioi, sub_neg_eq_add, zero_add] at h4
      exact h4
    refine h3.congr_fun (fun t _ => ?_) measurableSet_Ioi
    change ‖C.rate (t - T) (B.out x)‖ = ‖C.rate t (C.free (-T) (B.out x))‖
    rw [norm_rate, norm_rate, ← C.free_add, sub_eq_add_neg]
  rw [← Ioc_union_Ioi_eq_Ioi hT]
  exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union h1

/-- **Waves that only move out are dense**: the force has a limited effect on them from now on. -/
def HasOutgoing (C : Collision H) : Prop := Dense {z | IntegrableOn (C.strength z) (Ioi 0)}

section Waves

variable [CompleteSpace H]

omit [CompleteSpace H] in
/-- Nothing stands still in the free motion. -/
lemma IsSplit.eq_zero_of_fixed (h : C.IsSplit) {v : H} (hv : ∀ t, C.free t v = v) : v = 0 := by
  have h1 := h.leaves v v
  simp only [hv] at h1
  exact inner_self_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h1)

/-- **Waves that only move out from some time on are dense.** -/
lemma IsSplit.exists_out_near (h : C.IsSplit) (y : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ z, ‖y - z‖ < ε ∧ IntegrableOn (C.strength z) (Ioi 0) := by
  have h1 : Tendsto (fun δ => ‖y - blur C.free δ y‖) (𝓝[≠] 0) (𝓝 0) := by
    have := (tendsto_blur_zero C.continuous_free C.free_zero y).const_sub y
    rw [sub_self] at this
    simpa using (this.norm).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun Δ => ‖blur C.free Δ y‖) atTop (𝓝 0) := by
    simpa using (tendsto_blur_atTop C.continuous_free C.free_add (x := y) fun v hv => by
      rw [h.eq_zero_of_fixed hv, inner_zero_left]).norm
  obtain ⟨δ, h3, hδ⟩ := ((h1.eventually (gt_mem_nhds (show 0 < ε / 8 by positivity))).and
    self_mem_nhdsWithin).exists
  obtain ⟨Δ, h4, hΔ⟩ := ((h2.eventually (gt_mem_nhds (show 0 < ε / 8 by positivity))).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨B, hB⟩ := h.exists_band δ Δ hδ hΔ.ne'
  obtain ⟨T, h5, hT⟩ := (((B.inn_leaves y).norm.eventually
    (gt_mem_nhds (show ‖(0 : H)‖ < ε / 4 by rw [norm_zero]; positivity))).and
      (eventually_ge_atTop 0)).exists
  refine ⟨C.free (-T) (B.out (C.free T y)), ?_, B.integrable_strength_shift _ hT⟩
  have hcomm : ∀ η, blur C.free η (C.free T y) = C.free T (blur C.free η y) := fun η =>
    (blur_map C.continuous_free (U' := C.free)
      (C.free T).toContinuousLinearEquiv.toContinuousLinearMap (fun t x => by
        change C.free T (C.free t x) = C.free t (C.free T x)
        rw [← C.free_add, ← C.free_add, add_comm]) η y).symm
  have h6 := hB (C.free T y)
  rw [hcomm, hcomm, ← map_sub, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at h6
  have h7 : ‖y - C.free (-T) (B.out (C.free T y))‖ = ‖C.free T y - B.out (C.free T y)‖ := by
    rw [← (C.free T).norm_map, map_sub, C.free_free_neg]
  have h8 : C.free T y - B.out (C.free T y) =
      (C.free T y - B.out (C.free T y) - B.inn (C.free T y)) + B.inn (C.free T y) := by abel
  rw [h7, h8]
  exact (norm_add_le _ _).trans_lt (by linarith)

lemma IsSplit.hasOutgoing (h : C.IsSplit) : C.HasOutgoing := fun y => by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨z, h1, h2⟩ := h.exists_out_near y hε
  exact ⟨z, h2, by rwa [dist_eq_norm]⟩

omit [CompleteSpace H] in
/-- Two motions stay as far apart as the free motions in which they end. -/
lemma IsMotion.norm_sub_of_tendsto {χ η : ℝ → H} {a b : H} {l : Filter ℝ} [l.NeBot]
    (h1 : C.IsMotion χ) (h2 : C.IsMotion η) (h3 : Tendsto χ l (𝓝 a)) (h4 : Tendsto η l (𝓝 b))
    (t : ℝ) : ‖χ t - η t‖ = ‖a - b‖ := by
  refine tendsto_nhds_unique ?_ (h3.sub h4).norm
  simp only [h1.norm_sub_eq h2 _ t]
  exact tendsto_const_nhds

/-- **Every free motion is the end of exactly one collision**, for a force of any strength. -/
theorem HasOutgoing.existsUnique_tendsto (h : C.HasOutgoing) (φ : H) :
    ∃! χ, C.IsMotion χ ∧ Tendsto χ atTop (𝓝 φ) := by
  have h0 : ∀ n : ℕ, ∃ z, ‖φ - z‖ < 1 / ((n : ℝ) + 1) ∧ IntegrableOn (C.strength z) (Ioi 0) :=
    fun n => by
      obtain ⟨z, h1, h2⟩ := Metric.mem_closure_iff.1 (h φ) (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨z, by rwa [dist_eq_norm] at h2, h1⟩
  choose z hz hi using h0
  have hu : Tendsto z atTop (𝓝 φ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [norm_sub_rev]; exact (hz n).le
  choose χ hχ hlim _ using fun n => C.exists_motion_tendsto_of_strength (hi n)
  have hc : CauchySeq fun n => χ n 0 := by
    have := hu.cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [dist_eq_norm, (hχ _).norm_sub_of_tendsto (hχ _) (hlim _) (hlim _)] using this
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  have hx' := tendsto_iff_norm_sub_tendsto_zero.1 hx
  refine ⟨C.path x, ⟨C.path_isMotion x, ?_⟩, fun η hη => ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, h1, h2⟩ := ((hx'.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))).and
      ((tendsto_iff_norm_sub_tendsto_zero.1 hu).eventually
        (gt_mem_nhds (show 0 < ε / 3 by positivity)))).exists
    filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.1 (hlim n)).eventually
      (gt_mem_nhds (show 0 < ε / 3 by positivity))] with t h3
    have h4 := (hχ n).norm_sub_eq (C.path_isMotion x) t 0
    rw [C.path_zero] at h4
    rw [dist_eq_norm]
    have e : C.path x t - φ = -(χ n t - C.path x t) + (χ n t - z n) + (z n - φ) := by abel
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    have := norm_add_le (-(χ n t - C.path x t)) (χ n t - z n)
    rw [norm_neg] at this
    linarith
  · refine hη.1.unique (C.path_isMotion x) (s := 0) ?_
    have h1 : Tendsto (fun n => χ n 0) atTop (𝓝 (η 0)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [(hχ _).norm_sub_of_tendsto hη.1 (hlim _) hη.2]
      exact tendsto_iff_norm_sub_tendsto_zero.1 hu
    rw [C.path_zero]
    exact tendsto_nhds_unique h1 hx

/-- The state now of the collision that ends in the free motion `φ`. -/
def HasOutgoing.start (h : C.HasOutgoing) (φ : H) : H := (h.existsUnique_tendsto φ).choose 0

lemma HasOutgoing.tendsto_start (h : C.HasOutgoing) (φ : H) :
    Tendsto (C.path (h.start φ)) atTop (𝓝 φ) := by
  have h1 := (h.existsUnique_tendsto φ).choose_spec.1
  have h2 := h1.1.eq_path
  rw [HasOutgoing.start, ← h2]
  exact h1.2

lemma HasOutgoing.start_eq (h : C.HasOutgoing) {x φ : H} (hx : Tendsto (C.path x) atTop (𝓝 φ)) :
    h.start φ = x := by
  have h1 := (h.existsUnique_tendsto φ).unique ⟨C.path_isMotion x, hx⟩
    ⟨C.path_isMotion (h.start φ), h.tendsto_start φ⟩
  have h2 := congrFun h1 0
  rw [C.path_zero, C.path_zero] at h2
  exact h2.symm

/-- The start of a collision for each free motion at its end, as a map. It keeps all overlaps. -/
def HasOutgoing.starts (h : C.HasOutgoing) : H →ₗᵢ[ℂ] H where
  toFun := h.start
  map_add' a b := h.start_eq (((h.tendsto_start a).add (h.tendsto_start b)).congr fun t =>
    (C.path_add _ _ t).symm)
  map_smul' c a := h.start_eq (((h.tendsto_start a).const_smul c).congr fun t =>
    (C.path_smul c _ t).symm)
  norm_map' a := by
    refine tendsto_nhds_unique ?_ (h.tendsto_start a).norm
    simp only [(C.path_isMotion _).norm_eq _ 0, C.path_zero]
    exact tendsto_const_nhds

lemma HasOutgoing.starts_apply (h : C.HasOutgoing) (φ : H) : h.starts φ = h.start φ := rfl

/-- The end of a collision that starts later. -/
lemma tendsto_path_evolve {x φ : H} (h : Tendsto (C.path x) atTop (𝓝 φ)) (s : ℝ) :
    Tendsto (C.path (C.evolve s x)) atTop (𝓝 (C.free s φ)) := by
  have h1 := ((C.free s).continuous.tendsto φ).comp
    (h.comp (tendsto_atTop_add_const_right atTop s tendsto_id))
  exact h1.congr fun t => (C.path_evolve x t s).symm

lemma HasOutgoing.evolve_start (h : C.HasOutgoing) (s : ℝ) (φ : H) :
    C.evolve s (h.start φ) = h.start (C.free s φ) :=
  (h.start_eq (tendsto_path_evolve (h.tendsto_start φ) s)).symm

/-! ### Bound states stay behind -/

/-- **A state that flies apart has no bound part.** -/
theorem IsSplit.orthogonal_of_tendsto (h : C.IsSplit) {x φ : H}
    (hx : Tendsto (C.path x) atTop (𝓝 φ)) {v : H} (hv : C.IsBound v) : ⟪v, x⟫_ℂ = 0 := by
  obtain ⟨E, hE⟩ := hv
  have h1 : ∀ t, ‖⟪v, x⟫_ℂ‖ = ‖⟪v, C.evolve t x⟫_ℂ‖ := fun t => by
    rw [← (C.evolve t).inner_map_map, hE, inner_smul_left, norm_mul, RCLike.norm_conj,
      ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h2 : Tendsto (fun t => ⟪v, C.evolve t x⟫_ℂ) atTop (𝓝 0) := by
    have h3 : Tendsto (fun t => ‖v‖ * ‖C.path x t - φ‖ + ‖⟪v, C.free t φ⟫_ℂ‖) atTop (𝓝 0) := by
      have a := (tendsto_iff_norm_sub_tendsto_zero.1 hx).const_mul ‖v‖
      have b := (h.leaves v φ).norm
      rw [mul_zero] at a
      rw [norm_zero] at b
      simpa using a.add b
    refine squeeze_zero_norm (fun t => ?_) h3
    have e : C.evolve t x = C.free t (C.path x t - φ) + C.free t φ := by
      rw [map_sub, sub_add_cancel, C.evolve_apply]
    rw [e, inner_add_right]
    refine (norm_add_le _ _).trans ?_
    gcongr
    refine (norm_inner_le_norm _ _).trans_eq ?_
    rw [LinearIsometryEquiv.norm_map]
  have h4 := h2.norm
  rw [norm_zero] at h4
  refine norm_eq_zero.1 (tendsto_nhds_unique ?_ h4)
  simp only [← h1]
  exact tendsto_const_nhds

/-! ### Enss's argument -/

omit [CompleteSpace H] in
/-- The force does less and less to the part of a fading wave that moves out. -/
lemma Band.tendsto_strength (B : C.Band) {x : ℕ → H} (hx : IsFading x) :
    Tendsto (fun j => ∫ t in Ioi (0 : ℝ), C.strength (B.out (x j)) t) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hx.bounded
  have h1 := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun j t => C.strength (B.out (x j)) t) (f := fun _ => 0) (fun t => |B.k t| * R)
    (fun j => (C.continuous_strength _).aestronglyMeasurable) (B.integrable.abs.mul_const R)
    (fun j => by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [strength, norm_norm, norm_rate]
      refine (B.out_le t ht _).trans ?_
      gcongr
      · exact le_abs_self _
      · exact hR j) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h2 := (B.out_local t ht x hx).norm
      rw [norm_zero] at h2
      exact h2.congr fun j => (norm_rate t _).symm)
  simpa using h1

/-- The part of a fading wave that moves out is almost the start of a collision. -/
lemma IsSplit.tendsto_start_sub (h : C.IsSplit) (B : C.Band) {x : ℕ → H} (hx : IsFading x) :
    Tendsto (fun j => h.hasOutgoing.start (B.out (x j)) - B.out (x j)) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hx.bounded
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  have h1 : Tendsto (fun j => √(2 * (‖B.out‖ * R) * ∫ t in Ioi (0 : ℝ), C.strength (B.out (x j)) t))
      atTop (𝓝 0) := by
    have := ((B.tendsto_strength hx).const_mul (2 * (‖B.out‖ * R))).sqrt
    rwa [mul_zero, Real.sqrt_zero] at this
  refine squeeze_zero_norm (fun j => ?_) h1
  obtain ⟨χ, h2, h3, h4⟩ := C.exists_motion_tendsto_of_strength (B.integrable_strength (x j))
  have h5 : h.hasOutgoing.start (B.out (x j)) = χ 0 := by
    refine h.hasOutgoing.start_eq ?_
    rwa [← h2.eq_path]
  rw [h5]
  refine Real.le_sqrt_of_sq_le (h4.trans ?_)
  have h6 : 0 ≤ ∫ t in Ioi (0 : ℝ), C.strength (B.out (x j)) t :=
    integral_nonneg fun _ => norm_nonneg _
  gcongr
  exact (B.out.le_opNorm _).trans (by gcongr; exact hR j)

lemma path_reverse (x : H) (t : ℝ) : C.reverse.path x t = C.path x (-t) := by
  have h := ((C.path_isMotion x).reverse).eq_path
  simp only [neg_zero, C.path_zero] at h
  exact (congrFun h t).symm

lemma evolve_reverse (x : H) (t : ℝ) : C.reverse.evolve t x = C.evolve (-t) x := by
  rw [evolve_apply, path_reverse, evolve_apply]
  rfl

lemma isBound_reverse {v : H} (h : C.reverse.IsBound v) : C.IsBound v := by
  obtain ⟨E, hE⟩ := h
  refine ⟨-E, fun t => ?_⟩
  have h1 := hE (-t)
  rw [evolve_reverse, neg_neg] at h1
  rw [h1]
  congr 3
  push_cast
  ring

/-- **A state with no bound part that never ends as a free motion is zero.** -/
theorem IsSplit.eq_zero [TopologicalSpace.SeparableSpace H] (h : C.IsSplit) {ψ : H}
    (hb : ∀ v, C.IsBound v → ⟪v, ψ⟫_ℂ = 0) (ho : ∀ φ, ⟪h.hasOutgoing.start φ, ψ⟫_ℂ = 0) :
    ψ = 0 := by
  -- later and later times at which the state overlaps with nothing
  obtain ⟨n, hn, hw⟩ := WeakReturn.exists_weakly_null (C.evolve 1)
    (fun v c hv => C.orthogonal_step hb hv)
  simp only [evolve_iterate, mul_one] at hw
  set x : ℕ → H := fun j => C.evolve (n j) ψ with hx
  have hnx : ∀ j, ‖x j‖ = ‖ψ‖ := fun j => (C.evolve _).norm_map ψ
  have hf : IsFading x := ⟨⟨‖ψ‖, fun j => (hnx j).le⟩, hw⟩
  -- the mean of the free motion is close to that of the full motion
  have hdiff : ∀ δ : ℝ, δ ≠ 0 →
      Tendsto (fun j => ‖blur C.evolve δ (x j) - blur C.free δ (x j)‖) atTop (𝓝 0) := fun δ hδ => by
    have h1 := ((h.isLocal δ hδ x hf).norm).const_mul |δ|
    rw [norm_zero, mul_zero] at h1
    exact squeeze_zero (fun _ => norm_nonneg _) (fun j => C.norm_blur_sub_le hδ (x j)) h1
  have hcomm : ∀ δ j, blur C.evolve δ (x j) = C.evolve (n j) (blur C.evolve δ ψ) := fun δ j =>
    (blur_map C.continuous_evolve (U' := C.evolve)
      (C.evolve (n j)).toContinuousLinearEquiv.toContinuousLinearMap (fun t x => by
        change C.evolve (n j) (C.evolve t x) = C.evolve t (C.evolve (n j) x)
        rw [← C.evolve_add, ← C.evolve_add, add_comm]) δ ψ).symm
  by_contra hψ
  have hψ0 : 0 < ‖ψ‖ := norm_pos_iff.2 hψ
  set ε := ‖ψ‖ / 16
  have hε : 0 < ε := by positivity
  -- energies that are neither too high nor too low
  have h1 : Tendsto (fun δ => ‖ψ - blur C.evolve δ ψ‖) (𝓝[≠] 0) (𝓝 0) := by
    have := (tendsto_blur_zero C.continuous_evolve C.evolve_zero ψ).const_sub ψ
    rw [sub_self] at this
    simpa using (this.norm).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun Δ => ‖blur C.evolve Δ ψ‖) atTop (𝓝 0) := by
    simpa using (tendsto_blur_atTop C.continuous_evolve C.evolve_add (x := ψ) fun v hv =>
      hb v ⟨0, fun t => by simp [hv t]⟩).norm
  obtain ⟨δ, h3, hδ⟩ := ((h1.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
  obtain ⟨Δ, h4, hΔ⟩ := ((h2.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 0)).exists
  obtain ⟨B, hB⟩ := h.exists_band δ Δ hδ hΔ.ne'
  have hrest : ∀ᶠ j in atTop, ‖x j - B.out (x j) - B.inn (x j)‖ ≤ 8 * ε := by
    filter_upwards [(hdiff δ hδ).eventually (gt_mem_nhds hε),
      (hdiff Δ hΔ.ne').eventually (gt_mem_nhds hε)] with j h5 h6
    refine (hB (x j)).trans ?_
    have h7 : ‖x j - blur C.free δ (x j)‖ ≤ 2 * ε := by
      have e : x j - blur C.free δ (x j) = C.evolve (n j) (ψ - blur C.evolve δ ψ) +
          (blur C.evolve δ (x j) - blur C.free δ (x j)) := by rw [map_sub, hcomm]; abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      linarith
    have h8 : ‖blur C.free Δ (x j)‖ ≤ 2 * ε := by
      have e : blur C.free Δ (x j) = C.evolve (n j) (blur C.evolve Δ ψ) -
          (blur C.evolve Δ (x j) - blur C.free Δ (x j)) := by rw [hcomm]; abel
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      linarith
    linarith
  -- the part that moves out would end as a free motion
  have hout : Tendsto (fun j => ⟪B.out (x j), x j⟫_ℂ) atTop (𝓝 0) := by
    have h5 := (h.tendsto_start_sub B hf).norm.mul_const ‖ψ‖
    rw [norm_zero, zero_mul] at h5
    refine squeeze_zero_norm (fun j => ?_) h5
    have h6 : ⟪h.hasOutgoing.start (B.out (x j)), x j⟫_ℂ = 0 := by
      have h7 := ho (C.free (-(n j : ℝ)) (B.out (x j)))
      rw [← h.hasOutgoing.evolve_start, ← (C.evolve (n j)).inner_map_map, ← C.evolve_add,
          add_neg_cancel,
        C.evolve_zero] at h7
      exact h7
    have e : ⟪B.out (x j), x j⟫_ℂ = -⟪h.hasOutgoing.start (B.out (x j)) - B.out (x j), x j⟫_ℂ := by
      rw [inner_sub_left, h6, zero_sub, neg_neg]
    rw [e, norm_neg, ← hnx j]
    exact norm_inner_le_norm _ _
  -- the part that moves in would have been far out before
  have hinn : Tendsto (fun j => ⟪B.inn (x j), x j⟫_ℂ) atTop (𝓝 0) := by
    have h5 := (h.reverse.tendsto_start_sub B.reverse hf).norm.mul_const ‖ψ‖
    rw [norm_zero, zero_mul] at h5
    set z := ContinuousLinearMap.adjoint h.reverse.hasOutgoing.starts.toContinuousLinearMap ψ
    have h6 : Tendsto (fun j => ‖ψ‖ * ‖B.inn (C.free (n j) z)‖) atTop (𝓝 0) := by
      have := ((B.inn_leaves z).comp (tendsto_natCast_atTop_atTop.comp hn)).norm.const_mul ‖ψ‖
      simpa [Function.comp_def] using this
    have h7 := h5.add h6
    rw [add_zero] at h7
    refine squeeze_zero_norm (fun j => ?_) h7
    have h8 : ⟪h.reverse.hasOutgoing.start (B.inn (x j)), x j⟫_ℂ =
        ⟪x j, B.inn (C.free (n j) z)⟫_ℂ := by
      have h9 := h.reverse.hasOutgoing.evolve_start (n j) (B.inn (x j))
      rw [evolve_reverse] at h9
      have h10 : ⟪h.reverse.hasOutgoing.start (B.inn (x j)), x j⟫_ℂ =
          ⟪h.reverse.hasOutgoing.start (C.free (-(n j : ℝ)) (B.inn (x j))), ψ⟫_ℂ := by
        rw [← (C.evolve (-(n j : ℝ))).inner_map_map, h9, hx]
        simp only []
        rw [← C.evolve_add, neg_add_cancel, C.evolve_zero]
        rfl
      have h11 : ⟪h.reverse.hasOutgoing.start (C.free (-(n j : ℝ)) (B.inn (x j))), ψ⟫_ℂ =
          ⟪C.free (-(n j : ℝ)) (B.inn (x j)), z⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right h.reverse.hasOutgoing.starts.toContinuousLinearMap
        _ ψ).symm
      rw [h10, h11, ← (C.free (n j)).inner_map_map, C.free_free_neg, B.inner_inn]
    have e : ⟪B.inn (x j), x j⟫_ℂ =
        -⟪h.reverse.hasOutgoing.start (B.inn (x j)) - B.inn (x j), x j⟫_ℂ +
        ⟪h.reverse.hasOutgoing.start (B.inn (x j)), x j⟫_ℂ := by rw [inner_sub_left]; ring
    rw [e, h8]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    gcongr
    · rw [← hnx j]; exact norm_inner_le_norm _ _
    · rw [← hnx j]; exact norm_inner_le_norm _ _
  have hsum := (hout.add hinn).norm
  rw [add_zero, norm_zero] at hsum
  obtain ⟨j, h5, h6⟩ := (hrest.and (hsum.eventually (gt_mem_nhds
    (show 0 < ‖ψ‖ * ‖ψ‖ / 4 by positivity)))).exists
  have h7 : ⟪x j, x j⟫_ℂ = ⟪x j - B.out (x j) - B.inn (x j), x j⟫_ℂ +
      (⟪B.out (x j), x j⟫_ℂ + ⟪B.inn (x j), x j⟫_ℂ) := by
    rw [inner_sub_left, inner_sub_left]; ring
  have h8 : ‖ψ‖ * ‖ψ‖ = ‖⟪x j, x j⟫_ℂ‖ := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, hnx, sq]
  have h9 : ‖⟪x j - B.out (x j) - B.inn (x j), x j⟫_ℂ‖ ≤ 8 * ε * ‖ψ‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hnx]
    gcongr
  have h10 : ‖ψ‖ * ‖ψ‖ ≤ 8 * ε * ‖ψ‖ + ‖ψ‖ * ‖ψ‖ / 4 := by
    have h12 := norm_add_le ⟪x j - B.out (x j) - B.inn (x j), x j⟫_ℂ
      (⟪B.out (x j), x j⟫_ℂ + ⟪B.inn (x j), x j⟫_ℂ)
    rw [← h7, ← h8] at h12
    exact h12.trans (add_le_add h9 h6.le)
  have h11 : 8 * ε * ‖ψ‖ = ‖ψ‖ * ‖ψ‖ / 2 := by simp only [ε]; ring
  rw [h11] at h10
  nlinarith

/-! ### What becomes of each state -/

variable [TopologicalSpace.SeparableSpace H]

/-- **A state with no bound part flies apart freely**, for a force of any strength. -/
theorem IsSplit.exists_tendsto (h : C.IsSplit) {x : H}
    (hb : ∀ v, C.IsBound v → ⟪v, x⟫_ℂ = 0) : ∃ φ, Tendsto (C.path x) atTop (𝓝 φ) := by
  let R : Submodule ℂ H := LinearMap.range h.hasOutgoing.starts.toLinearMap
  have hR : IsComplete (R : Set H) := by
    have := h.hasOutgoing.starts.isometry.isUniformInducing.isComplete_range
    have h4 : (R : Set H) = range h.hasOutgoing.starts := LinearMap.coe_range _
    rw [h4]
    exact this
  have : CompleteSpace R := completeSpace_coe_iff_isComplete.2 hR
  have h1 : x - R.starProjection x ∈ Rᗮ := R.sub_starProjection_mem_orthogonal x
  have h2 : R.starProjection x ∈ R := R.starProjection_apply_mem x
  obtain ⟨φ, hφ⟩ := h2
  have hφ' : h.hasOutgoing.start φ = R.starProjection x := hφ
  have h3 : x - R.starProjection x = 0 := by
    refine h.eq_zero (fun v hv => ?_) fun φ' => (Submodule.mem_orthogonal _ _).1 h1 _ ⟨φ', rfl⟩
    rw [inner_sub_right, hb v hv, ← hφ',
      h.orthogonal_of_tendsto (h.hasOutgoing.tendsto_start φ) hv, sub_zero]
  refine ⟨φ, ?_⟩
  rw [sub_eq_zero.1 h3, ← hφ']
  exact h.hasOutgoing.tendsto_start φ

/-- It also came in freely. -/
theorem IsSplit.exists_tendsto_atBot (h : C.IsSplit) {x : H}
    (hb : ∀ v, C.IsBound v → ⟪v, x⟫_ℂ = 0) : ∃ φ, Tendsto (C.path x) atBot (𝓝 φ) := by
  obtain ⟨φ, hφ⟩ := h.reverse.exists_tendsto (x := x) fun v hv => hb v (isBound_reverse hv)
  refine ⟨φ, (hφ.comp tendsto_neg_atBot_atTop).congr fun t => ?_⟩
  rw [Function.comp_apply, path_reverse, neg_neg]

omit [TopologicalSpace.SeparableSpace H] in
lemma isBound_reverse' {v : H} (h : C.IsBound v) : C.reverse.IsBound v := by
  obtain ⟨E, hE⟩ := h
  refine ⟨-E, fun t => ?_⟩
  rw [evolve_reverse, hE]
  congr 3
  push_cast
  ring

omit [TopologicalSpace.SeparableSpace H] in
/-- A state that came in freely has no bound part. -/
theorem IsSplit.orthogonal_of_tendsto_atBot (h : C.IsSplit) {x φ : H}
    (hx : Tendsto (C.path x) atBot (𝓝 φ)) {v : H} (hv : C.IsBound v) : ⟪v, x⟫_ℂ = 0 := by
  refine h.reverse.orthogonal_of_tendsto (φ := φ) ?_ (isBound_reverse' hv)
  exact (hx.comp tendsto_neg_atTop_atBot).congr fun t => (path_reverse x t).symm

/-- **Every collision with a force of any strength has one outcome, and every outcome comes from one
collision.** The free motion `φ` long before fixes the free motion `S φ` long after. The map `S`
keeps every overlap and reaches every state. So particles that come in freely always go out freely,
and a strong force doesn't capture them. -/
theorem IsSplit.exists_scattering (h : C.IsSplit) : ∃ S : H ≃ₗᵢ[ℂ] H,
    (∀ φ, ∃ χ, C.IsMotion χ ∧ Tendsto χ atBot (𝓝 φ) ∧ Tendsto χ atTop (𝓝 (S φ))) ∧
      ∀ χ φ, C.IsMotion χ → (Tendsto χ atBot (𝓝 φ) ↔ Tendsto χ atTop (𝓝 (S φ))) := by
  have hback : ∀ φ, Tendsto (C.path (h.reverse.hasOutgoing.start φ)) atBot (𝓝 φ) := fun φ => by
    refine ((h.reverse.hasOutgoing.tendsto_start φ).comp tendsto_neg_atBot_atTop).congr fun t => ?_
    rw [Function.comp_apply, path_reverse, neg_neg]
  choose S hS using fun φ => h.exists_tendsto fun v hv =>
    h.orthogonal_of_tendsto_atBot (hback φ) hv
  have hst : ∀ φ, h.hasOutgoing.starts (S φ) = h.reverse.hasOutgoing.starts φ :=
      fun φ => h.hasOutgoing.start_eq (hS φ)
  let S' : H →ₗᵢ[ℂ] H :=
    { toFun := S
      map_add' := fun a b => h.hasOutgoing.starts.injective (by
        rw [map_add, hst, hst, hst, map_add])
      map_smul' := fun c a => h.hasOutgoing.starts.injective (by
        rw [RingHom.id_apply, map_smul, hst, hst, map_smul])
      norm_map' := fun a => by
        change ‖S a‖ = ‖a‖
        rw [← h.hasOutgoing.starts.norm_map, hst, LinearIsometry.norm_map] }
  have hsurj : Function.Surjective S' := fun φ => by
    obtain ⟨a, ha⟩ := h.exists_tendsto_atBot fun v hv =>
      h.orthogonal_of_tendsto (h.hasOutgoing.tendsto_start φ) hv
    refine ⟨a, h.hasOutgoing.starts.injective ?_⟩
    change h.hasOutgoing.starts (S a) = _
    rw [hst]
    refine h.reverse.hasOutgoing.start_eq ?_
    exact (ha.comp tendsto_neg_atTop_atBot).congr fun t => (path_reverse _ t).symm
  have hiff : ∀ χ φ, C.IsMotion χ → (Tendsto χ atBot (𝓝 φ) ↔ Tendsto χ atTop (𝓝 (S φ))) := by
    intro χ φ hχ
    rw [hχ.eq_path]
    constructor
    · intro h1
      have h2 : h.reverse.hasOutgoing.start φ = χ 0 := h.reverse.hasOutgoing.start_eq
        ((h1.comp tendsto_neg_atTop_atBot).congr fun t => (path_reverse _ t).symm)
      rw [← h2]
      exact hS φ
    · intro h1
      have h2 : h.reverse.hasOutgoing.start φ = χ 0 :=
          (hst φ).symm.trans (h.hasOutgoing.start_eq h1)
      rw [← h2]
      exact hback φ
  exact ⟨LinearIsometryEquiv.ofSurjective S' hsurj,
    fun φ => ⟨_, C.path_isMotion _, hback φ, hS φ⟩, hiff⟩

/-- The states that are sums and limits of bound states. -/
def boundPart (C : Collision H) : Submodule ℂ H :=
  (Submodule.span ℂ {v | C.IsBound v}).topologicalClosure

/-- **Every state is the sum of a bound part and a part that comes in and flies apart freely.** The
two are at right angles to each other. -/
theorem IsSplit.exists_add (h : C.IsSplit) (x : H) : ∃ b y φ φ', x = b + y ∧ b ∈ C.boundPart ∧
    ⟪b, y⟫_ℂ = 0 ∧ Tendsto (C.path y) atBot (𝓝 φ) ∧ Tendsto (C.path y) atTop (𝓝 φ') := by
  have : CompleteSpace C.boundPart :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have h1 := C.boundPart.sub_starProjection_mem_orthogonal x
  have h2 := C.boundPart.starProjection_apply_mem x
  have h3 : ∀ v, C.IsBound v → ⟪v, x - C.boundPart.starProjection x⟫_ℂ = 0 := fun v hv =>
    (Submodule.mem_orthogonal _ _).1 h1 v
      (Submodule.le_topologicalClosure _ (Submodule.subset_span hv))
  obtain ⟨φ, hφ⟩ := h.exists_tendsto_atBot h3
  obtain ⟨φ', hφ'⟩ := h.exists_tendsto h3
  exact ⟨_, _, φ, φ', (add_sub_cancel _ x).symm, h2, (Submodule.mem_orthogonal _ _).1 h1 _ h2,
    hφ, hφ'⟩

end Waves

end Collision

end

end PhyslibQuantumMechanics.Dynamics
