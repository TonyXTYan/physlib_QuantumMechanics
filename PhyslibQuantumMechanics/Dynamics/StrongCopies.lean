/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.StrongCollision
import PhyslibQuantumMechanics.Dynamics.Copies

/-!
# A strong force in every copy of a space

## Overview

`StrongForce` treats the relative position of two atoms. The space of two atoms is made of copies of
that space, one for each state of the centre of mass. This file shows that what holds for a
collision holds for the same collision in every copy at once.

## Key results

* `Strong.path_copy` : each copy has its own motion.
* `Strong.exists_scattering` : **what comes in freely goes out freely, in every copy and so for the
  whole.**
* `Strong.exists_add` : **every state is a part that is bound in each copy and a part that flies
  apart freely.**
* `Strong.evolve_bound` : a bound state moves as the copies do and turns its phase.

## Hypotheses

A collision `C` with the property `IsSplit` of `StrongCollision`, for instance a potential of any
strength that falls off at least like `1/r²`. In the whole space the force is that of `C` in each
copy, and the free motion is that of `C` followed by a motion `G` that leaves each `S.lift A` alone.
-/

namespace PhyslibQuantumMechanics.Dynamics

open Filter MeasureTheory Set Complex
open scoped InnerProductSpace Topology ComplexConjugate

noncomputable section

/-! ### A collision in every copy of a space -/

namespace Strong

open Collision Copies

variable {ι H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The motion seen from the free frame, as a map. -/
def frame (C : Collision H) (t : ℝ) : H →L[ℂ] H :=
  asMap (C.free (-t)) ∘L asMap (C.evolve t)

omit [CompleteSpace K] in
lemma frame_apply (C : Collision H) (t : ℝ) (x : H) : frame C t x = C.path x t := by
  change C.free (-t) (C.free t (C.path x t)) = _
  rw [C.free_neg_free]

omit [CompleteSpace K] in
lemma norm_frame (C : Collision H) (t : ℝ) (x : H) : ‖frame C t x‖ = ‖x‖ := by
  rw [frame_apply, (C.path_isMotion x).norm_eq t 0, C.path_zero]

variable {C : Collision H} {C' : Collision K} (S : Copies ι H K) {G : ℝ → K ≃ₗᵢ[ℂ] K}
  (hG : ∀ t A x, G t (S.lift A x) = S.lift A (G t x))
  (hf : ∀ t x, C'.free t x = G t (S.lift (asMap (C.free t)) x))
  (hF : ∀ x, C'.force x = S.lift C.force x)

include hG hf hF

/-- The force does the same in each copy. -/
lemma rate_copy (t : ℝ) (i : ι) (f : H) : C'.rate t (S.J i f) = S.J i (C.rate t f) := by
  have h1 : C'.force (C'.free t (S.J i f)) =
      C'.free t (S.J i (C.free (-t) (C.force (C.free t f)))) := by
    rw [hf, hf, hF, ← hG, lift_J, lift_J, lift_J, asMap_apply, asMap_apply, C.free_free_neg]
  rw [C'.rate_apply, h1, C'.free_neg_free, C.rate_apply, map_smul]

/-- **Each copy has its own motion.** -/
lemma path_copy (t : ℝ) (i : ι) (f : H) : C'.path (S.J i f) t = S.J i (C.path f t) := by
  have h1 : C'.IsMotion fun t => S.J i (C.path f t) := fun t => by
    rw [rate_copy S hG hf hF]
    exact ((S.J i).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (C.path_isMotion f t)
  have h2 := h1.eq_path
  simp only [C.path_zero] at h2
  exact (congrFun h2 t).symm

lemma frame_lift (t : ℝ) (x : K) : C'.path x t = S.lift (frame C t) x := by
  rw [← frame_apply]
  refine congrArg (fun T : K →L[ℂ] K => T x) (S.ext (A := frame C' t) fun i f => ?_)
  rw [frame_apply, path_copy S hG hf hF, lift_J, frame_apply]

/-- **What comes in freely goes out freely, in every copy and so for the whole.** -/
theorem exists_scattering (h : C.IsSplit) {T : H ≃ₗᵢ[ℂ] H}
    (hT : ∀ χ φ, C.IsMotion χ → (Tendsto χ atBot (𝓝 φ) ↔ Tendsto χ atTop (𝓝 (T φ)))) (φ : K) :
    ∃ χ, C'.IsMotion χ ∧ Tendsto χ atBot (𝓝 φ) ∧ Tendsto χ atTop (𝓝 (S.lift (asMap T) φ)) := by
  set A := h.reverse.hasOutgoing.starts.toContinuousLinearMap
  have hA : ∀ f, Tendsto (C.path (A f)) atBot (𝓝 f) := fun f => by
    refine ((h.reverse.hasOutgoing.tendsto_start f).comp tendsto_neg_atBot_atTop).congr fun t => ?_
    rw [Function.comp_apply, path_reverse, neg_neg]
    rfl
  have hn : ∀ t f, ‖(frame C t ∘L A) f‖ ≤ 1 * ‖f‖ := fun t f => by
    rw [one_mul]
    change ‖frame C t (A f)‖ ≤ _
    rw [norm_frame]
    exact (h.reverse.hasOutgoing.starts.norm_map f).le
  have key : ∀ t, C'.path (S.lift A φ) t = S.lift (frame C t ∘L A) φ := fun t => by
    rw [frame_lift S hG hf hF, lift_comp]
  refine ⟨C'.path (S.lift A φ), C'.path_isMotion _, ?_, ?_⟩
  · have h1 := S.tendsto_lift (l := atBot) (A := fun t => frame C t ∘L A)
      (B := ContinuousLinearMap.id ℂ H) zero_le_one (Eventually.of_forall hn)
      (fun f => (hA f).congr fun t => (frame_apply C t (A f)).symm) φ
    rw [lift_id] at h1
    exact h1.congr fun t => (key t).symm
  · have h1 := S.tendsto_lift (l := atTop) (A := fun t => frame C t ∘L A) (B := asMap T)
      zero_le_one (Eventually.of_forall hn)
      (fun f => ((hT _ f (C.path_isMotion _)).1 (hA f)).congr fun t =>
        (frame_apply C t (A f)).symm) φ
    exact h1.congr fun t => (key t).symm

omit hG hf hF in
/-- The states that are bound in each copy. -/
def boundPart (C : Collision H) (S : Copies ι H K) : Submodule ℂ K :=
  (Submodule.span ℂ {y | ∃ i v, C.IsBound v ∧ y = S.J i v}).topologicalClosure

omit hG hf hF in
instance completeSpace_boundPart (C : Collision H) : CompleteSpace C.boundPart :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

omit hG hf hF in
instance completeSpace_boundPart_copies (C : Collision H) (S : Copies ι H K) :
    CompleteSpace (boundPart C S) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- What is left of a state without its bound part. -/
def rest (C : Collision H) : H →L[ℂ] H :=
  ContinuousLinearMap.id ℂ H - C.boundPart.starProjection

omit [CompleteSpace K] hG hf hF in
lemma J_mem_boundPart (i : ι) {v : H} (hv : v ∈ C.boundPart) : S.J i v ∈ boundPart C S := by
  refine map_mem_closure (S.J i).continuous hv fun w hw => ?_
  refine Submodule.span_induction (p := fun w _ => S.J i w ∈
    (Submodule.span ℂ {y | ∃ i v, C.IsBound v ∧ y = S.J i v} : Submodule ℂ K)) ?_ ?_ ?_ ?_ hw
  · exact fun w hw => Submodule.subset_span ⟨i, w, hw, rfl⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  · exact fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb
  · exact fun c a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha

omit hG hf hF in
lemma lift_projection {y : K} (hy : y ∈ (boundPart C S)ᗮ) :
    S.lift C.boundPart.starProjection y = 0 := by
  refine ext_inner_right ℂ fun z => ?_
  rw [inner_zero_left]
  have h3 : ⟪S.lift C.boundPart.starProjection y, z⟫_ℂ =
      ⟪y, S.lift C.boundPart.starProjection z⟫_ℂ :=
    S.inner_lift (fun f g => C.boundPart.inner_starProjection_left_eq_right f g) y z
  rw [h3]
  refine S.induction (p := fun z => ⟪y, S.lift C.boundPart.starProjection z⟫_ℂ = 0)
    (isClosed_eq (by fun_prop) continuous_const) (by simp)
    (fun a b ha hb => by rw [map_add, inner_add_right, ha, hb, add_zero]) (fun i f => ?_) z
  rw [lift_J]
  exact (Submodule.mem_orthogonal' _ _).1 hy _
    (J_mem_boundPart S i (C.boundPart.starProjection_apply_mem f))

omit hG hf hF in
lemma lift_rest {y : K} (hy : y ∈ (boundPart C S)ᗮ) : S.lift (rest C) y = y := by
  rw [rest, lift_sub, _root_.sub_apply, lift_id, lift_projection S hy, sub_zero]

omit hG hf hF in
lemma inner_rest (f : H) {v : H} (hv : C.IsBound v) : ⟪v, rest C f⟫_ℂ = 0 :=
  (Submodule.mem_orthogonal _ _).1 (C.boundPart.sub_starProjection_mem_orthogonal f) v
    (Submodule.le_topologicalClosure _ (Submodule.subset_span hv))

/-- If the rest of each state becomes free, so does a state at right angles to all bound ones. -/
lemma exists_tendsto_path {y : K} (hy : y ∈ (boundPart C S)ᗮ) {l : Filter ℝ} (A : H →ₗᵢ[ℂ] H)
    (hA : ∀ f, ∃ φ, A φ = rest C f ∧ Tendsto (C.path (rest C f)) l (𝓝 φ)) :
    ∃ φ, Tendsto (C'.path y) l (𝓝 φ) := by
  have hn : ∀ t f, ‖(frame C t ∘L rest C) f‖ ≤ ‖rest C‖ * ‖f‖ := fun t f => by
    change ‖frame C t (rest C f)‖ ≤ _
    rw [norm_frame]
    exact (rest C).le_opNorm f
  have key : ∀ t, C'.path y t = S.lift (frame C t ∘L rest C) y := fun t => by
    rw [frame_lift S hG hf hF, ← lift_comp, lift_rest S hy]
  refine ⟨S.lift (ContinuousLinearMap.adjoint A.toContinuousLinearMap ∘L rest C) y, ?_⟩
  refine (S.tendsto_lift (A := fun t => frame C t ∘L rest C) (norm_nonneg (rest C))
    (Eventually.of_forall hn) (fun f => ?_) y).congr fun t => (key t).symm
  obtain ⟨φ, h3, h4⟩ := hA f
  have h5 : ContinuousLinearMap.adjoint A.toContinuousLinearMap (rest C f) = φ := by
    refine ext_inner_right ℂ fun z => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ← h3]
    exact A.inner_map_map φ z
  change Tendsto (fun t => frame C t (rest C f)) l
    (𝓝 (ContinuousLinearMap.adjoint A.toContinuousLinearMap (rest C f)))
  rw [h5]
  exact h4.congr fun t => (frame_apply C t (rest C f)).symm

/-- **Every state is a part that is bound in each copy and a part that flies apart freely.** -/
theorem exists_add [TopologicalSpace.SeparableSpace H] (h : C.IsSplit) (x : K) :
    ∃ b y φ φ', x = b + y ∧ b ∈ boundPart C S ∧ ⟪b, y⟫_ℂ = 0 ∧
      Tendsto (C'.path y) atBot (𝓝 φ) ∧ Tendsto (C'.path y) atTop (𝓝 φ') := by
  have h1 := (boundPart C S).sub_starProjection_mem_orthogonal x
  have h2 := (boundPart C S).starProjection_apply_mem x
  obtain ⟨φ, hφ⟩ := exists_tendsto_path S hG hf hF h1 (l := atBot)
    h.reverse.hasOutgoing.starts fun f => by
      obtain ⟨φ, hφ⟩ := h.exists_tendsto_atBot (x := rest C f) fun v hv => inner_rest f hv
      refine ⟨φ, h.reverse.hasOutgoing.start_eq ?_, hφ⟩
      exact (hφ.comp tendsto_neg_atTop_atBot).congr fun t => (path_reverse _ t).symm
  obtain ⟨φ', hφ'⟩ := exists_tendsto_path S hG hf hF h1 (l := atTop)
      h.hasOutgoing.starts fun f => by
      obtain ⟨φ, hφ⟩ := h.exists_tendsto (x := rest C f) fun v hv => inner_rest f hv
      exact ⟨φ, h.hasOutgoing.start_eq hφ, hφ⟩
  exact ⟨_, _, φ, φ', (add_sub_cancel _ x).symm, h2, (Submodule.mem_orthogonal _ _).1 h1 _ h2, hφ,
      hφ'⟩

/-- **A state that is bound in a copy moves as the copy does**, and turns its phase. -/
theorem evolve_bound {v : H} {E : ℝ} (hv : ∀ t, C.evolve t v = cexp (-(E * t : ℝ) * I) • v)
    (i : ι) (t : ℝ) :
    C'.evolve t (S.J i v) = cexp (-(E * t : ℝ) * I) • G t (S.J i v) := by
  rw [C'.evolve_apply, path_copy S hG hf hF, hf, lift_J, asMap_apply, ← C.evolve_apply, hv,
    map_smul, map_smul]

end Strong

end

end PhyslibQuantumMechanics.Dynamics
