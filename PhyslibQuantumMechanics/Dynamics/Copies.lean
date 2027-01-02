/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.FlowLimit
import PhyslibQuantumMechanics.Dynamics.FreeFlight
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# A motion that happens in many copies of a space at once

## Overview

The wave functions of two particles are made of many copies of the wave functions of one: one copy
for each state of the other particle. What is known about one particle then holds in every copy at
once. This file shows that for maps, for limits, for motions in time and for collisions.

## Key results

* `Copies` : copies of `H` that fill `K`.
* `Copies.lift` : a map of `H` in every copy.
* `Copies.isFlow_lift` : a motion in time takes place in every copy.
* `Copies.isWeak` : **a force that is weak in each copy is weak for the whole**, also if a second
  free motion moves the copies among each other.
* `Copies.scattering_eq` : and each collision has the outcome that it has in the copies.

## Hypotheses

The copies are orthogonal to each other and together come close to every state. The second free
motion has to commute with everything that happens within the copies.
-/

namespace PhyslibQuantumMechanics.Dynamics

open Filter MeasureTheory Set UnitaryFlow
open scoped InnerProductSpace Topology

noncomputable section

variable {ι H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable (ι H K) in
/-- The space `K` is made of copies `J i` of the space `H`, at right angles to each other. -/
structure Copies where
  /-- the copy number `i` of a state -/
  J : ι → H →ₗᵢ[ℂ] K
  /-- different copies are at right angles -/
  orthogonal : OrthogonalFamily ℂ (fun _ : ι => H) J
  /-- and together they come close to every state -/
  total : ⊤ ≤ (⨆ i, LinearMap.range (J i).toLinearMap).topologicalClosure

namespace Copies

variable (S : Copies ι H K)

omit [CompleteSpace H] [CompleteSpace K] in
/-- What holds for the copies, for sums and for limits holds for every state. -/
lemma induction {p : K → Prop} (hc : IsClosed {x | p x}) (h0 : p 0)
    (ha : ∀ x y, p x → p y → p (x + y)) (hJ : ∀ i f, p (S.J i f)) (x : K) : p x := by
  have h1 : ∀ y ∈ ⨆ i, LinearMap.range (S.J i).toLinearMap, p y := fun y hy => by
    refine Submodule.iSup_induction _ (motive := p) hy (fun i z hz => ?_) h0 ha
    obtain ⟨f, rfl⟩ := hz
    exact hJ i f
  have h2 : x ∈ closure ((⨆ i, LinearMap.range (S.J i).toLinearMap : Submodule ℂ K) : Set K) :=
    S.total trivial
  exact closure_minimal h1 hc h2

omit [CompleteSpace H] [CompleteSpace K] in
/-- Two maps that agree on the copies are the same. -/
lemma ext {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] {A B : K →L[ℂ] G}
    (h : ∀ i f, A (S.J i f) = B (S.J i f)) : A = B :=
  ContinuousLinearMap.ext fun x => S.induction (p := fun x => A x = B x)
    (isClosed_eq A.continuous B.continuous) (by simp)
    (fun x y h1 h2 => by rw [map_add, map_add, h1, h2]) h x

/-! ### A map in every copy -/

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
lemma sum_sq {x : lp (fun _ : ι => H) 2} : HasSum (fun i => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  have := lp.hasSum_norm (p := 2) (by norm_num) x
  simpa using this

omit [CompleteSpace H] in
lemma summable_map (A : H →L[ℂ] H) (x : lp (fun _ : ι => H) 2) :
    Summable fun i => ‖A (x i)‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_)
    (sum_sq (x := x).summable.mul_left (‖A‖ ^ 2))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2

omit [CompleteSpace H] in
lemma memℓp_map (A : H →L[ℂ] H) (x : lp (fun _ : ι => H) 2) :
    Memℓp (fun i => A (x i)) 2 :=
  memℓp_gen (by simpa using summable_map A x)

/-- The map `A` at each place of a sequence. -/
def each (A : H →L[ℂ] H) : lp (fun _ : ι => H) 2 →ₗ[ℂ] lp (fun _ : ι => H) 2 where
  toFun x := ⟨fun i => A (x i), memℓp_map A x⟩
  map_add' x y := by ext i; exact map_add A (x i) (y i)
  map_smul' c x := by ext i; exact map_smul A c (x i)

omit [CompleteSpace H] in
lemma norm_each_le {A : H →L[ℂ] H} {M : ℝ} (hM : 0 ≤ M) (h : ∀ f, ‖A f‖ ≤ M * ‖f‖)
    (x : lp (fun _ : ι => H) 2) : ‖each A x‖ ≤ M * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  refine hasSum_le (fun i => ?_) (sum_sq (x := each A x)) ((sum_sq (x := x)).mul_left (M ^ 2))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h _) 2

lemma isHilbertSum : IsHilbertSum ℂ (fun _ : ι => H) S.J := IsHilbertSum.mk S.orthogonal S.total

/-- The map `A` in every copy. -/
def lift (A : H →L[ℂ] H) : K →L[ℂ] K :=
  LinearMap.mkContinuous
    (S.isHilbertSum.linearIsometryEquiv.symm.toLinearEquiv.toLinearMap ∘ₗ each A ∘ₗ
      S.isHilbertSum.linearIsometryEquiv.toLinearEquiv.toLinearMap) ‖A‖ fun x => by
    change ‖S.isHilbertSum.linearIsometryEquiv.symm (each A (S.isHilbertSum.linearIsometryEquiv x))‖
      ≤ _
    rw [LinearIsometryEquiv.norm_map]
    refine (norm_each_le (norm_nonneg A) A.le_opNorm _).trans_eq ?_
    rw [LinearIsometryEquiv.norm_map]

lemma norm_lift_le {A : H →L[ℂ] H} {M : ℝ} (hM : 0 ≤ M) (h : ∀ f, ‖A f‖ ≤ M * ‖f‖) (x : K) :
    ‖S.lift A x‖ ≤ M * ‖x‖ := by
  change ‖S.isHilbertSum.linearIsometryEquiv.symm (each A (S.isHilbertSum.linearIsometryEquiv x))‖
    ≤ _
  rw [LinearIsometryEquiv.norm_map]
  refine (norm_each_le hM h _).trans_eq ?_
  rw [LinearIsometryEquiv.norm_map]

lemma lift_J (A : H →L[ℂ] H) (i : ι) (f : H) : S.lift A (S.J i f) = S.J i (A f) := by
  classical
  have h1 : ∀ g : H, S.isHilbertSum.linearIsometryEquiv (S.J i g) = lp.single 2 i g := fun g => by
    rw [← S.isHilbertSum.linearIsometryEquiv_symm_apply_single g,
      LinearIsometryEquiv.apply_symm_apply]
  change S.isHilbertSum.linearIsometryEquiv.symm
    (each A (S.isHilbertSum.linearIsometryEquiv (S.J i f))) = _
  rw [LinearIsometryEquiv.symm_apply_eq, h1, h1]
  ext j
  change A ((lp.single 2 i f : lp (fun _ : ι => H) 2) j) = (lp.single 2 i (A f) :
    lp (fun _ : ι => H) 2) j
  by_cases hj : j = i
  · subst hj; simp
  · rw [lp.single_apply_ne _ _ _ hj, lp.single_apply_ne _ _ _ hj, map_zero]

lemma lift_comp (A B : H →L[ℂ] H) (x : K) : S.lift A (S.lift B x) = S.lift (A ∘L B) x :=
  congrArg (fun T : K →L[ℂ] K => T x) (S.ext (A := S.lift A ∘L S.lift B) (B := S.lift (A ∘L B))
    fun i f => by simp [lift_J])

lemma lift_id (x : K) : S.lift (ContinuousLinearMap.id ℂ H) x = x :=
  congrArg (fun T : K →L[ℂ] K => T x) (S.ext (A := S.lift _) (B := ContinuousLinearMap.id ℂ K)
    fun i f => by simp [lift_J])

lemma lift_sub (A B : H →L[ℂ] H) : S.lift (A - B) = S.lift A - S.lift B :=
  S.ext fun i f => by simp [lift_J]

lemma lift_add (A B : H →L[ℂ] H) : S.lift (A + B) = S.lift A + S.lift B :=
  S.ext fun i f => by simp [lift_J]

lemma lift_smul (c : ℂ) (A : H →L[ℂ] H) : S.lift (c • A) = c • S.lift A :=
  S.ext fun i f => by simp [lift_J]

lemma norm_lift_opNorm_le (A : H →L[ℂ] H) : ‖S.lift A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (S.norm_lift_le (norm_nonneg _) A.le_opNorm)

omit [CompleteSpace H] [CompleteSpace K] in
lemma inner_J_J [DecidableEq ι] (i j : ι) (f g : H) :
    ⟪S.J i f, S.J j g⟫_ℂ = if i = j then ⟪f, g⟫_ℂ else 0 := by
  split_ifs with h
  · subst h; exact (S.J i).inner_map_map f g
  · exact S.orthogonal h f g

lemma inner_lift {A B : H →L[ℂ] H} (h : ∀ f g, ⟪A f, g⟫_ℂ = ⟪f, B g⟫_ℂ) (x y : K) :
    ⟪S.lift A x, y⟫_ℂ = ⟪x, S.lift B y⟫_ℂ := by
  classical
  refine S.induction (p := fun x => ⟪S.lift A x, y⟫_ℂ = ⟪x, S.lift B y⟫_ℂ)
    (isClosed_eq (by fun_prop) (by fun_prop)) (by simp)
    (fun a b h1 h2 => by rw [map_add, inner_add_left, inner_add_left, h1, h2]) (fun i f => ?_) x
  refine S.induction (p := fun y => ⟪S.lift A (S.J i f), y⟫_ℂ = ⟪S.J i f, S.lift B y⟫_ℂ)
    (isClosed_eq (by fun_prop) (by fun_prop)) (by simp)
    (fun a b h1 h2 => by rw [map_add, inner_add_right, inner_add_right, h1, h2]) (fun j g => ?_) y
  rw [lift_J, lift_J, inner_J_J, inner_J_J, h]

/-! ### Limits -/

omit [CompleteSpace H] [CompleteSpace K] in
/-- Maps with a common bound that converge on the copies converge everywhere. -/
lemma tendsto_of_J {α : Type*} {l : Filter α} {A : α → K →L[ℂ] K} {B : K →L[ℂ] K} {C : ℝ}
    (hA : ∀ᶠ a in l, ∀ x, ‖A a x‖ ≤ C * ‖x‖)
    (h : ∀ i f, Tendsto (fun a => A a (S.J i f)) l (𝓝 (B (S.J i f)))) (x : K) :
    Tendsto (fun a => A a x) l (𝓝 (B x)) := by
  refine S.induction (p := fun x => Tendsto (fun a => A a x) l (𝓝 (B x))) ?_
    (by simpa using tendsto_const_nhds)
    (fun x y h1 h2 => by simpa using h1.add h2) h x
  refine isClosed_of_closure_subset fun x hx => ?_
  rw [mem_ofPred_eq, Metric.tendsto_nhds]
  intro ε hε
  set D := |C| + ‖B‖ + 1
  have hD : 0 < D := by positivity
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx (ε / (2 * D)) (by positivity)
  filter_upwards [hA, Metric.tendsto_nhds.1 hy (ε / 2) (half_pos hε)] with a h1 h2
  rw [dist_eq_norm] at h2 hxy ⊢
  have e : A a x - B x = A a (x - y) - B (x - y) + (A a y - B y) := by
    rw [map_sub, map_sub]; abel
  have h3 : ‖A a (x - y)‖ ≤ |C| * ‖x - y‖ :=
    (h1 _).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
  have h4 : ‖B (x - y)‖ ≤ ‖B‖ * ‖x - y‖ := B.le_opNorm _
  have h5 : D * ‖x - y‖ < ε / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hxy
    linarith
  rw [e]
  calc ‖A a (x - y) - B (x - y) + (A a y - B y)‖
      ≤ ‖A a (x - y)‖ + ‖B (x - y)‖ + ‖A a y - B y‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ < ε := by
        have : D * ‖x - y‖ = |C| * ‖x - y‖ + ‖B‖ * ‖x - y‖ + ‖x - y‖ := by ring
        linarith [norm_nonneg (x - y)]

/-- Maps that converge on `H` converge in every copy. -/
lemma tendsto_lift {α : Type*} {l : Filter α} {A : α → H →L[ℂ] H} {B : H →L[ℂ] H} {C : ℝ}
    (hC : 0 ≤ C) (hA : ∀ᶠ a in l, ∀ f, ‖A a f‖ ≤ C * ‖f‖)
    (h : ∀ f, Tendsto (fun a => A a f) l (𝓝 (B f))) (x : K) :
    Tendsto (fun a => S.lift (A a) x) l (𝓝 (S.lift B x)) :=
  S.tendsto_of_J (hA.mono fun _ ha => S.norm_lift_le hC ha)
    (fun i f => by
      simpa only [lift_J, Function.comp_def] using ((S.J i).continuous.tendsto _).comp (h f)) x

lemma continuous_lift {U : ℝ → H →L[ℂ] H} (hU : ∀ t f, ‖U t f‖ = ‖f‖)
    (h : ∀ f, Continuous fun t => U t f) (x : K) : Continuous fun t => S.lift (U t) x :=
  continuous_iff_continuousAt.2 fun t => S.tendsto_lift (C := 1) zero_le_one
    (Eventually.of_forall fun s f => by rw [hU, one_mul]) (fun f => (h f).tendsto t) x

/-- Symmetries that are continuous in time act continuously on a moving state. -/
lemma continuous_moving {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : ℝ → H ≃ₗᵢ[ℂ] H} (hA : ∀ x, Continuous fun t => A t x) {x : ℝ → H} (hx : Continuous x) :
    Continuous fun t => A t (x t) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 (hx.tendsto t)).add
    (tendsto_iff_norm_sub_tendsto_zero.1 ((hA (x t)).tendsto t))
  rw [add_zero] at h1
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h1
  rw [← (A s).norm_map (x s - x t), map_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- A map that keeps the norm keeps it in every copy. -/
lemma norm_lift {A B : H →L[ℂ] H} (hA : ∀ f, ‖A f‖ = ‖f‖) (hB : ∀ f, ‖B f‖ = ‖f‖)
    (h : ∀ f, B (A f) = f) (x : K) : ‖S.lift A x‖ = ‖x‖ := by
  refine le_antisymm ((S.norm_lift_le zero_le_one (fun f => by rw [hA, one_mul]) x).trans_eq
    (one_mul _)) ?_
  have h1 : S.lift B (S.lift A x) = x := by
    rw [lift_comp, show B ∘L A = ContinuousLinearMap.id ℂ H from ContinuousLinearMap.ext h, lift_id]
  have h2 := S.norm_lift_le zero_le_one (fun f => by rw [hB, one_mul]) (S.lift A x)
  rwa [h1, one_mul] at h2

/-- A symmetry as a map. -/
def asMap (A : H ≃ₗᵢ[ℂ] H) : H →L[ℂ] H := A.toContinuousLinearEquiv.toContinuousLinearMap

omit [CompleteSpace H] in
lemma asMap_apply (A : H ≃ₗᵢ[ℂ] H) (f : H) : asMap A f = A f := rfl

lemma lift_lift_symm (A : H ≃ₗᵢ[ℂ] H) (x : K) : S.lift (asMap A) (S.lift (asMap A.symm) x) = x := by
  have h : asMap A ∘L asMap A.symm = ContinuousLinearMap.id ℂ H :=
    ContinuousLinearMap.ext fun f => A.apply_symm_apply f
  rw [lift_comp, h, lift_id]

lemma lift_symm_lift (A : H ≃ₗᵢ[ℂ] H) (x : K) : S.lift (asMap A.symm) (S.lift (asMap A) x) = x := by
  have h : asMap A.symm ∘L asMap A = ContinuousLinearMap.id ℂ H :=
    ContinuousLinearMap.ext fun f => A.symm_apply_apply f
  rw [lift_comp, h, lift_id]

/-- A symmetry in every copy. -/
def liftEquiv (A : H ≃ₗᵢ[ℂ] H) : K ≃ₗᵢ[ℂ] K where
  toLinearEquiv := LinearEquiv.ofLinearMap (S.lift (asMap A)).toLinearMap
    (S.lift (asMap A.symm)).toLinearMap (LinearMap.ext (S.lift_lift_symm A))
    (LinearMap.ext (S.lift_symm_lift A))
  norm_map' := S.norm_lift (A := asMap A) (B := asMap A.symm) A.norm_map A.symm.norm_map
    A.symm_apply_apply

lemma liftEquiv_apply (A : H ≃ₗᵢ[ℂ] H) (x : K) : S.liftEquiv A x = S.lift (asMap A) x := rfl

lemma continuous_liftEquiv {A : ℝ → H ≃ₗᵢ[ℂ] H} (h : ∀ f, Continuous fun t => A t f) (x : K) :
    Continuous fun t => S.liftEquiv (A t) x :=
  S.continuous_lift (U := fun t => asMap (A t)) (fun t => (A t).norm_map) h x

lemma liftEquiv_symm (A : H ≃ₗᵢ[ℂ] H) (x : K) :
    (S.liftEquiv A).symm x = S.liftEquiv A.symm x := rfl

/-- The same copies, seen after a symmetry of the whole space. -/
def move (W : K ≃ₗᵢ[ℂ] K) : Copies ι H K where
  J i := W.toLinearIsometry.comp (S.J i)
  orthogonal i j h f g := by
    change ⟪W (S.J i f), W (S.J j g)⟫_ℂ = 0
    rw [W.inner_map_map]; exact S.orthogonal h f g
  total := by
    intro x _
    have h1 := S.total (x := W.symm x) trivial
    have h2 := map_mem_closure W.continuous h1
      (t := ((⨆ i, LinearMap.range (W.toLinearIsometry.comp (S.J i)).toLinearMap : Submodule ℂ K) :
        Set K)) fun y hy => by
        refine Submodule.iSup_induction _ (motive := fun y => W y ∈ _) hy (fun i z hz => ?_)
          (by rw [map_zero]; exact Submodule.zero_mem _)
          (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
        obtain ⟨f, rfl⟩ := hz
        exact Submodule.mem_iSup_of_mem i ⟨f, rfl⟩
    rwa [W.apply_symm_apply] at h2

lemma move_lift (W : K ≃ₗᵢ[ℂ] K) (A : H →L[ℂ] H) (x : K) :
    (S.move W).lift A x = W (S.lift A (W.symm x)) := by
  have h := (S.move W).ext (A := (S.move W).lift A)
    (B := W.toContinuousLinearEquiv.toContinuousLinearMap ∘L S.lift A ∘L
      W.symm.toContinuousLinearEquiv.toContinuousLinearMap) fun i f => by
    rw [lift_J]
    change W (S.J i (A f)) = W (S.lift A (W.symm (W (S.J i f))))
    rw [W.symm_apply_apply, lift_J]
  exact congrArg (fun T : K →L[ℂ] K => T x) h

/-- **A motion in time takes place in every copy at once.** -/
theorem isFlow_lift {R : H →L[ℂ] H} {U : ℝ → H →L[ℂ] H} (h : IsFlow R U) :
    IsFlow (S.lift R) fun t => S.lift (U t) where
  zero x := by
    rw [show U 0 = ContinuousLinearMap.id ℂ H from ContinuousLinearMap.ext h.zero, lift_id]
  add s t x := by
    rw [lift_comp, show U s ∘L U t = U (s + t) from ContinuousLinearMap.ext (h.add s t)]
  norm_map t := S.norm_lift (h.norm_map t) (h.norm_map (-t)) fun f => by
    rw [h.add, neg_add_cancel, h.zero]
  continuous := S.continuous_lift h.norm_map h.continuous
  comm t x := by
    rw [lift_comp, lift_comp, show R ∘L U t = U t ∘L R from ContinuousLinearMap.ext (h.comm t)]
  deriv x t := by
    rw [hasDerivAt_iff_tendsto_slope]
    have h1 : ∀ s, slope (fun t => S.lift R (S.lift (U t) x)) t s =
        S.lift (((s - t)⁻¹ : ℝ) • (R ∘L U s - R ∘L U t)) x := fun s => by
      rw [slope_def_module, lift_comp, lift_comp, ← Complex.coe_smul, ← Complex.coe_smul, lift_smul,
        lift_sub]
      rfl
    have h2 : -Complex.I • S.lift (U t) x = S.lift (-Complex.I • U t) x := by rw [lift_smul]; rfl
    rw [h2]
    refine (S.tendsto_lift (C := 1) zero_le_one ?_ (fun f => ?_) x).congr fun s => (h1 s).symm
    · filter_upwards [self_mem_nhdsWithin] with s hs f
      have hs' : s - t ≠ 0 := sub_ne_zero.2 hs
      have h3 : ‖R (U s f) - R (U t f)‖ ≤ ‖f‖ * ‖s - t‖ :=
        convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => R (U t f))
          (fun r _ => (h.deriv f r).hasDerivWithinAt) (fun r _ => by
            rw [norm_smul, norm_neg, Complex.norm_I, one_mul, h.norm_map]) trivial trivial
      change ‖((s - t)⁻¹ : ℝ) • (R (U s f) - R (U t f))‖ ≤ _
      rw [norm_smul, norm_inv, one_mul, inv_mul_le_iff₀ (norm_pos_iff.2 hs'), mul_comm]
      exact h3
    · refine (hasDerivAt_iff_tendsto_slope.1 (h.deriv f t)).congr fun s => ?_
      rw [slope_def_module]
      rfl

/-! ### A weak force in every copy -/

/-- **If a weak force acts in every copy, and the free motion also moves the copies among each
other, then the force is weak for the whole.** The second motion `G` may be any that commutes with
what happens within the copies. -/
theorem isWeak {C : Collision H} {k : ℝ → ℝ} {D : Set H} (h : C.IsWeak k D) (C' : Collision K)
    (G : ℝ → K ≃ₗᵢ[ℂ] K) (hG : ∀ t A x, G t (S.lift A x) = S.lift A (G t x))
    (hf : ∀ t x, C'.free t x = G t (S.lift (asMap (C.free t)) x))
    (hr : ∀ x, C'.reach x = S.lift C.reach x) :
    C'.IsWeak k {x | Integrable fun t => ‖C'.reach (C'.free t x)‖} where
  measurable := h.measurable
  nonneg := h.nonneg
  integrable := h.integrable
  lt_one := h.lt_one
  le t ht y := by
    rw [hf, hr, hr, ← hG, LinearIsometryEquiv.norm_map, lift_comp, lift_comp]
    exact S.norm_lift_le (h.nonneg _) (fun f => h.le t ht f) y
  dense := by
    have hcont : ∀ x, Continuous fun t => ‖C'.reach (C'.free t x)‖ := fun x =>
      (C'.reach.continuous.comp (C'.continuous_free x)).norm
    intro x
    refine S.induction
      (p := fun x => x ∈ closure {x | Integrable fun t => ‖C'.reach (C'.free t x)‖})
      isClosed_closure (subset_closure (by simp)) (fun x y hx hy => ?_) (fun i f => ?_) x
    · refine map_mem_closure₂ continuous_add hx hy fun a ha b hb => ?_
      refine (ha.add hb).mono' (hcont _).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
      rw [norm_norm, map_add, map_add]
      exact norm_add_le _ _
    · refine map_mem_closure (S.J i).continuous (h.dense f) fun g hg => ?_
      refine (h.leaves g hg).congr (Eventually.of_forall fun t => ?_)
      change _ = ‖C'.reach (C'.free t (S.J i g))‖
      rw [hf, hr, ← hG, LinearIsometryEquiv.norm_map, lift_J, lift_J, LinearIsometry.norm_map]
      rfl
  leaves _ hx := hx

/-- **The outcome of a collision is that of each copy.** Nothing passes from one copy to another. -/
theorem scattering_eq {C : Collision H} {k : ℝ → ℝ} {D : Set H} (h : C.IsWeak k D)
    (C' : Collision K) (G : ℝ → K ≃ₗᵢ[ℂ] K) (hG : ∀ t A x, G t (S.lift A x) = S.lift A (G t x))
    (hf : ∀ t x, C'.free t x = G t (S.lift (asMap (C.free t)) x))
    (hr : ∀ x, C'.reach x = S.lift C.reach x) (hs : ∀ x, C'.sign x = S.lift C.sign x)
    {T : H ≃ₗᵢ[ℂ] H} (hT : ∀ χ, C.IsMotion χ →
      ∃ φ, Tendsto χ atBot (𝓝 φ) ∧ Tendsto χ atTop (𝓝 (T φ)))
    {T' : K ≃ₗᵢ[ℂ] K} (hT' : ∀ χ, C'.IsMotion χ →
      ∃ φ, Tendsto χ atBot (𝓝 φ) ∧ Tendsto χ atTop (𝓝 (T' φ))) (x : K) :
    T' x = S.lift (asMap T) x := by
  have hforce : ∀ x, C'.force x = S.lift C.force x := fun x => by
    change C'.reach (C'.sign (C'.reach x)) = _
    rw [hr, hs, hr, lift_comp, lift_comp]
    rfl
  have hrate : ∀ t i f, C'.rate t (S.J i f) = S.J i (C.rate t f) := fun t i f => by
    have h1 : C'.force (C'.free t (S.J i f)) =
        C'.free t (S.J i (C.free (-t) (C.force (C.free t f)))) := by
      rw [hf, hf, hforce, ← hG, lift_J, lift_J, lift_J, asMap_apply, asMap_apply, C.free_free_neg]
    rw [C'.rate_apply, h1, C'.free_neg_free, C.rate_apply, map_smul]
  have key : asMap T' = S.lift (asMap T) := S.ext fun i φ => by
    obtain ⟨χ, ⟨h1, h2⟩, -⟩ := h.reverse.existsUnique_tendsto φ
    have h3 : C.IsMotion fun t => χ (-t) := C.reverse_reverse_isMotion (by simpa using h1)
    have h4 : Tendsto (fun t => χ (-t)) atBot (𝓝 φ) := h2.comp tendsto_neg_atBot_atTop
    obtain ⟨φ', h5, h6⟩ := hT _ h3
    obtain rfl := tendsto_nhds_unique h5 h4
    have h7 : C'.IsMotion fun t => S.J i (χ (-t)) := fun t => by
      rw [hrate]
      exact ((S.J i).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (h3 t)
    obtain ⟨ψ, h8, h9⟩ := hT' _ h7
    have h10 := tendsto_nhds_unique h8 (((S.J i).continuous.tendsto _).comp h4)
    rw [h10] at h9
    rw [lift_J]
    exact tendsto_nhds_unique h9 (((S.J i).continuous.tendsto _).comp h6)
  exact congrArg (fun A : K →L[ℂ] K => A x) key

end Copies

end

end PhyslibQuantumMechanics.Dynamics
