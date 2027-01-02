/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.ShortRangeForce
import PhyslibQuantumMechanics.Dynamics.TwoWaves
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The kinetic energy of a free wave

## Overview

The kinetic energy is unbounded, so it belongs only to some waves. This file says to which, and it
shows that they move as Schrödinger's equation says. There is a basis of such waves, which is what a
field theory needs for its modes.

## Key results

* `IsKinetic τ f g` : the wave `g` is the kinetic energy of `f`, over `ħ`.
* `IsKinetic.hasDerivAt` : **Schrödinger's equation for a free wave.**
* `exists_kinetic_basis` : **a basis of waves that all have a kinetic energy**, for every mass.

## Hypotheses

The rate `τ = 2π²ħ/m` of a particle of the mass `m` is not zero in `IsKinetic.hasDerivAt`, and any
number in `exists_kinetic_basis`.
-/

namespace PhyslibQuantumMechanics.Dynamics.FreeWaves

open Filter MeasureTheory Set Complex FourierTransform SchwartzMap
open scoped InnerProductSpace Topology ComplexConjugate

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

lemma phases_eq_turn (θ : ℝ) : phases (V := V) θ =
    PairMotion.turn (e := fun ξ : V => ‖ξ‖ ^ 2) (by fun_prop) θ := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  filter_upwards [phases_ae θ f, PairMotion.turn_ae (e := fun ξ : V => ‖ξ‖ ^ 2) (by fun_prop) θ f]
    with ξ h1 h2
  rw [h1, h2]
  rfl

/-- The wave vectors of a wave with a finite kinetic energy change at a rate. -/
lemma hasDerivAt_phases {f g : Wave V} (h : g =ᵐ[volume] fun ξ => (‖ξ‖ ^ 2 : ℂ) * f ξ) (θ : ℝ) :
    HasDerivAt (fun θ => phases θ f) (-I • phases θ g) θ := by
  simp only [phases_eq_turn]
  exact PairMotion.hasDerivAt_turn _ (h.trans (Eventually.of_forall fun ξ => by push_cast; rfl)) θ

/-- The wave `g` is the kinetic energy of the wave `f`, over `ħ`, for a particle whose wave vectors
turn with the rate `τ`. For the mass `m` this is `τ = 2π²ħ/m`. -/
def IsKinetic (τ : ℝ) (f g : Wave V) : Prop :=
  (𝓕 g : Wave V) =ᵐ[volume] fun ξ => ((τ * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (𝓕 f : Wave V) ξ

/-- **Schrödinger's equation for a free wave.** -/
theorem IsKinetic.hasDerivAt {τ : ℝ} (hτ : τ ≠ 0) {f g : Wave V} (h : IsKinetic τ f g) (t : ℝ) :
    HasDerivAt (fun t => drift (τ * t) f) (-I • drift (τ * t) g) t := by
  have h1 : (((τ⁻¹ : ℝ) : ℂ) • (𝓕 g : Wave V) : Wave V) =ᵐ[volume]
      fun ξ => (‖ξ‖ ^ 2 : ℂ) * (𝓕 f : Wave V) ξ := by
    filter_upwards [Lp.coeFn_smul ((τ⁻¹ : ℝ) : ℂ) (𝓕 g : Wave V), h] with ξ h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul, ← mul_assoc]
    congr 1
    have hτ' : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ
    push_cast
    field_simp
  have h2 := (hasDerivAt_phases h1 (τ * t)).scomp t ((hasDerivAt_id t).const_mul τ)
  have h3 := ((Lp.fourierTransformₗᵢ V ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap
    |>.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h2
  refine h3.congr_deriv ?_
  change (Lp.fourierTransformₗᵢ V ℂ).symm ((τ * 1) • -I • phases (τ * t) (((τ⁻¹ : ℝ) : ℂ) • 𝓕 g)) =
    -I • (Lp.fourierTransformₗᵢ V ℂ).symm (phases (τ * t) (𝓕 g))
  have e : (τ * 1) • -I • phases (τ * t) (((τ⁻¹ : ℝ) : ℂ) • (𝓕 g : Wave V)) =
      -I • phases (τ * t) (𝓕 g) := by
    have hτ' : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ
    rw [mul_one, map_smul, ← algebraMap_smul ℂ τ, Complex.coe_algebraMap, smul_smul, smul_smul]
    congr 1
    push_cast
    field_simp
  rw [e, map_smul]

/-! ### Modes with a kinetic energy -/

lemma IsKinetic.smul {τ : ℝ} {f g : Wave V} (h : IsKinetic τ f g) (c : ℂ) :
    IsKinetic τ (c • f) (c • g) := by
  unfold IsKinetic
  rw [fourier_smul, fourier_smul]
  filter_upwards [Lp.coeFn_smul c (𝓕 f : Wave V), Lp.coeFn_smul c (𝓕 g : Wave V), h]
    with ξ h1 h2 h3
  rw [h1, h2, Pi.smul_apply, Pi.smul_apply, h3, smul_eq_mul, smul_eq_mul]
  ring

lemma IsKinetic.add {τ : ℝ} {f f' g g' : Wave V} (h : IsKinetic τ f g) (h' : IsKinetic τ f' g') :
    IsKinetic τ (f + f') (g + g') := by
  unfold IsKinetic
  rw [FourierAdd.fourier_add, FourierAdd.fourier_add]
  filter_upwards [Lp.coeFn_add (𝓕 f : Wave V) (𝓕 f'), Lp.coeFn_add (𝓕 g : Wave V) (𝓕 g'), h, h']
    with ξ h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4]
  ring

lemma IsKinetic.rate {τ : ℝ} {f g : Wave V} (h : IsKinetic 1 f g) :
    IsKinetic τ f ((τ : ℂ) • g) := by
  unfold IsKinetic
  rw [fourier_smul]
  filter_upwards [Lp.coeFn_smul (τ : ℂ) (𝓕 g : Wave V), h] with ξ h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  push_cast
  ring

/-- Smooth waves have a kinetic energy. -/
lemma isKinetic_smooth (f : 𝓢(V, ℂ)) : ∃ g, IsKinetic 1 (f.toLp 2) g := by
  have hg : Function.HasTemperateGrowth fun ξ : V => ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by fun_prop
  refine ⟨(𝓕⁻ (smulLeftCLM ℂ (fun ξ : V => ((‖ξ‖ ^ 2 : ℝ) : ℂ)) (𝓕 f))).toLp 2, ?_⟩
  unfold IsKinetic
  rw [toLp_fourier_eq, toLp_fourier_eq, fourier_fourierInv_eq]
  filter_upwards [(smulLeftCLM ℂ (fun ξ : V => ((‖ξ‖ ^ 2 : ℝ) : ℂ)) (𝓕 f)).coeFn_toLp 2 volume,
    (𝓕 f).coeFn_toLp 2 volume] with ξ h1 h2
  rw [h1, h2, smulLeftCLM_apply_apply hg, smul_eq_mul, one_mul]

variable (V) in
/-- The waves with a finite kinetic energy. -/
def kinetic : Submodule ℂ (Wave V) where
  carrier := {f | ∃ g, IsKinetic 1 f g}
  add_mem' := fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g + g', h.add h'⟩
  zero_mem' := ⟨0, by simpa using (isKinetic_smooth (0 : 𝓢(V, ℂ))).choose_spec.smul 0⟩
  smul_mem' := fun c _ ⟨g, h⟩ => ⟨c • g, h.smul c⟩

variable (V) in
/-- **There is a basis of waves that all have a kinetic energy.** -/
theorem exists_kinetic_basis : ∃ (N : Set ℕ) (u : HilbertBasis N ℂ (Wave V)),
    ∀ τ n, ∃ g, IsKinetic τ (u n) g := by
  have : Nonempty (kinetic V) := ⟨0⟩
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have := Lp.SecondCountableTopology (p := 2) (E := ℂ) (μ := (volume : Measure V))
  have : TopologicalSpace.SeparableSpace (kinetic V) := inferInstance
  let f : ℕ → Wave V := fun n => (TopologicalSpace.denseSeq (kinetic V) n : Wave V)
  have hf : ∀ n, f n ∈ kinetic V := fun n => (TopologicalSpace.denseSeq (kinetic V) n).2
  have hd : Dense (kinetic V : Set (Wave V)) :=
    (ShortRange.dense_smooth (V := V)).mono (by rintro _ ⟨g, rfl⟩; exact isKinetic_smooth g)
  have hs : ⊤ ≤ (Submodule.span ℂ (range f)).topologicalClosure := by
    intro x _
    have h1 : x ∈ closure (kinetic V : Set (Wave V)) := hd x
    refine closure_minimal (fun y hy => ?_) isClosed_closure h1
    have h2 := map_mem_closure continuous_subtype_val
      ((TopologicalSpace.denseRange_denseSeq (kinetic V)) ⟨y, hy⟩)
      (t := (Submodule.span ℂ (range f) : Set (Wave V))) (by
        rintro _ ⟨n, rfl⟩
        exact Submodule.subset_span ⟨n, rfl⟩)
    exact h2
  let e := InnerProductSpace.gramSchmidtNormed ℂ f
  let N : Set ℕ := {n | e n ≠ 0}
  have ho : Orthonormal ℂ fun n : N => e n := InnerProductSpace.gramSchmidtNormed_orthonormal' f
  have hr : Submodule.span ℂ (range fun n : N => e n) = Submodule.span ℂ (range f) := by
    have h1 : Submodule.span ℂ (range e) = Submodule.span ℂ (range f) := by
      rw [InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt]
    rw [← h1]
    refine le_antisymm (Submodule.span_mono (by rintro _ ⟨n, rfl⟩; exact ⟨n, rfl⟩))
      (Submodule.span_le.2 ?_)
    rintro _ ⟨n, rfl⟩
    by_cases h : e n = 0
    · rw [h]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨n, h⟩, rfl⟩
  have hk : ∀ n, e n ∈ kinetic V := fun n => by
    have h1 : e n ∈ Submodule.span ℂ (range f) := by
      rw [← InnerProductSpace.span_gramSchmidt ℂ f,
        ← InnerProductSpace.span_gramSchmidtNormed_range]
      exact Submodule.subset_span ⟨n, rfl⟩
    exact Submodule.span_le.2 (by rintro _ ⟨m, rfl⟩; exact hf m) h1
  refine ⟨N, HilbertBasis.mk ho (by rw [hr]; exact hs), fun τ n => ?_⟩
  rw [HilbertBasis.coe_mk]
  obtain ⟨g, hg⟩ := hk n
  exact ⟨_, hg.rate⟩

end

end PhyslibQuantumMechanics.Dynamics.FreeWaves
