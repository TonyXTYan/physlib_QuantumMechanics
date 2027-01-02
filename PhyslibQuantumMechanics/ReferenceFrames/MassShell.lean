/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Physlib.Relativity.LorentzGroup.Boosts.Apply

/-!
# The mass shell of a relativistic particle on a line, and its rapidity

## Overview

A free particle of mass `m` that moves along one line has the momentum `p` and the energy
`E(p) = √((pc)² + (mc²)²)`. Its states are square-integrable for the measure `dp / E(p)`, which is the
same for every observer. With the rapidity `η`, where `p = m c sinh η`, that measure is `dη` up to a
constant, and a Lorentz boost is a shift of `η`.

## Key results

* `energy_momentum` : `E(m c sinh η) = m c² cosh η`.
* `shell`, `measurePreserving_rapidity` : **the invariant measure `c dp / E(p)` is the measure `dη`.**
* `boost_momentum`, `boost_energy` : Physlib's Lorentz boost with the velocity `tanh χ` takes the
  particle of rapidity `η` to the one of rapidity `η - χ`.
* `transport` : a bijection that keeps the measure gives a unitary between the two `L²` spaces.

## Hypotheses

The mass and the speed of light are positive. A particle without mass has no rest frame, and is not
covered.
-/

namespace PhyslibQuantumMechanics.ReferenceFrames.Relativistic

open MeasureTheory Real
open scoped ENNReal

/-! ## A. Energy, momentum and rapidity -/

/-- The energy of a free particle of mass `m` and momentum `p`. -/
noncomputable def energy (m c p : ℝ) : ℝ := √((p * c) ^ 2 + (m * c ^ 2) ^ 2)

/-- The momentum of a particle of mass `m` and rapidity `η`. Its velocity is `c tanh η`. -/
noncomputable def momentum (m c η : ℝ) : ℝ := m * c * sinh η

/-- The rapidity of a particle of mass `m` and momentum `p`. -/
noncomputable def rapidity (m c p : ℝ) : ℝ := arsinh (p / (m * c))

variable {m c : ℝ}

theorem energy_pos (hm : 0 < m) (hc : 0 < c) (p : ℝ) : 0 < energy m c p :=
  sqrt_pos.2 (by positivity)

/-- **Energy and rapidity**: `E = m c² cosh η`. -/
theorem energy_momentum (hm : 0 < m) (hc : 0 < c) (η : ℝ) :
    energy m c (momentum m c η) = m * c ^ 2 * cosh η := by
  have h : (momentum m c η * c) ^ 2 + (m * c ^ 2) ^ 2 = (m * c ^ 2 * cosh η) ^ 2 := by
    rw [momentum, mul_pow (m * c ^ 2), cosh_sq]; ring
  rw [energy, h, sqrt_sq (mul_nonneg (by positivity) (cosh_pos η).le)]

theorem rapidity_momentum (hm : 0 < m) (hc : 0 < c) (η : ℝ) :
    rapidity m c (momentum m c η) = η := by
  rw [rapidity, momentum, mul_div_cancel_left₀ _ (by positivity), arsinh_sinh]

theorem momentum_rapidity (hm : 0 < m) (hc : 0 < c) (p : ℝ) :
    momentum m c (rapidity m c p) = p := by
  rw [rapidity, momentum, sinh_arsinh, mul_div_cancel₀ _ (by positivity)]

/-- The velocity is `c tanh η = p c² / E`. -/
theorem velocity_momentum (hm : 0 < m) (hc : 0 < c) (η : ℝ) :
    momentum m c η * c ^ 2 / energy m c (momentum m c η) = c * tanh η := by
  have := (cosh_pos η).ne'
  rw [energy_momentum hm hc, momentum, tanh_eq_sinh_div_cosh]
  field_simp

/-- `rapidity` as a measurable equivalence from momenta to rapidities. -/
noncomputable def rapidityEquiv (hm : 0 < m) (hc : 0 < c) : ℝ ≃ᵐ ℝ where
  toFun := rapidity m c
  invFun := momentum m c
  left_inv := momentum_rapidity hm hc
  right_inv := rapidity_momentum hm hc
  measurable_toFun := (continuous_arsinh.comp (continuous_id.div_const _)).measurable
  measurable_invFun := (continuous_const.mul continuous_sinh).measurable

@[simp] theorem rapidityEquiv_apply (hm : 0 < m) (hc : 0 < c) (p : ℝ) :
    rapidityEquiv hm hc p = rapidity m c p := rfl

@[simp] theorem rapidityEquiv_symm_apply (hm : 0 < m) (hc : 0 < c) (η : ℝ) :
    (rapidityEquiv hm hc).symm η = momentum m c η := rfl

/-! ## B. The invariant measure -/

/-- **The invariant measure** `c dp / E(p)` on the momenta of a particle of mass `m`. Textbooks use
`dp / (2 E)`, which differs by a constant. -/
noncomputable def shell (m c : ℝ) : Measure ℝ :=
  volume.withDensity fun p => ENNReal.ofReal (c / energy m c p)

theorem hasDerivAt_rapidity (hm : 0 < m) (hc : 0 < c) (p : ℝ) :
    HasDerivAt (rapidity m c) (c / energy m c p) p := by
  have h := ((hasDerivAt_id p).div_const (m * c)).arsinh
  have e : energy m c p = m * c ^ 2 * √(1 + (p / (m * c)) ^ 2) := by
    rw [energy, ← sqrt_sq (by positivity : 0 ≤ m * c ^ 2), ← sqrt_mul (sq_nonneg _),
      sqrt_sq (by positivity : 0 ≤ m * c ^ 2)]
    congr 1; field_simp; ring
  have hs : 0 < √(1 + (p / (m * c)) ^ 2) := sqrt_pos.2 (by positivity)
  have e' : c / energy m c p = (√(1 + (id p / (m * c)) ^ 2))⁻¹ • (1 / (m * c)) := by
    rw [e]
    simp only [id, smul_eq_mul]
    field_simp
  rw [e']
  exact h

/-- **The invariant measure is the measure `dη` on rapidities.** -/
theorem measurePreserving_rapidity (hm : 0 < m) (hc : 0 < c) :
    MeasurePreserving (rapidityEquiv hm hc) (shell m c) volume := by
  refine ⟨(rapidityEquiv hm hc).measurable, ?_⟩
  have h := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure ℝ) (s := Set.univ)
    (f := rapidity m c) MeasurableSet.univ.nullMeasurableSet
    (fun p _ => (hasDerivAt_rapidity hm hc p).hasFDerivAt.hasFDerivWithinAt)
    (rapidityEquiv hm hc).injective.injOn
  have hu : rapidity m c '' Set.univ = Set.univ :=
    Set.image_univ_of_surjective (rapidityEquiv hm hc).surjective
  simp only [Measure.restrict_univ, ContinuousLinearMap.det_toSpanSingleton, hu,
    abs_of_pos (div_pos hc (energy_pos hm hc _))] at h
  exact h

instance : SFinite (shell m c) := by unfold shell; infer_instance

/-! ## C. Lorentz boosts are shifts of the rapidity -/

section Boost
open Lorentz LorentzGroup

theorem abs_tanh_lt_one' (χ : ℝ) : |tanh χ| < 1 :=
  abs_lt.2 ⟨neg_one_lt_tanh χ, tanh_lt_one χ⟩

theorem γ_tanh (χ : ℝ) : γ (tanh χ) = cosh χ := by
  have hp := cosh_pos χ
  have h : 1 - tanh χ ^ 2 = (1 / cosh χ) ^ 2 := by
    rw [tanh_eq_sinh_div_cosh]; field_simp; linarith [cosh_sq χ]
  rw [γ, h, sqrt_sq (by positivity), one_div_one_div]

variable {d : ℕ} (i : Fin d) (χ η : ℝ) (P : Vector d)

/-- **The momentum after a boost.** `P` is the energy-momentum vector `(E/c, p)`. In the frame that
moves with the velocity `c tanh χ` the momentum along that axis has the rapidity `η - χ`. -/
theorem boost_momentum (h0 : P (Sum.inl 0) = m * c * cosh η) (h1 : P (Sum.inr i) = momentum m c η) :
    (boost i (tanh χ) (abs_tanh_lt_one' χ) • P) (Sum.inr i) = momentum m c (η - χ) := by
  have := (cosh_pos χ).ne'
  rw [Vector.boost_inr_self_eq, h0, h1, γ_tanh, momentum, momentum, sinh_sub, tanh_eq_sinh_div_cosh]
  field_simp

/-- The energy after a boost, `E'/c = m c cosh (η - χ)`. -/
theorem boost_energy (h0 : P (Sum.inl 0) = m * c * cosh η) (h1 : P (Sum.inr i) = momentum m c η) :
    (boost i (tanh χ) (abs_tanh_lt_one' χ) • P) (Sum.inl 0) = m * c * cosh (η - χ) := by
  have := (cosh_pos χ).ne'
  rw [Vector.boost_time_eq, h0, h1, γ_tanh, momentum, cosh_sub, tanh_eq_sinh_div_cosh]
  field_simp

end Boost

/-! ## D. A bijection that keeps the measure gives a unitary -/

section Transport
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The unitary `ψ ↦ ψ ∘ e⁻¹` of a bijection that takes the measure `μ` to `ν`. -/
noncomputable def transport (e : α ≃ᵐ β) (h : MeasurePreserving e μ ν) :
    Lp F 2 μ ≃ₗᵢ[ℂ] Lp F 2 ν where
  toFun := Lp.compMeasurePreservingₗᵢ ℂ e.symm (h.symm e)
  map_add' := map_add _
  map_smul' := map_smul _
  invFun := Lp.compMeasurePreserving e h
  left_inv ψ := by
    change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ ψ) = ψ
    ext1
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving e.symm (h.symm e) ψ) h,
      h.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving ψ (h.symm e))] with x h1 h2
    simpa using h1.trans h2
  right_inv ψ := by
    change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ ψ) = ψ
    ext1
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving e h ψ) (h.symm e),
      (h.symm e).quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving ψ h)] with x h1 h2
    simpa using h1.trans h2
  norm_map' := LinearIsometry.norm_map _

theorem transport_ae (e : α ≃ᵐ β) (h : MeasurePreserving e μ ν) (ψ : Lp F 2 μ) :
    transport e h ψ =ᵐ[ν] fun y => ψ (e.symm y) :=
  Lp.coeFn_compMeasurePreserving ψ (h.symm e)

theorem transport_symm_ae (e : α ≃ᵐ β) (h : MeasurePreserving e μ ν) (ψ : Lp F 2 ν) :
    (transport e h).symm ψ =ᵐ[μ] fun x => ψ (e x) :=
  Lp.coeFn_compMeasurePreserving ψ h

/-- Two such unitaries in a row. -/
theorem transport_transport {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ} (e : α ≃ᵐ β)
    (h : MeasurePreserving e μ ν) (e' : β ≃ᵐ γ) (h' : MeasurePreserving e' ν ρ)
    (h'' : MeasurePreserving (e.trans e') μ ρ) (ψ : Lp F 2 μ) :
    transport e' h' (transport e h ψ) = transport (e.trans e') h'' ψ := by
  ext1
  filter_upwards [transport_ae e' h' (transport e h ψ),
    (h'.symm e').quasiMeasurePreserving.ae (transport_ae e h ψ),
    transport_ae (e.trans e') h'' ψ] with x h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

theorem transport_congr {e e' : α ≃ᵐ β} (he : e = e') (h : MeasurePreserving e μ ν)
    (h' : MeasurePreserving e' μ ν) (ψ : Lp F 2 μ) : transport e h ψ = transport e' h' ψ := by
  subst he; rfl

end Transport

end PhyslibQuantumMechanics.ReferenceFrames.Relativistic
