/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.StrongForce
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Any number of particles with forces of any strength

## Overview

Many particles with forces between each two of them have many ways to end up: all free, or some of
them bound in groups. This file treats the case where all end up free. It shows that every free
motion of all the particles is the end of exactly one collision, and the beginning of exactly one,
whatever the strength of the forces. The proof follows a free wave. Two particles with different
velocities separate, so the force between them soon stops.

## Key results

* `position_evolve` : the position of a free wave grows with its velocity.
* `exists_slab_le` : the share of a wave between two particles near each other falls off like
  `1/t²`.
* `hasOutgoing_slabs` : a potential that falls off in some direction each lets free waves escape.
* `Particles`, `Particles.collision` : any number of particles with a potential for each two.
* `Particles.attracting` : an example with any strength.
* `Particles.existsUnique_tendsto` : **every free motion of all particles is the end of exactly one
  collision**, `Particles.existsUnique_tendsto_atBot` : and the beginning of exactly one.

## Hypotheses

Finitely many particles in any dimension except zero. The positions are weighted by the masses, as
usual: particle `i` is at `√τᵢ yᵢ` with `τᵢ = 2π²ħ/mᵢ`, and then all move with the same rate in `y`.
The potential between two particles is measurable and at most `c/(1 + r²)` for some `c`, however
large. What is not proved: that every motion ends like this, or in free particles and bound groups.
For three or more particles with strong forces that is a much harder theorem.
-/

namespace PhyslibQuantumMechanics.Dynamics.ManyParticles

open Filter MeasureTheory Set Metric FourierTransform SchwartzMap LineDeriv FreeWaves
open OutgoingWaves StrongForce Collision
open scoped Topology ENNReal ContDiff InnerProductSpace ComplexConjugate

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-! ### The position of a free wave -/

/-- Multiplying by the coordinate along `m`. -/
def along (m : X) (u : 𝓢(X, ℂ)) : 𝓢(X, ℂ) := smulLeftCLM ℂ (inner ℝ · m) u

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
lemma along_apply (m : X) (u : 𝓢(X, ℂ)) (x : X) : along m u x = ⟪x, m⟫_ℝ • u x :=
  smulLeftCLM_apply_apply (coord_growth m) u x

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
lemma smulLeft_smul {g : X → ℝ} (hg : g.HasTemperateGrowth) (c : ℂ) (u : 𝓢(X, ℂ)) :
    smulLeftCLM ℂ g (c • u) = c • smulLeftCLM ℂ g u := by
  ext x
  rw [smulLeftCLM_apply_apply hg, smul_apply, smul_apply, smulLeftCLM_apply_apply hg, smul_comm]

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
lemma along_smul (m : X) (c : ℂ) (u : 𝓢(X, ℂ)) : along m (c • u) = c • along m u :=
  smulLeft_smul (coord_growth m) c u

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
lemma along_sub (m : X) (u v : 𝓢(X, ℂ)) : along m (u - v) = along m u - along m v :=
  map_sub (smulLeftCLM ℂ (inner ℝ · m)) u v

/-- The wave vector along `m`, as a map. -/
def speed (m : X) (u : 𝓢(X, ℂ)) : 𝓢(X, ℂ) := 𝓕⁻ (along m (𝓕 u))

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
/-- The product rule for a factor on a smooth wave. -/
lemma lineDeriv_phase (θ : ℝ) (m : X) (w : 𝓢(X, ℂ)) :
    (∂_{m} (phaseSmooth θ w) : 𝓢(X, ℂ)) = phaseSmooth θ (∂_{m} w) +
      (-(2 * θ * Complex.I) : ℂ) • phaseSmooth θ (along m w) := by
  ext ξ
  have h1 : HasFDerivAt (phase θ : X → ℂ)
      ((phase θ ξ * (-(2 * θ) * Complex.I)) • (Complex.ofRealCLM ∘L innerSL ℝ ξ)) ξ := by
    have h2 : HasFDerivAt (fun ξ : X => ‖ξ‖ ^ 2) (2 • innerSL ℝ ξ) ξ :=
      (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt
    have h3 := ((Complex.ofRealCLM.hasFDerivAt.comp ξ ((h2.const_mul θ).neg)).mul_const
      Complex.I).cexp
    refine h3.congr_fderiv ?_
    ext v
    simp [phase]
    ring
  have h2 : HasFDerivAt (fun ξ => phase θ ξ * w ξ) _ ξ := h1.mul (w.hasFDerivAt ξ)
  have h3 : (phaseSmooth θ w : X → ℂ) = fun ξ => phase θ ξ * w ξ := by
    funext ξ
    rw [phaseSmooth, smulLeftCLM_apply_apply (phase_growth θ), smul_eq_mul]
  rw [lineDerivOp_apply_eq_fderiv, h3, h2.fderiv]
  change _ = phaseSmooth θ (∂_{m} w) ξ + (-(2 * θ * Complex.I) : ℂ) • phaseSmooth θ (along m w) ξ
  rw [phaseSmooth, phaseSmooth, smulLeftCLM_apply_apply (phase_growth θ),
    smulLeftCLM_apply_apply (phase_growth θ), along_apply, lineDerivOp_apply_eq_fderiv]
  simp
  ring

lemma along_fourierInv (m : X) (w : 𝓢(X, ℂ)) :
    (2 * Real.pi * Complex.I) • along m (𝓕⁻ w) = -𝓕⁻ (∂_{m} w : 𝓢(X, ℂ)) := by
  rw [fourierInv_lineDerivOp_eq, neg_smul, neg_neg]
  rfl

/-- **The position of a free wave grows with its velocity.** -/
theorem position_evolve (θ : ℝ) (m : X) (u : 𝓢(X, ℂ)) :
    (θ : ℂ) • evolveSmooth θ (speed m u) =
      (Real.pi : ℂ) • (along m (evolveSmooth θ u) - evolveSmooth θ (along m u)) := by
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h1 : (2 * Real.pi * Complex.I) • along m (evolveSmooth θ u) =
      (2 * Real.pi * Complex.I) • evolveSmooth θ (along m u) +
        (2 * θ * Complex.I : ℂ) • evolveSmooth θ (speed m u) := by
    rw [evolveSmooth, along_fourierInv, lineDeriv_phase, lineDerivOp_fourier_eq,
      FourierTransform.fourierInv_add, FourierTransform.fourierInv_smul]
    have h2 : phaseSmooth θ (𝓕 (-(2 * Real.pi * Complex.I) •
        smulLeftCLM ℂ (inner ℝ · m) u)) = -(2 * Real.pi * Complex.I) •
          phaseSmooth θ (𝓕 (along m u)) := by
      rw [FourierTransform.fourier_smul, phaseSmooth, map_smul]
      rfl
    rw [h2, FourierTransform.fourierInv_smul, evolveSmooth, evolveSmooth, speed,
      FourierTransform.fourier_fourierInv_eq]
    module
  have h3 : (2 * Complex.I : ℂ) ≠ 0 := by simp
  refine smul_right_injective _ h3 ?_
  simp only [smul_smul, smul_sub]
  have h4 := eq_sub_of_add_eq' h1.symm
  calc (2 * Complex.I * θ : ℂ) • evolveSmooth θ (speed m u)
      = (2 * θ * Complex.I : ℂ) • evolveSmooth θ (speed m u) := by congr 1; ring
    _ = _ := by rw [h4]; congr 2 <;> ring

/-- A wave vector and a position along the same direction don't commute. -/
lemma along_speed (m : X) (u : 𝓢(X, ℂ)) : along m (speed m u) =
    speed m (along m u) - ((‖m‖ ^ 2 : ℝ) / (2 * Real.pi * Complex.I) : ℂ) • u := by
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  refine smul_right_injective _ hpi ?_
  simp only
  have h1 : (∂_{m} (along m (𝓕 u)) : 𝓢(X, ℂ)) =
      ((‖m‖ ^ 2 : ℝ) : ℂ) • 𝓕 u + along m (∂_{m} (𝓕 u)) := by
    ext ξ
    have h2 : HasFDerivAt (fun ξ : X => ⟪ξ, m⟫_ℝ) ((innerSL ℝ).flip m) ξ :=
      ((innerSL ℝ).flip m).hasFDerivAt
    have h3 : HasFDerivAt (fun ξ : X => ⟪ξ, m⟫_ℝ • (𝓕 u : 𝓢(X, ℂ)) ξ) _ ξ :=
      h2.smul ((𝓕 u : 𝓢(X, ℂ)).hasFDerivAt ξ)
    have h4 : (along m (𝓕 u) : X → ℂ) = fun ξ => ⟪ξ, m⟫_ℝ • (𝓕 u : 𝓢(X, ℂ)) ξ :=
      funext fun ξ => along_apply m _ ξ
    rw [lineDerivOp_apply_eq_fderiv, h4, h3.fderiv]
    change _ = ((‖m‖ ^ 2 : ℝ) : ℂ) • (𝓕 u : 𝓢(X, ℂ)) ξ + along m (∂_{m} (𝓕 u : 𝓢(X, ℂ))) ξ
    rw [along_apply,
      lineDerivOp_apply_eq_fderiv]
    have e : innerSL ℝ m m = ‖m‖ ^ 2 := real_inner_self_eq_norm_sq m
    simp
    rw [e]
    push_cast
    ring
  rw [speed, along_fourierInv, h1, lineDerivOp_fourier_eq, FourierTransform.fourierInv_add,
    FourierTransform.fourierInv_smul, FourierTransform.fourierInv_fourier_eq, smul_sub, smul_smul,
    mul_div_cancel₀ _ hpi]
  have h5 : along m (𝓕 (-(2 * Real.pi * Complex.I) • smulLeftCLM ℂ (inner ℝ · m) u)) =
      -(2 * Real.pi * Complex.I) • along m (𝓕 (along m u)) := by
    rw [FourierTransform.fourier_smul, along_smul]
    rfl
  rw [h5, FourierTransform.fourierInv_smul, speed]
  module

/-! ### A wave leaves every slab -/

/-- The share of a wave in the slab near the plane at right angles to `m`. -/
def slab (m x : X) : ℝ := (1 + ⟪x, m⟫_ℝ ^ 2)⁻¹

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
lemma slab_pos (m x : X) : 0 < slab m x := by unfold slab; positivity

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
lemma slab_mul_le (m x : X) :
    slab m x ≤ 1 ∧ slab m x * |⟪x, m⟫_ℝ| ≤ 1 ∧ slab m x * (|⟪x, m⟫_ℝ| * |⟪x, m⟫_ℝ|) ≤ 1 := by
  set r := ⟪x, m⟫_ℝ with hr
  have h : 0 < 1 + r ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg r])
  · rw [slab, ← hr, inv_mul_le_iff₀ h, mul_one, ← sq_abs]
    nlinarith [sq_nonneg (|r| - 1)]
  · rw [slab, ← hr, inv_mul_le_iff₀ h, mul_one, abs_mul_abs_self]
    nlinarith

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
lemma continuous_slab (m : X) : Continuous (slab m) := by
  unfold slab
  have h : Continuous fun x : X => 1 + ⟪x, m⟫_ℝ ^ 2 :=
    continuous_const.add ((continuous_id.inner continuous_const).pow 2)
  exact h.inv₀ fun x => (by positivity : (0 : ℝ) < 1 + ⟪x, m⟫_ℝ ^ 2).ne'

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
lemma norm_slab_ofReal_le (m x : X) : ‖(slab m x : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (slab_pos m x).le]
  exact (slab_mul_le m x).1

/-- The share in the slab as a map. -/
def slabMap (m : X) : Wave X →L[ℂ] Wave X :=
  times (fun x => (slab m x : ℂ)) 1
    (Complex.continuous_ofReal.comp (continuous_slab m)).aestronglyMeasurable
    (norm_slab_ofReal_le m)

lemma slabMap_ae (m : X) (f : Wave X) :
    ∀ᵐ x, (slabMap m f : Wave X) x = (slab m x : ℂ) * f x := times_ae _ _ f

lemma norm_slabMap_le (m : X) (x : Wave X) : ‖slabMap m x‖ ≤ ‖x‖ :=
  (norm_times_apply_le _ _ x).trans_eq (one_mul _)

/-- The size of a smooth wave. -/
def amount (u : 𝓢(X, ℂ)) : ℝ := ‖(u.toLp 2 : Wave X)‖

lemma amount_evolve (θ : ℝ) (u : 𝓢(X, ℂ)) : amount (evolveSmooth θ u) = amount u := by
  rw [amount, ← drift_smooth, LinearIsometryEquiv.norm_map, amount]

lemma amount_nonneg (u : 𝓢(X, ℂ)) : 0 ≤ amount u := norm_nonneg _

lemma toLp_add (u v : 𝓢(X, ℂ)) : ((u + v).toLp 2 : Wave X) =
    (u.toLp 2 : Wave X) + (v.toLp 2 : Wave X) :=
  map_add (toLpCLM ℂ (E := X) ℂ 2 volume) u v

lemma toLp_sub (u v : 𝓢(X, ℂ)) : ((u - v).toLp 2 : Wave X) =
    (u.toLp 2 : Wave X) - (v.toLp 2 : Wave X) :=
  map_sub (toLpCLM ℂ (E := X) ℂ 2 volume) u v

lemma toLp_smul (c : ℂ) (u : 𝓢(X, ℂ)) : ((c • u).toLp 2 : Wave X) = c • (u.toLp 2 : Wave X) :=
  map_smul (toLpCLM ℂ (E := X) ℂ 2 volume) c u

/-- How much of a smooth wave is in the slab. -/
def inside (m : X) (u : 𝓢(X, ℂ)) : ℝ := ‖slabMap m (u.toLp 2 : Wave X)‖

lemma inside_le {f u : 𝓢(X, ℂ)} (m : X) (h : ∀ x, slab m x * ‖f x‖ ≤ ‖u x‖) :
    inside m f ≤ amount u := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [slabMap_ae m (f.toLp 2 : Wave X), f.coeFn_toLp 2 volume,
    u.coeFn_toLp 2 volume] with x h1 h2 h3
  rw [h1, h2, h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg (slab_pos m x).le]
  exact h x

lemma inside_smul (m : X) (c : ℂ) (u : 𝓢(X, ℂ)) : inside m (c • u) = ‖c‖ * inside m u := by
  rw [inside, toLp_smul, map_smul, norm_smul, inside]

lemma inside_sub_le (m : X) (u v : 𝓢(X, ℂ)) : inside m (u - v) ≤ inside m u + inside m v := by
  rw [inside, toLp_sub, map_sub]
  exact norm_sub_le _ _

lemma inside_evolve_le (m : X) (θ : ℝ) (u : 𝓢(X, ℂ)) : inside m (evolveSmooth θ u) ≤ amount u := by
  rw [← amount_evolve θ u]
  exact inside_le m fun x => mul_le_of_le_one_left (norm_nonneg _) (slab_mul_le m x).1

lemma inside_along_le (m : X) (θ : ℝ) (u : 𝓢(X, ℂ)) :
    inside m (along m (evolveSmooth θ u)) ≤ amount u := by
  rw [← amount_evolve θ u]
  refine inside_le m fun x => ?_
  rw [along_apply, norm_smul, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) (slab_mul_le m x).2.1

lemma inside_along_along_le (m : X) (θ : ℝ) (u : 𝓢(X, ℂ)) :
    inside m (along m (along m (evolveSmooth θ u))) ≤ amount u := by
  rw [← amount_evolve θ u]
  refine inside_le m fun x => ?_
  rw [along_apply, along_apply, norm_smul, norm_smul, Real.norm_eq_abs, ← mul_assoc |_|,
    ← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) (slab_mul_le m x).2.2

/-- One step of the decay: a wave that is a difference of two, divided by the time. -/
lemma inside_step (m : X) {θ : ℝ} (hθ : θ ≠ 0) {f g h : 𝓢(X, ℂ)}
    (e : (θ : ℂ) • f = (Real.pi : ℂ) • (g - h)) {a b : ℝ} (ha : inside m g ≤ a)
    (hb : inside m h ≤ b) : inside m f ≤ Real.pi * |θ|⁻¹ * (a + b) := by
  have h1 : |θ| * inside m f = Real.pi * inside m (g - h) := by
    have h2 := congrArg (inside m) e
    rw [inside_smul, inside_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg Real.pi_pos.le] at h2
    exact h2
  have hθ' : 0 < |θ| := abs_pos.2 hθ
  have h3 : inside m f = Real.pi * |θ|⁻¹ * inside m (g - h) := by
    rw [mul_right_comm, ← h1]
    field_simp
  rw [h3]
  have h4 := (inside_sub_le m g h).trans (add_le_add ha hb)
  gcongr

/-- How much of a free wave with a velocity along `m` is left in the slab. -/
lemma inside_speed_le (m : X) {θ : ℝ} (hθ : θ ≠ 0) (u : 𝓢(X, ℂ)) :
    inside m (evolveSmooth θ (speed m u)) ≤ Real.pi * |θ|⁻¹ * (amount u + amount (along m u)) :=
  inside_step m hθ (position_evolve θ m u) (inside_along_le m θ u)
    (inside_evolve_le m θ (along m u))

/-- The same with one more factor of the position. -/
lemma inside_along_speed_le (m : X) {θ : ℝ} (hθ : θ ≠ 0) (u : 𝓢(X, ℂ)) :
    inside m (along m (evolveSmooth θ (speed m u))) ≤
      Real.pi * |θ|⁻¹ * (amount u + amount (along m u)) := by
  refine inside_step m hθ ?_ (inside_along_along_le m θ u) (inside_along_le m θ (along m u))
  rw [← along_smul, position_evolve, along_smul, along_sub]

lemma evolveSmooth_sub_smul (θ : ℝ) (c : ℂ) (u v : 𝓢(X, ℂ)) :
    evolveSmooth θ (u - c • v) = evolveSmooth θ u - c • evolveSmooth θ v := by
  simp only [evolveSmooth, phaseSmooth, sub_eq_add_neg, ← neg_smul,
    FourierTransform.fourier_add, FourierTransform.fourier_smul, map_add, map_smul,
    FourierTransform.fourierInv_add, FourierTransform.fourierInv_smul]

/-- **The share of a wave in the slab falls off like `1/θ²`**, if the wave has no part without a
velocity along `m`. -/
theorem exists_slab_le (m : X) (g : 𝓢(X, ℂ)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : ℝ, θ ≠ 0 →
    ‖slabMap m (drift θ ((speed m (speed m (speed m g))).toLp 2 : Wave X))‖ ≤ C * (θ ^ 2)⁻¹ := by
  obtain ⟨v, hv⟩ : ∃ v, v = speed m g := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, κ = ((‖m‖ ^ 2 : ℝ) / (2 * Real.pi * Complex.I) : ℂ) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = amount v + amount (along m v) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = amount (along m v) + amount (along m (along m v)) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = amount g + amount (along m g) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := ha ▸ add_nonneg (amount_nonneg _) (amount_nonneg _)
  have hb0 : 0 ≤ b := hb ▸ add_nonneg (amount_nonneg _) (amount_nonneg _)
  have hc0 : 0 ≤ c := hc ▸ add_nonneg (amount_nonneg _) (amount_nonneg _)
  refine ⟨Real.pi * (Real.pi * a + (Real.pi * b + ‖κ‖ * (Real.pi * c))), by positivity,
    fun θ hθ => ?_⟩
  have h2 : inside m (along m (evolveSmooth θ (speed m v))) ≤ Real.pi * |θ|⁻¹ * a :=
    ha ▸ inside_along_speed_le m hθ v
  have h3 : inside m (evolveSmooth θ (speed m (along m v))) ≤ Real.pi * |θ|⁻¹ * b :=
    hb ▸ inside_speed_le m hθ (along m v)
  have h4 : inside m (evolveSmooth θ v) ≤ Real.pi * |θ|⁻¹ * c := by
    rw [hv, hc]
    exact inside_speed_le m hθ g
  have h5 : inside m (evolveSmooth θ (along m (speed m v))) ≤
      Real.pi * |θ|⁻¹ * b + ‖κ‖ * (Real.pi * |θ|⁻¹ * c) := by
    rw [along_speed, ← hκ, evolveSmooth_sub_smul]
    refine (inside_sub_le m _ _).trans (add_le_add h3 ?_)
    rw [inside_smul]
    gcongr
  have h6 := inside_step m hθ (position_evolve θ m (speed m v)) h2 h5
  rw [drift_smooth, ← hv]
  refine h6.trans (le_of_eq ?_)
  rw [← sq_abs θ, sq, mul_inv]
  ring

/-! ### Waves that leave every slab -/

section Slabs

variable {ι : Type*} [Fintype ι] (m : ι → X)

/-- The product of the velocities along the directions `m a` for `a` in `s`, each cubed. -/
def paces (s : Finset ι) (ξ : X) : ℝ := ∏ a ∈ s, ⟪ξ, m a⟫_ℝ ^ 3

omit [Fintype ι] in
omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
lemma paces_growth (s : Finset ι) : (paces m s : X → ℝ).HasTemperateGrowth := by
  classical
  induction s using Finset.induction with
  | empty =>
    have h1 : (paces m ∅ : X → ℝ) = fun _ => 1 := by
      funext ξ
      rw [paces, Finset.prod_empty]
    rw [h1]
    exact Function.HasTemperateGrowth.const 1
  | insert a s ha ih =>
    have h1 : (paces m (insert a s) : X → ℝ) = fun ξ => ⟪ξ, m a⟫_ℝ ^ 3 * paces m s ξ := by
      funext ξ
      rw [paces, Finset.prod_insert ha, paces]
    rw [h1]
    exact ((coord_growth (m a)).pow 3).mul ih

/-- A wave without parts that are slow in one of the directions. -/
def moving (w : 𝓢(X, ℂ)) : 𝓢(X, ℂ) := 𝓕⁻ (smulLeftCLM ℂ (paces m Finset.univ) w)

lemma moving_eq (a : ι) (w : 𝓢(X, ℂ)) :
    ∃ g : 𝓢(X, ℂ), moving m w = speed (m a) (speed (m a) (speed (m a) g)) := by
  classical
  refine ⟨𝓕⁻ (smulLeftCLM ℂ (paces m (Finset.univ.erase a)) w), ?_⟩
  simp only [speed, moving, FourierTransform.fourier_fourierInv_eq]
  congr 1
  ext ξ
  rw [smulLeftCLM_apply_apply (paces_growth m _), along_apply, along_apply, along_apply,
    smulLeftCLM_apply_apply (paces_growth m _), smul_smul, smul_smul, smul_smul, paces,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), paces]
  congr 1
  ring

omit [Fintype ι] in
lemma ae_paces_ne_zero (hm : ∀ a, m a ≠ 0) (s : Finset ι) :
    ∀ᵐ ξ : X, paces m s ξ ≠ 0 := by
  have h1 : ∀ a : ι, ∀ᵐ ξ : X, ⟪ξ, m a⟫_ℝ ≠ 0 := fun a => by
    have h2 : ((ℝ ∙ m a)ᗮ : Submodule ℝ X) ≠ ⊤ := by
      rw [Ne, Submodule.orthogonal_eq_top_iff, Submodule.span_singleton_eq_bot]
      exact hm a
    have h3 := Measure.addHaar_submodule (volume : Measure X) _ h2
    rw [ae_iff]
    refine measure_mono_null (fun ξ hξ => ?_) h3
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    simpa using hξ
  have h4 : ∀ᵐ ξ : X, ∀ a ∈ s, ⟪ξ, m a⟫_ℝ ≠ 0 :=
    (Finset.eventually_all s).2 fun a _ => h1 a
  filter_upwards [h4] with ξ h
  exact Finset.prod_ne_zero_iff.2 fun a ha => pow_ne_zero 3 (h a ha)

/-- **Almost every wave moves in all the directions.** -/
theorem dense_moving (hm : ∀ a, m a ≠ 0) :
    Dense {x : Wave X | ∃ w : 𝓢(X, ℂ), x = ((moving m w).toLp 2 : Wave X)} := by
  let L : 𝓢(X, ℂ) →ₗ[ℂ] Wave X :=
    { toFun := fun w => (moving m w).toLp 2
      map_add' := fun u v => by
        rw [moving, map_add, FourierTransform.fourierInv_add, toLp_add]; rfl
      map_smul' := fun c u => by
        rw [moving, smulLeft_smul (paces_growth m _), FourierTransform.fourierInv_smul,
            toLp_smul]; rfl }
  have h1 : {x : Wave X | ∃ w : 𝓢(X, ℂ), x = ((moving m w).toLp 2 : Wave X)} =
      (LinearMap.range L : Set _) := by
    ext x
    exact ⟨fun ⟨w, hw⟩ => ⟨w, hw.symm⟩, fun ⟨w, hw⟩ => ⟨w, hw.symm⟩⟩
  rw [h1, Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro f hf
  rw [Submodule.mem_orthogonal] at hf
  set f' : Wave X := 𝓕 f with hf'
  have h2 : ∀ᵐ ξ : X, (paces m Finset.univ ξ : ℂ) * f' ξ = 0 := by
    have hloc : LocallyIntegrable fun ξ : X => (paces m Finset.univ ξ : ℂ) * f' ξ := by
      have h3 : LocallyIntegrable (f' : X → ℂ) :=
        (Lp.memLp f').locallyIntegrable (by norm_num)
      have h4 := h3.locallyIntegrableOn univ
      rw [← locallyIntegrableOn_univ]
      exact h4.continuousOn_mul
        (Complex.continuous_ofReal.comp (paces_growth m Finset.univ).1.continuous).continuousOn
        isOpen_univ.isLocallyClosed
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hg' => ?_
    have hgc : ContDiff ℝ ∞ fun x => (g x : ℂ) := Complex.ofRealCLM.contDiff.comp hg
    have hgs : HasCompactSupport fun x => (g x : ℂ) := hg'.comp_left Complex.ofReal_zero
    set w : 𝓢(X, ℂ) := hgs.toSchwartzMap hgc with hw
    have h5 : ⟪L w, f⟫_ℂ = 0 := hf _ ⟨w, rfl⟩
    have h6 : 𝓕 (L w) = ((smulLeftCLM ℂ (paces m Finset.univ) w).toLp 2 : Wave X) := by
      change 𝓕 ((moving m w).toLp 2 : Wave X) = _
      rw [toLp_fourier_eq, moving, FourierTransform.fourier_fourierInv_eq]
    rw [← (Lp.fourierTransformₗᵢ X ℂ).inner_map_map] at h5
    change ⟪(𝓕 (L w) : Wave X), f'⟫_ℂ = 0 at h5
    rw [h6, L2.inner_def] at h5
    rw [← h5]
    refine integral_congr_ae ?_
    filter_upwards [(smulLeftCLM ℂ (paces m Finset.univ) w).coeFn_toLp 2 volume] with ξ h7
    have h8 : w ξ = (g ξ : ℂ) := rfl
    rw [h7, smulLeftCLM_apply_apply (paces_growth m _), h8, RCLike.inner_apply]
    simp
    ring
  have h9 : f' = 0 := by
    refine Lp.ext ?_
    filter_upwards [h2, ae_paces_ne_zero m hm Finset.univ, Lp.coeFn_zero ℂ 2 (volume : Measure X)]
      with ξ h10 h11 h12
    rw [h12]
    exact (mul_eq_zero.1 h10).resolve_left (by exact_mod_cast h11)
  exact (Lp.fourierTransformₗᵢ X ℂ).map_eq_zero_iff.1 h9

variable {W : X → ℝ} (mW : Measurable W) {M : ℝ} (hM : 0 < M) (hW : ∀ x, |W x| ≤ M)

/-- The potential as a map. -/
def total : Wave X →L[ℂ] Wave X :=
  times (fun x => (W x : ℂ)) M (Complex.measurable_ofReal.comp mW).aestronglyMeasurable fun x => by
    rw [Complex.norm_real]; exact hW x

/-- **The collision of many particles** with the total potential `W` over `ħ`, as the motion of one
point in the space of all their positions, weighted by the masses. -/
def collision : Collision (Wave X) :=
  Collision.ofForce (fun t => drift t) (fun s t x => by rw [drift_add])
    (fun x => continuous_drift x) (total mW hW) (inner_times _ _ fun _ => Complex.conj_ofReal _) hM
    (norm_times_apply_le _ _)

/-- **The force multiplies the wave by the potential.** -/
theorem force_ae (ψ : Wave X) :
    (collision mW hM hW).force ψ =ᵐ[volume] fun x => (W x : ℂ) * ψ x := by
  have h : (collision mW hM hW).force ψ = total mW hW ψ :=
    Collision.ofForce_force _ _ _ _ _ _ _ ψ
  rw [h]
  exact times_ae _ _ ψ

variable {m}

/-- The force is at most the sum of the shares in the slabs. -/
lemma norm_force_le {K : ℝ} (hK : 0 ≤ K) (h : ∀ x, |W x| ≤ K * ∑ a, slab (m a) x) (ψ : Wave X) :
    ‖(collision mW hM hW).force ψ‖ ≤ K * ∑ a, ‖slabMap (m a) ψ‖ := by
  have hn : ∀ a, ∀ᵐ x : X, (slabMap (m a) ψ : Wave X) x = (slab (m a) x : ℂ) * ψ x := fun a =>
    slabMap_ae (m a) ψ
  have h1 : ‖(collision mW hM hW).force ψ‖ ≤
      ‖K • ∑ a, ((Lp.memLp (slabMap (m a) ψ)).norm.toLp : Lp ℝ 2 (volume : Measure X))‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    have h2 := Lp.coeFn_smul K
      (∑ a, ((Lp.memLp (slabMap (m a) ψ)).norm.toLp : Lp ℝ 2 (volume : Measure X)))
    have h3 := Lp.coeFn_finsetSum (Finset.univ : Finset ι)
      fun a => ((Lp.memLp (slabMap (m a) ψ)).norm.toLp : Lp ℝ 2 (volume : Measure X))
    have h4 : ∀ᵐ x : X, ∀ a, ((Lp.memLp (slabMap (m a) ψ)).norm.toLp :
        Lp ℝ 2 (volume : Measure X)) x = ‖(slabMap (m a) ψ : Wave X) x‖ :=
      ae_all_iff.2 fun a => (Lp.memLp (slabMap (m a) ψ)).norm.coeFn_toLp
    filter_upwards [force_ae mW hM hW ψ, h2, h3, h4, ae_all_iff.2 hn] with x e1 e2 e3 e4 e5
    rw [e1, e2, Pi.smul_apply, e3, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have e6 : ∑ a, ((Lp.memLp (slabMap (m a) ψ)).norm.toLp :
        Lp ℝ 2 (volume : Measure X)) x = (∑ a, slab (m a) x) * ‖ψ x‖ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [e4 a, e5 a, norm_mul, Complex.norm_real, Real.norm_of_nonneg (slab_pos _ x).le]
    rw [Finset.sum_apply, e6, ← mul_assoc, Real.norm_of_nonneg (by
      have : 0 ≤ ∑ a, slab (m a) x := Finset.sum_nonneg fun a _ => (slab_pos _ x).le
      positivity)]
    gcongr
    exact h x
  refine h1.trans ?_
  rw [norm_smul, Real.norm_of_nonneg hK]
  gcongr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => le_of_eq ?_)
  rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable _)]

/-- **The force on a moving wave adds up to a finite amount**, over all times. -/
theorem integrable_strength {K : ℝ} (hK : 0 ≤ K) (h : ∀ x, |W x| ≤ K * ∑ a, slab (m a) x)
    (w : 𝓢(X, ℂ)) :
    Integrable ((collision mW hM hW).strength ((moving m w).toLp 2 : Wave X)) := by
  set x : Wave X := (moving m w).toLp 2 with hx
  have h1 : ∀ a, ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : ℝ, θ ≠ 0 →
      ‖slabMap (m a) (drift θ x)‖ ≤ C * (θ ^ 2)⁻¹ := fun a => by
    obtain ⟨g, hg⟩ := moving_eq m a w
    rw [hx, hg]
    exact exists_slab_le (m a) g
  choose C hC hdecay using h1
  have h2 : Integrable fun θ : ℝ => K * ∑ a, (‖x‖ + C a) * (1 + θ ^ 2)⁻¹ :=
    (integrable_finsetSum _ fun a _ => integrable_inv_one_add_sq.const_mul _).const_mul K
  refine h2.mono' ((collision mW hM hW).continuous_strength x).aestronglyMeasurable ?_
  have h3 : ∀ᵐ θ : ℝ, θ ≠ 0 := by simp [ae_iff]
  filter_upwards [h3] with θ hθ
  have e : ‖(collision mW hM hW).strength x θ‖ = ‖(collision mW hM hW).force (drift θ x)‖ := by
    rw [Collision.strength, norm_norm, Collision.norm_rate]
    rfl
  rw [e]
  refine (norm_force_le mW hM hW hK h _).trans ?_
  gcongr with a
  have h4 : ‖slabMap (m a) (drift θ x)‖ ≤ ‖x‖ :=
    (norm_slabMap_le _ _).trans_eq (LinearIsometryEquiv.norm_map _ _)
  have h5 := hdecay a θ hθ
  have hθ2 : 0 < θ ^ 2 := by positivity
  change ‖slabMap (m a) (drift θ x)‖ ≤ _
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)] at *
  linarith

/-- **Free waves escape from a potential that falls off in some direction each**, whatever its
strength. -/
theorem hasOutgoing_slabs (hm : ∀ a, m a ≠ 0) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x, |W x| ≤ K * ∑ a, slab (m a) x) : (collision mW hM hW).HasOutgoing :=
  (dense_moving m hm).mono fun x hx => by
    obtain ⟨w, hw⟩ := hx
    rw [mem_ofPred_eq, hw]
    exact (integrable_strength mW hM hW hK h w).integrableOn

/-- The same backwards in time. -/
theorem hasOutgoing_slabs_reverse (hm : ∀ a, m a ≠ 0) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x, |W x| ≤ K * ∑ a, slab (m a) x) : (collision mW hM hW).reverse.HasOutgoing :=
  (dense_moving m hm).mono fun x hx => by
    obtain ⟨w, hw⟩ := hx
    rw [mem_ofPred_eq, hw]
    have h1 : (collision mW hM hW).reverse.strength ((moving m w).toLp 2 : Wave X) =
        fun t => (collision mW hM hW).strength ((moving m w).toLp 2 : Wave X) (-t) := by
      funext t
      rw [Collision.strength, Collision.reverse_rate, norm_neg, Collision.strength]
    rw [h1]
    exact (integrable_strength mW hM hW hK h w).comp_neg.integrableOn

end Slabs

/-! ### Particles with a potential for each two -/

/-- `n` particles in the space `V`, with a potential for each two of them. -/
structure Particles (n : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] where
  /-- `2π²ħ/m` for the mass `m` of each particle -/
  rate : Fin n → ℝ
  /-- the masses are finite and positive -/
  rate_pos : ∀ i, 0 < rate i
  /-- the potential between two particles over `ħ`, as a function of the distance vector -/
  between : Fin n → Fin n → V → ℝ
  /-- it is measurable -/
  measurable_between : ∀ i j, Measurable (between i j)
  /-- its strength, of any size -/
  strength : ℝ
  /-- it isn't negative -/
  strength_nonneg : 0 ≤ strength
  /-- the potential falls off at least like `1/r²` -/
  between_le : ∀ i j x, |between i j x| ≤ strength * near x

namespace Particles

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (P : Particles n V)

/-- **The conditions can be met**, for any masses and any strength: an attraction `-c/(1 + r²)`
between each two particles. -/
def attracting (rate : Fin n → ℝ) (h : ∀ i, 0 < rate i) {c : ℝ} (hc : 0 ≤ c) :
    Particles n V where
  rate := rate
  rate_pos := h
  between _ _ x := -(c * near x)
  measurable_between _ _ := (measurable_near.const_mul c).neg
  strength := c
  strength_nonneg := hc
  between_le _ _ x := by rw [abs_neg, abs_of_nonneg (mul_nonneg hc (near_pos x).le)]

/-- All the positions, each divided by the square root of the particle's rate. -/
abbrev Places (n : ℕ) (V : Type*) : Type _ := PiLp 2 fun _ : Fin n => V

/-- The vector from particle `j` to particle `i`. -/
def apart (i j : Fin n) (y : Places n V) : V := √(P.rate i) • y i - √(P.rate j) • y j

omit [FiniteDimensional ℝ V] [BorelSpace V] in
lemma continuous_apart (i j : Fin n) : Continuous (P.apart i j) := by
  unfold apart
  fun_prop

/-- The pairs of particles, each once. -/
abbrev Pairs (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

/-- The total potential: one term for each two particles. -/
def potential (y : Places n V) : ℝ :=
  ∑ p : Pairs n, P.between p.1.1 p.1.2 (P.apart p.1.1 p.1.2 y)

lemma measurable_potential : Measurable P.potential :=
  Finset.measurable_sum _ fun _ _ =>
    (P.measurable_between _ _).comp (P.continuous_apart _ _).measurable

/-- A bound on the total potential. -/
def bound : ℝ := ∑ _ : Pairs n, P.strength + 1

omit [FiniteDimensional ℝ V] [BorelSpace V] in
lemma bound_pos : 0 < P.bound :=
  add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => P.strength_nonneg) one_pos

omit [FiniteDimensional ℝ V] [BorelSpace V] in
lemma potential_le (y : Places n V) : |P.potential y| ≤ P.bound := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun p _ => ?_).trans (le_add_of_nonneg_right zero_le_one))
  exact (P.between_le _ _ _).trans
    (mul_le_of_le_one_right P.strength_nonneg (near_le_one _))

/-- **The collision of the particles.** -/
def collision : Collision (Wave (Places n V)) :=
  ManyParticles.collision P.measurable_potential P.bound_pos P.potential_le

/-- **The force multiplies the wave by the sum of the potentials between each two particles.** -/
theorem force_ae (ψ : Wave (Places n V)) :
    P.collision.force ψ =ᵐ[volume] fun y => ((∑ p : Pairs n,
      P.between p.1.1 p.1.2 (√(P.rate p.1.1) • y p.1.1 - √(P.rate p.1.2) • y p.1.2) : ℝ) : ℂ) *
        ψ y :=
  ManyParticles.force_ae P.measurable_potential P.bound_pos P.potential_le ψ

/-- The direction in which two particles separate, for the unit vector `e`. -/
def separating (e : V) (p : Pairs n) : Places n V :=
  WithLp.toLp 2 (Pi.single p.1.1 (√(P.rate p.1.1) • e)) -
    WithLp.toLp 2 (Pi.single p.1.2 (√(P.rate p.1.2) • e))

omit [FiniteDimensional ℝ V] [BorelSpace V] in
lemma inner_separating (e : V) (p : Pairs n) (y : Places n V) :
    ⟪y, P.separating e p⟫_ℝ = ⟪P.apart p.1.1 p.1.2 y, e⟫_ℝ := by
  have h : ∀ (i : Fin n) (v : V), ⟪y, WithLp.toLp 2 (Pi.single i v)⟫_ℝ = ⟪y i, v⟫_ℝ := fun i v => by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  rw [separating, inner_sub_right, h, h, apart, inner_sub_left, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right]
  simp

omit [FiniteDimensional ℝ V] [BorelSpace V] in
lemma separating_ne_zero {e : V} (he : e ≠ 0) (p : Pairs n) : P.separating e p ≠ 0 := by
  intro h
  have h1 := congrArg (fun y : Places n V => y p.1.1) h
  have h2 : p.1.1 ≠ p.1.2 := p.2.ne
  simp [separating, h2, he, (Real.sqrt_pos.2 (P.rate_pos p.1.1)).ne'] at h1

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A point is nearer to a plane than to a point in it. -/
lemma near_le_inv {e x : V} (he : ‖e‖ = 1) : near x ≤ (1 + ⟪x, e⟫_ℝ ^ 2)⁻¹ := by
  have h := abs_real_inner_le_norm x e
  rw [he, mul_one] at h
  rw [near_eq, ← sq_abs ⟪x, e⟫_ℝ]
  gcongr

omit [FiniteDimensional ℝ V] [BorelSpace V] in
lemma potential_le_slabs {e : V} (he : ‖e‖ = 1) (y : Places n V) :
    |P.potential y| ≤ P.strength * ∑ p : Pairs n, slab (P.separating e p) y := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  refine (P.between_le _ _ _).trans (mul_le_mul_of_nonneg_left ?_ P.strength_nonneg)
  rw [slab, inner_separating]
  exact near_le_inv he

variable [Nontrivial V]

/-- Free waves of all the particles escape from all the forces. -/
theorem hasOutgoing : P.collision.HasOutgoing := by
  obtain ⟨e, he⟩ := exists_norm_eq V zero_le_one
  exact hasOutgoing_slabs _ _ _ (P.separating_ne_zero (norm_ne_zero_iff.1 (by rw [he]; simp)))
    P.strength_nonneg (P.potential_le_slabs he)

/-- The same backwards in time. -/
theorem hasOutgoing_reverse : P.collision.reverse.HasOutgoing := by
  obtain ⟨e, he⟩ := exists_norm_eq V zero_le_one
  exact hasOutgoing_slabs_reverse _ _ _
    (P.separating_ne_zero (norm_ne_zero_iff.1 (by rw [he]; simp)))
    P.strength_nonneg (P.potential_le_slabs he)

/-- **Every free motion of all the particles is the end of exactly one collision**, for any number
of particles and forces of any strength. -/
theorem existsUnique_tendsto (φ : Wave (Places n V)) :
    ∃! χ, P.collision.IsMotion χ ∧ Tendsto χ atTop (𝓝 φ) :=
  P.hasOutgoing.existsUnique_tendsto φ

/-- **And it is the beginning of exactly one.** -/
theorem existsUnique_tendsto_atBot (φ : Wave (Places n V)) :
    ∃! χ, P.collision.IsMotion χ ∧ Tendsto χ atBot (𝓝 φ) := by
  obtain ⟨χ, ⟨h1, h2⟩, h3⟩ := P.hasOutgoing_reverse.existsUnique_tendsto φ
  refine ⟨fun t => χ (-t), ⟨?_, h2.comp tendsto_neg_atBot_atTop⟩, fun η hη => ?_⟩
  · exact Collision.reverse_reverse_isMotion _ (by simpa using h1)
  · have h4 := h3 (fun t => η (-t)) ⟨hη.1.reverse, hη.2.comp tendsto_neg_atTop_atBot⟩
    funext t
    have h5 := congrFun h4 (-t)
    simpa using h5

/-- **The collisions keep all overlaps, and a collision that starts later ends later.** The map `W`
gives for each free motion at the end the state now. -/
theorem exists_starts : ∃ W : Wave (Places n V) →ₗᵢ[ℂ] Wave (Places n V),
    (∀ φ, Tendsto (P.collision.path (W φ)) atTop (𝓝 φ)) ∧
      ∀ s φ, P.collision.evolve s (W φ) = W (drift s φ) :=
  ⟨P.hasOutgoing.starts, P.hasOutgoing.tendsto_start, P.hasOutgoing.evolve_start⟩

end Particles

end

end PhyslibQuantumMechanics.Dynamics.ManyParticles
