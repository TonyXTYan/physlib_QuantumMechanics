/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.ReferenceFrames.FrameChange
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Entanglement depends on the quantum reference frame

## Overview

Whether two bodies are entangled depends on the body that looks at them. The laboratory sees the
particles A and B. From A, the two bodies are B and the laboratory. The examples here are Gaussian
states on the line. They are square-integrable, unlike the sharp positions in figure 3 of
Giacomini, Castro-Ruiz and Brukner, arXiv:1712.07207, which shows the same effect.

## Key results

* `isProduct_frameChange_iff` : A sees a product state exactly when the laboratory sees
  `φ(a) χ(b - a)`, where B is placed relative to A.
* `packet_isProduct`, `packet_entangled` : **two independent Gaussian packets are a product for the
  laboratory and entangled for A**, for all widths.
* `linked_entangled`, `linked_isProduct` : **two packets that are tied together are entangled for the
  laboratory and a product for A.**
* `purity_packet`, `purity_frameChange_packet` : for the first state the purity of one body is 1 for
  the laboratory and **`√(α / (α + β))` for A**. The packets are `exp(-α a²)` and `exp(-β b²)`. So the
  purity goes to 0 when A is spread out far more than B, and to 1 when A is far sharper than B.

## Hypotheses

`α` and `β` are positive. The states are not normalised, and the purity is divided by the fourth
power of the norm. A product state equals `φ(a) χ(b)` for almost every pair of positions. Nothing is
asked of `φ` and `χ`, which makes "not a product" the stronger statement.
-/

namespace PhyslibQuantumMechanics.ReferenceFrames

open MeasureTheory
open scoped ComplexConjugate

/-! ## A. Product states -/

section Product
variable {G : Type*} [MeasurableSpace G]

/-- The wave function is a product `φ(a) χ(b)` for almost every pair of positions. -/
def IsProduct (μ : Measure G) (f : G × G → ℂ) : Prop :=
  ∃ φ χ : G → ℂ, f =ᵐ[μ.prod μ] fun p => φ p.1 * χ p.2

theorem IsProduct.congr {μ : Measure G} {f g : G × G → ℂ} (h : IsProduct μ f)
    (e : g =ᵐ[μ.prod μ] f) : IsProduct μ g :=
  let ⟨φ, χ, hf⟩ := h
  ⟨φ, χ, e.trans hf⟩

/-- **When A sees a product**: exactly when the laboratory sees a state in which B is placed
relative to A. -/
theorem isProduct_frameChange_iff [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : Measure G) [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] (ψ : Lp ℂ 2 (μ.prod μ)) :
    IsProduct μ (frameChange μ ψ) ↔
      ∃ φ χ : G → ℂ, ψ =ᵐ[μ.prod μ] fun p => φ p.1 * χ (p.2 - p.1) := by
  constructor
  · rintro ⟨φ, χ, h⟩
    refine ⟨fun a => χ (-a), φ, ?_⟩
    filter_upwards [(measurePreserving_place μ).quasiMeasurePreserving.ae
      (h.symm.trans (frameChange_ae μ ψ))] with p hp
    simp only [place_apply, neg_neg, sub_neg_eq_add, sub_add_cancel] at hp
    rw [← hp, mul_comm]
  · rintro ⟨φ, χ, h⟩
    refine ⟨χ, fun c => φ (-c), ?_⟩
    filter_upwards [frameChange_ae μ ψ,
      (measurePreserving_place_symm μ).quasiMeasurePreserving.ae h] with q h1 h2
    simp only [place_symm_apply, sub_neg_eq_add, sub_add_cancel] at h2
    rw [h1, h2, mul_comm]

/-- **A test for product states.** If a product state is continuous, then
`f(a, b) f(a', b') = f(a, b') f(a', b)` for all positions. -/
theorem IsProduct.minor [TopologicalSpace G] {μ : Measure G} [SFinite μ] [μ.IsOpenPosMeasure]
    {f : G × G → ℂ} (h : IsProduct μ f) (hf : Continuous f) (a a' b b' : G) :
    f (a, b) * f (a', b') = f (a, b') * f (a', b) := by
  obtain ⟨φ, χ, h⟩ := h
  have hA : Dense {x : G | ∀ᵐ y ∂μ, f (x, y) = φ x * χ y} :=
    Measure.dense_of_ae (Measure.ae_ae_of_ae_prod h)
  have hB {x x' : G} (hx : ∀ᵐ y ∂μ, f (x, y) = φ x * χ y) (hx' : ∀ᵐ y ∂μ, f (x', y) = φ x' * χ y)
      (y y' : G) : f (x, y) * f (x', y') = f (x, y') * f (x', y) := by
    have hd := Measure.dense_of_ae (hx.and hx')
    have hc : IsClosed {p : G × G | f (x, p.1) * f (x', p.2) = f (x, p.2) * f (x', p.1)} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    refine (hd.prod hd).induction (P := fun p : G × G =>
      f (x, p.1) * f (x', p.2) = f (x, p.2) * f (x', p.1)) ?_ hc (y, y')
    rintro ⟨u, v⟩ ⟨⟨h1, h2⟩, h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4]; ring
  have hc : IsClosed {p : G × G | f (p.1, b) * f (p.2, b') = f (p.1, b') * f (p.2, b)} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  exact (hA.prod hA).induction (P := fun p : G × G =>
    f (p.1, b) * f (p.2, b') = f (p.1, b') * f (p.2, b)) (fun p hp => hB hp.1 hp.2 b b') hc (a, a')

end Product

/-! ## B. Gaussian states -/

/-- The wave function `exp(-(α a² + β b²))`: A and B in two independent packets. -/
noncomputable def packetFun (α β : ℝ) (p : ℝ × ℝ) : ℂ := (Real.exp (-(α * p.1 ^ 2 + β * p.2 ^ 2)) : ℝ)

theorem memLp_packetFun {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    MemLp (packetFun α β) 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have hc : Continuous (packetFun α β) := by unfold packetFun; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  have h := (integrable_exp_neg_mul_sq (b := 2 * α) (by positivity)).mul_prod
    (integrable_exp_neg_mul_sq (b := 2 * β) (by positivity))
  refine h.congr (.of_forall fun p => ?_)
  simp only [packetFun, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  rw [← Real.exp_add, ← Real.exp_nat_mul]
  congr 1; push_cast; ring

/-- **Two independent packets** as a state of the laboratory. -/
noncomputable def packet {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) := (memLp_packetFun hα hβ).toLp _

/-- **Two packets that are tied together**: `exp(-(α (b - a)² + β a²))`, with A in a packet about the
origin and B in a packet about A. -/
noncomputable def linked {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) := (frameChange (volume : Measure ℝ)).symm (packet hα hβ)

variable {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)

theorem packet_ae : packet hα hβ =ᵐ[(volume : Measure ℝ).prod (volume : Measure ℝ)] packetFun α β :=
  MemLp.coeFn_toLp _

/-- What A sees of two independent packets. -/
theorem frameChange_packet_ae : frameChange (volume : Measure ℝ) (packet hα hβ) =ᵐ[(volume : Measure ℝ).prod (volume : Measure ℝ)]
    fun q => (Real.exp (-(α * q.2 ^ 2 + β * (q.1 - q.2) ^ 2)) : ℝ) := by
  filter_upwards [frameChange_ae volume (packet hα hβ),
    (measurePreserving_place_symm volume).quasiMeasurePreserving.ae (packet_ae hα hβ)] with q h1 h2
  rw [h1]
  simpa [packetFun] using h2

theorem linked_ae : linked hα hβ =ᵐ[(volume : Measure ℝ).prod (volume : Measure ℝ)]
    fun p => (Real.exp (-(α * (p.2 - p.1) ^ 2 + β * p.1 ^ 2)) : ℝ) := by
  filter_upwards [frameChange_symm_ae volume (packet hα hβ),
    (measurePreserving_place volume).quasiMeasurePreserving.ae (packet_ae hα hβ)] with p h1 h2
  rw [linked, h1]
  simpa [packetFun] using h2

/-- The laboratory sees a product. -/
theorem packet_isProduct : IsProduct volume (packet hα hβ) := by
  refine ⟨fun a => (Real.exp (-(α * a ^ 2)) : ℝ), fun b => (Real.exp (-(β * b ^ 2)) : ℝ), ?_⟩
  filter_upwards [packet_ae hα hβ] with p hp
  rw [hp, packetFun, ← Complex.ofReal_mul, ← Real.exp_add, neg_add]

/-- **A sees entanglement** in the same state, whatever the widths. -/
theorem packet_entangled : ¬ IsProduct volume (frameChange (volume : Measure ℝ) (packet hα hβ)) := by
  intro h
  have h2 := (h.congr (frameChange_packet_ae hα hβ).symm).minor (by fun_prop) 0 1 0 1
  simp only [← Complex.ofReal_mul, ← Real.exp_add, Complex.ofReal_inj, Real.exp_eq_exp] at h2
  linarith

/-- **The laboratory sees entanglement** when the two packets are tied together. -/
theorem linked_entangled : ¬ IsProduct volume (linked hα hβ) := by
  intro h
  have h2 := (h.congr (linked_ae hα hβ).symm).minor (by fun_prop) 0 1 0 1
  simp only [← Complex.ofReal_mul, ← Real.exp_add, Complex.ofReal_inj, Real.exp_eq_exp] at h2
  linarith

/-- A sees a product in that state. -/
theorem linked_isProduct : IsProduct volume (frameChange (volume : Measure ℝ) (linked hα hβ)) := by
  rw [linked, LinearIsometryEquiv.apply_symm_apply]
  exact packet_isProduct hα hβ

/-! ## C. How much entanglement -/

/-- The density matrix of the first body, `ρ(a, a') = ∫ f(a, b) f(a', b)* db`. -/
noncomputable def densityKernel (f : ℝ × ℝ → ℂ) (a a' : ℝ) : ℂ := ∫ b, f (a, b) * conj (f (a', b))

/-- **The purity `tr ρ² / (tr ρ)²` of the first body.** -/
noncomputable def purity (f : ℝ × ℝ → ℂ) : ℝ :=
  (∫ a, ∫ a', ‖densityKernel f a a'‖ ^ 2) / (∫ a, ∫ b, ‖f (a, b)‖ ^ 2) ^ 2

/-- The purity depends only on the state. -/
theorem purity_congr_ae {f g : ℝ × ℝ → ℂ} (h : f =ᵐ[(volume : Measure ℝ).prod (volume : Measure ℝ)] g) :
    purity f = purity g := by
  have h' := Measure.ae_ae_of_ae_prod h
  have e1 : ∫ a, ∫ b, ‖f (a, b)‖ ^ 2 = ∫ a, ∫ b, ‖g (a, b)‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [h'] with a ha
    refine integral_congr_ae ?_
    filter_upwards [ha] with b hb
    rw [hb]
  have e2 : ∫ a, ∫ a', ‖densityKernel f a a'‖ ^ 2 = ∫ a, ∫ a', ‖densityKernel g a a'‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [h'] with a ha
    refine integral_congr_ae ?_
    filter_upwards [h'] with a' ha'
    have : densityKernel f a a' = densityKernel g a a' := by
      refine integral_congr_ae ?_
      filter_upwards [ha, ha'] with b hb hb'
      rw [hb, hb']
    rw [this]
  rw [purity, purity, e1, e2]

/-- The Gaussian integral with a linear term. -/
theorem integral_exp_quadratic {p : ℝ} (hp : 0 < p) (q r : ℝ) :
    ∫ x : ℝ, Real.exp (-(p * x ^ 2 + 2 * q * x + r)) = √(Real.pi / p) * Real.exp (q ^ 2 / p - r) := by
  have h (x : ℝ) : Real.exp (-(p * x ^ 2 + 2 * q * x + r)) =
      Real.exp (-p * (x + q / p) ^ 2) * Real.exp (q ^ 2 / p - r) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  simp only [h]
  rw [integral_mul_const, integral_add_right_eq_self (fun x => Real.exp (-p * x ^ 2)),
    integral_gaussian]

/-- **The purity of a Gaussian state** `exp(-(A a² + B b² + 2 C a b))` is `√(1 - C²/(A B))`. -/
theorem purity_gaussian {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : C ^ 2 < A * B) :
    purity (fun p => (Real.exp (-(A * p.1 ^ 2 + B * p.2 ^ 2 + 2 * C * p.1 * p.2)) : ℝ)) =
      √(1 - C ^ 2 / (A * B)) := by
  have hD : 0 < A * B - C ^ 2 := by linarith
  have hP : 0 < 2 * A - C ^ 2 / B := by
    rw [sub_pos, div_lt_iff₀ hB]; nlinarith
  -- the density matrix
  have hk (a a' : ℝ) : densityKernel
      (fun p => (Real.exp (-(A * p.1 ^ 2 + B * p.2 ^ 2 + 2 * C * p.1 * p.2)) : ℝ)) a a' =
      ((√(Real.pi / (2 * B)) *
        Real.exp ((C * (a + a')) ^ 2 / (2 * B) - A * (a ^ 2 + a' ^ 2)) : ℝ) : ℂ) := by
    rw [densityKernel, ← integral_exp_quadratic (by positivity : 0 < 2 * B), ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun b => ?_)
    dsimp only
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  -- the integral of its square over the second position, and then over the first
  have h1 (a : ℝ) : ∫ a', ‖densityKernel
      (fun p => (Real.exp (-(A * p.1 ^ 2 + B * p.2 ^ 2 + 2 * C * p.1 * p.2)) : ℝ)) a a'‖ ^ 2 =
      Real.pi / (2 * B) * √(Real.pi / (2 * A - C ^ 2 / B)) *
        Real.exp (-(4 * A * (A * B - C ^ 2) / (2 * A * B - C ^ 2)) * a ^ 2) := by
    have h (a' : ℝ) : ‖densityKernel
        (fun p => (Real.exp (-(A * p.1 ^ 2 + B * p.2 ^ 2 + 2 * C * p.1 * p.2)) : ℝ)) a a'‖ ^ 2 =
        Real.pi / (2 * B) * Real.exp (-((2 * A - C ^ 2 / B) * a' ^ 2 + 2 * (-(C ^ 2 / B * a)) * a' +
          (2 * A - C ^ 2 / B) * a ^ 2)) := by
      rw [hk, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by positivity),
        ← Real.exp_nat_mul]
      congr 2; push_cast; field_simp; ring
    simp only [h]
    rw [integral_const_mul, integral_exp_quadratic hP, mul_assoc]
    have h2 : 2 * A * B - C ^ 2 ≠ 0 := by nlinarith
    have h3 : 2 * A - C ^ 2 / B = (2 * A * B - C ^ 2) / B := by field_simp
    congr 3
    rw [h3]; field_simp; ring
  have h2 : (0 : ℝ) < 2 * A * B - C ^ 2 := by nlinarith
  -- the norm
  have h4 : ∫ a, ∫ b, ‖((Real.exp (-(A * a ^ 2 + B * b ^ 2 + 2 * C * a * b)) : ℝ) : ℂ)‖ ^ 2 =
      √(Real.pi / (2 * B)) * √(Real.pi / (2 * (A * B - C ^ 2) / B)) := by
    have h (a b : ℝ) : ‖((Real.exp (-(A * a ^ 2 + B * b ^ 2 + 2 * C * a * b)) : ℝ) : ℂ)‖ ^ 2 =
        Real.exp (-(2 * B * b ^ 2 + 2 * (2 * C * a) * b + 2 * A * a ^ 2)) := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    simp only [h, integral_exp_quadratic (by positivity : 0 < 2 * B)]
    have h' (a : ℝ) : (2 * C * a) ^ 2 / (2 * B) - 2 * A * a ^ 2 =
        -(2 * (A * B - C ^ 2) / B) * a ^ 2 := by
      field_simp; ring
    simp only [h', integral_const_mul, integral_gaussian]
  have h3 : 2 * A - C ^ 2 / B = (2 * A * B - C ^ 2) / B := by field_simp
  have h5 : Real.pi / (2 * A - C ^ 2 / B) *
      (Real.pi / (4 * A * (A * B - C ^ 2) / (2 * A * B - C ^ 2))) =
      (1 - C ^ 2 / (A * B)) * (Real.pi / (2 * (A * B - C ^ 2) / B)) ^ 2 := by
    rw [h3]; field_simp; ring
  have h6 : 0 < Real.pi / (2 * (A * B - C ^ 2) / B) := by positivity
  rw [purity]
  simp only [h1]
  rw [h4, integral_const_mul, integral_gaussian, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt h6.le, mul_assoc, ← Real.sqrt_mul (by positivity), h5,
    Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq h6.le, div_eq_iff (by positivity)]
  ring

/-- For the laboratory the two independent packets are pure. -/
theorem purity_packet : purity (packet hα hβ) = 1 := by
  have e : packetFun α β =
      fun p => ((Real.exp (-(α * p.1 ^ 2 + β * p.2 ^ 2 + 2 * 0 * p.1 * p.2)) : ℝ) : ℂ) := by
    funext p
    rw [packetFun, show 2 * 0 * p.1 * p.2 = 0 by ring, add_zero]
  rw [purity_congr_ae (packet_ae hα hβ), e,
    purity_gaussian hα hβ (by rw [zero_pow two_ne_zero]; positivity), zero_pow two_ne_zero, zero_div,
    sub_zero, Real.sqrt_one]

/-- **For A the purity is `√(α / (α + β))`**, always below 1. -/
theorem purity_frameChange_packet :
    purity (frameChange (volume : Measure ℝ) (packet hα hβ)) = √(α / (α + β)) := by
  have e : (fun q : ℝ × ℝ => ((Real.exp (-(α * q.2 ^ 2 + β * (q.1 - q.2) ^ 2)) : ℝ) : ℂ)) =
      fun p => ((Real.exp (-(β * p.1 ^ 2 + (α + β) * p.2 ^ 2 + 2 * (-β) * p.1 * p.2)) : ℝ) : ℂ) := by
    funext q
    rw [show α * q.2 ^ 2 + β * (q.1 - q.2) ^ 2 =
      β * q.1 ^ 2 + (α + β) * q.2 ^ 2 + 2 * (-β) * q.1 * q.2 by ring]
  have h : 1 - (-β) ^ 2 / (β * (α + β)) = α / (α + β) := by field_simp; ring
  rw [purity_congr_ae (frameChange_packet_ae hα hβ), e,
    purity_gaussian hβ (by positivity) (by nlinarith [mul_pos hα hβ]), h]

end PhyslibQuantumMechanics.ReferenceFrames
