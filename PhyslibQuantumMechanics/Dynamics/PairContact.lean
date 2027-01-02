/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.KineticEnergy
import PhyslibQuantumMechanics.Dynamics.PairForce
import PhyslibQuantumMechanics.Dynamics.ContactCutoff

/-!
# Two particles with a point contact, with their centre of mass

## Overview

`ContactForce` and `ContactCutoff` treat the relative motion of two particles that act on each other
only where they touch. This file adds the centre of mass. With a cut-off the pair solves
Schrödinger's equation for two particles. Without one the motion is the limit, and it still adds up
in time and keeps the norm. If the scattering length is positive there is a bound pair, and it moves
as one free particle with the sum of the two masses.

## Key results

* `touch`, `contact` : the contact with a cut-off in the relative momentum.
* `hasDerivAt_whole` : **Schrödinger's equation for two particles with a contact.**
* `exists_contact_motion` : **the motion without a cut-off, as the limit of those with one.**
* `whole_boundPair` : **a bound pair moves as one free particle.**

## Hypotheses

Three dimensions and two particles with the positive rates `τ₁` and `τ₂`, where `τ = 2π²ħ/m` for the
mass `m`. `α` is any real number. Wave vectors are counted per turn, so the scattering length is
`1/(2πα)`. The equation is tested against products of two waves that each have a finite kinetic
energy, and it is proved for every cut-off that is large enough. How the two particles move long
after they touch isn't treated.
-/

namespace PhyslibQuantumMechanics.Dynamics.PairContact

open Filter MeasureTheory Set Complex FourierTransform
open PhyslibQuantumMechanics.Dynamics.FreeWaves PhyslibQuantumMechanics.Dynamics.PairMotion
open PhyslibQuantumMechanics.Dynamics.Copies PhyslibQuantumMechanics.Dynamics.UnitaryFlow
open PhyslibQuantumMechanics.Dynamics.Contact PhyslibQuantumMechanics.QuantumFields
open scoped InnerProductSpace Topology ComplexConjugate

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### The energy with a cut-off -/

/-- The contact with the cut-off `L`, as a map on waves of the relative momentum. -/
def touch (α L : ℝ) : Wave V →L[ℂ] Wave V :=
  (coupling α L : ℂ) • InnerProductSpace.rankOne ℂ (low V L) (low V L)

lemma touch_apply (α L : ℝ) (ψ : Wave V) :
    touch α L ψ = (coupling α L * ⟪low V L, ψ⟫_ℂ) • low V L := by
  rw [touch, smul_apply, InnerProductSpace.rankOne_apply, smul_smul]

lemma inner_touch (α L : ℝ) (ψ φ : Wave V) : ⟪touch α L ψ, φ⟫_ℂ = ⟪ψ, touch α L φ⟫_ℂ := by
  rw [touch_apply, touch_apply, inner_smul_left, inner_smul_right, map_mul, Complex.conj_ofReal,
    inner_conj_symm]
  ring

lemma cutResolvent_free (hV : Module.finrank ℝ V = 3) {α κ : ℝ} (hκ : 0 < κ) {L : ℝ} (hL : 0 < L)
    (h1 : 2 * Real.pi ^ 2 * α - 4 * Real.pi * L ≠ 0) (h2 : cutAnswer V α κ L ≠ 0) (ψ : Wave V) :
    cutResolvent α hκ L ψ + free hκ (touch α L (cutResolvent α hκ L ψ)) = free hκ ψ := by
  set R := cutResolvent α hκ L ψ
  refine Lp.ext ?_
  have h0 : cutResolvent α hκ L ψ = R := rfl
  filter_upwards [cut_equation hV hκ hL h1 h2 ψ, Lp.coeFn_add R (free hκ (touch α L R)),
    free_ae hκ (touch α L R), free_ae hκ ψ,
    Lp.coeFn_smul (coupling α L * ⟪low V L, R⟫_ℂ) (low V L)] with p e1 e2 e3 e4 e5
  rw [e2, Pi.add_apply, e3, e4, ← e1, touch_apply, e5, Pi.smul_apply, smul_eq_mul, mul_add, h0,
    ← mul_assoc (green κ p : ℂ) ((‖p‖ ^ 2 + κ ^ 2 : ℝ) : ℂ)]
  have h3 : (green κ p : ℂ) * ((‖p‖ ^ 2 + κ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, green, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
  rw [h3, one_mul]

/-- **The energy with a cut-off, for states with a finite kinetic energy.** -/
lemma cutResolvent_energy (hV : Module.finrank ℝ V = 3) {α κ : ℝ} (hκ : 0 < κ) {L : ℝ} (hL : 0 < L)
    (h1 : 2 * Real.pi ^ 2 * α - 4 * Real.pi * L ≠ 0) (h2 : cutAnswer V α κ L ≠ 0) (ψ : Wave V) :
    cutResolvent α hκ L (ψ + touch α L (free hκ ψ)) = free hκ ψ := by
  refine ext_inner_left ℂ fun φ => ?_
  rw [← inner_cutResolvent, inner_add_right, ← inner_touch, ← inner_free, ← inner_add_left,
    cutResolvent_free hV hκ hL h1 h2, inner_free]

/-! ### A state of the generator keeps its shape -/

/-- **A state of one energy only turns its phase.** -/
lemma flow_eigen {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {R : H →L[ℂ] H}
    {U : ℝ → H →L[ℂ] H} (hU : IsFlow R U) {b : H} {r : ℝ} (hr : r ≠ 0)
    (hb : R b = ((r⁻¹ : ℝ) : ℂ) • b) (t : ℝ) : U t b = cexp (-I * (r * t)) • b := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  have h1 : ∀ s, HasDerivAt (fun t => U t b) (((r : ℂ) * -I) • U s b) s := fun s => by
    have h2 := (hU.deriv b s).const_smul (r : ℂ)
    rw [smul_smul] at h2
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    change U t b = (r : ℂ) • R (U t b)
    rw [hU.comm, hb, map_smul, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hr', one_smul]
  have h3 : ∀ s, HasDerivAt (fun t : ℝ => cexp (I * (r * t)) • U t b) 0 s := fun s => by
    have h4 : HasDerivAt (fun t : ℝ => cexp (I * (r * t))) (cexp (I * (r * s)) * (I * r)) s := by
      have h5 : HasDerivAt (fun t : ℝ => I * ((r : ℂ) * (t : ℂ))) (I * (r * 1)) s :=
        ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (r : ℂ)).const_mul I
      simpa using h5.cexp
    refine (h4.smul (h1 s)).congr_deriv ?_
    rw [smul_smul, ← add_smul]
    ring_nf
    simp
  have h6 := is_const_of_deriv_eq_zero (fun s => (h3 s).differentiableAt) (fun s => (h3 s).deriv)
    t 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, hU.zero] at h6
  calc U t b = cexp (-I * (r * t)) • cexp (I * (r * t)) • U t b := by
        rw [smul_smul, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, one_smul]
    _ = _ := by rw [h6]

/-! ### Relative and total momentum -/

variable {B F : Type*} [Countable F] (u : HilbertBasis B ℂ (Wave V)) (v : HilbertBasis F ℂ (Wave V))

/-- From two positions to the relative and the total momentum. -/
def momenta {τ₁ τ₂ : ℝ} (h : 0 < τ₁ + τ₂) : Pair V ≃ₗᵢ[ℂ] Pair V :=
  (fourierBoth u v).trans (toTotal _ _ (shares_add h))

lemma momenta_product_ae {τ₁ τ₂ : ℝ} (h : 0 < τ₁ + τ₂) (f g : Wave V) :
    momenta u v h (product f g) =ᵐ[both V] fun q =>
      (𝓕 f : Wave V) (q.1 + (τ₂ / (τ₁ + τ₂)) • q.2) *
        (𝓕 g : Wave V) ((τ₁ / (τ₁ + τ₂)) • q.2 - q.1) := by
  have hq := (measurePreserving_split _ _ (shares_add h) (V := V)).symm _ |>.quasiMeasurePreserving
  filter_upwards [toTotal_ae _ _ (shares_add h) (product (𝓕 f) (𝓕 g)),
    hq.ae (product_ae (𝓕 f : Wave V) (𝓕 g : Wave V))] with q h1 h2
  have h3 : momenta u v h (product f g) = toTotal _ _ (shares_add h) (product (𝓕 f) (𝓕 g)) := by
    rw [← fourierBoth_product u v]
    rfl
  rw [h3, h1]
  exact h2

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma energy_split {τ₁ τ₂ : ℝ} (h : 0 < τ₁ + τ₂) (q P : V) :
    τ₁ * ‖q + (τ₂ / (τ₁ + τ₂)) • P‖ ^ 2 + τ₂ * ‖(τ₁ / (τ₁ + τ₂)) • P - q‖ ^ 2 =
      (τ₁ + τ₂) * ‖q‖ ^ 2 + τ₁ * τ₂ / (τ₁ + τ₂) * ‖P‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_right, inner_smul_left,
    real_inner_comm q P, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  simp only [conj_trivial]
  field_simp
  ring

/-- **If each of two particles has a finite kinetic energy, so have their relative motion and their
centre of mass.** -/
lemma exists_energies {τ₁ τ₂ : ℝ} (h₁ : 0 < τ₁) (h₂ : 0 < τ₂) {f f' g g' : Wave V}
    (hf : IsKinetic τ₁ f f') (hg : IsKinetic τ₂ g g') : ∃ x y : Pair V,
      (x =ᵐ[both V] fun q => ((‖q.1‖ ^ 2 : ℝ) : ℂ) * momenta u v (add_pos h₁ h₂) (product f g) q) ∧
      (y =ᵐ[both V] fun q => ((‖q.2‖ ^ 2 : ℝ) : ℂ) * momenta u v (add_pos h₁ h₂) (product f g) q) ∧
      momenta u v (add_pos h₁ h₂) (product f' g + product f g') =
        ((τ₁ + τ₂ : ℝ) : ℂ) • x + ((τ₁ * τ₂ / (τ₁ + τ₂) : ℝ) : ℂ) • y := by
  have h := add_pos h₁ h₂
  set τ := τ₁ + τ₂ with hτ
  set T := τ₁ * τ₂ / τ with hT'
  have hT : 0 < T := by positivity
  set N := momenta u v h
  set k := N (product f' g + product f g') with hk
  let e : V × V → ℝ := fun q => τ * ‖q.1‖ ^ 2 + T * ‖q.2‖ ^ 2
  have he : ∀ q, 0 ≤ e q := fun q => by positivity
  have hk' : k =ᵐ[both V] fun q => (e q : ℂ) * N (product f g) q := by
    have hq := (measurePreserving_split _ _ (shares_add h) (V := V)).symm _
      |>.quasiMeasurePreserving
    have hs : k = N (product f' g) + N (product f g') := map_add N _ _
    filter_upwards [Lp.coeFn_add (N (product f' g)) (N (product f g')),
      momenta_product_ae u v h f' g, momenta_product_ae u v h f g', momenta_product_ae u v h f g,
      hq.ae (Measure.quasiMeasurePreserving_fst.ae hf),
      hq.ae (Measure.quasiMeasurePreserving_snd.ae hg)] with q h1 h2 h3 h4 h5 h6
    have h5' : (𝓕 f' : Wave V) (q.1 + (τ₂ / (τ₁ + τ₂)) • q.2) =
      ((τ₁ * ‖q.1 + (τ₂ / (τ₁ + τ₂)) • q.2‖ ^ 2 : ℝ) : ℂ) *
        (𝓕 f : Wave V) (q.1 + (τ₂ / (τ₁ + τ₂)) • q.2) := h5
    have h6' : (𝓕 g' : Wave V) ((τ₁ / (τ₁ + τ₂)) • q.2 - q.1) =
      ((τ₂ * ‖(τ₁ / (τ₁ + τ₂)) • q.2 - q.1‖ ^ 2 : ℝ) : ℂ) *
        (𝓕 g : Wave V) ((τ₁ / (τ₁ + τ₂)) • q.2 - q.1) := h6
    have he' : e q = _ := (energy_split h q.1 q.2).symm
    rw [hs, h1, Pi.add_apply, h2, h3, h4, h5', h6', he']
    push_cast
    ring
  have key : ∀ (s : V × V → ℝ) (c : ℝ), 0 < c → Measurable s → (∀ q, 0 ≤ s q) →
      (∀ q, c * s q ≤ e q) →
      ∃ x : Pair V, x =ᵐ[both V] fun q => ((s q : ℝ) : ℂ) * N (product f g) q := by
    intro s c hc ms h0 hs
    have mh : AEStronglyMeasurable (fun q => ((s q / e q : ℝ) : ℂ)) (both V) :=
      (Complex.measurable_ofReal.comp (ms.div (by fun_prop))).aestronglyMeasurable
    have hh : ∀ q, ‖((s q / e q : ℝ) : ℂ)‖ ≤ c⁻¹ := fun q => by
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (h0 q) (he q))]
      refine div_le_of_le_mul₀ (he q) (by positivity) ?_
      rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
      exact hs q
    refine ⟨mult _ c⁻¹ mh hh k, ?_⟩
    filter_upwards [mult_ae mh hh k, hk'] with q h1 h2
    rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    rcases eq_or_ne (e q) 0 with h3 | h3
    · have h4 : s q = 0 := by
        have := hs q
        rw [h3] at this
        nlinarith [h0 q]
      rw [h4, zero_div, zero_mul]
    · rw [div_mul_cancel₀ _ h3]
  obtain ⟨x, hx⟩ := key (fun q => ‖q.1‖ ^ 2) τ h (by fun_prop) (fun q => by positivity) fun q =>
    le_add_of_nonneg_right (by positivity)
  obtain ⟨y, hy⟩ := key (fun q => ‖q.2‖ ^ 2) T hT (by fun_prop) (fun q => by positivity) fun q =>
    le_add_of_nonneg_left (by positivity)
  refine ⟨x, y, hx, hy, Lp.ext ?_⟩
  filter_upwards [hk', hx, hy, Lp.coeFn_add ((τ : ℂ) • x) ((T : ℂ) • y),
    Lp.coeFn_smul (τ : ℂ) x, Lp.coeFn_smul (T : ℂ) y] with q h1 h2 h3 h4 h5 h6
  rw [h1, h4, Pi.add_apply, h5, h6, Pi.smul_apply, Pi.smul_apply, h2, h3, smul_eq_mul, smul_eq_mul]
  simp only [e]
  push_cast
  ring

/-! ### The motion of the pair -/

lemma two_phases_eq_turn (θ : ℝ) : (two u v).lift (phases θ) =
    turn (μ := both V) (e := fun q : V × V => ‖q.2‖ ^ 2) (by fun_prop) θ :=
  ext_product u v fun f g => by
    rw [two_lift]
    refine Lp.ext ?_
    filter_upwards [product_ae f (phases θ g), product_ae f g,
      turn_ae (μ := both V) (e := fun q : V × V => ‖q.2‖ ^ 2) (by fun_prop) θ (product f g),
      Measure.quasiMeasurePreserving_snd.ae (phases_ae θ g)] with q h1 h2 h3 h4
    rw [h1, h3, h2, h4, FreeWaves.phase, turnBy]
    ring

/-- A product rule where only one of the two factors has a rate by itself. -/
lemma hasDerivAt_inner_mixed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a Z : ℝ → H} {a' : H} {d : ℂ} {t : ℝ} (ha : HasDerivAt a a' t) (hZ : ContinuousAt Z t)
    (h : HasDerivAt (fun s => ⟪a t, Z s⟫_ℂ) d t) :
    HasDerivAt (fun s => ⟪a s, Z s⟫_ℂ) (⟪a', Z t⟫_ℂ + d) t := by
  have h1 : HasDerivAt (fun s => ⟪a s - a t, Z s⟫_ℂ) ⟪a', Z t⟫_ℂ t := by
    rw [hasDerivAt_iff_tendsto_slope] at ha ⊢
    refine (ha.inner (hZ.tendsto.mono_left nhdsWithin_le_nhds)).congr fun s => ?_
    rw [slope_def_module, slope_def_module, sub_self, inner_zero_left, sub_zero,
      ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, smul_eq_mul]
  refine (h1.add h).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  change _ = ⟪a s - a t, Z s⟫_ℂ + ⟪a t, Z s⟫_ℂ
  rw [← inner_add_left, sub_add_cancel]

lemma continuous_rate {H : Type*} [TopologicalSpace H] {x : ℝ → H} (hx : Continuous x) (τ : ℝ) :
    Continuous fun t => x (τ * t) := hx.comp (continuous_const.mul continuous_id)

lemma continuous_turned {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {c : ℝ → ℂ} {x : ℝ → H}
    (hc : Continuous c) (hx : Continuous x) (τ : ℝ) : Continuous fun t => c t • x (τ * t) :=
  hc.smul (continuous_rate hx τ)

/-- Two motions that don't disturb each other, and a phase, are one motion. -/
lemma add_turned {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {A B : ℝ → H →L[ℂ] H}
    (hA : ∀ a b x, A a (A b x) = A (a + b) x) (hB : ∀ a b x, B a (B b x) = B (a + b) x)
    (hAB : ∀ a b x, B a (A b x) = A b (B a x)) (T τ k s t : ℝ) (x : H) :
    A (T * s) (cexp (I * (k * (τ * s) : ℝ)) • B (τ * s)
      (A (T * t) (cexp (I * (k * (τ * t) : ℝ)) • B (τ * t) x))) =
      A (T * (s + t)) (cexp (I * (k * (τ * (s + t)) : ℝ)) • B (τ * (s + t)) x) := by
  have e1 : T * s + T * t = T * (s + t) := by ring
  have e2 : τ * s + τ * t = τ * (s + t) := by ring
  have e3 : I * (k * (τ * s) : ℝ) + I * (k * (τ * t) : ℝ) = I * (k * (τ * (s + t)) : ℝ) := by
    push_cast
    ring
  rw [map_smul (A (T * t)), map_smul (B (τ * s)), hAB, hB, map_smul, map_smul, map_smul, hA,
    smul_smul, ← Complex.exp_add, e1, e2, e3]

/-- The rates of the three parts add up to one energy. -/
lemma add_rates {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (y c w z : H)
    (T τ k : ℝ) : ⟪(-T) • -I • y, z⟫_ℂ + (I * (k : ℝ) * ⟪w, z⟫_ℂ + τ * -I * ⟪c, z⟫_ℂ) =
      -I * ⟪(T : ℂ) • y + (τ : ℂ) • c - (k : ℂ) • w, z⟫_ℂ := by
  rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
    ← Complex.coe_smul, smul_smul, inner_smul_left, map_mul, map_neg, Complex.conj_I,
    Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal]
  push_cast
  ring

variable {τ₁ τ₂ : ℝ} (h : 0 < τ₁ + τ₂) (κ : ℝ) (U : ℝ → Wave V →L[ℂ] Wave V)

/-- The motion of the pair as a function of the relative and the total momentum. The flow `U` counts
energies from `-κ²`, and the phase in front undoes that. -/
def inner (_ : 0 < τ₁ + τ₂) (t : ℝ) (x : Pair V) : Pair V := (two u v).lift
  (phases (τ₁ * τ₂ / (τ₁ + τ₂) * t)) (cexp (I * (κ ^ 2 * ((τ₁ + τ₂) * t) : ℝ)) •
    (one u v).lift (U ((τ₁ + τ₂) * t)) x)

/-- **The motion of two particles whose relative motion is `U`**, while the centre of mass moves
freely. -/
def whole (t : ℝ) (ψ : Pair V) : Pair V :=
  (momenta u v h).symm (inner u v κ U h t (momenta u v h ψ))

variable {κ U} {R : Wave V →L[ℂ] Wave V} (hU : IsFlow R U)

include hU in
lemma whole_zero (ψ : Pair V) : whole u v h κ U 0 ψ = ψ := by
  have h1 := ((one u v).isFlow_lift hU).zero
  have h2 : phases (V := V) 0 = ContinuousLinearMap.id ℂ (Wave V) :=
    ContinuousLinearMap.ext phases_zero
  rw [whole, inner, mul_zero, mul_zero, mul_zero, h1, h2, Copies.lift_id, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, one_smul, LinearIsometryEquiv.symm_apply_apply]

include hU in
lemma whole_add (s t : ℝ) (ψ : Pair V) :
    whole u v h κ U s (whole u v h κ U t ψ) = whole u v h κ U (s + t) ψ := by
  have h1 := ((one u v).isFlow_lift hU).add
  have h2 : ∀ a b : ℝ, phases (V := V) a ∘L phases b = phases (a + b) := fun a b =>
    ContinuousLinearMap.ext fun f => (phases_add a b f).symm
  rw [whole, whole, whole, LinearIsometryEquiv.apply_symm_apply]
  have h3 : inner u v κ U h s (inner u v κ U h t (momenta u v h ψ)) =
      inner u v κ U h (s + t) (momenta u v h ψ) := by
    have h4 := add_turned (A := fun a => (two u v).lift (phases a))
      (B := fun a => (one u v).lift (U a)) (fun a b x => by rw [Copies.lift_comp, h2]) h1
      (fun a b x => one_two u v (U a) (phases b) x) (τ₁ * τ₂ / (τ₁ + τ₂)) (τ₁ + τ₂) (κ ^ 2) s t
      (momenta u v h ψ)
    exact h4
  rw [h3]

include hU in
lemma norm_whole (t : ℝ) (ψ : Pair V) : ‖whole u v h κ U t ψ‖ = ‖ψ‖ := by
  have h1 := ((one u v).isFlow_lift hU).norm_map
  have h2 : ∀ θ x, ‖(two u v).lift (phases θ) x‖ = ‖x‖ := fun θ x =>
    ((two u v).liftEquiv (phaseEquiv θ)).norm_map x
  rw [whole, LinearIsometryEquiv.norm_map, inner, h2, norm_smul, mul_comm I, norm_exp_ofReal_mul_I,
    one_mul, h1, LinearIsometryEquiv.norm_map]

include hU in
lemma continuous_shape (x : Pair V) : Continuous fun t : ℝ =>
    cexp (I * (κ ^ 2 * ((τ₁ + τ₂) * t) : ℝ)) • (one u v).lift (U ((τ₁ + τ₂) * t)) x := by
  have h0 : Continuous fun t : ℝ => (one u v).lift (U t) x :=
    (one u v).continuous_lift hU.norm_map hU.continuous x
  exact continuous_turned (c := fun t : ℝ => cexp (I * (κ ^ 2 * ((τ₁ + τ₂) * t) : ℝ))) (by fun_prop)
    h0 (τ₁ + τ₂)

/-- The contact as a map on two positions. It acts only on the relative momentum. -/
def contact (G : Wave V →L[ℂ] Wave V) (ψ : Pair V) : Pair V :=
  (momenta u v h).symm (((τ₁ + τ₂ : ℝ) : ℂ) • (one u v).lift G (momenta u v h ψ))

lemma one_free_ae {κ : ℝ} (hκ : 0 < κ) (x : Pair V) :
    (one u v).lift (free hκ) x =ᵐ[both V] fun q => (green κ q.1 : ℂ) * x q := by
  have mg : Measurable fun p : V => (green κ p : ℂ) :=
    (Complex.continuous_ofReal.comp (continuous_green hκ)).measurable
  have hg : ∀ p : V, ‖(green κ p : ℂ)‖ ≤ (κ ^ 2)⁻¹ := fun p => by
    rw [Complex.norm_real, Real.norm_of_nonneg (green_pos hκ p).le]; exact green_le hκ p
  have h1 : (one u v).lift (free hκ) = onFirst mg hg := one_onWave u v mg hg
  rw [h1]
  exact mult_ae (mg.comp measurable_fst).aestronglyMeasurable (fun _ => hg _) x

include hU in
/-- **Schrödinger's equation for two particles with a contact**, tested against products of waves
with finite kinetic energies. `G` is the contact, and `hR` says that `R` is the inverse of the
relative energy with it, plus `κ²`. -/
theorem hasDerivAt_whole (hκ : 0 < κ) {G : Wave V →L[ℂ] Wave V}
    (hs : ∀ x y, ⟪R x, y⟫_ℂ = ⟪x, R y⟫_ℂ) (hR : ∀ x, R (x + G (free hκ x)) = free hκ x)
    (h₁ : 0 < τ₁) (h₂ : 0 < τ₂) {f f' g g' : Wave V} (hf : IsKinetic τ₁ f f')
    (hg : IsKinetic τ₂ g g') (ψ : Pair V) (t : ℝ) :
    HasDerivAt (fun s => ⟪product f g, whole u v h κ U s ψ⟫_ℂ)
      (-I * ⟪product f' g + product f g' + contact u v h G (product f g),
        whole u v h κ U t ψ⟫_ℂ) t := by
  set τ := τ₁ + τ₂ with hτ
  set T := τ₁ * τ₂ / τ with hT
  set N := momenta u v h with hN
  set w := N (product f g) with hw
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_energies u v h₁ h₂ hf hg
  have hx' : x =ᵐ[both V] fun q => ((‖q.1‖ ^ 2 : ℝ) : ℂ) * w q := hx
  have hy' : y =ᵐ[both V] fun q => ((‖q.2‖ ^ 2 : ℝ) : ℂ) * w q := hy
  have hxy' : N (product f' g + product f g') = (τ : ℂ) • x + (T : ℂ) • y := hxy
  set P : ℝ → Pair V →L[ℂ] Pair V := fun θ => (two u v).lift (phases θ) with hP
  have hPi : ∀ θ a b, ⟪P (-θ) a, b⟫_ℂ = ⟪a, P θ b⟫_ℂ := fun θ a b => by
    rw [← ((two u v).liftEquiv (phaseEquiv θ)).inner_map_map (P (-θ) a) b]
    congr 1
    exact ((two u v).liftEquiv (phaseEquiv θ)).apply_symm_apply a
  set c := x + ((κ ^ 2 : ℝ) : ℂ) • w with hc
  have hcw : (one u v).lift (free hκ) c = w := by
    refine Lp.ext ?_
    filter_upwards [one_free_ae u v hκ c, Lp.coeFn_add x (((κ ^ 2 : ℝ) : ℂ) • w),
      Lp.coeFn_smul ((κ ^ 2 : ℝ) : ℂ) w, hx'] with q e1 e2 e3 e4
    rw [e1, e2, Pi.add_apply, e3, Pi.smul_apply, e4, smul_eq_mul, ← add_mul, ← mul_assoc,
      ← Complex.ofReal_add, ← Complex.ofReal_mul, green, inv_mul_cancel₀ (by positivity),
      Complex.ofReal_one, one_mul]
  have hRw : (one u v).lift R (c + (one u v).lift G w) = w := by
    have e1 : R ∘L (ContinuousLinearMap.id ℂ _ + G ∘L free hκ) = free hκ :=
      ContinuousLinearMap.ext hR
    have e2 : c + (one u v).lift G w =
        (one u v).lift (ContinuousLinearMap.id ℂ _ + G ∘L free hκ) c := by
      rw [Copies.lift_add, add_apply, Copies.lift_id, ← Copies.lift_comp, hcw]
    rw [e2, Copies.lift_comp, e1, hcw]
  have hi : ∀ a b, ⟪(one u v).lift R a, b⟫_ℂ = ⟪a, (one u v).lift R b⟫_ℂ := (one u v).inner_lift hs
  have hF := (one u v).isFlow_lift hU
  set Z : ℝ → Pair V := fun s => cexp (I * (κ ^ 2 * (τ * s) : ℝ)) • (one u v).lift (U (τ * s)) (N ψ)
    with hZ
  have hZc : Continuous Z := continuous_shape u v hU (N ψ)
  have e0 : ∀ a s, ⟪a, whole u v h κ U s ψ⟫_ℂ = ⟪P (-(T * s)) (N a), Z s⟫_ℂ := fun a s => by
    rw [hPi, ← N.inner_map_map a, whole, LinearIsometryEquiv.apply_symm_apply]
    rfl
  have ha : HasDerivAt (fun s => P (-(T * s)) w) ((-T) • -I • P (-(T * t)) y) t := by
    have e1 := (hasDerivAt_turn (μ := both V) (e := fun q : V × V => ‖q.2‖ ^ 2) (by fun_prop) hy'
      (-(T * t)))
    simp only [← two_phases_eq_turn u v] at e1
    have e2 : HasDerivAt (fun s : ℝ => -(T * s)) (-T) t := by
      have e3 := (hasDerivAt_id t).const_mul (-T)
      rw [mul_one] at e3
      exact e3.congr_of_eventuallyEq (Eventually.of_forall fun s => (neg_mul T s).symm)
    exact e1.scomp t e2
  have hRZ : HasDerivAt (fun s => (one u v).lift R (Z s))
      ((I * (κ ^ 2 * τ : ℝ)) • (one u v).lift R (Z t) + (τ * -I : ℂ) • Z t) t := by
    have e1 : HasDerivAt (fun s => (one u v).lift R ((one u v).lift (U (τ * s)) (N ψ)))
        (τ • -I • (one u v).lift (U (τ * t)) (N ψ)) t := by
      have e2 : HasDerivAt (fun s : ℝ => τ * s) τ t := by
        simpa using (hasDerivAt_id t).const_mul τ
      exact (hF.deriv (N ψ) (τ * t)).scomp t e2
    have e3 : HasDerivAt (fun s : ℝ => cexp (I * (κ ^ 2 * (τ * s) : ℝ)))
        (cexp (I * (κ ^ 2 * (τ * t) : ℝ)) * (I * (κ ^ 2 * τ : ℝ))) t := by
      have e4 : HasDerivAt (fun s : ℝ => κ ^ 2 * (τ * s)) (κ ^ 2 * τ) t := by
        simpa using ((hasDerivAt_id t).const_mul τ).const_mul (κ ^ 2)
      exact (e4.ofReal_comp.const_mul I).cexp
    have e5 := e3.smul e1
    refine (e5.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · exact map_smul _ _ _
    · rw [hZ]
      simp only
      rw [map_smul, smul_smul, smul_smul, ← algebraMap_smul ℂ τ, Complex.coe_algebraMap, smul_smul,
        smul_smul, add_comm]
      congr 2 <;> ring
  have hb : HasDerivAt (fun s => ⟪P (-(T * t)) w, Z s⟫_ℂ)
      (I * (κ ^ 2 * τ : ℝ) * ⟪P (-(T * t)) w, Z t⟫_ℂ +
        τ * -I * ⟪P (-(T * t)) (c + (one u v).lift G w), Z t⟫_ℂ) t := by
    have e1 : ∀ z, ⟪P (-(T * t)) w, z⟫_ℂ =
        ⟪P (-(T * t)) (c + (one u v).lift G w), (one u v).lift R z⟫_ℂ := fun z => by
      rw [← hi, hP]
      simp only
      rw [one_two, hRw]
    have e2 := (hasDerivAt_const t (P (-(T * t)) (c + (one u v).lift G w))).inner ℂ hRZ
    refine (e2.congr_of_eventuallyEq (Eventually.of_forall fun s => e1 (Z s))).congr_deriv ?_
    rw [inner_zero_left, add_zero, inner_add_right, inner_smul_right, inner_smul_right, ← e1]
  have hm := hasDerivAt_inner_mixed ha hZc.continuousAt hb
  refine (hm.congr_of_eventuallyEq (Eventually.of_forall fun s => e0 _ s)).congr_deriv ?_
  set c' := c + (one u v).lift G w with hc'
  have e6 : N (product f' g + product f g' + contact u v h G (product f g)) =
      (T : ℂ) • y + (τ : ℂ) • c' - ((κ ^ 2 * τ : ℝ) : ℂ) • w := by
    have e7 : N (contact u v h G (product f g)) = (τ : ℂ) • (one u v).lift G w :=
      LinearIsometryEquiv.apply_symm_apply _ _
    rw [map_add, hxy', e7, hc', hc, Complex.ofReal_mul]
    module
  have e8 : P (-(T * t)) ((T : ℂ) • y + (τ : ℂ) • c' - ((κ ^ 2 * τ : ℝ) : ℂ) • w) =
      (T : ℂ) • P (-(T * t)) y + (τ : ℂ) • P (-(T * t)) c' -
        ((κ ^ 2 * τ : ℝ) : ℂ) • P (-(T * t)) w := by
    rw [map_sub, map_add, map_smul, map_smul, map_smul]
  rw [e0, e6, e8]
  exact add_rates _ _ _ _ _ _ _

include hU in
lemma continuous_whole (ψ : Pair V) : Continuous fun t => whole u v h κ U t ψ := by
  refine (momenta u v h).symm.continuous.comp ?_
  exact continuous_moving (A := fun t => (two u v).liftEquiv (phaseEquiv (τ₁ * τ₂ / (τ₁ + τ₂) * t)))
    ((two u v).continuous_liftEquiv fun f => continuous_rate (continuous_phases f) _)
    (continuous_shape u v hU _)

/-- The motions of the pair converge if the relative motions do. -/
lemma tendsto_whole {ι : Type*} {l : Filter ι} {W : ι → ℝ → Wave V →L[ℂ] Wave V}
    {R' : ι → Wave V →L[ℂ] Wave V} (hW : ∀ᶠ i in l, IsFlow (R' i) (W i))
    (hl : ∀ ψ t, Tendsto (fun i => W i t ψ) l (𝓝 (U t ψ))) (ψ : Pair V) (t : ℝ) :
    Tendsto (fun i => whole u v h κ (W i) t ψ) l (𝓝 (whole u v h κ U t ψ)) := by
  have h1 := (one u v).tendsto_lift (l := l) (A := fun i => W i ((τ₁ + τ₂) * t))
    (B := U ((τ₁ + τ₂) * t)) (C := 1) zero_le_one
    (hW.mono fun i hi f => by rw [hi.norm_map, one_mul]) (fun f => hl f _) (momenta u v h ψ)
  have h2 := h1.const_smul (cexp (I * (κ ^ 2 * ((τ₁ + τ₂) * t) : ℝ)))
  have h3 := (((two u v).lift (phases (τ₁ * τ₂ / (τ₁ + τ₂) * t))).continuous.tendsto _).comp h2
  exact ((momenta u v h).symm.continuous.tendsto _).comp h3

/-- The bound pair: the relative motion is the one bound state of the contact, and the centre of
mass is in the wave `g`, as a function of its momentum. -/
def boundPair (hV : Module.finrank ℝ V = 3) {α : ℝ} (hα : 0 < α) (g : Wave V) : Pair V :=
  (momenta u v h).symm (product (greenWave hV hα) g)

/-- **A bound pair moves as one free particle.** Its energy is that of the bound state and that of
its centre of mass, and the rate `τ₁τ₂/(τ₁ + τ₂)` belongs to the sum of the two masses. -/
theorem whole_boundPair (hV : Module.finrank ℝ V = 3) {α : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    (hne : κ ≠ α) (hU' : IsFlow (resolvent hV α hκ) U) (g : Wave V) (t : ℝ) :
    whole u v h κ U t (boundPair u v h hV hα g) = boundPair u v h hV hα
      (cexp (I * (α ^ 2 * ((τ₁ + τ₂) * t) : ℝ)) • phases (τ₁ * τ₂ / (τ₁ + τ₂) * t) g) := by
  have hr : κ ^ 2 - α ^ 2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero (by positivity) (sub_ne_zero.2 hne)
  have h1 := flow_eigen hU' hr (bound_pair hV hκ hα hne) ((τ₁ + τ₂) * t)
  rw [whole, boundPair, boundPair, LinearIsometryEquiv.apply_symm_apply]
  congr 1
  rw [inner, one_lift, h1, map_smul, two_lift, product_smul_left, product_smul_right, smul_smul,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **Two particles with a point contact, as the limit of contacts with a cut-off.** The motion `Y`
of the point contact starts from every state, adds up in time, keeps the norm and is continuous.
With the cut-off `L` the motion `Z L` solves Schrödinger's equation, and it comes ever closer to
`Y`. -/
theorem exists_contact_motion (hV : Module.finrank ℝ V = 3) (α : ℝ) (h₁ : 0 < τ₁) (h₂ : 0 < τ₂) :
    ∃ (Y : ℝ → Pair V → Pair V) (Z : ℝ → ℝ → Pair V → Pair V),
      (∀ ψ, Y 0 ψ = ψ) ∧ (∀ s t ψ, Y s (Y t ψ) = Y (s + t) ψ) ∧ (∀ t ψ, ‖Y t ψ‖ = ‖ψ‖) ∧
      (∀ ψ, Continuous fun t => Y t ψ) ∧
      (∀ᶠ L in atTop, ∀ ψ, Z L 0 ψ = ψ ∧ ∀ (f f' g g' : Wave V), IsKinetic τ₁ f f' →
        IsKinetic τ₂ g g' → ∀ t, HasDerivAt (fun s => ⟪product f g, Z L s ψ⟫_ℂ)
          (-I * ⟪product f' g + product f g' +
            contact u v (add_pos h₁ h₂) (touch α L) (product f g), Z L t ψ⟫_ℂ) t) ∧
      (∀ ψ t, Tendsto (fun L => Z L t ψ) atTop (𝓝 (Y t ψ))) ∧
      ∀ (hα : 0 < α) (g : Wave V) (t : ℝ),
        Y t (boundPair u v (add_pos h₁ h₂) hV hα g) = boundPair u v (add_pos h₁ h₂) hV hα
          (cexp (I * (α ^ 2 * ((τ₁ + τ₂) * t) : ℝ)) • phases (τ₁ * τ₂ / (τ₁ + τ₂) * t) g) := by
  have h := add_pos h₁ h₂
  obtain ⟨κ, hκ, hne⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≠ α :=
    ⟨|α| + 1, by positivity, fun e => by linarith [le_abs_self α]⟩
  obtain ⟨U, W, hU, hW, hl⟩ := exists_tendsto_motion hV hκ hne
  refine ⟨whole u v h κ U, fun L => whole u v h κ (W L), whole_zero u v h hU, whole_add u v h hU,
    norm_whole u v h hU, continuous_whole u v h hU, ?_, tendsto_whole u v h hW hl, fun hα g t =>
      whole_boundPair u v h hV hα hκ hne hU g t⟩
  filter_upwards [hW, (tendsto_cutAnswer hV α hκ).eventually_ne (answer_ne_zero hne),
    eventually_gt_atTop 0, eventually_gt_atTop (Real.pi * α / 2)] with L a0 a1 a2 a3 ψ
  have a4 : 2 * Real.pi ^ 2 * α - 4 * Real.pi * L ≠ 0 := by
    have := Real.pi_pos
    refine ne_of_lt ?_
    nlinarith
  exact ⟨whole_zero u v h a0 ψ, fun f f' g g' hf hg t => hasDerivAt_whole u v h a0 hκ
    (inner_cutResolvent α hκ L)
    (cutResolvent_energy hV hκ a2 a4 (Complex.ofReal_ne_zero.1 a1)) h₁ h₂ hf hg ψ t⟩

end

end PhyslibQuantumMechanics.Dynamics.PairContact
