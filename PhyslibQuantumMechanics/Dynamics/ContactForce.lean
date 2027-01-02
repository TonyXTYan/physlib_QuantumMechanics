/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.ContactIntegrals
import PhyslibQuantumMechanics.Dynamics.FreeWaves
import PhyslibQuantumMechanics.Dynamics.FlowLimit

/-!
# Two atoms that act on each other only where they touch

## Overview

A contact force between two atoms acts only when they are at the same place. In three dimensions it
can't be added to the energy as it stands, and in `ContactCoupling` it needs a cut-off. This file
builds it without one. The states are square-integrable functions of the relative momentum `p`, with
the units `ħ = 1` and twice the reduced mass `1`, so that free atoms have the energy `p²`.

What is built is the inverse of `H + κ²`. It is the one for free atoms plus one term, which only
holds the wave that comes out of the point of contact. The whole force is in one number, the
scattering length `1/α`. The energy `H` itself is the same for every `κ`, it gives each state a
motion in time, and it binds a pair exactly if the scattering length is positive.

## Key results

* `resolvent` : the inverse of `H + κ²`.
* `resolvent_sub` : all these inverses belong to one energy.
* `inner_resolvent`, `resolvent_injective` : it is self-adjoint and loses no state.
* `bound_pair`, `bound_pair_unique` : **the atoms bind exactly if the scattering length is
  positive, and then with the energy `-α²` only.**
* `exists_motion` : **every state has a motion in time, without a cut-off.**

## Hypotheses

Three dimensions, two atoms, and only their relative motion. `α` is any real number, and `α = 0`
stands for an infinite scattering length. That `1/α` is the scattering length is shown by the
strength in `ContactCutoff`, whose sum is renormalised as in `ContactCoupling`, and not by solving
for the scattered wave. How the atoms move long after the collision isn't treated here.

-/

namespace PhyslibQuantumMechanics.Dynamics.Contact

open Filter MeasureTheory Set Metric
open PhyslibQuantumMechanics.Dynamics.FreeWaves PhyslibQuantumMechanics.Dynamics.UnitaryFlow
open scoped InnerProductSpace Topology ComplexConjugate

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Free atoms -/

lemma aesm_green {κ : ℝ} (hκ : 0 < κ) :
    AEStronglyMeasurable (fun p : V => (green κ p : ℂ)) :=
  (Complex.continuous_ofReal.comp (continuous_green hκ)).aestronglyMeasurable

lemma memLp_green (hV : Module.finrank ℝ V = 3) {κ : ℝ} (hκ : 0 < κ) :
    MemLp (fun p : V => (green κ p : ℂ)) 2 (volume : Measure V) := by
  rw [memLp_two_iff_integrable_sq_norm (aesm_green hκ)]
  simpa [Complex.norm_real, sq] using integrable_green_mul hV hκ hκ

/-- The wave with the energy `-κ²` that comes from the point of contact, as a function of the
momentum. -/
def greenWave (hV : Module.finrank ℝ V = 3) {κ : ℝ} (hκ : 0 < κ) : Wave V :=
  (memLp_green hV hκ).toLp

lemma greenWave_ae (hV : Module.finrank ℝ V = 3) {κ : ℝ} (hκ : 0 < κ) :
    greenWave hV hκ =ᵐ[volume] fun p : V => (green κ p : ℂ) := (memLp_green hV hκ).coeFn_toLp

/-- The inverse of `p² + κ²`. -/
def free {κ : ℝ} (hκ : 0 < κ) : Wave V →L[ℂ] Wave V :=
  times (fun p => (green κ p : ℂ)) (κ ^ 2)⁻¹ (aesm_green hκ) fun p => by
    rw [Complex.norm_real, Real.norm_of_nonneg (green_pos hκ p).le]; exact green_le hκ p

lemma free_ae {κ : ℝ} (hκ : 0 < κ) (ψ : Wave V) :
    free hκ ψ =ᵐ[volume] fun p => (green κ p : ℂ) * ψ p := times_ae _ _ ψ

lemma inner_free {κ : ℝ} (hκ : 0 < κ) (ψ φ : Wave V) :
    ⟪free hκ ψ, φ⟫_ℂ = ⟪ψ, free hκ φ⟫_ℂ := inner_times _ _ (fun _ => Complex.conj_ofReal _) ψ φ

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma green_sub' {κ l : ℝ} (hκ : 0 < κ) (hl : 0 < l) (p : V) : ((l ^ 2 - κ ^ 2 : ℝ) : ℂ) *
    ((green κ p : ℂ) * green l p) = green κ p - green l p := by
  have := green_sub hκ hl p
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← this]
  push_cast; rfl

lemma free_free {κ l : ℝ} (hκ : 0 < κ) (hl : 0 < l) (ψ : Wave V) :
    ((l ^ 2 - κ ^ 2 : ℝ) : ℂ) • free hκ (free hl ψ) = free hκ ψ - free hl ψ := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul ((l ^ 2 - κ ^ 2 : ℝ) : ℂ) (free hκ (free hl ψ)),
    Lp.coeFn_sub (free hκ ψ) (free hl ψ), free_ae hκ (free hl ψ), free_ae hl ψ, free_ae hκ ψ]
    with p h1 h2 h3 h4 h5
  rw [h1, h2, Pi.smul_apply, Pi.sub_apply, h3, h4, h5, smul_eq_mul, ← sub_mul, ← green_sub' hκ hl]
  ring

lemma free_greenWave (hV : Module.finrank ℝ V = 3) {κ l : ℝ} (hκ : 0 < κ) (hl : 0 < l) :
    ((l ^ 2 - κ ^ 2 : ℝ) : ℂ) • free hκ (greenWave hV hl) = greenWave hV hκ - greenWave hV hl := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul ((l ^ 2 - κ ^ 2 : ℝ) : ℂ) (free hκ (greenWave hV hl)),
    Lp.coeFn_sub (greenWave hV hκ) (greenWave hV hl), free_ae hκ (greenWave hV hl),
    greenWave_ae hV hl, greenWave_ae hV hκ] with p h1 h2 h3 h4 h5
  rw [h1, h2, Pi.smul_apply, Pi.sub_apply, h3, h4, h5, smul_eq_mul, ← green_sub' hκ hl]

lemma inner_greenWave (hV : Module.finrank ℝ V = 3) {κ l : ℝ} (hκ : 0 < κ) (hl : 0 < l) :
    ((l ^ 2 - κ ^ 2 : ℝ) : ℂ) * ⟪greenWave hV hκ, greenWave hV hl⟫_ℂ =
      ((2 * Real.pi ^ 2 * (l - κ) : ℝ) : ℂ) := by
  have h1 : ⟪greenWave hV hκ, greenWave hV hl⟫_ℂ = ((∫ p : V, green κ p * green l p : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [greenWave_ae hV hκ, greenWave_ae hV hl] with p h1 h2
    rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal]
    push_cast
    ring
  rw [h1, ← Complex.ofReal_mul, integral_green_mul hV hκ hl]

/-! ### The contact -/

/-- How strongly the contact answers a wave with the energy `-κ²`. Here `α` is the inverse of the
scattering length. -/
def answer (α κ : ℝ) : ℂ := ((2 * Real.pi ^ 2 * (α - κ) : ℝ) : ℂ)

lemma answer_ne_zero {α κ : ℝ} (h : κ ≠ α) : answer α κ ≠ 0 := by
  rw [answer, Complex.ofReal_ne_zero]
  exact mul_ne_zero (by positivity) (sub_ne_zero.2 (Ne.symm h))

/-- **The inverse of `H + κ²` for two atoms with a point contact of scattering length `1/α`.** -/
def resolvent (hV : Module.finrank ℝ V = 3) (α : ℝ) {κ : ℝ} (hκ : 0 < κ) : Wave V →L[ℂ] Wave V :=
  free hκ - (answer α κ)⁻¹ • InnerProductSpace.rankOne ℂ (greenWave hV hκ) (greenWave hV hκ)

lemma resolvent_apply (hV : Module.finrank ℝ V = 3) (α : ℝ) {κ : ℝ} (hκ : 0 < κ) (ψ : Wave V) :
    resolvent hV α hκ ψ =
      free hκ ψ - ((answer α κ)⁻¹ * ⟪greenWave hV hκ, ψ⟫_ℂ) • greenWave hV hκ := by
  rw [resolvent, sub_apply, smul_apply, InnerProductSpace.rankOne_apply, smul_smul]

lemma conj_answer (α κ : ℝ) : conj (answer α κ) = answer α κ := Complex.conj_ofReal _

lemma inner_resolvent (hV : Module.finrank ℝ V = 3) (α : ℝ) {κ : ℝ} (hκ : 0 < κ) (ψ φ : Wave V) :
    ⟪resolvent hV α hκ ψ, φ⟫_ℂ = ⟪ψ, resolvent hV α hκ φ⟫_ℂ := by
  rw [resolvent_apply, resolvent_apply, inner_sub_left, inner_sub_right, inner_free,
    inner_smul_left, inner_smul_right, map_mul, map_inv₀, conj_answer, inner_conj_symm]
  ring

/-- **All these inverses belong to one energy.** -/
theorem resolvent_sub (hV : Module.finrank ℝ V = 3) {α κ l : ℝ} (hκ : 0 < κ) (hl : 0 < l)
    (h1 : κ ≠ α) (h2 : l ≠ α) (ψ : Wave V) : resolvent hV α hκ ψ - resolvent hV α hl ψ =
      ((l ^ 2 - κ ^ 2 : ℝ) : ℂ) • resolvent hV α hκ (resolvent hV α hl ψ) := by
  have d1 := answer_ne_zero h1
  have d2 := answer_ne_zero h2
  have e1 := free_free hκ hl ψ
  have e2 := free_greenWave hV hκ hl
  have e3 : ((l ^ 2 - κ ^ 2 : ℝ) : ℂ) * ⟪greenWave hV hκ, free hl ψ⟫_ℂ =
      ⟪greenWave hV hκ, ψ⟫_ℂ - ⟪greenWave hV hl, ψ⟫_ℂ := by
    have h3 := free_greenWave hV hl hκ
    have h4 := congrArg (fun u => ⟪u, ψ⟫_ℂ) h3
    simp only [inner_smul_left, inner_sub_left, Complex.conj_ofReal, inner_free] at h4
    have h5 : ((l ^ 2 - κ ^ 2 : ℝ) : ℂ) = -((κ ^ 2 - l ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h5, neg_mul, h4]
    ring
  have e4 := inner_greenWave hV hκ hl
  have e5 : answer α l - answer α κ + ((2 * Real.pi ^ 2 * (l - κ) : ℝ) : ℂ) = 0 := by
    unfold answer; push_cast; ring
  rw [resolvent_apply hV α hl ψ, resolvent_apply hV α hκ ψ, resolvent_apply, map_sub, map_smul,
    inner_sub_right, inner_smul_right]
  set δ := ((l ^ 2 - κ ^ 2 : ℝ) : ℂ)
  set a := ⟪greenWave hV hl, ψ⟫_ℂ
  set b := ⟪greenWave hV hκ, ψ⟫_ℂ
  set m := ⟪greenWave hV hκ, greenWave hV hl⟫_ℂ
  set n := ⟪greenWave hV hκ, free hl ψ⟫_ℂ
  set D := answer α κ
  set D' := answer α l
  have e6 : δ • (free hκ (free hl ψ) - (D'⁻¹ * a) • free hκ (greenWave hV hl) -
      (D⁻¹ * (n - D'⁻¹ * a * m)) • greenWave hV hκ) =
      δ • free hκ (free hl ψ) - (D'⁻¹ * a) • (δ • free hκ (greenWave hV hl)) -
      (D⁻¹ * (δ * n - D'⁻¹ * a * (δ * m))) • greenWave hV hκ := by module
  rw [e6, e1, e2, e3, e4]
  have e7 : D⁻¹ * b = D'⁻¹ * a +
      D⁻¹ * (b - a - D'⁻¹ * a * ((2 * Real.pi ^ 2 * (l - κ) : ℝ) : ℂ)) := by
    field_simp
    linear_combination a * e5
  rw [e7]
  module

lemma isSelfAdjoint_of_inner {R : Wave V →L[ℂ] Wave V} (h : ∀ ψ φ, ⟪R ψ, φ⟫_ℂ = ⟪ψ, R φ⟫_ℂ) :
    IsSelfAdjoint R :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 h

/-- A symmetric map that loses no state has values close to every state. -/
lemma denseRange_of_injective {R : Wave V →L[ℂ] Wave V} (h : ∀ ψ φ, ⟪R ψ, φ⟫_ℂ = ⟪ψ, R φ⟫_ℂ)
    (h0 : ∀ ψ, R ψ = 0 → ψ = 0) : DenseRange R := by
  have h1 : (LinearMap.range (R : Wave V →ₗ[ℂ] Wave V)).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro φ hφ
    refine h0 φ ?_
    rw [← inner_self_eq_zero (𝕜 := ℂ), ← h]
    exact (Submodule.mem_orthogonal _ _).1 hφ _ ⟨_, rfl⟩
  have h2 := Submodule.dense_iff_topologicalClosure_eq_top.2 h1
  exact h2

/-- No wave is the same for all momenta. -/
lemma eq_zero_of_const (hV : Module.finrank ℝ V = 3) {ψ : Wave V} {c : ℂ}
    (h : ψ =ᵐ[volume] fun _ => c) : ψ = 0 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h1 : MemLp (fun _ : V => c) 2 (volume : Measure V) := (memLp_congr_ae h).1 (Lp.memLp ψ)
  rw [memLp_const_iff (by simp) (by simp)] at h1
  have h2 : c = 0 := by
    rcases h1 with h1 | h1
    · exact h1
    · simp [measure_univ_of_isAddLeftInvariant] at h1
  refine Lp.ext (h.trans ?_)
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure V)] with p hp
  rw [hp, h2]; rfl

/-- The contact loses no state. -/
theorem resolvent_injective (hV : Module.finrank ℝ V = 3) (α : ℝ) {κ : ℝ} (hκ : 0 < κ)
    {ψ : Wave V} (h : resolvent hV α hκ ψ = 0) : ψ = 0 := by
  rw [resolvent_apply, sub_eq_zero] at h
  set c := (answer α κ)⁻¹ * ⟪greenWave hV hκ, ψ⟫_ℂ
  refine eq_zero_of_const hV (c := c) ?_
  have h1 : (free hκ ψ : V → ℂ) =ᵐ[volume] ((c • greenWave hV hκ : Wave V) : V → ℂ) := by rw [h]
  filter_upwards [h1, free_ae hκ ψ, Lp.coeFn_smul c (greenWave hV hκ), greenWave_ae hV hκ]
    with p h1 h2 h3 h4
  rw [h2, h3, Pi.smul_apply, h4, smul_eq_mul, mul_comm] at h1
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.2 (green_pos hκ p).ne') h1

/-! ### The bound pair -/

lemma greenWave_ne_zero (hV : Module.finrank ℝ V = 3) {κ : ℝ} (hκ : 0 < κ) :
    greenWave hV hκ ≠ 0 := fun h => by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h1 := greenWave_ae hV hκ
  rw [h] at h1
  have h2 : ∀ᵐ _ : V, False := by
    filter_upwards [h1, Lp.coeFn_zero ℂ 2 (volume : Measure V)] with p h3 h4
    rw [h4] at h3
    exact (Complex.ofReal_ne_zero.2 (green_pos hκ p).ne') h3.symm
  have h3 := (isOpen_univ (X := V)).measure_pos volume ⟨0, trivial⟩
  rw [show (univ : Set V) = {_p : V | ¬ False} by simp, ae_iff.1 h2] at h3
  exact lt_irrefl _ h3

/-- **With a positive scattering length `1/α` the two atoms form a pair of the energy `-α²`.** -/
theorem bound_pair (hV : Module.finrank ℝ V = 3) {α κ : ℝ} (hκ : 0 < κ) (hα : 0 < α)
    (h : κ ≠ α) : resolvent hV α hκ (greenWave hV hα) =
      (((κ ^ 2 - α ^ 2)⁻¹ : ℝ) : ℂ) • greenWave hV hα := by
  have hd : α ^ 2 - κ ^ 2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero (by positivity) (sub_ne_zero.2 (Ne.symm h))
  have hδ : ((α ^ 2 - κ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd
  have e1 := free_greenWave hV hκ hα
  have e2 : ((α ^ 2 - κ ^ 2 : ℝ) : ℂ) * ⟪greenWave hV hκ, greenWave hV hα⟫_ℂ = answer α κ :=
    inner_greenWave hV hκ hα
  refine smul_right_injective _ hδ ?_
  change ((α ^ 2 - κ ^ 2 : ℝ) : ℂ) • resolvent hV α hκ (greenWave hV hα) =
    ((α ^ 2 - κ ^ 2 : ℝ) : ℂ) • _
  have e3 : ((α ^ 2 - κ ^ 2 : ℝ) : ℂ) * (((κ ^ 2 - α ^ 2)⁻¹ : ℝ) : ℂ) = -1 := by
    rw [← Complex.ofReal_mul]
    have : (α ^ 2 - κ ^ 2) * (κ ^ 2 - α ^ 2)⁻¹ = -1 := by
      rw [← neg_sub (α ^ 2), inv_neg, mul_neg, mul_inv_cancel₀ hd]
    rw [this]; simp
  rw [resolvent_apply, smul_sub, e1, smul_smul, smul_smul, mul_left_comm, e2,
    inv_mul_cancel₀ (answer_ne_zero h), e3]
  module

/-- **And there is no other bound pair.** If `ψ` has the energy `-β²`, then `β = α`. So for a
negative scattering length the atoms don't bind, although they attract each other. -/
theorem bound_pair_unique (hV : Module.finrank ℝ V = 3) {α κ β : ℝ} (hκ : 0 < κ) (hβ : 0 < β)
    (h1 : κ ≠ α) (h2 : κ ≠ β) {ψ : Wave V} (hψ : ψ ≠ 0)
    (h : resolvent hV α hκ ψ = (((κ ^ 2 - β ^ 2)⁻¹ : ℝ) : ℂ) • ψ) : β = α := by
  by_contra hc
  have hd : κ ^ 2 - β ^ 2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero (by positivity) (sub_ne_zero.2 h2)
  have e1 := resolvent_sub hV hβ hκ hc h1 ψ
  rw [h, map_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hd, Complex.ofReal_one,
    one_smul, sub_eq_self, smul_eq_zero] at e1
  exact e1.elim (Complex.ofReal_ne_zero.2 (inv_ne_zero hd)) hψ

/-! ### The motion -/

lemma map_change (A : Wave V →L[ℂ] Wave V) (c : ℂ) (u b : Wave V) :
    A (-Complex.I • (u - c • b)) = -Complex.I • (A u - c • A b) := by
  rw [map_smul, map_sub, map_smul]

/-- **Two atoms with a point contact have a motion in time, without any cut-off.** It is linear,
keeps the norm and adds up in time, and for every `κ` it follows Schrödinger's equation
`i ∂ψ/∂t = Hψ`, written with the inverse `R` of `H + κ²`. -/
theorem exists_motion (hV : Module.finrank ℝ V = 3) (α : ℝ) :
    ∃ U : ℝ → Wave V →L[ℂ] Wave V, (∀ ψ, U 0 ψ = ψ) ∧ (∀ s t ψ, U s (U t ψ) = U (s + t) ψ) ∧
      (∀ t ψ, ‖U t ψ‖ = ‖ψ‖) ∧ (∀ ψ, Continuous fun t => U t ψ) ∧
      ∀ (κ : ℝ) (hκ : 0 < κ), κ ≠ α → ∀ ψ t, HasDerivAt (fun t => resolvent hV α hκ (U t ψ))
        (-Complex.I • (U t ψ - ((κ ^ 2 : ℝ) : ℂ) • resolvent hV α hκ (U t ψ))) t := by
  obtain ⟨l, hl, hlα⟩ : ∃ l : ℝ, 0 < l ∧ l ≠ α :=
    ⟨|α| + 1, by positivity, fun h => by linarith [le_abs_self α]⟩
  obtain ⟨W, hW⟩ := exists_isFlow (isSelfAdjoint_of_inner (inner_resolvent hV α hl))
    (denseRange_of_injective (inner_resolvent hV α hl) fun _ => resolvent_injective hV α hl)
  let e : ℝ → ℂ := fun t => Complex.exp (((l ^ 2 * t : ℝ) : ℂ) * Complex.I)
  have he : ∀ t, ‖e t‖ = 1 := fun t => Complex.norm_exp_ofReal_mul_I _
  have hea : ∀ s t, e s * e t = e (s + t) := fun s t => by
    simp only [e]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hed : ∀ t, HasDerivAt e (e t * (((l ^ 2 : ℝ) : ℂ) * Complex.I)) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => ((l ^ 2 * t : ℝ) : ℂ) * Complex.I)
        (((l ^ 2 * 1 : ℝ) : ℂ) * Complex.I) t :=
      (((hasDerivAt_id t).const_mul (l ^ 2)).ofReal_comp).mul_const _
    rw [mul_one] at h1
    exact h1.cexp
  have hl' : ∀ ψ t, HasDerivAt (fun t => resolvent hV α hl (e t • W t ψ))
      (-Complex.I • (e t • W t ψ - ((l ^ 2 : ℝ) : ℂ) • resolvent hV α hl (e t • W t ψ))) t :=
    fun ψ t => by
      have h1 := (hed t).smul (hW.deriv ψ t)
      simp only [map_smul]
      refine h1.congr_deriv ?_
      module
  refine ⟨fun t => e t • W t, fun ψ => ?_, fun s t ψ => ?_, fun t ψ => ?_, fun ψ => ?_, ?_⟩
  · simp [e, hW.zero]
  · rw [smul_apply, smul_apply, smul_apply, map_smul, smul_smul, hea, hW.add]
  · rw [smul_apply, norm_smul, he, one_mul, hW.norm_map]
  · exact (continuous_iff_continuousAt.2 fun t => (hed t).continuousAt).smul (hW.continuous ψ)
  · intro κ hκ hκα ψ t
    have h1 : ∀ φ, resolvent hV α hκ φ = resolvent hV α hl φ +
        ((l ^ 2 - κ ^ 2 : ℝ) : ℂ) • resolvent hV α hκ (resolvent hV α hl φ) := fun φ => by
      rw [← resolvent_sub hV hκ hl hκα hlα, add_sub_cancel]
    have h2 := hl' ψ t
    have h3 := h2.add
      ((((resolvent hV α hκ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h2).const_smul
      ((l ^ 2 - κ ^ 2 : ℝ) : ℂ))
    have h4 : (fun t => resolvent hV α hκ ((e t • W t) ψ)) = fun t =>
        resolvent hV α hl (e t • W t ψ) + ((l ^ 2 - κ ^ 2 : ℝ) : ℂ) •
          resolvent hV α hκ (resolvent hV α hl (e t • W t ψ)) := funext fun s => h1 _
    change HasDerivAt (fun t => resolvent hV α hκ ((e t • W t) ψ)) _ t
    rw [h4]
    refine h3.congr_deriv ?_
    set u := e t • W t ψ
    have h5 := h1 u
    have h6 : resolvent hV α hκ (-Complex.I • (u - ((l ^ 2 : ℝ) : ℂ) • resolvent hV α hl u)) =
        -Complex.I • (resolvent hV α hκ u -
          ((l ^ 2 : ℝ) : ℂ) • resolvent hV α hκ (resolvent hV α hl u)) :=
      map_change _ _ _ _
    change -Complex.I • (u - ((l ^ 2 : ℝ) : ℂ) • resolvent hV α hl u) + ((l ^ 2 - κ ^ 2 : ℝ) : ℂ) •
      resolvent hV α hκ (-Complex.I • (u - ((l ^ 2 : ℝ) : ℂ) • resolvent hV α hl u)) =
      -Complex.I • (u - ((κ ^ 2 : ℝ) : ℂ) • resolvent hV α hκ u)
    rw [h6]
    have h7 : resolvent hV α hl u = resolvent hV α hκ u -
        ((l ^ 2 - κ ^ 2 : ℝ) : ℂ) • resolvent hV α hκ (resolvent hV α hl u) := by
      rw [h5]; abel
    set a := resolvent hV α hκ u
    set c := resolvent hV α hκ (resolvent hV α hl u)
    rw [h7]
    push_cast
    module

end

end PhyslibQuantumMechanics.Dynamics.Contact
