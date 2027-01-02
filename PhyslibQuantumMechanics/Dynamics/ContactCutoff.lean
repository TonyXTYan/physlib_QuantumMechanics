/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.ContactForce

/-!
# A point contact as the limit of contacts with a cut-off

## Overview

`ContactForce` builds two atoms with a point contact directly. This file shows that they are what is
left when a cut-off is taken away. With the cut-off `L` only momenta below `L` take part, and the
energy is `p² + g|χ⟩⟨χ|` with the strength `g = 1/(2π²α - 4πL)`, so that the scattering length stays
`1/α`. As `L` grows the strength goes to zero from below, and the motion converges for every state
and at every time.

## Key results

* `cut_equation` : `cutResolvent` is the inverse of the energy with a cut-off, plus `κ²`.
* `tendsto_coupling` : **the strength goes to zero, and in the end it attracts.**
* `tendsto_cutResolvent` : the inverses converge in norm.
* `exists_tendsto_motion` : **so do the motions.**

## Hypotheses

As in `ContactForce`. `κ` is any positive number other than `α`. The motions count energies from
`-κ²`, which changes each state by a phase that is the same for all of them.

-/

namespace PhyslibQuantumMechanics.Dynamics.Contact

open Filter MeasureTheory Set Metric
open PhyslibQuantumMechanics.Dynamics.FreeWaves PhyslibQuantumMechanics.Dynamics.UnitaryFlow
open scoped InnerProductSpace Topology ComplexConjugate

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

lemma memLp_low (L : ℝ) :
    MemLp ((ball (0 : V) L).indicator fun _ => (1 : ℂ)) 2 (volume : Measure V) :=
  memLp_indicator_const 2 measurableSet_ball.nullMeasurableSet 1 (Or.inr measure_ball_lt_top.ne)

variable (V) in
/-- All momenta below the cut-off `L`, each with the same share. -/
def low (L : ℝ) : Wave V := (memLp_low L).toLp

lemma low_ae (L : ℝ) : low V L =ᵐ[volume] (ball (0 : V) L).indicator fun _ => (1 : ℂ) :=
  (memLp_low L).coeFn_toLp

lemma free_low_ae {κ : ℝ} (hκ : 0 < κ) (L : ℝ) : free hκ (low V L) =ᵐ[volume]
    (ball (0 : V) L).indicator fun p => (green κ p : ℂ) := by
  filter_upwards [free_ae hκ (low V L), low_ae L] with p h1 h2
  rw [h1, h2]
  by_cases h : p ∈ ball (0 : V) L
  · rw [indicator_of_mem h, indicator_of_mem h, mul_one]
  · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]

/-- The strength of the contact with the cut-off `L`. It is chosen so that the scattering length
stays `1/α`. -/
def coupling (α L : ℝ) : ℝ := (2 * Real.pi ^ 2 * α - 4 * Real.pi * L)⁻¹

variable (V) in
/-- The answer of the contact with a cut-off. -/
def cutAnswer (α κ L : ℝ) : ℝ := 2 * Real.pi ^ 2 * α - ∫ p in ball (0 : V) L, gap κ ‖p‖

/-- The inverse of `H + κ²` for the contact with the cut-off `L`. -/
def cutResolvent (α : ℝ) {κ : ℝ} (hκ : 0 < κ) (L : ℝ) : Wave V →L[ℂ] Wave V :=
  free hκ - ((cutAnswer V α κ L : ℂ))⁻¹ •
    InnerProductSpace.rankOne ℂ (free hκ (low V L)) (free hκ (low V L))

lemma cutResolvent_apply (α : ℝ) {κ : ℝ} (hκ : 0 < κ) (L : ℝ) (ψ : Wave V) :
    cutResolvent α hκ L ψ = free hκ ψ -
      ((cutAnswer V α κ L : ℂ)⁻¹ * ⟪free hκ (low V L), ψ⟫_ℂ) • free hκ (low V L) := by
  rw [cutResolvent, sub_apply, smul_apply, InnerProductSpace.rankOne_apply, smul_smul]

lemma inner_cutResolvent (α : ℝ) {κ : ℝ} (hκ : 0 < κ) (L : ℝ) (ψ φ : Wave V) :
    ⟪cutResolvent α hκ L ψ, φ⟫_ℂ = ⟪ψ, cutResolvent α hκ L φ⟫_ℂ := by
  rw [cutResolvent_apply, cutResolvent_apply, inner_sub_left, inner_sub_right, inner_free,
    inner_smul_left, inner_smul_right, map_mul, map_inv₀, Complex.conj_ofReal, inner_conj_symm]
  ring

lemma inner_low (hV : Module.finrank ℝ V = 3) {κ : ℝ} (hκ : 0 < κ) {L : ℝ} (hL : 0 < L) :
    ⟪low V L, free hκ (low V L)⟫_ℂ =
      ((4 * Real.pi * L - ∫ p in ball (0 : V) L, gap κ ‖p‖ : ℝ) : ℂ) := by
  have h1 : ∫ p in ball (0 : V) L, green κ p =
      4 * Real.pi * L - ∫ p in ball (0 : V) L, gap κ ‖p‖ := by
    have hi : IntegrableOn (fun p : V => green κ p) (ball 0 L) :=
      ((continuous_green hκ).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : V) L)).mono_set ball_subset_closedBall
    rw [← integral_ball hV hL, eq_sub_iff_add_eq,
      ← integral_add hi (integrable_gap hV hκ).integrableOn]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_ne_zero hV)] with p hp
    rw [gap_eq hκ hp, add_sub_cancel]
  rw [← h1, ← integral_complex_ofReal, L2.inner_def, ← integral_indicator measurableSet_ball]
  refine integral_congr_ae ?_
  filter_upwards [low_ae L, free_low_ae hκ L] with p h2 h3
  rw [h2, h3, RCLike.inner_apply]
  by_cases h : p ∈ ball (0 : V) L
  · simp only [indicator_of_mem h, map_one, mul_one]
  · simp only [indicator_of_notMem h, mul_zero, map_zero]

/-- **The contact with a cut-off really has the energy `p² + g|χ⟩⟨χ|`**, where `χ` holds all momenta
below the cut-off: `φ = R ψ` solves `(p² + κ²) φ + g ⟨χ, φ⟩ χ = ψ`. -/
theorem cut_equation (hV : Module.finrank ℝ V = 3) {α κ : ℝ} (hκ : 0 < κ) {L : ℝ} (hL : 0 < L)
    (h1 : 2 * Real.pi ^ 2 * α - 4 * Real.pi * L ≠ 0) (h2 : cutAnswer V α κ L ≠ 0) (ψ : Wave V) :
    ∀ᵐ p : V, ((‖p‖ ^ 2 + κ ^ 2 : ℝ) : ℂ) * cutResolvent α hκ L ψ p +
      coupling α L * ⟪low V L, cutResolvent α hκ L ψ⟫_ℂ * low V L p = ψ p := by
  set c := (cutAnswer V α κ L : ℂ)⁻¹ * ⟪free hκ (low V L), ψ⟫_ℂ with hc
  have h2' : (cutAnswer V α κ L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2
  have h1' : ((2 * Real.pi ^ 2 * α - 4 * Real.pi * L : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1
  have h3 : coupling α L * ⟪low V L, cutResolvent α hκ L ψ⟫_ℂ = c := by
    rw [cutResolvent_apply, inner_sub_right, ← inner_free, inner_smul_right, inner_low hV hκ hL,
      coupling, Complex.ofReal_inv, ← hc]
    have h4 : ⟪free hκ (low V L), ψ⟫_ℂ = cutAnswer V α κ L * c := by
      rw [hc, mul_inv_cancel_left₀ h2']
    rw [h4, inv_mul_eq_iff_eq_mul₀ h1', cutAnswer]
    push_cast
    ring
  have h5 : (cutResolvent α hκ L ψ : V → ℂ) =ᵐ[volume]
      ((free hκ ψ - c • free hκ (low V L) : Wave V) : V → ℂ) := by rw [cutResolvent_apply]
  filter_upwards [h5, Lp.coeFn_sub (free hκ ψ) (c • free hκ (low V L)),
    Lp.coeFn_smul c (free hκ (low V L)), free_ae hκ ψ, free_ae hκ (low V L)] with p e1 e2 e3 e4 e5
  have h6 : ((‖p‖ ^ 2 + κ ^ 2 : ℝ) : ℂ) * (green κ p : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, green, mul_inv_cancel₀ (denom_pos hκ p).ne', Complex.ofReal_one]
  rw [h3, e1, e2, Pi.sub_apply, e3, Pi.smul_apply, e4, e5, smul_eq_mul]
  linear_combination (ψ p - c * low V L p) * h6

/-- So it loses no state. -/
lemma cutResolvent_injective (hV : Module.finrank ℝ V = 3) {α κ : ℝ} (hκ : 0 < κ) {L : ℝ}
    (hL : 0 < L) (h1 : 2 * Real.pi ^ 2 * α - 4 * Real.pi * L ≠ 0) (h2 : cutAnswer V α κ L ≠ 0)
    {ψ : Wave V} (h : cutResolvent α hκ L ψ = 0) : ψ = 0 := by
  refine Lp.ext ?_
  filter_upwards [cut_equation hV hκ hL h1 h2 ψ, Lp.coeFn_zero ℂ 2 (volume : Measure V)]
    with p h3 h4
  rw [h, inner_zero_right, mul_zero, zero_mul, add_zero, h4] at h3
  rw [h4, ← h3]
  simp

/-! ### Taking the cut-off away -/

lemma tendsto_ball {f : V → ℝ} (hf : Integrable f) :
    Tendsto (fun L : ℝ => ∫ p in ball (0 : V) L, f p) atTop (𝓝 (∫ p, f p)) :=
  (aecover_ball (x := (0 : V)) tendsto_id).integral_tendsto_of_countably_generated hf

/-- **The strength of the contact goes to zero**: the smaller the contact, the weaker it has to be,
and in the end it always attracts. -/
theorem tendsto_coupling (α : ℝ) : Tendsto (coupling α) atTop (𝓝[<] 0) := by
  have h1 : Tendsto (fun L : ℝ => 2 * Real.pi ^ 2 * α - 4 * Real.pi * L) atTop atBot := by
    have h2 : Tendsto (fun L : ℝ => 4 * Real.pi * L) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    exact tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp h2)
  exact tendsto_inv_atBot_nhdsLT_zero.comp h1

lemma tendsto_cutAnswer (hV : Module.finrank ℝ V = 3) (α : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun L => (cutAnswer V α κ L : ℂ)) atTop (𝓝 (answer α κ)) := by
  refine (Complex.continuous_ofReal.tendsto _).comp ?_
  have h1 := (tendsto_ball (integrable_gap hV hκ)).const_sub (2 * Real.pi ^ 2 * α)
  rw [integral_gap hV hκ, ← mul_sub] at h1
  exact h1

lemma tendsto_free_low (hV : Module.finrank ℝ V = 3) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun L => free hκ (low V L)) atTop (𝓝 (greenWave hV hκ)) := by
  have hi := integrable_green_mul hV hκ hκ
  have e1 : ∀ L, ⟪free hκ (low V L), free hκ (low V L)⟫_ℂ =
      ((∫ p in ball (0 : V) L, green κ p * green κ p : ℝ) : ℂ) := fun L => by
    rw [← integral_complex_ofReal, L2.inner_def, ← integral_indicator measurableSet_ball]
    refine integral_congr_ae ?_
    filter_upwards [free_low_ae hκ L] with p h3
    rw [h3, RCLike.inner_apply]
    by_cases h : p ∈ ball (0 : V) L
    · simp only [indicator_of_mem h, Complex.conj_ofReal, Complex.ofReal_mul]
    · simp only [indicator_of_notMem h, zero_mul]
  have e2 : ∀ L, ⟪free hκ (low V L), greenWave hV hκ⟫_ℂ =
      ((∫ p in ball (0 : V) L, green κ p * green κ p : ℝ) : ℂ) := fun L => by
    rw [← integral_complex_ofReal, L2.inner_def, ← integral_indicator measurableSet_ball]
    refine integral_congr_ae ?_
    filter_upwards [free_low_ae hκ L, greenWave_ae hV hκ] with p h3 h4
    rw [h3, h4, RCLike.inner_apply]
    by_cases h : p ∈ ball (0 : V) L
    · simp only [indicator_of_mem h, Complex.conj_ofReal, Complex.ofReal_mul]
    · simp only [indicator_of_notMem h, map_zero, mul_zero]
  have e3 : ⟪greenWave hV hκ, greenWave hV hκ⟫_ℂ = ((∫ p : V, green κ p * green κ p : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [greenWave_ae hV hκ] with p h1
    rw [h1, RCLike.inner_apply, Complex.conj_ofReal]
    push_cast
    ring
  have e4 : ∀ L, ‖free hκ (low V L) - greenWave hV hκ‖ =
      √((∫ p : V, green κ p * green κ p) - ∫ p in ball (0 : V) L, green κ p * green κ p) :=
    fun L => by
      have a1 := @norm_sub_sq ℂ (Wave V) _ _ _ (free hκ (low V L)) (greenWave hV hκ)
      have a2 := @inner_self_eq_norm_sq ℂ (Wave V) _ _ _ (free hκ (low V L))
      have a3 := @inner_self_eq_norm_sq ℂ (Wave V) _ _ _ (greenWave hV hκ)
      rw [RCLike.re_to_complex] at a1 a2 a3
      rw [e1, Complex.ofReal_re] at a2
      rw [e3, Complex.ofReal_re] at a3
      rw [e2, Complex.ofReal_re, ← a2, ← a3] at a1
      rw [← Real.sqrt_sq (norm_nonneg (free hκ (low V L) - greenWave hV hκ)), a1]
      congr 1
      ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := ((tendsto_ball hi).const_sub (∫ p : V, green κ p * green κ p)).sqrt
  rw [sub_self, Real.sqrt_zero] at h1
  exact h1.congr fun L => (e4 L).symm

lemma tendsto_rankOne {ι : Type*} {l : Filter ι} {u : ι → Wave V} {v : Wave V}
    (h : Tendsto u l (𝓝 v)) : Tendsto (fun i => InnerProductSpace.rankOne ℂ (u i) (u i)) l
      (𝓝 (InnerProductSpace.rankOne ℂ v v)) := by
  have h0 := tendsto_iff_norm_sub_tendsto_zero.1 h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun i => ‖u i - v‖ * ‖u i‖ + ‖v‖ * ‖u i - v‖) l (𝓝 0) := by
    simpa using (h0.mul h.norm).add (h0.const_mul ‖v‖)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) h1
  have e : InnerProductSpace.rankOne ℂ (u i) (u i) - InnerProductSpace.rankOne ℂ v v =
      InnerProductSpace.rankOne ℂ (u i - v) (u i) + InnerProductSpace.rankOne ℂ v (u i - v) := by
    rw [map_sub, map_sub, sub_apply]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [InnerProductSpace.norm_rankOne, InnerProductSpace.norm_rankOne]

/-- **Without the cut-off the inverses converge to the one of the point contact.** -/
theorem tendsto_cutResolvent (hV : Module.finrank ℝ V = 3) {α κ : ℝ} (hκ : 0 < κ) (h : κ ≠ α) :
    Tendsto (fun L => cutResolvent (V := V) α hκ L) atTop (𝓝 (resolvent hV α hκ)) := by
  have h1 := tendsto_free_low hV hκ
  exact tendsto_const_nhds.sub (((tendsto_cutAnswer hV α hκ).inv₀ (answer_ne_zero h)).smul
    (tendsto_rankOne h1))

/-- **The point contact is the limit of contacts with a cut-off, also in time.** Count energies from
`-κ²`. From some cut-off on there is a motion `W L` with the cut-off `L`, there is a motion `U`
without one, and for every state and at every time `W L` comes to `U`. -/
theorem exists_tendsto_motion (hV : Module.finrank ℝ V = 3) {α κ : ℝ} (hκ : 0 < κ) (h : κ ≠ α) :
    ∃ (U : ℝ → Wave V →L[ℂ] Wave V) (W : ℝ → ℝ → Wave V →L[ℂ] Wave V),
      IsFlow (resolvent hV α hκ) U ∧ (∀ᶠ L in atTop, IsFlow (cutResolvent α hκ L) (W L)) ∧
      ∀ ψ t, Tendsto (fun L => W L t ψ) atTop (𝓝 (U t ψ)) := by
  have hd := denseRange_of_injective (inner_resolvent hV α hκ) fun _ => resolvent_injective hV α hκ
  obtain ⟨U, hU⟩ := exists_isFlow (isSelfAdjoint_of_inner (inner_resolvent hV α hκ)) hd
  have h1 : ∀ᶠ L in atTop, ∃ W, IsFlow (cutResolvent (V := V) α hκ L) W := by
    filter_upwards [(tendsto_cutAnswer hV α hκ).eventually_ne (answer_ne_zero h),
      eventually_gt_atTop 0, eventually_gt_atTop (Real.pi * α / 2)] with L a1 a2 a3
    have a4 : 2 * Real.pi ^ 2 * α - 4 * Real.pi * L ≠ 0 := by
      have := Real.pi_pos
      refine ne_of_lt ?_
      nlinarith
    exact exists_isFlow (isSelfAdjoint_of_inner (inner_cutResolvent α hκ L))
      (denseRange_of_injective (inner_cutResolvent α hκ L) fun _ =>
        cutResolvent_injective hV hκ a2 a4 (Complex.ofReal_ne_zero.1 a1))
  classical
  let W : ℝ → ℝ → Wave V →L[ℂ] Wave V := fun L =>
    if hL : ∃ W, IsFlow (cutResolvent (V := V) α hκ L) W then hL.choose else 0
  have hW : ∀ᶠ L in atTop, IsFlow (cutResolvent α hκ L) (W L) := by
    filter_upwards [h1] with L hL
    simp only [W, dite_eq_left hL]
    exact hL.choose_spec
  exact ⟨U, W, hU, hW, fun ψ t => hU.tendsto hW
    (Eventually.of_forall fun L => inner_cutResolvent α hκ L) hd (tendsto_cutResolvent hV hκ h) ψ t⟩

end

end PhyslibQuantumMechanics.Dynamics.Contact
