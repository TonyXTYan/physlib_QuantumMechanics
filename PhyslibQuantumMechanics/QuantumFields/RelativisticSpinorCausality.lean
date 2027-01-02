/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.QuantumFields.RelativisticCausality
import PhyslibQuantumMechanics.QuantumFields.RelativisticSpinor

/-!
# Light cones for particles of spin ½

## Overview

A particle of spin ½ has several components, and Dirac's matrices give its energy. This file takes
the free field of such particles without a cut-off on the momenta. Each measurement has a weight `f`
with one value for each component, at a time `t`.

The field and its adjoint anticommute if light can't get from one weight to the other. A measurement
is made of pairs of fields, so two such measurements commute. As for spin 0 the reason is classical:
each component solves the Klein-Gordon equation, and the energy operator doesn't reach beyond the
place where a wave is. Both signs of the energy are needed, which stand for particles and
antiparticles.

## Key results

* `DiracMatrices` : a matrix for the energy whose square is `|p|² + m²`, in any dimension.
  `diracMatrices` is the usual choice in three dimensions, with four components.
* `inner_state` : the overlap of two one-particle states is that of `f` with the wave from `g`.
* `inner_state_eq_zero` : it vanishes if the weights are further apart than light travels.
* `anticommutator_spacelike` : then the field and the adjoint field anticommute.
* `spinor_spacelike_commute` : **then two measurements commute**, each made of an adjoint
  field and a field.
* `exists_modes_of_sign` : modes as these theorems need them exist, each with a definite sign of the
  energy.

## Hypotheses

Units have `ħ = c = 1`. The mass is positive, and space has any finite dimension for which the
matrices are given. The weights are Schwartz functions, and there is a gap `δ > 0` between them on
top of the distance that light travels. Measurements reach finitely many modes, as in
`RelativisticCausality`: any orthonormal modes whose span holds the states of all of them. The
field is free.
-/

namespace PhyslibQuantumMechanics.QuantumFields.Relativistic

open PhyslibQuantumMechanics.ManyParticles MeasureTheory KleinGordon LineDeriv Filter
open scoped InnerProductSpace ComplexConjugate SchwartzMap FourierTransform Topology

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S] {m : ℝ}

variable (V S m) in
/-- Dirac's matrices: the energy of a particle with momentum `v` is `velocity v + mass`, and its
square is `|v|² + m²`. -/
structure DiracMatrices where
  /-- the part that grows with the momentum -/
  velocity : V →L[ℝ] S →L[ℂ] S
  /-- the energy at rest -/
  mass : S →L[ℂ] S
  /-- the energy is a symmetric operator -/
  symm : ∀ v a b, ⟪(velocity v + mass) a, b⟫_ℂ = ⟪a, (velocity v + mass) b⟫_ℂ
  /-- its square is the square of the relativistic energy -/
  sq : ∀ v a, (velocity v + mass) ((velocity v + mass) a) = ((‖v‖ ^ 2 + m ^ 2 : ℝ) : ℂ) • a

namespace DiracMatrices

variable (D : DiracMatrices V S m)

/-- The energy at the wave vector `ξ`. -/
def energyAt (ξ : V) : S →L[ℂ] S := D.velocity ((2 * Real.pi) • ξ) + D.mass

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma dispersion_sq (m : ℝ) (ξ : V) :
    dispersion (m ^ 2) ξ ^ 2 = ‖(2 * Real.pi) • ξ‖ ^ 2 + m ^ 2 := by
  rw [dispersion, Real.sq_sqrt (by positivity), norm_smul, mul_pow, mul_pow,
    Real.norm_eq_abs, sq_abs, mul_pow]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [CompleteSpace S] in
lemma energyAt_sq (ξ : V) (a : S) :
    D.energyAt ξ (D.energyAt ξ a) = ((dispersion (m ^ 2) ξ ^ 2 : ℝ) : ℂ) • a := by
  rw [dispersion_sq]
  exact D.sq _ a

/-- The energy as an operator on wave functions, `-i α·∇ + β m`. -/
def hamiltonian (f : 𝓢(V, S)) : 𝓢(V, S) :=
  ∑ i, SchwartzMap.postcompCLM (𝕜 := ℂ) ((-Complex.I) • D.velocity (stdOrthonormalBasis ℝ V i))
    (∂_{stdOrthonormalBasis ℝ V i} f) + SchwartzMap.postcompCLM (𝕜 := ℂ) D.mass f

omit [FiniteDimensional ℝ V] [BorelSpace V] [MeasurableSpace V] [CompleteSpace S] in
lemma postcomp_apply (L : S →L[ℂ] S) (f : 𝓢(V, S)) (x : V) :
    SchwartzMap.postcompCLM (𝕜 := ℂ) L f x = L (f x) := rfl

lemma fourier_postcomp (L : S →L[ℂ] S) (f : 𝓢(V, S)) (ξ : V) :
    𝓕 (SchwartzMap.postcompCLM (𝕜 := ℂ) L f) ξ = L (𝓕 f ξ) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq,
    ← ContinuousLinearMap.integral_comp_comm]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Circle.smul_def, postcomp_apply, map_smul]
  · exact (Real.fourierIntegral_convergent_iff ξ).2 f.integrable

/-- On waves the operator is multiplication by the energy. -/
lemma fourier_hamiltonian (f : 𝓢(V, S)) (ξ : V) :
    𝓕 (D.hamiltonian f) ξ = D.energyAt ξ (𝓕 f ξ) := by
  have h1 : 𝓕 (D.hamiltonian f) ξ =
      ∑ i, 𝓕 (SchwartzMap.postcompCLM (𝕜 := ℂ)
        ((-Complex.I) • D.velocity (stdOrthonormalBasis ℝ V i))
          (∂_{stdOrthonormalBasis ℝ V i} f)) ξ +
        𝓕 (SchwartzMap.postcompCLM (𝕜 := ℂ) D.mass f) ξ := by
    rw [hamiltonian, FourierTransform.fourier_add, FourierTransform.fourier_sum]
    simp
  have hξ : (2 * Real.pi) • ξ = ∑ i, ((2 * Real.pi) * ⟪stdOrthonormalBasis ℝ V i, ξ⟫_ℝ) •
      stdOrthonormalBasis ℝ V i := by
    conv_lhs => rw [← (stdOrthonormalBasis ℝ V).sum_repr ξ]
    rw [Finset.smul_sum]
    simp [smul_smul, OrthonormalBasis.repr_apply_apply]
  rw [h1, energyAt, add_apply, fourier_postcomp, hξ, map_sum,
    sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht : (fun ξ : V => ⟪ξ, stdOrthonormalBasis ℝ V i⟫_ℝ).HasTemperateGrowth := by fun_prop
  rw [fourier_postcomp, SchwartzMap.fourier_lineDerivOp_eq]
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply ht, map_smul]
  rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul, smul_smul, smul_smul, real_inner_comm]
  congr 1
  push_cast
  linear_combination (-2 * Real.pi * (⟪stdOrthonormalBasis ℝ V i, ξ⟫_ℝ : ℂ)) * Complex.I_mul_I

omit [MeasurableSpace V] [BorelSpace V] [CompleteSpace S] in
/-- The operator doesn't reach beyond the place where the wave function is. -/
lemma tsupport_hamiltonian (f : 𝓢(V, S)) {x : V} (hx : D.hamiltonian f x ≠ 0) :
    x ∈ tsupport f := by
  by_contra h
  refine hx ?_
  have h1 : f x = 0 := image_eq_zero_of_notMem_tsupport h
  have h2 : ∀ v : V, (∂_{v} f) x = 0 := fun v =>
    image_eq_zero_of_notMem_tsupport fun h' => h (SchwartzMap.tsupport_lineDerivOp_subset v f h')
  rw [hamiltonian]
  simp only [add_apply, sum_apply, postcomp_apply, h1, h2, map_zero,
    Finset.sum_const_zero, add_zero]

/-! ### One particle -/

lemma fourier_cos (r : ℝ) (g : 𝓢(V, S)) (ξ : V) :
    𝓕 (cosEvolution S r (m ^ 2) g) ξ = cosMultiplier r (m ^ 2) ξ • 𝓕 g ξ := by
  rw [cosEvolution, SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_cosMultiplier r (sq_nonneg m))]

lemma fourier_sine (r : ℝ) (g : 𝓢(V, S)) (ξ : V) :
    𝓕 (sineEvolution S r (m ^ 2) g) ξ = multiplier r (m ^ 2) ξ • 𝓕 g ξ := by
  rw [sineEvolution, SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_multiplier r (sq_nonneg m))]

/-- The amplitude at the wave vector `ξ` of the state `exp(i t H) f`. -/
def amplitude (t : ℝ) (f : 𝓢(V, S)) (ξ : V) : S :=
  cosMultiplier t (m ^ 2) ξ • 𝓕 f ξ + (Complex.I * multiplier t (m ^ 2) ξ) • 𝓕 (D.hamiltonian f) ξ

omit [CompleteSpace S] in
lemma memLp_amplitude (t : ℝ) (f : 𝓢(V, S)) :
    MemLp (D.amplitude t f) 2 (volume : Measure V) := by
  have hc := (hasTemperateGrowth_cosMultiplier (E := V) t (sq_nonneg m)).1.continuous
  have hs := (hasTemperateGrowth_multiplier (E := V) t (sq_nonneg m)).1.continuous
  refine MemLp.add ?_ ?_
  · refine MemLp.of_le_mul (c := 1) ((𝓕 f).memLp 2 volume)
      (hc.smul (𝓕 f).continuous).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    rw [norm_smul]
    gcongr
    rw [cosMultiplier, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  · refine MemLp.of_le_mul (c := |t|) ((𝓕 (D.hamiltonian f)).memLp 2 volume)
      ((continuous_const.mul hs).smul (𝓕 (D.hamiltonian f)).continuous).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul]
    gcongr
    exact norm_multiplier_le _ _ _

/-- The one-particle state `exp(i t H) f`, for a weight `f` at the time `t`. -/
def state (t : ℝ) (f : 𝓢(V, S)) : Lp S 2 (volume : Measure V) := (D.memLp_amplitude t f).toLp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [CompleteSpace S] in
lemma inner_energyAt (ξ : V) (a b : S) :
    ⟪D.energyAt ξ a, b⟫_ℂ = ⟪a, D.energyAt ξ b⟫_ℂ := D.symm _ a b

lemma inner_amplitude (hm : 0 < m) (t s : ℝ) (f g : 𝓢(V, S)) (ξ : V) :
    ⟪D.amplitude t f ξ, D.amplitude s g ξ⟫_ℂ =
      ⟪𝓕 f ξ, 𝓕 (cosEvolution S (s - t) (m ^ 2) g) ξ⟫_ℂ +
      Complex.I * ⟪𝓕 f ξ, 𝓕 (sineEvolution S (s - t) (m ^ 2) (D.hamiltonian g)) ξ⟫_ℂ := by
  have hd := dispersion_pos (pow_pos hm 2) ξ
  have hd' : (dispersion (m ^ 2) ξ : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have e1 : ⟪D.energyAt ξ (𝓕 f ξ), D.energyAt ξ (𝓕 g ξ)⟫_ℂ =
      (dispersion (m ^ 2) ξ : ℂ) ^ 2 * ⟪𝓕 f ξ, 𝓕 g ξ⟫_ℂ := by
    rw [inner_energyAt, energyAt_sq, inner_smul_right]
    push_cast
    rfl
  rw [fourier_cos, fourier_sine, amplitude, amplitude, fourier_hamiltonian, fourier_hamiltonian]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, e1,
    inner_energyAt, map_mul, Complex.conj_I, multiplier, cosMultiplier,
    Real.sincPropagator_eq_sin_div hd.ne', Complex.conj_ofReal, mul_sub, Real.cos_sub,
    Real.sin_sub]
  push_cast
  field_simp
  linear_combination (-(⟪𝓕 f ξ, 𝓕 g ξ⟫_ℂ * dispersion (m ^ 2) ξ *
    Complex.sin (dispersion (m ^ 2) ξ * t) * Complex.sin (dispersion (m ^ 2) ξ * s))) *
    Complex.I_mul_I

omit [CompleteSpace S] in
lemma integrable_inner_fourier (f g : 𝓢(V, S)) :
    Integrable (fun ξ => ⟪𝓕 f ξ, 𝓕 g ξ⟫_ℂ) (volume : Measure V) := by
  refine (L2.integrable_inner (𝕜 := ℂ) (((𝓕 f).memLp 2 volume).toLp)
    (((𝓕 g).memLp 2 volume).toLp)).congr ?_
  filter_upwards [((𝓕 f).memLp 2 (volume : Measure V)).coeFn_toLp,
    ((𝓕 g).memLp 2 (volume : Measure V)).coeFn_toLp] with ξ h1 h2
  rw [h1, h2]

/-- The overlap of two states is the overlap of `f` with the wave that starts from `g`. -/
theorem inner_state (hm : 0 < m) (t s : ℝ) (f g : 𝓢(V, S)) :
    ⟪D.state t f, D.state s g⟫_ℂ = (∫ x, ⟪f x, cosEvolution S (s - t) (m ^ 2) g x⟫_ℂ) +
      Complex.I * ∫ x, ⟪f x, sineEvolution S (s - t) (m ^ 2) (D.hamiltonian g) x⟫_ℂ := by
  rw [← SchwartzMap.integral_inner_fourier_fourier f (cosEvolution S (s - t) (m ^ 2) g),
    ← SchwartzMap.integral_inner_fourier_fourier f
      (sineEvolution S (s - t) (m ^ 2) (D.hamiltonian g)), L2.inner_def,
    ← integral_const_mul, ← integral_add]
  · refine integral_congr_ae ?_
    filter_upwards [(D.memLp_amplitude t f).coeFn_toLp, (D.memLp_amplitude s g).coeFn_toLp]
      with ξ h1 h2
    rw [state, state, h1, h2, D.inner_amplitude hm]
  · exact integrable_inner_fourier _ _
  · exact (integrable_inner_fourier _ _).const_mul _

/-- The time derivative of a wave that hasn't arrived is zero too. -/
lemma cosEvolution_eq_zero (g : 𝓢(V, S)) (x : V) {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (hg : ∀ y, g y ≠ 0 → r + δ ≤ ‖y - x‖) : cosEvolution S r (m ^ 2) g x = 0 := by
  have h1 := (hasDerivAt_sineEvolution_apply (sq_nonneg m) g x r).hasDerivWithinAt
    (s := Set.Ici r)
  have h2 : HasDerivWithinAt (fun r => sineEvolution S r (m ^ 2) g x) 0 (Set.Ici r) r := by
    refine (hasDerivWithinAt_const r (Set.Ici r) (0 : S)).congr_of_eventuallyEq ?_
      (sineEvolution_apply_eq_zero' (sq_nonneg m) g x hr hδ hg)
    filter_upwards [Ico_mem_nhdsGE (by linarith : r < r + δ / 2)] with q hq
    exact sineEvolution_apply_eq_zero' (sq_nonneg m) g x (hr.trans hq.1) (half_pos hδ)
      fun y hy => by linarith [hg y hy, hq.2]
  exact (uniqueDiffWithinAt_Ici r).eq_deriv _ h1 h2

/-- **No overlap outside the light cones.** -/
theorem inner_state_eq_zero (hm : 0 < m) {t s δ : ℝ} (hδ : 0 < δ) {f g : 𝓢(V, S)}
    (h : ∀ x y, f x ≠ 0 → g y ≠ 0 → |s - t| + δ ≤ ‖x - y‖) : ⟪D.state t f, D.state s g⟫_ℂ = 0 := by
  have key : ∀ {t s : ℝ} {f g : 𝓢(V, S)},
      (∀ x y, f x ≠ 0 → g y ≠ 0 → |s - t| + δ ≤ ‖x - y‖) → t ≤ s →
      ⟪D.state t f, D.state s g⟫_ℂ = 0 := by
    intro t s f g h hts
    have h0 := sub_nonneg.2 hts
    rw [abs_of_nonneg h0] at h
    rw [D.inner_state hm, integral_eq_zero_of_ae, integral_eq_zero_of_ae, mul_zero, add_zero]
    all_goals refine Eventually.of_forall fun x => ?_
    all_goals by_cases hx : f x = 0
    · simp [hx]
    · have h1 : sineEvolution S (s - t) (m ^ 2) (D.hamiltonian g) x = 0 := by
        refine sineEvolution_apply_eq_zero' (sq_nonneg m) _ x h0 hδ fun y hy => ?_
        have hc : IsClosed {y : V | s - t + δ ≤ ‖y - x‖} :=
          isClosed_le continuous_const (by fun_prop)
        refine closure_minimal (fun z hz => ?_) hc (D.tsupport_hamiltonian g hy)
        rw [Set.mem_ofPred_eq, norm_sub_rev]
        exact h x z hx hz
      simp [h1]
    · simp [hx]
    · have h1 : cosEvolution S (s - t) (m ^ 2) g x = 0 :=
        cosEvolution_eq_zero g x h0 hδ fun y hy => by
          rw [norm_sub_rev]
          exact h x y hx hy
      simp [h1]
  rcases le_total t s with hts | hts
  · exact key h hts
  · rw [← inner_conj_symm, key (fun x y hx hy => ?_) hts, map_zero]
    rw [abs_sub_comm, norm_sub_rev]
    exact h y x hy hx

/-! ### The field -/

variable {F E : Type*} [DecidableEq F] [Fintype F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The coefficients of the field with the weight `a.1` at the time `a.2`, on the modes `b`. -/
def coefficient (b : F → Lp S 2 (volume : Measure V)) (n : F) (a : 𝓢(V, S) × ℝ) : ℂ :=
  ⟪D.state a.2 a.1, b n⟫_ℂ

omit [CompleteSpace S] [DecidableEq F] in
lemma twoPoint_coefficient {b : F → Lp S 2 (volume : Measure V)} (hb : Orthonormal ℂ b)
    {a : 𝓢(V, S) × ℝ} (ha : D.state a.2 a.1 ∈ Submodule.span ℂ (Set.range b))
    (c : 𝓢(V, S) × ℝ) :
    twoPoint (D.coefficient b) a c = ⟪D.state a.2 a.1, D.state c.2 c.1⟫_ℂ := by
  simp only [twoPoint, coefficient, inner_conj_symm]
  generalize D.state c.2 c.1 = v
  generalize D.state a.2 a.1 = w at ha ⊢
  induction ha using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨k, rfl⟩ := hu
    classical
    simp [orthonormal_iff_ite.1 hb]
  | zero => simp
  | add u w _ _ h1 h2 => simp only [inner_add_left, add_mul, Finset.sum_add_distrib, h1, h2]
  | smul z u _ h1 => simp only [inner_smul_left, mul_assoc, ← Finset.mul_sum, h1]

variable (M : FermionModes F E) (P : F → Prop) [DecidablePred P]

/-- **The field and its adjoint anticommute outside each other's light cones.** -/
theorem anticommutator_spacelike (hm : 0 < m) {b : F → Lp S 2 (volume : Measure V)}
    (hb : Orthonormal ℂ b) {t s δ : ℝ} (hδ : 0 < δ) {f g : 𝓢(V, S)}
    (h : ∀ x y, f x ≠ 0 → g y ≠ 0 → |s - t| + δ ≤ ‖x - y‖)
    (hf : D.state t f ∈ Submodule.span ℂ (Set.range b)) :
    spinor M P (D.coefficient b) (f, t) * spinorAdj M P (D.coefficient b) (g, s) +
      spinorAdj M P (D.coefficient b) (g, s) * spinor M P (D.coefficient b) (f, t) = 0 := by
  have e : twoPoint (D.coefficient b) (f, t) (g, s) = 0 :=
    (D.twoPoint_coefficient hb (a := (f, t)) hf (g, s)).trans (D.inner_state_eq_zero hm hδ h)
  rw [anticomm_adj, e, zero_smul]

/-- **Measurements of spin ½ that light can't connect commute.** -/
theorem spinor_spacelike_commute (hm : 0 < m) {b : F → Lp S 2 (volume : Measure V)}
    (hb : Orthonormal ℂ b) {t s δ : ℝ} (hδ : 0 < δ) {f f' g g' : 𝓢(V, S)}
    (h : ∀ x y, (f x ≠ 0 ∨ f' x ≠ 0) → (g y ≠ 0 ∨ g' y ≠ 0) → |s - t| + δ ≤ ‖x - y‖)
    (hf : ∀ u ∈ [D.state t f, D.state t f', D.state s g, D.state s g'],
      u ∈ Submodule.span ℂ (Set.range b)) :
    Commute
      (spinorAdj M P (D.coefficient b) (f, t) * spinor M P (D.coefficient b) (f', t))
      (spinorAdj M P (D.coefficient b) (g, s) * spinor M P (D.coefficient b) (g', s)) := by
  refine pair_commute ?_ (anticomm_adj_adj M P _ _ _) (anticomm M P _ _ _) ?_
  · exact D.anticommutator_spacelike M P hm hb hδ (fun x y hx hy => h x y (.inr hx) (.inl hy))
      (hf _ (by simp))
  · rw [add_comm]
    refine D.anticommutator_spacelike M P hm hb hδ (fun x y hx hy => ?_) (hf _ (by simp))
    rw [abs_sub_comm, norm_sub_rev]
    exact h y x (.inl hy) (.inr hx)

/-! ### Modes of definite energy -/

/-- A state of positive (`σ = 1`) or negative (`σ = -1`) energy. -/
def HasSign (σ : ℝ) (u : Lp S 2 (volume : Measure V)) : Prop :=
  ∀ᵐ ξ, D.energyAt ξ (u ξ) = ((σ * dispersion (m ^ 2) ξ : ℝ) : ℂ) • u ξ

/-- The states with a given sign of the energy. -/
def signSpace (σ : ℝ) : Submodule ℂ (Lp S 2 (volume : Measure V)) where
  carrier := {u | D.HasSign σ u}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero S 2 (volume : Measure V)] with ξ h
    simp only [h, Pi.zero_apply, map_zero, smul_zero]
  add_mem' {u v} hu hv := by
    filter_upwards [hu, hv, Lp.coeFn_add u v] with ξ h1 h2 h3
    rw [h3, Pi.add_apply, map_add, h1, h2, smul_add]
  smul_mem' c u hu := by
    filter_upwards [hu, Lp.coeFn_smul c u] with ξ h1 h2
    rw [h2, Pi.smul_apply, map_smul, h1, smul_comm]

omit [CompleteSpace S] in
/-- States of opposite sign are orthogonal. -/
lemma inner_signs (hm : 0 < m) {u v : Lp S 2 (volume : Measure V)} (hu : D.HasSign 1 u)
    (hv : D.HasSign (-1) v) : ⟪u, v⟫_ℂ = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hu, hv] with ξ h1 h2
  have hd : (dispersion (m ^ 2) ξ : ℂ) ≠ 0 := by
    exact_mod_cast (dispersion_pos (pow_pos hm 2) ξ).ne'
  have h := D.inner_energyAt ξ (u ξ) (v ξ)
  rw [h1, h2, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
  push_cast at h
  have h3 : 2 * (dispersion (m ^ 2) ξ : ℂ) * ⟪u ξ, v ξ⟫_ℂ = 0 := by linear_combination h
  exact (mul_eq_zero.1 h3).resolve_left (mul_ne_zero two_ne_zero hd)

/-- The part of a state with the sign `σ`. -/
def half (σ t : ℝ) (f : 𝓢(V, S)) (ξ : V) : S :=
  (2⁻¹ : ℂ) • (D.amplitude t f ξ +
    ((σ * (dispersion (m ^ 2) ξ)⁻¹ : ℝ) : ℂ) • D.amplitude t (D.hamiltonian f) ξ)

lemma amplitude_hamiltonian (t : ℝ) (f : 𝓢(V, S)) (ξ : V) :
    D.amplitude t (D.hamiltonian f) ξ = D.energyAt ξ (D.amplitude t f ξ) := by
  simp only [amplitude, fourier_hamiltonian, map_add, map_smul]

omit [CompleteSpace S] in
lemma memLp_half (hm : 0 < m) (σ t : ℝ) (f : 𝓢(V, S)) :
    MemLp (D.half σ t f) 2 (volume : Measure V) := by
  refine MemLp.const_smul (MemLp.add (D.memLp_amplitude t f) ?_) _
  have hp := fun ξ : V => dispersion_pos (pow_pos hm 2) ξ
  have hd : Continuous fun ξ : V => dispersion (m ^ 2) ξ := by unfold dispersion; fun_prop
  have hc : Continuous fun ξ : V => ((σ * (dispersion (m ^ 2) ξ)⁻¹ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.mul (hd.inv₀ fun ξ => (hp ξ).ne'))
  refine MemLp.of_le_mul (c := |σ| * m⁻¹) (D.memLp_amplitude t (D.hamiltonian f))
    (hc.aestronglyMeasurable.smul (D.memLp_amplitude t _).aestronglyMeasurable)
    (Eventually.of_forall fun ξ => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 (hp ξ))]
  have : m ≤ dispersion (m ^ 2) ξ := by
    have h := sqrt_le_dispersion (m ^ 2) ξ
    rwa [Real.sqrt_sq hm.le] at h
  gcongr

lemma half_mem (hm : 0 < m) {σ : ℝ} (hσ : σ ^ 2 = 1) (t : ℝ) (f : 𝓢(V, S)) :
    (D.memLp_half hm σ t f).toLp ∈ D.signSpace σ := by
  change D.HasSign σ _
  filter_upwards [(D.memLp_half hm σ t f).coeFn_toLp] with ξ h
  have hd : (dispersion (m ^ 2) ξ : ℂ) ≠ 0 := by
    exact_mod_cast (dispersion_pos (pow_pos hm 2) ξ).ne'
  have hσ' : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  rw [h, half, amplitude_hamiltonian, map_smul, map_add, map_smul, energyAt_sq]
  generalize D.amplitude t f ξ = x
  generalize D.energyAt ξ x = y
  match_scalars <;> push_cast <;> field_simp
  exact hσ'.symm

lemma halves_add (hm : 0 < m) (t : ℝ) (f : 𝓢(V, S)) :
    (D.memLp_half hm 1 t f).toLp + (D.memLp_half hm (-1) t f).toLp = D.state t f := by
  refine Lp.ext ?_
  filter_upwards [(D.memLp_half hm 1 t f).coeFn_toLp, (D.memLp_half hm (-1) t f).coeFn_toLp,
    Lp.coeFn_add (D.memLp_half hm 1 t f).toLp (D.memLp_half hm (-1) t f).toLp,
    (D.memLp_amplitude t f).coeFn_toLp] with ξ h1 h2 h3 h4
  rw [h3, Pi.add_apply, h1, h2, state, h4, half, half, ← smul_add]
  rw [show ∀ a b : S, ∀ z : ℝ, a + ((1 * z : ℝ) : ℂ) • b + (a + ((-1 * z : ℝ) : ℂ) • b) =
    (2 : ℂ) • a by intro a b z; push_cast; module, smul_smul]
  norm_num

/-- **Modes as the theorems above need them exist**, each with a definite sign of the energy, for
every finite set of measurements. A field that removes the particles of positive energy and adds
antiparticles for the others is then `spinor M (fun n => n.isLeft)`. -/
theorem exists_modes_of_sign (hm : 0 < m) (A : Finset (𝓢(V, S) × ℝ)) :
    ∃ (n k : ℕ) (b : Fin n ⊕ Fin k → Lp S 2 (volume : Measure V)), Orthonormal ℂ b ∧
      (∀ a ∈ A, D.state a.2 a.1 ∈ Submodule.span ℂ (Set.range b)) ∧
      (∀ i, D.HasSign 1 (b (.inl i))) ∧ ∀ i, D.HasSign (-1) (b (.inr i)) := by
  classical
  let W (σ : ℝ) : Submodule ℂ (Lp S 2 (volume : Measure V)) :=
    Submodule.span ℂ (A.image fun a => (D.memLp_half hm σ a.2 a.1).toLp : Finset _)
  have hfin : ∀ σ, FiniteDimensional ℂ (W σ) := fun σ =>
    FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet _)
  have hW : ∀ σ : ℝ, σ ^ 2 = 1 → W σ ≤ D.signSpace σ := fun σ hσ => by
    refine Submodule.span_le.2 fun u hu => ?_
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
    exact D.half_mem hm hσ _ _
  let b₁ := stdOrthonormalBasis ℂ (W 1)
  let b₂ := stdOrthonormalBasis ℂ (W (-1))
  have s₁ : ∀ i, D.HasSign 1 (b₁ i : Lp S 2 (volume : Measure V)) := fun i =>
    hW 1 (by norm_num) (b₁ i).2
  have s₂ : ∀ i, D.HasSign (-1) (b₂ i : Lp S 2 (volume : Measure V)) := fun i =>
    hW (-1) (by norm_num) (b₂ i).2
  have hspan : ∀ {σ : ℝ} {N : ℕ} (b : OrthonormalBasis (Fin N) ℂ (W σ)),
      W σ = Submodule.span ℂ (Set.range fun i => (b i : Lp S 2 (volume : Measure V))) :=
    fun {σ N} b => by
      have h := congrArg (Submodule.map (W σ).subtype) b.toBasis.span_eq
      rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at h
      simpa [Function.comp_def] using h.symm
  refine ⟨_, _, Sum.elim (fun i => (b₁ i : Lp S 2 (volume : Measure V))) fun i => b₂ i,
    ?_, ?_, s₁, s₂⟩
  · rw [orthonormal_iff_ite]
    rintro (i | i) (j | j)
    · simpa [Sum.inl.injEq] using orthonormal_iff_ite.1 b₁.orthonormal i j
    · simpa using D.inner_signs hm (s₁ i) (s₂ j)
    · have h := D.inner_signs hm (s₁ j) (s₂ i)
      simpa using inner_eq_zero_symm.1 h
    · simpa [Sum.inr.injEq] using orthonormal_iff_ite.1 b₂.orthonormal i j
  · intro a ha
    rw [← D.halves_add hm, Set.Sum.elim_range, Submodule.span_union]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [← hspan b₁]
      exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ ha))
    · rw [← hspan b₂]
      exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ ha))

end DiracMatrices

/-! ### Dirac's matrices in space -/

/-- The part of Dirac's matrix that is linear in the momentum, for four components. -/
def velocityMatrix (v : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(v 2 : ℂ), v 0 - Complex.I * v 1, 0, 0;
    v 0 + Complex.I * v 1, -v 2, 0, 0;
    0, 0, -v 2, -(v 0 - Complex.I * v 1);
    0, 0, -(v 0 + Complex.I * v 1), v 2]

/-- The part at rest. -/
def massMatrix (m : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, (m : ℂ), 0; 0, 0, 0, (m : ℂ); (m : ℂ), 0, 0, 0; 0, (m : ℂ), 0, 0]

lemma diracMatrix_isHermitian (m : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (velocityMatrix v + massMatrix m).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [velocityMatrix, massMatrix, sub_eq_add_neg]

lemma diracMatrix_sq (m : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (velocityMatrix v + massMatrix m) * (velocityMatrix v + massMatrix m) =
      ((‖v‖ ^ 2 + m ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [velocityMatrix, massMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- **Dirac's matrices for three dimensions of space**, so `DiracMatrices` isn't empty. -/
def diracMatrices (m : ℝ) :
    DiracMatrices (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℂ (Fin 4)) m where
  velocity := LinearMap.toContinuousLinearMap
    { toFun v := Matrix.toEuclideanCLM (𝕜 := ℂ) (velocityMatrix v)
      map_add' v w := by
        rw [← map_add]
        congr 1
        ext i j
        fin_cases i <;> fin_cases j <;> simp [velocityMatrix] <;> ring
      map_smul' r v := by
        rw [RingHom.id_apply, ← Complex.coe_smul, ← map_smul]
        congr 1
        ext i j
        fin_cases i <;> fin_cases j <;> simp [velocityMatrix] <;> ring }
  mass := Matrix.toEuclideanCLM (𝕜 := ℂ) (massMatrix m)
  symm v a b := by
    change ⟪(Matrix.toEuclideanCLM (𝕜 := ℂ) (velocityMatrix v) +
      Matrix.toEuclideanCLM (𝕜 := ℂ) (massMatrix m)) a, b⟫_ℂ = ⟪a,
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (velocityMatrix v) +
      Matrix.toEuclideanCLM (𝕜 := ℂ) (massMatrix m)) b⟫_ℂ
    rw [← map_add, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, Matrix.star_eq_conjTranspose, (diracMatrix_isHermitian m v).eq]
  sq v a := by
    change (Matrix.toEuclideanCLM (𝕜 := ℂ) (velocityMatrix v) +
      Matrix.toEuclideanCLM (𝕜 := ℂ) (massMatrix m))
      ((Matrix.toEuclideanCLM (𝕜 := ℂ) (velocityMatrix v) +
      Matrix.toEuclideanCLM (𝕜 := ℂ) (massMatrix m)) a) = _
    rw [← map_add, ← mul_apply_eq_comp, ← map_mul, diracMatrix_sq, map_smul, map_one]
    rfl

end

end PhyslibQuantumMechanics.QuantumFields.Relativistic
