/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.Transitions
import Mathlib.MeasureTheory.Integral.Prod

/-!
# From a source correlation to a finite-time spectral integral

For a continuous Hilbert-space source `F`, suppose the two-time inner product has an
integrable spectral density `W`. Integrating this correlation over a square in time
gives the squared norm of the integrated source. Fubini's theorem applies because the
oscillating exponential has modulus one. The two time integrals then give conjugate
factors, producing the squared sinc line shape at each energy.

The spectral representation of the correlation is a hypothesis. The identity is at
finite time and uses no assumption about a transition rate or a large-time limit.
-/

namespace PhyslibQuantumMechanics.Dynamics.Transitions

open MeasureTheory Set
open scoped Real InnerProductSpace ComplexConjugate
open Complex (I)

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma norm_sq_integral_eq_correlation {μ : Measure ℝ} [SFinite μ]
    {F : ℝ → E} (hF : Integrable F μ) :
    ((‖∫ s, F s ∂μ‖ ^ 2 : ℝ) : ℂ) = ∫ p, ⟪F p.1, F p.2⟫_ℂ ∂μ.prod μ := by
  have hi : Integrable (fun p : ℝ × ℝ => ⟪F p.1, F p.2⟫_ℂ) (μ.prod μ) :=
    hF.op_fst_snd (op := inner ℂ) (by fun_prop)
      ⟨1, fun x y => by rw [one_mul]; exact norm_inner_le_norm x y⟩ hF
  have h (x : E) : (∫ u, ⟪x, F u⟫_ℂ ∂μ) = ⟪x, ∫ u, F u ∂μ⟫_ℂ :=
    (innerSL ℂ x).integral_comp_comm hF
  rw [integral_prod _ hi]
  simp_rw [h, ← inner_conj_symm (F _) (∫ u, F u ∂μ)]
  rw [integral_conj, h, inner_self_eq_norm_sq_to_K]
  simp

private def phaseDifference (ω : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (I * ω * ((p.2 : ℂ) - p.1))

private lemma norm_phaseDifference (ω : ℝ) (p : ℝ × ℝ) : ‖phaseDifference ω p‖ = 1 := by
  rw [phaseDifference, show I * ω * ((p.2 : ℂ) - p.1) = ((ω * (p.2 - p.1) : ℝ) : ℂ) * I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma integral_phaseDifference {t : ℝ} (ht : 0 ≤ t) (ω : ℝ) :
    (∫ p, phaseDifference ω p ∂(volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) =
      (((t * Real.sinc (ω * t / 2)) ^ 2 : ℝ) : ℂ) := by
  have h (p : ℝ × ℝ) : phaseDifference ω p =
      conj (Complex.exp (I * ω * p.1)) * Complex.exp (I * ω * p.2) := by
    rw [phaseDifference, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  simp_rw [h]
  rw [integral_prod_mul (fun s : ℝ => conj (Complex.exp (I * ω * s)))
    (fun u : ℝ => Complex.exp (I * ω * u)), integral_conj, Complex.conj_mul',
    ← intervalIntegral.integral_of_le ht, integral_phase, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    ← Complex.ofReal_pow, sq_abs]

private lemma integrable_weighted_phase {W : ℝ → ℝ} (hW : Integrable W)
    (ħ E₀ : ℝ) (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    Integrable (Function.uncurry (fun p e => (W e : ℂ) * phaseDifference ((e - E₀) / ħ) p))
      (μ.prod volume) := by
  have hw : Integrable (fun e => (W e : ℂ)) := hW.ofReal
  have hc : Continuous (fun z : (ℝ × ℝ) × ℝ => phaseDifference ((z.2 - E₀) / ħ) z.1) := by
    unfold phaseDifference
    fun_prop
  exact (hw.comp_snd μ).mul_bdd (c := 1) hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => (norm_phaseDifference _ _).le)

/-- **Finite-time spectral weight.** Suppose the source correlation is the Fourier integral
of an integrable density `W` at frequencies `(e - E₀) / ħ`. For positive `ħ` and nonnegative
duration, the squared norm of the time-integrated source with prefactor `-i/ħ` equals the
energy integral of the first-order line shape. -/
theorem integral_source_norm_sq {ħ E₀ t : ℝ} {W : ℝ → ℝ} {F : ℝ → E}
    (hħ : 0 < ħ) (ht : 0 ≤ t) (hF : Continuous F) (hW : Integrable W)
    (hc : ∀ s u : ℝ, ⟪F s, F u⟫_ℂ = ∫ e : ℝ, (W e : ℂ) *
      Complex.exp (I * (((e - E₀) / ħ : ℝ) : ℂ) * ((u : ℂ) - s))) :
    ‖(∫ s in (0 : ℝ)..t, -(I / ħ) • F s)‖ ^ 2 =
      ∫ e, firstProbability ħ t (e - E₀) (W e) := by
  let μ := volume.restrict (Ioc (0 : ℝ) t)
  have hi : Integrable F μ := hF.integrableOn_Ioc
  have h : ‖∫ s, F s ∂μ‖ ^ 2 =
      ∫ e, W e * (t * Real.sinc ((e - E₀) / ħ * t / 2)) ^ 2 := by
    apply Complex.ofReal_injective
    rw [norm_sq_integral_eq_correlation hi, ← integral_complex_ofReal]
    simp_rw [hc]
    refine (integral_integral_swap (integrable_weighted_phase hW ħ E₀ (μ.prod μ))).trans ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun e => ?_)
    dsimp only
    rw [integral_const_mul, integral_phaseDifference ht, Complex.ofReal_mul]
  rw [intervalIntegral.integral_of_le ht, integral_smul, norm_smul, mul_pow, norm_neg,
    norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hħ, h,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun e => ?_)
  dsimp only
  rw [firstProbability, show (e - E₀) / ħ * t / 2 = (e - E₀) * t / (2 * ħ) by ring]
  ring

end

end PhyslibQuantumMechanics.Dynamics.Transitions
