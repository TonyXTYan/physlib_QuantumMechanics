/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibAlpha.QuantumMechanics.Hydrogen.RadialFunctions
import PhyslibQuantumMechanics.NuclearSize.ChargeCloud
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The size shift of atomic levels

## Overview

In atomic units an electron bound to a nucleus of charge `Z` and finite size gains the energy
`Z (1/r - φ(r))`, with `φ` the potential of the charge. Its mean in a state is `Z` times the lost
attraction of `NuclearSize/ChargeCloud`. Here are bounds on exact energies, the value for
hydrogen-like levels, and the step to several electrons.

## Key results

* `shift_between` : for the lowest state of a given symmetry the exact shift lies between the mean of the
  size correction in the perturbed state and its mean in the unperturbed state.
* `hydrogen_field` : for a level `νs` the first-order shift is `(2/3) (Z⁴/ν³) ⟨r²⟩`.
* `ground_shift` : for `1s` the first-order shift is `(2/3) Z⁴ ⟨r²⟩ - (2/3) Z⁵ ⟨r³⟩` up to `(2/5) Z⁶ ⟨r⁴⟩`.
* `manyElectron_shift` : for several electrons the density is that of all electrons together.
* `transition_shift` : a line is shifted by the difference of the coefficients of its two levels.

Lengths are in Bohr radii and energies in hartree. The electrons are non-relativistic.
-/

namespace PhyslibQuantumMechanics.NuclearSize

open Real Set MeasureTheory

/-! ## A. Exact energies -/

/-- **Bounds on the exact shift.** Let `h ψ` be the mean energy of a trial state for a point nucleus and
`v ψ` the mean of the size correction. If `E₀` is the lowest value of `h`, taken at `ψ₀`, and `E₁` the
lowest value of `h + v`, taken at `ψ₁`, then `v ψ₁ ≤ E₁ - E₀ ≤ v ψ₀`. The trial states may be all normalised
states of one symmetry, such as the triplet S states of helium. -/
theorem shift_between {𝓢 : Type*} {h v : 𝓢 → ℝ} {E₀ E₁ : ℝ} {ψ₀ ψ₁ : 𝓢} (h0 : ∀ ψ, E₀ ≤ h ψ)
    (e0 : h ψ₀ = E₀) (h1 : ∀ ψ, E₁ ≤ h ψ + v ψ) (e1 : h ψ₁ + v ψ₁ = E₁) :
    v ψ₁ ≤ E₁ - E₀ ∧ E₁ - E₀ ≤ v ψ₀ :=
  ⟨by linarith [h0 ψ₁], by linarith [h1 ψ₀]⟩

/-! ## B. Hydrogen-like levels -/

/-- The size coefficient of a level with the electron density `n₀` at the nucleus: the first-order shift
divided by `⟨r²⟩`. -/
noncomputable def sizeCoefficient (Z n₀ : ℝ) : ℝ := Z * (2 * π / 3 * n₀)

/-- The density at the nucleus in the level `νs` of a hydrogen-like ion, `Z³ |R(0)|²/(4π ∫u²)`, with
Physlib's radial functions in units of `a₀/Z`. -/
noncomputable def hydrogenDensity (Z : ℝ) (ν : ℕ) : ℝ :=
  Z ^ 3 / (4 * π) * (PhyslibAlpha.Hydrogen.radialR ν 0 0 ^ 2 / PhyslibAlpha.Hydrogen.radialMoment ν 0 0)

/-- **Hydrogen-like levels.** The level `νs` has the size coefficient `(2/3) Z⁴/ν³`. -/
theorem hydrogen_field (Z : ℝ) {ν : ℕ} (hν : 0 < ν) :
    sizeCoefficient Z (hydrogenDensity Z ν) = 2 / 3 * Z ^ 4 / ν ^ 3 := by
  have h : (ν : ℝ) ≠ 0 := by exact_mod_cast hν.ne'
  rw [sizeCoefficient, hydrogenDensity, PhyslibAlpha.Hydrogen.radialR_zero_sq_div hν]
  field_simp; ring

variable {μ : Measure ℝ}

lemma abs_exp_sub_le {x : ℝ} (hx : 0 ≤ x) : |exp (-x) - (1 - x)| ≤ x ^ 2 / 2 := by
  have h1 := one_sub_le_exp_neg x
  have h2 := quadratic_le_exp_of_nonneg hx
  have h3 : 0 < 1 + x + x ^ 2 / 2 := by positivity
  have h4 : exp (-x) ≤ (1 + x + x ^ 2 / 2)⁻¹ := by rw [exp_neg]; gcongr
  have h5 : (1 + x + x ^ 2 / 2)⁻¹ ≤ 1 - x + x ^ 2 / 2 := by
    rw [inv_le_iff_one_le_mul₀ h3]; nlinarith [pow_nonneg hx 4]
  rw [abs_of_nonneg (by linarith)]; linarith

/-- **The ground state of a hydrogen-like ion.** Its density is `(Z³/π) e^{-2Zr}`. The first-order shift is
`(2/3) Z⁴ ⟨r²⟩ - (2/3) Z⁵ ⟨r³⟩` up to `(2/5) Z⁶ ⟨r⁴⟩`, with the moments of the nuclear charge. -/
theorem ground_shift [IsProbabilityMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (h2 : Integrable (fun s => s ^ 2) μ) (h3 : Integrable (fun s => s ^ 3) μ)
    (h4 : Integrable (fun s => s ^ 4) μ) {Z : ℝ} (hZ : 0 < Z) :
    |Z * lostAttraction μ (fun r => Z ^ 3 / π * exp (-(2 * Z * r))) -
        (2 / 3 * Z ^ 4 * ∫ s, s ^ 2 ∂μ - 2 / 3 * Z ^ 5 * ∫ s, s ^ 3 ∂μ)| ≤
      2 / 5 * Z ^ 6 * ∫ s, s ^ 4 ∂μ := by
  have hM : ∀ r : ℝ, 0 < r → |Z ^ 3 / π * exp (-(2 * Z * r))| ≤ Z ^ 3 / π := fun r hr => by
    rw [abs_of_nonneg (by positivity)]
    have : exp (-(2 * Z * r)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [mul_pos hZ hr])
    exact mul_le_of_le_one_right (by positivity) this
  have hn : ∀ r : ℝ, 0 < r → |Z ^ 3 / π * exp (-(2 * Z * r)) - (Z ^ 3 / π + -(2 * Z ^ 4 / π) * r)| ≤
      2 * Z ^ 5 / π * r ^ 2 := fun r hr => by
    have h := abs_exp_sub_le (x := 2 * Z * r) (by positivity)
    have e : Z ^ 3 / π * exp (-(2 * Z * r)) - (Z ^ 3 / π + -(2 * Z ^ 4 / π) * r) =
        Z ^ 3 / π * (exp (-(2 * Z * r)) - (1 - 2 * Z * r)) := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity)]
    calc Z ^ 3 / π * |exp (-(2 * Z * r)) - (1 - 2 * Z * r)| ≤ Z ^ 3 / π * ((2 * Z * r) ^ 2 / 2) := by
          gcongr
      _ = _ := by ring
  have h := lostAttraction_cusp hμ h2 h3 h4 (by fun_prop) hM hn
  have h' := mul_le_mul_of_nonneg_left h hZ.le
  rw [← abs_of_pos hZ, ← abs_mul, abs_of_pos hZ] at h'
  have hπ := pi_ne_zero
  refine le_trans (le_of_eq ?_) (h'.trans (le_of_eq ?_))
  · congr 1; field_simp; ring
  · field_simp

/-! ## C. Several electrons -/

/-- The distances `r i` of the electrons from the nucleus have together the radial density `4πr² n(r)`. -/
def HasDensity {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω) (r : ι → Ω → ℝ)
    (n : ℝ → ℝ) : Prop :=
  ∑ i, P.map (r i) = (volume.restrict (Ioi 0)).withDensity fun x => ENNReal.ofReal (4 * π * x ^ 2 * n x)

/-- One electron with any non-negative radial density satisfies `HasDensity`, so it is not an empty
condition. -/
lemma hasDensity_single (n : ℝ → ℝ) :
    HasDensity ((volume.restrict (Ioi 0)).withDensity fun x => ENNReal.ofReal (4 * π * x ^ 2 * n x))
      (fun _ : Unit => id) n := by
  simp [HasDensity]

/-- **Several electrons.** The mean of the size correction, summed over the electrons, is the lost attraction
for the density of all electrons together. -/
theorem manyElectron_shift [IsProbabilityMeasure μ] {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {r : ι → Ω → ℝ} (hr : ∀ i, Measurable (r i)) {n : ℝ → ℝ} (hm : Measurable n)
    (hn : ∀ x, 0 < x → 0 ≤ n x) (hd : HasDensity P r n)
    (hi : ∀ i, Integrable (fun ω => 1 / r i ω - ∫ s, 1 / max (r i ω) s ∂μ) P) :
    ∫ ω, ∑ i, (1 / r i ω - ∫ s, 1 / max (r i ω) s ∂μ) ∂P = lostAttraction μ n := by
  have hf : Measurable fun x : ℝ => 1 / x - ∫ s, 1 / max x s ∂μ := by
    have : StronglyMeasurable fun x : ℝ => ∫ s, 1 / max x s ∂μ :=
      StronglyMeasurable.integral_prod_right (f := fun x s => 1 / max x s)
        (by fun_prop : Measurable fun p : ℝ × ℝ => 1 / max p.1 p.2).stronglyMeasurable
    exact (by fun_prop : Measurable fun x : ℝ => 1 / x).sub this.measurable
  rw [integral_finsetSum _ fun i _ => hi i]
  have e : ∀ i, ∫ ω, (1 / r i ω - ∫ s, 1 / max (r i ω) s ∂μ) ∂P =
      ∫ x, (1 / x - ∫ s, 1 / max x s ∂μ) ∂(P.map (r i)) := fun i =>
    (integral_map (hr i).aemeasurable hf.aestronglyMeasurable).symm
  simp_rw [e]
  rw [← integral_finsetSum_measure fun i _ =>
    (integrable_map_measure hf.aestronglyMeasurable (hr i).aemeasurable).2 (hi i), hd,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), lostAttraction]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have := hn x hx
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]

/-! ## D. Lines -/

/-- **A line** between two levels with densities `a` and `b` at the nucleus is shifted by
`Z (2π/3) (b - a) ⟨r²⟩`. For an ionisation energy `a` is the density in the ion that is left. -/
theorem transition_shift (Z a b R : ℝ) :
    sizeCoefficient Z b * R - sizeCoefficient Z a * R = Z * (2 * π / 3) * (b - a) * R := by
  rw [sizeCoefficient, sizeCoefficient]; ring

end PhyslibQuantumMechanics.NuclearSize
