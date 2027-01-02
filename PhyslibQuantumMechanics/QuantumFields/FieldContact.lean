/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.PairContact
import PhyslibQuantumMechanics.QuantumFields.FieldScattering

/-!
# A point contact in the field theory of a boson and a fermion

## Overview

A contact force between two fields needs a cut-off. This file takes it away for one boson and one
fermion in all of space. With a cut-off in the relative momentum the states solve the Schrödinger
equation of the field. As the cut-off grows they converge at every time, while the strength is
chosen so that the scattering length stays the same.

## Key results

* `field_contact` : **the motion of the field with a point contact, as the limit of those with a
  cut-off**, and the bound pair in it, which moves as one free particle.

## Hypotheses

Those of `FieldScattering` on the field and its modes, three dimensions, and positive rates `τ₁` and
`τ₂`. `α` is any real number, and the scattering length is `1/(2πα)`. The field equation is proved
with a cut-off `L` that is large enough. Without one there is no such equation here, only the limit.
How the two move long after they touch isn't treated.
-/

namespace PhyslibQuantumMechanics.QuantumFields.PairScattering

open Filter MeasureTheory Set Complex UniformSpace
open PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Dynamics.FreeWaves
open PhyslibQuantumMechanics.Dynamics.PairMotion PhyslibQuantumMechanics.Dynamics.PairContact
open PhyslibQuantumMechanics.ManyParticles
open scoped InnerProductSpace Topology ComplexConjugate

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable {B F : Type*} [Countable F] (u : HilbertBasis B ℂ (Wave V)) (v : HilbertBasis F ℂ (Wave V))

variable {E : Type*} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : MixedModes B F E) {Ω : E} (h : IsVacuum M Ω)
  (hB : ∀ x, {n | M.bose.ann n x ≠ 0}.Finite) (hF : ∀ x, {n | M.fermi.ann n x ≠ 0}.Finite)

/-- **A point contact in the field theory, as the limit of contacts with a cut-off.** -/
theorem field_contact (hV : Module.finrank ℝ V = 3) (α : ℝ) {τ₁ τ₂ : ℝ} (h₁ : 0 < τ₁) (h₂ : 0 < τ₂)
    {S : B → Wave V} {T : F → Wave V} (hS : ∀ n, IsKinetic τ₁ (u n) (S n))
    (hT : ∀ n, IsKinetic τ₂ (v n) (T n)) :
    ∃ (Y : ℝ → Pair V → Pair V) (Z : ℝ → ℝ → Pair V → Pair V),
      (∀ ψ, Y 0 ψ = ψ) ∧ (∀ s t ψ, Y s (Y t ψ) = Y (s + t) ψ) ∧ (∀ t ψ, ‖Y t ψ‖ = ‖ψ‖) ∧
      (∀ ψ, Continuous fun t => Y t ψ) ∧
      (∀ᶠ L in atTop, ∀ ψ, Z L 0 ψ = ψ ∧ ∀ t (w : E),
        HasDerivAt (fun s => ⟪(w : Completion E), fieldState u v M h (Z L s ψ)⟫_ℂ)
          (-I * ⟪fieldHamiltonian M (positionPairs u v) hB hF S T
            (fun a => contact u v (add_pos h₁ h₂) (touch α L) (product (u a.1) (v a.2))) w,
              fieldState u v M h (Z L t ψ)⟫_ℂ) t) ∧
      (∀ ψ t, Tendsto (fun L => fieldState u v M h (Z L t ψ)) atTop
        (𝓝 (fieldState u v M h (Y t ψ)))) ∧
      ∀ (hα : 0 < α) (g : Wave V) (t : ℝ),
        Y t (boundPair u v (add_pos h₁ h₂) hV hα g) = boundPair u v (add_pos h₁ h₂) hV hα
          (cexp (I * (α ^ 2 * ((τ₁ + τ₂) * t) : ℝ)) • phases (τ₁ * τ₂ / (τ₁ + τ₂) * t) g) := by
  obtain ⟨Y, Z, y1, y2, y3, y4, hZ, hl, hb⟩ := exists_contact_motion u v hV α h₁ h₂
  refine ⟨Y, Z, y1, y2, y3, y4, ?_, fun ψ t => ?_, hb⟩
  · filter_upwards [hZ] with L hL ψ
    refine ⟨(hL ψ).1, fun t => ?_⟩
    have h5 := (schrodinger_iff M (positionPairs u v) hB hF h S T
      (fun a => contact u v (add_pos h₁ h₂) (touch α L) (product (u a.1) (v a.2))) 1
      (fun s => Z L s ψ) t).2 fun a => by
        have h6 := (hL ψ).2 _ _ _ _ (hS a.1) (hT a.2) t
        change HasDerivAt (fun s => ⟪productBasis u v a, _⟫_ℂ) _ t
        rw [productBasis_apply]
        refine h6.congr_deriv ?_
        rw [Complex.ofReal_one, div_one]
        rfl
    simp only [Complex.ofReal_one, div_one] at h5
    exact h5
  · exact ((pairMap M (positionPairs u v) h).continuous.tendsto _).comp (hl ψ t)

end

end PhyslibQuantumMechanics.QuantumFields.PairScattering
