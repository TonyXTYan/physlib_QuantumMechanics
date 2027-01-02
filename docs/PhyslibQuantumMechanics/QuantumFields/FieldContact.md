# A point contact in the field theory of a boson and a fermion

Module `PhyslibQuantumMechanics.QuantumFields.FieldContact`, source [`PhyslibQuantumMechanics/QuantumFields/FieldContact.lean`](../../../PhyslibQuantumMechanics/QuantumFields/FieldContact.lean).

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

### `PhyslibQuantumMechanics.QuantumFields.PairScattering.field_contact`

**A point contact in the field theory, as the limit of contacts with a cut-off.**

```lean
theorem PhyslibQuantumMechanics.QuantumFields.PairScattering.field_contact.{u_1, u_2, u_3, u_4}
  {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) {E : Type u_4}
  [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {Ω : E}
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω)
  (hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite)
  (hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite) (hV : Module.finrank ℝ V = 3) (α : ℝ)
  {τ₁ τ₂ : ℝ} (h₁ : 0 < τ₁) (h₂ : 0 < τ₂)
  {S : B → ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  {T : F → ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)}
  (hS : ∀ (n : B), PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₁ (u n) (S n))
  (hT : ∀ (n : F), PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₂ (v n) (T n)) :
  ∃ Y Z,
    (∀ (ψ : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)), Y 0 ψ = ψ) ∧
      (∀ (s t : ℝ) (ψ : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)),
          Y s (Y t ψ) = Y (s + t) ψ) ∧
        (∀ (t : ℝ) (ψ : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)), ‖Y t ψ‖ = ‖ψ‖) ∧
          (∀ (ψ : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)),
              Continuous fun t => Y t ψ) ∧
            (∀ᶠ (L : ℝ) in Filter.atTop,
                ∀ (ψ : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)),
                  Z L 0 ψ = ψ ∧
                    ∀ (t : ℝ) (w : E),
                      HasDerivAt
                        (fun s =>
                          inner ℂ (↑w)
                            (PhyslibQuantumMechanics.QuantumFields.PairScattering.fieldState u v M h
                              (Z L s ψ)))
                        (-Complex.I *
                          inner ℂ
                            (PhyslibQuantumMechanics.QuantumFields.fieldHamiltonian M
                              (PhyslibQuantumMechanics.QuantumFields.positionPairs u v) hB hF S T
                              (fun a =>
                                PhyslibQuantumMechanics.Dynamics.PairContact.contact u v ⋯
                                  (PhyslibQuantumMechanics.Dynamics.PairContact.touch α L)
                                  (PhyslibQuantumMechanics.QuantumFields.product (u a.1) (v a.2)))
                              w)
                            (PhyslibQuantumMechanics.QuantumFields.PairScattering.fieldState u v M h
                              (Z L t ψ)))
                        t) ∧
              (∀ (ψ : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) (t : ℝ),
                  Filter.Tendsto
                    (fun L =>
                      PhyslibQuantumMechanics.QuantumFields.PairScattering.fieldState u v M h
                        (Z L t ψ))
                    Filter.atTop
                    (nhds
                      (PhyslibQuantumMechanics.QuantumFields.PairScattering.fieldState u v M h
                        (Y t ψ)))) ∧
                ∀ (hα : 0 < α) (g : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (t : ℝ),
                  Y t (PhyslibQuantumMechanics.Dynamics.PairContact.boundPair u v ⋯ hV hα g) =
                    PhyslibQuantumMechanics.Dynamics.PairContact.boundPair u v ⋯ hV hα
                      (Complex.exp (Complex.I * ↑(α ^ 2 * ((τ₁ + τ₂) * t))) •
                        (PhyslibQuantumMechanics.Dynamics.FreeWaves.phases
                            (τ₁ * τ₂ / (τ₁ + τ₂) * t))
                          g)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`
- `hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite`
- `hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite`
- `hV : Module.finrank ℝ V = 3`
- `h₁ : 0 < τ₁`
- `h₂ : 0 < τ₂`
- `hS : ∀ (n : B), PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₁ (u n) (S n)`
- `hT : ∀ (n : F), PhyslibQuantumMechanics.Dynamics.FreeWaves.IsKinetic τ₂ (v n) (T n)`
