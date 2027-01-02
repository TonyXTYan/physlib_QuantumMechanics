/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.TimeEvolution
import PhyslibQuantumMechanics.ReferenceFrames.Momentum
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The Hamiltonian in the frame of a quantum particle

## Overview

Three bodies A, B and C move under forces between them, and C carries the frame. With the total
momentum of the three equal to 0, the momentum of C is `-(p_A + p_B)`, and the Hamiltonian is

`H = p_A²/2m_A + p_B²/2m_B + (p_A + p_B)²/2m_C + V_AB(x_B - x_A) + V_BC(-x_B) + V_CA(x_A)`.

Seen from A the Hamiltonian has the same form, with the three masses and the three potentials moved
round by one place. The masses enter through their inverses `w = 1/m`, so a laboratory of infinite
mass is `w_C = 0`, the usual textbook Hamiltonian.

## Key results

* `hamiltonian_change` : **the form of the Hamiltonian is the same in every frame**,
  `H_A S = S H_C`.
* `hamiltonian_heavy_laboratory` : for `w_C = 0` the Hamiltonian in the frame of A, written out. B
  moves with the reduced mass, and a term `w_A π_B · π_C` couples B to the laboratory.
* `solves_change_iff` : **`ψ` solves the Schrödinger equation of the laboratory exactly when `S ψ`
  solves the one of A.**
* `frameChange_evol` : on `L²`, for every bounded Hamiltonian `H`, the evolution under `S H S⁻¹` of
  `S ψ` is `S` of the evolution of `ψ`.

With all masses 1 this is the Hamiltonian in equation 20 of Vanrietvelde, Höhn, Giacomini and
Castro-Ruiz, arXiv:1809.00556.

## Hypotheses

In the first three results the states are Schwartz functions at each time, and nothing is asked of
the potentials, because the equation is read point by point. That a solution exists and stays a
Schwartz function is not shown here. The last result has solutions for every bounded `H`, by
`Dynamics.schrodinger`. Kinetic energies are sums over a finite family of directions `e`: for the
line `e = 1`, and in space an orthonormal basis.
-/

namespace PhyslibQuantumMechanics.ReferenceFrames

open MeasureTheory SchwartzMap LineDeriv Complex
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {ι : Type*} [Fintype ι]

/-! ## A. Kinetic energy -/

/-- The sum of the squares of the momenta along the directions `m i`. -/
noncomputable def momentumSq (ħ : ℝ) (m : ι → E × E) (ψ : 𝓢(E × E, F)) : 𝓢(E × E, F) :=
  ∑ i, momentum ħ (m i) (momentum ħ (m i) ψ)

theorem momentumSq_change (ħ : ℝ) (m : ι → E × E) (ψ : 𝓢(E × E, F)) :
    momentumSq ħ m (change ψ) = change (momentumSq ħ (fun i => (placeL E).symm (m i)) ψ) := by
  simp only [momentumSq, momentum_change, map_sum]

theorem momentumSq_neg (ħ : ℝ) (m : ι → E × E) (ψ : 𝓢(E × E, F)) :
    momentumSq ħ (fun i => -m i) ψ = momentumSq ħ m ψ := by
  simp only [momentumSq, momentum_neg, map_neg, neg_neg]

/-- Momenta along two directions commute. -/
theorem momentum_comm (ħ : ℝ) (m n : E × E) (ψ : 𝓢(E × E, F)) :
    momentum ħ m (momentum ħ n ψ) = momentum ħ n (momentum ħ m ψ) := by
  have h : ∂_{m} (∂_{n} ψ) = ∂_{n} (∂_{m} ψ) := by
    ext p
    have hs : ContDiffAt ℝ 2 ψ p := (ψ.smooth 2).contDiffAt
    have hd : DifferentiableAt ℝ (fderiv ℝ ψ) p :=
      (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have e (v w : E × E) : ∂_{v} (∂_{w} ψ) p = fderiv ℝ (fderiv ℝ ψ) p v w := by
      have e' : ((∂_{w} ψ : 𝓢(E × E, F)) : E × E → F) = fun q => fderiv ℝ ψ q w :=
        funext fun q => lineDerivOp_apply_eq_fderiv w ψ q
      rw [lineDerivOp_apply_eq_fderiv, e', fderiv_clm_apply hd (differentiableAt_const w)]
      simp
    rw [e, e]
    exact (hs.isSymmSndFDerivAt (by simp)).eq m n
  simp only [momentum_apply, lineDerivOp_smul, h]

/-- The square of a sum of momenta. -/
theorem momentumSq_add (ħ : ℝ) (m n : ι → E × E) (ψ : 𝓢(E × E, F)) :
    momentumSq ħ (fun i => m i + n i) ψ =
      momentumSq ħ m ψ + (2 : ℂ) • ∑ i, momentum ħ (m i) (momentum ħ (n i) ψ) +
        momentumSq ħ n ψ := by
  simp only [momentumSq, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [momentum_add, momentum_add, map_add, map_add, momentum_comm ħ (n i) (m i)]
  module

/-! ## B. The Hamiltonian and its change -/

/-- **The Hamiltonian of two bodies seen from a third.** `w₁`, `w₂` and `w₃` are the inverse masses
of the first body, of the second and of the body that carries the frame. `V₁₂`, `V₂₃` and `V₃₁` are
the potentials, each a function of the position of its second body seen from its first. -/
noncomputable def hamiltonian (ħ : ℝ) (e : ι → E) (w₁ w₂ w₃ : ℝ) (V₁₂ V₂₃ V₃₁ : E → ℝ)
    (ψ : 𝓢(E × E, F)) (p : E × E) : F :=
  ((w₁ / 2 : ℝ) : ℂ) • momentumSq ħ (fun i => (e i, 0)) ψ p +
    ((w₂ / 2 : ℝ) : ℂ) • momentumSq ħ (fun i => (0, e i)) ψ p +
    ((w₃ / 2 : ℝ) : ℂ) • momentumSq ħ (fun i => (e i, e i)) ψ p +
    ((V₁₂ (p.2 - p.1) + V₂₃ (-p.2) + V₃₁ p.1 : ℝ) : ℂ) • ψ p

/-- **Every frame has the same Hamiltonian**, `H_A S = S H_C`. From A the first body is B, the
second is the laboratory C, and A carries the frame. So the masses and the potentials move round by
one place, and nothing else changes. -/
theorem hamiltonian_change (ħ : ℝ) (e : ι → E) (wA wB wC : ℝ) (VAB VBC VCA : E → ℝ)
    (ψ : 𝓢(E × E, F)) (q : E × E) :
    hamiltonian ħ e wB wC wA VBC VCA VAB (change ψ) q =
      hamiltonian ħ e wA wB wC VAB VBC VCA ψ (-q.2, q.1 - q.2) := by
  have h1 : momentumSq ħ (fun i => (e i, (0 : E))) (change ψ) =
      change (momentumSq ħ (fun i => ((0 : E), e i)) ψ) := by
    rw [momentumSq_change]; simp
  have h2 : momentumSq ħ (fun i => ((0 : E), e i)) (change ψ) =
      change (momentumSq ħ (fun i => (e i, e i)) ψ) := by
    rw [momentumSq_change, ← momentumSq_neg ħ (fun i => (e i, e i))]; simp
  have h3 : momentumSq ħ (fun i => (e i, e i)) (change ψ) =
      change (momentumSq ħ (fun i => (e i, (0 : E))) ψ) := by
    rw [momentumSq_change, ← momentumSq_neg ħ (fun i => (e i, (0 : E)))]; simp
  have a1 : q.1 - q.2 - -q.2 = q.1 := by abel
  have a2 : -(q.1 - q.2) = q.2 - q.1 := by abel
  simp only [hamiltonian, h1, h2, h3, change_apply, a1, a2]
  rw [show VBC (q.2 - q.1) + VCA (-q.2) + VAB q.1 = VAB q.1 + VBC (q.2 - q.1) + VCA (-q.2) by ring]
  abel

/-- **A laboratory of infinite mass, seen from A.** The laboratory's Hamiltonian is
`p_A²/2m_A + p_B²/2m_B + V(x_B - x_A)`. In the frame of A, particle B has the inverse mass
`1/m_A + 1/m_B` of the relative motion, the laboratory has the mass of A, and the two are coupled
through their momenta. -/
theorem hamiltonian_heavy_laboratory (ħ : ℝ) (e : ι → E) (wA wB : ℝ) (V : E → ℝ)
    (φ : 𝓢(E × E, F)) (q : E × E) :
    hamiltonian ħ e wB 0 wA 0 0 V φ q =
      (((wA + wB) / 2 : ℝ) : ℂ) • momentumSq ħ (fun i => (e i, 0)) φ q +
        ((wA / 2 : ℝ) : ℂ) • momentumSq ħ (fun i => (0, e i)) φ q +
        (wA : ℂ) • (∑ i, momentum₁ ħ (e i) (momentum₂ ħ (e i) φ)) q + (V q.1 : ℂ) • φ q := by
  have h := momentumSq_add ħ (fun i => (e i, (0 : E))) (fun i => ((0 : E), e i)) φ
  simp only [Prod.mk_add_mk, add_zero, zero_add] at h
  simp only [hamiltonian, h, add_apply, smul_apply, Pi.zero_apply, zero_add, zero_div, ofReal_zero,
    zero_smul, add_zero, momentum₁, momentum₂]
  push_cast
  module

/-! ## C. The Schrödinger equation -/

/-- `iħ ∂ψ/∂t = H ψ` at every time and every pair of positions. -/
def Solves (ħ : ℝ) (H : 𝓢(E × E, F) → E × E → F) (ψ : ℝ → 𝓢(E × E, F)) : Prop :=
  ∀ t p, HasDerivAt (fun s => ψ s p) (-(I / ħ) • H (ψ t) p) t

/-- **The dynamics is the same in both frames.** A state obeys the Schrödinger equation of the
laboratory exactly when the state that A sees obeys the one of A. -/
theorem solves_change_iff (ħ : ℝ) (e : ι → E) (wA wB wC : ℝ) (VAB VBC VCA : E → ℝ)
    (ψ : ℝ → 𝓢(E × E, F)) :
    Solves ħ (hamiltonian ħ e wB wC wA VBC VCA VAB) (fun t => change (ψ t)) ↔
      Solves ħ (hamiltonian ħ e wA wB wC VAB VBC VCA) ψ := by
  simp only [Solves, hamiltonian_change, change_apply]
  exact ⟨fun h t p => by simpa using h t (place p), fun h t q => h t _⟩

/-! ## D. Bounded Hamiltonians on `L²` -/

section Bounded
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  (μ : Measure G) [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] [CompleteSpace F]

/-- The Hamiltonian that A uses, `S H S⁻¹`, for a bounded `H` of the laboratory. -/
noncomputable def seen (H : Lp F 2 (μ.prod μ) →L[ℂ] Lp F 2 (μ.prod μ)) :
    Lp F 2 (μ.prod μ) →L[ℂ] Lp F 2 (μ.prod μ) :=
  (frameChange μ).toContinuousLinearEquiv.toContinuousLinearMap ∘L H ∘L
    (frameChange μ).symm.toContinuousLinearEquiv.toContinuousLinearMap

omit [CompleteSpace F] in
@[simp] theorem seen_frameChange (H : Lp F 2 (μ.prod μ) →L[ℂ] Lp F 2 (μ.prod μ))
    (ψ : Lp F 2 (μ.prod μ)) : seen μ H (frameChange μ ψ) = frameChange μ (H ψ) := by
  simp [seen]

/-- **Evolve and change the frame, in either order.** -/
theorem frameChange_evol (ħ : ℝ) (H : Lp F 2 (μ.prod μ) →L[ℂ] Lp F 2 (μ.prod μ))
    (t : ℝ) (ψ : Lp F 2 (μ.prod μ)) :
    frameChange μ (Dynamics.evol ħ H t ψ) = Dynamics.evol ħ (seen μ H) t (frameChange μ ψ) := by
  have h := Dynamics.eq_evol_of_hasDerivAt ħ (seen μ H)
    (φ := fun s => frameChange μ (Dynamics.evol ħ H s ψ)) (fun s => ?_) t
  · simpa using h
  · have hd := ((frameChange μ).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.restrictScalars
      ℝ).comp_hasDerivAt s (Dynamics.hasDerivAt_evol_apply ħ H ψ s)
    refine hd.congr_deriv ?_
    change frameChange μ ((-(I / ħ)) • H (Dynamics.evol ħ H s ψ)) =
      (-(I / ħ)) • seen μ H (frameChange μ (Dynamics.evol ħ H s ψ))
    rw [map_smul, seen_frameChange]

end Bounded

end PhyslibQuantumMechanics.ReferenceFrames
