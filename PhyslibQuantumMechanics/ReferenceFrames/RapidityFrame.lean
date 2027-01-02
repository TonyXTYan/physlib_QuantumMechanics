/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.ReferenceFrames.FrameEntanglement
import PhyslibQuantumMechanics.ReferenceFrames.MassShell

/-!
# The rest frame of a relativistic quantum particle on a line

## Overview

A laboratory C sees two particles A and B with the momenta `p_A` and `p_B` on one line. In the rest
frame of A, the particle B has the momentum `(p_B E_A - E_B p_A) / (m_A c²)` and the laboratory has
`-(m_C / m_A) p_A`. If A is in a superposition of momenta, each part of the state is boosted by its own
velocity. In rapidities this is `(η_A, η_B) ↦ (η_B - η_A, -η_A)`, the rule `place` of `FrameChange`, so
the theorems there carry over.

The step to A is equation 2 of Giacomini, Castro-Ruiz and Brukner, arXiv:1811.08228, with a second
particle added as in Apadula, Castro-Ruiz and Brukner, arXiv:2212.14081.

## Key results

* `seenMomentum_momentum`, `seenEnergy` : what A sees of B, and `E_B' = (E_A E_B - c² p_A p_B) / (m_A c²)`.
* `restFrame`, `restFrame_ae` : **the unitary from the laboratory's frame to the rest frame of A** on
  states that are square-integrable for the invariant measures `dp/E`, and its formula in momenta.
* `restFrame_eq` : in rapidities it is `frameChange`.
* `restFrame_three` : from C to A, on to B and back to C gives the state back.
* `gamma_reciprocal` : the mean time dilation of the laboratory for A is that of A for the laboratory,
  for every superposition.
* `seenMomentum_boost` : a boost of the laboratory changes nothing that A sees of B.
* `restFrame_entangled` : independent packets for the laboratory are entangled for A.
* `tendsto_seenMomentum` : as `c → ∞`, B has the momentum `p_B - (m_B/m_A) p_A`, the Galilean rule.

## Hypotheses

The masses and the speed of light are positive. All motion is along one line, so there is no Wigner
rotation, and spin would be carried along unchanged. **That A sees the others by this rule is the
definition of the frame, taken from the papers; it isn't derived here.** The frame is fixed by the
velocity of A and not by its position. Interactions and time evolution are not treated. The sum of the
energies is not the same in the two frames, because the clocks differ.
-/

namespace PhyslibQuantumMechanics.ReferenceFrames.Relativistic

open MeasureTheory Real Filter
open scoped ENNReal Topology

variable {mA mB mC c : ℝ}

/-! ## A. What A sees -/

/-- The momentum of B in the rest frame of A, from the momenta in the laboratory. -/
noncomputable def seenMomentum (mA mB c pA pB : ℝ) : ℝ :=
  (pB * energy mA c pA - energy mB c pB * pA) / (mA * c ^ 2)

/-- **A sees the relative rapidity.** -/
theorem seenMomentum_momentum (hA : 0 < mA) (hB : 0 < mB) (hc : 0 < c) (a b : ℝ) :
    seenMomentum mA mB c (momentum mA c a) (momentum mB c b) = momentum mB c (b - a) := by
  rw [seenMomentum, energy_momentum hA hc, energy_momentum hB hc]
  simp only [momentum, sinh_sub]
  field_simp

/-- **The energy of B for A** is the invariant product of the two energy-momentum vectors, divided by
the mass of A. -/
theorem seenEnergy (hA : 0 < mA) (hB : 0 < mB) (hc : 0 < c) (pA pB : ℝ) :
    energy mB c (seenMomentum mA mB c pA pB) =
      (energy mA c pA * energy mB c pB - c ^ 2 * (pA * pB)) / (mA * c ^ 2) := by
  obtain ⟨a, rfl⟩ := (rapidityEquiv hA hc).symm.surjective pA
  obtain ⟨b, rfl⟩ := (rapidityEquiv hB hc).symm.surjective pB
  simp only [rapidityEquiv_symm_apply]
  rw [seenMomentum_momentum hA hB hc, energy_momentum hB hc, energy_momentum hA hc,
    energy_momentum hB hc]
  simp only [momentum, cosh_sub]
  field_simp

/-- A is at rest in its own frame. -/
theorem seenMomentum_self (p : ℝ) : seenMomentum mA mA c p p = 0 := by
  rw [seenMomentum, mul_comm p, sub_self, zero_div]

/-! ## B. The unitary -/

/-- The momenta of two particles as rapidities. -/
noncomputable def rapidities (h₁ : 0 < mA) (h₂ : 0 < mB) (hc : 0 < c) : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
  (rapidityEquiv h₁ hc).prodCongr (rapidityEquiv h₂ hc)

theorem measurePreserving_rapidities (h₁ : 0 < mA) (h₂ : 0 < mB) (hc : 0 < c) :
    MeasurePreserving (rapidities h₁ h₂ hc) ((shell mA c).prod (shell mB c))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  (measurePreserving_rapidity h₁ hc).prod (measurePreserving_rapidity h₂ hc)

/-- States in momenta as states in rapidities. -/
noncomputable def toRapidity (h₁ : 0 < mA) (h₂ : 0 < mB) (hc : 0 < c) :
    Lp ℂ 2 ((shell mA c).prod (shell mB c)) ≃ₗᵢ[ℂ] Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  transport (rapidities h₁ h₂ hc) (measurePreserving_rapidities h₁ h₂ hc)

/-- The momenta of B and the laboratory for A, from those of A and B for the laboratory. -/
noncomputable def restPlace (hA : 0 < mA) (hB : 0 < mB) (hC : 0 < mC) (hc : 0 < c) : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
  ((rapidities hA hB hc).trans (placeEquiv ℝ)).trans (rapidities hB hC hc).symm

/-- **The rule in momenta.** The laboratory recoils with the velocity of A, so its momentum is scaled
by the ratio of the masses. -/
theorem restPlace_apply (hA : 0 < mA) (hB : 0 < mB) (hC : 0 < mC) (hc : 0 < c) (p : ℝ × ℝ) :
    restPlace hA hB hC hc p = (seenMomentum mA mB c p.1 p.2, -(mC / mA * p.1)) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (rapidities hA hB hc).symm.surjective p
  have e : restPlace hA hB hC hc ((rapidities hA hB hc).symm (a, b)) =
      (momentum mB c (b - a), momentum mC c (-a)) := by
    change (rapidities hB hC hc).symm (place (rapidities hA hB hc ((rapidities hA hB hc).symm (a, b)))) = _
    rw [MeasurableEquiv.apply_symm_apply]; rfl
  rw [e]
  change _ = (seenMomentum mA mB c (momentum mA c a) (momentum mB c b), -(mC / mA * momentum mA c a))
  rw [seenMomentum_momentum hA hB hc, momentum, momentum, momentum, sinh_neg]
  congr 1
  field_simp

/-- Back to the laboratory the same rule holds, with the two bodies exchanged. -/
theorem restPlace_symm_apply (hA : 0 < mA) (hB : 0 < mB) (hC : 0 < mC) (hc : 0 < c) (q : ℝ × ℝ) :
    (restPlace hA hB hC hc).symm q = (-(mA / mC * q.2), seenMomentum mC mB c q.2 q.1) := by
  rw [MeasurableEquiv.symm_apply_eq]
  obtain ⟨⟨b, l⟩, rfl⟩ := (rapidities hB hC hc).symm.surjective q
  change (momentum mB c b, momentum mC c l) =
    restPlace hA hB hC hc (-(mA / mC * momentum mC c l), seenMomentum mC mB c (momentum mC c l) (momentum mB c b))
  have e : -(mA / mC * momentum mC c l) = momentum mA c (-l) := by
    rw [momentum, momentum, sinh_neg]; field_simp
  rw [e, seenMomentum_momentum hC hB hc, restPlace_apply]
  dsimp only
  rw [seenMomentum_momentum hA hB hc, sub_neg_eq_add, sub_add_cancel]
  congr 1
  rw [momentum, momentum, sinh_neg]
  field_simp

theorem measurePreserving_restPlace (hA : 0 < mA) (hB : 0 < mB) (hC : 0 < mC) (hc : 0 < c) :
    MeasurePreserving (restPlace hA hB hC hc) ((shell mA c).prod (shell mB c))
      ((shell mB c).prod (shell mC c)) :=
  ((measurePreserving_rapidities hA hB hc).trans (measurePreserving_place volume)).trans
    ((measurePreserving_rapidities hB hC hc).symm _)

/-- **The change to the rest frame of A**, a unitary from the states of A and B for the laboratory to
the states of B and the laboratory for A. -/
noncomputable def restFrame (hA : 0 < mA) (hB : 0 < mB) (hC : 0 < mC) (hc : 0 < c) :
    Lp ℂ 2 ((shell mA c).prod (shell mB c)) ≃ₗᵢ[ℂ] Lp ℂ 2 ((shell mB c).prod (shell mC c)) :=
  transport (restPlace hA hB hC hc) (measurePreserving_restPlace hA hB hC hc)

/-- **The formula in momenta.** The amplitude for B at `q.1` and the laboratory at `q.2` is the
laboratory's amplitude for A at `-(m_A/m_C) q.2` and B at the momentum boosted by the same velocity. -/
theorem restFrame_ae (hA : 0 < mA) (hB : 0 < mB) (hC : 0 < mC) (hc : 0 < c)
    (ψ : Lp ℂ 2 ((shell mA c).prod (shell mB c))) :
    restFrame hA hB hC hc ψ =ᵐ[(shell mB c).prod (shell mC c)]
      fun q => ψ (-(mA / mC * q.2), seenMomentum mC mB c q.2 q.1) := by
  filter_upwards [transport_ae (restPlace hA hB hC hc) (measurePreserving_restPlace hA hB hC hc) ψ]
    with q hq
  rw [restFrame, hq, restPlace_symm_apply]

/-- **In rapidities it is the change of frame of `FrameChange`.** -/
theorem restFrame_eq (hA : 0 < mA) (hB : 0 < mB) (hC : 0 < mC) (hc : 0 < c)
    (ψ : Lp ℂ 2 ((shell mA c).prod (shell mB c))) :
    toRapidity hB hC hc (restFrame hA hB hC hc ψ) = frameChange volume (toRapidity hA hB hc ψ) := by
  have h : frameChange volume (toRapidity hA hB hc ψ) =
      transport (placeEquiv ℝ) (measurePreserving_place volume) (toRapidity hA hB hc ψ) := rfl
  have e : (restPlace hA hB hC hc).trans (rapidities hB hC hc) =
      (rapidities hA hB hc).trans (placeEquiv ℝ) := by
    ext1; funext p
    exact (rapidities hB hC hc).apply_symm_apply _
  have h1 : MeasurePreserving ((restPlace hA hB hC hc).trans (rapidities hB hC hc))
      ((shell mA c).prod (shell mB c)) ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (measurePreserving_rapidities hB hC hc).comp (measurePreserving_restPlace hA hB hC hc)
  have h2 : MeasurePreserving ((rapidities hA hB hc).trans (placeEquiv ℝ))
      ((shell mA c).prod (shell mB c)) ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (measurePreserving_place volume).comp (measurePreserving_rapidities hA hB hc)
  exact (transport_transport _ _ _ _ h1 ψ).trans ((transport_congr e h1 h2 ψ).trans
    ((transport_transport _ _ _ _ h2 ψ).symm.trans h.symm))

/-- **Round the three frames**: from the laboratory to A, on to B and back. Each step uses the masses
of its own three bodies. -/
theorem restFrame_three (hA : 0 < mA) (hB : 0 < mB) (hC : 0 < mC) (hc : 0 < c)
    (ψ : Lp ℂ 2 ((shell mA c).prod (shell mB c))) :
    restFrame hC hA hB hc (restFrame hB hC hA hc (restFrame hA hB hC hc ψ)) = ψ := by
  apply (toRapidity hA hB hc).injective
  rw [restFrame_eq, restFrame_eq, restFrame_eq, frameChange_three]

/-! ## C. Means -/

/-- The mean of `f` for A is the mean of `f ∘ restPlace` for the laboratory. -/
theorem integral_restFrame (hA : 0 < mA) (hB : 0 < mB) (hC : 0 < mC) (hc : 0 < c)
    (ψ : Lp ℂ 2 ((shell mA c).prod (shell mB c))) (f : ℝ × ℝ → ℝ) :
    ∫ q, f q * ‖restFrame hA hB hC hc ψ q‖ ^ 2 ∂(shell mB c).prod (shell mC c) =
      ∫ p, f (seenMomentum mA mB c p.1 p.2, -(mC / mA * p.1)) * ‖ψ p‖ ^ 2
        ∂(shell mA c).prod (shell mB c) := by
  have h := (measurePreserving_restPlace hA hB hC hc).integral_comp
    (restPlace hA hB hC hc).measurableEmbedding
    fun q => f q * ‖ψ ((restPlace hA hB hC hc).symm q)‖ ^ 2
  simp only [MeasurableEquiv.symm_apply_apply] at h
  simp only [restPlace_apply] at h
  refine Eq.trans ?_ h.symm
  refine integral_congr_ae ?_
  filter_upwards [transport_ae _ (measurePreserving_restPlace hA hB hC hc) ψ] with q hq
  rw [restFrame, hq]

/-- The Lorentz factor of a body, the rate at which its clock runs slow. -/
noncomputable def gamma (m c p : ℝ) : ℝ := energy m c p / (m * c ^ 2)

/-- **Time dilation is mutual, also on average.** The mean Lorentz factor of the laboratory for A is the
mean Lorentz factor of A for the laboratory, whatever the superposition of velocities. -/
theorem gamma_reciprocal (hA : 0 < mA) (hB : 0 < mB) (hC : 0 < mC) (hc : 0 < c)
    (ψ : Lp ℂ 2 ((shell mA c).prod (shell mB c))) :
    ∫ q, gamma mC c q.2 * ‖restFrame hA hB hC hc ψ q‖ ^ 2 ∂(shell mB c).prod (shell mC c) =
      ∫ p, gamma mA c p.1 * ‖ψ p‖ ^ 2 ∂(shell mA c).prod (shell mB c) := by
  rw [integral_restFrame hA hB hC hc ψ fun q => gamma mC c q.2]
  refine integral_congr_ae (.of_forall fun p => ?_)
  obtain ⟨a, ha⟩ := (rapidityEquiv hA hc).symm.surjective p.1
  have e : -(mC / mA * p.1) = momentum mC c (-a) := by
    rw [← ha, rapidityEquiv_symm_apply, momentum, momentum, sinh_neg]; field_simp
  simp only [e]
  rw [← ha, rapidityEquiv_symm_apply, gamma, gamma, energy_momentum hC hc, energy_momentum hA hc,
    cosh_neg]
  congr 1
  field_simp

/-- **The energy that A assigns to B**, as a mean over the laboratory's state. -/
theorem mean_seenEnergy (hA : 0 < mA) (hB : 0 < mB) (hC : 0 < mC) (hc : 0 < c)
    (ψ : Lp ℂ 2 ((shell mA c).prod (shell mB c))) :
    ∫ q, energy mB c q.1 * ‖restFrame hA hB hC hc ψ q‖ ^ 2 ∂(shell mB c).prod (shell mC c) =
      ∫ p, (energy mA c p.1 * energy mB c p.2 - c ^ 2 * (p.1 * p.2)) / (mA * c ^ 2) * ‖ψ p‖ ^ 2
        ∂(shell mA c).prod (shell mB c) := by
  rw [integral_restFrame hA hB hC hc ψ fun q => energy mB c q.1]
  simp only [seenEnergy hA hB hc]

/-! ## D. Boosts of the laboratory -/

/-- **A boost of the laboratory changes nothing that A sees of B.** With both rapidities shifted by
`χ`, the relative one is kept and that of the laboratory moves. By `boost_momentum` the shift is a
Lorentz boost. -/
theorem seenMomentum_boost (hA : 0 < mA) (hB : 0 < mB) (hc : 0 < c) (χ a b : ℝ) :
    seenMomentum mA mB c (momentum mA c (a - χ)) (momentum mB c (b - χ)) =
      seenMomentum mA mB c (momentum mA c a) (momentum mB c b) := by
  rw [seenMomentum_momentum hA hB hc, seenMomentum_momentum hA hB hc, sub_sub_sub_cancel_right]

/-! ## E. Entanglement -/

/-- Two independent packets that are Gaussian in rapidity, as a state in momenta. -/
noncomputable def shellPacket (hA : 0 < mA) (hB : 0 < mB) (hc : 0 < c) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) : Lp ℂ 2 ((shell mA c).prod (shell mB c)) :=
  (toRapidity hA hB hc).symm (packet hα hβ)

/-- **For A they are entangled**, in rapidities, for all masses and widths. -/
theorem restFrame_entangled (hA : 0 < mA) (hB : 0 < mB) (hC : 0 < mC) (hc : 0 < c) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    ¬ IsProduct volume (toRapidity hB hC hc (restFrame hA hB hC hc (shellPacket hA hB hc hα hβ))) := by
  rw [restFrame_eq, shellPacket, LinearIsometryEquiv.apply_symm_apply]
  exact packet_entangled hα hβ

/-- The purity of B for A is `√(α / (α + β))`. -/
theorem purity_restFrame (hA : 0 < mA) (hB : 0 < mB) (hC : 0 < mC) (hc : 0 < c) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    purity (toRapidity hB hC hc (restFrame hA hB hC hc (shellPacket hA hB hc hα hβ))) =
      √(α / (α + β)) := by
  rw [restFrame_eq, shellPacket, LinearIsometryEquiv.apply_symm_apply]
  exact purity_frameChange_packet hα hβ

/-! ## F. Slow particles -/

/-- **The limit of slow particles.** For fixed momenta and `c → ∞`, A sees B with the momentum
`p_B - (m_B/m_A) p_A`, which is `m_B` times the difference of the velocities. -/
theorem tendsto_seenMomentum (hA : 0 < mA) (hB : 0 < mB) (pA pB : ℝ) :
    Tendsto (fun c => seenMomentum mA mB c pA pB) atTop (𝓝 (pB - mB / mA * pA)) := by
  have h0 (p : ℝ) : Tendsto (fun c : ℝ => p / c) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h1 (m p : ℝ) (hm : 0 < m) :
      Tendsto (fun c => energy m c p / c ^ 2) atTop (𝓝 m) := by
    have h : Tendsto (fun c : ℝ => √((p / c) ^ 2 + m ^ 2)) atTop (𝓝 (√(0 ^ 2 + m ^ 2))) :=
      (((h0 p).pow 2).add_const _).sqrt
    rw [zero_pow two_ne_zero, zero_add, sqrt_sq hm.le] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with c hc
    rw [eq_div_iff (by positivity), energy, ← sqrt_sq (by positivity : 0 ≤ c ^ 2),
      ← sqrt_mul (by positivity), sqrt_sq (by positivity : 0 ≤ c ^ 2)]
    congr 1; field_simp
  have h2 := (((h1 mA pA hA).const_mul pB).sub ((h1 mB pB hB).mul_const pA)).div_const mA
  have e : (pB * mA - mB * pA) / mA = pB - mB / mA * pA := by field_simp
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with c hc
  rw [seenMomentum]
  field_simp

end PhyslibQuantumMechanics.ReferenceFrames.Relativistic
