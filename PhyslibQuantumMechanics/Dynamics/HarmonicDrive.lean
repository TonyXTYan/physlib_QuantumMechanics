/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Physlib.Electromagnetism.Vacuum.HarmonicWave
import PhyslibQuantumMechanics.Dynamics.TwoBeams

/-!
# From a monochromatic electric field to the two driving phases of a Bragg pulse

Use the y component of Physlib's vacuum wave along +x, at a fixed reference point.
Its real field is A cos(ωt − kx + θ). With the time convention exp(−iωt), the phase
at the reference point is kx − θ. Sampling the same monochromatic wave a quarter
period later supplies the imaginary part, so the sign follows even for nonzero θ.

The electric dipole interaction and the rotating-wave approximation are inputs.
For a real signed dipole projection d, we take the absorption coefficient to be
−d/(2ħ) times the complex carrier. In SI, A is in V/m, d in C m, ħ in J s, k in
rad/m and all frequencies in rad/s. Energies in the equations are divided by ħ.
The phase reference is fixed throughout the pulse. We do not calculate the dipole
matrix element, the recoil energies or the error of discarding the other frequency.
-/

namespace PhyslibQuantumMechanics.Bragg

open Electromagnetism Electromagnetism.ElectromagneticPotential
open Complex Matrix Set PhyslibQuantumMechanics.Rabi
open scoped ComplexConjugate

/-- A y-polarised free-space wave travelling along +x. The offset θ has the
sign used by Physlib's `harmonicWaveX`. The wave number is strictly positive. -/
structure HarmonicBeam where
  k : ℝ
  amplitude : ℝ
  offset : ℝ
  k_pos : 0 < k

namespace HarmonicBeam

variable (b : HarmonicBeam) (V : FreeSpace) (r : Space 3)

/-- Angular frequency ω = k c in vacuum. -/
noncomputable def omega : ℝ := b.k * (V.c : ℝ)

/-- Positive wave number in free space gives positive angular frequency. -/
theorem omega_pos : 0 < b.omega V := mul_pos b.k_pos V.c.val_pos

/-- Phase of the negative-time-frequency carrier at time zero. -/
noncomputable def phase : ℝ := b.k * r 0 - b.offset

/-- The y component of the real electric field. Time zero is `Time.mk 0`. -/
noncomputable def field (t : ℝ) : ℝ :=
  (harmonicWaveX V b.k ![b.amplitude, 0] ![b.offset, 0]).electricField V.c ⟨t⟩ r (0 : Fin 2).succ

/-- The real field is the real part of the carrier with local phase kx − θ. -/
theorem field_eq (t : ℝ) :
    b.field V r t = b.amplitude * (ph (b.phase r - b.omega V * t)).re := by
  rw [field, harmonicWaveX_electricField_succ _ _ b.k_pos.ne', ph_re]
  change b.amplitude * Real.cos (b.k * (V.c : ℝ) * t - b.k * r 0 + b.offset) = _
  rw [← Real.cos_neg, phase, omega]
  congr 2
  ring

/-- The in-phase and quadrature samples of the unwindowed wave.
A quarter-period *advance* in the second sample selects exp(−iωt). -/
noncomputable def carrier (t : ℝ) : ℂ :=
  b.field V r t + b.field V r (t + Real.pi / (2 * b.omega V)) * I

/-- Exact reconstruction for a single positive frequency. -/
theorem carrier_eq (t : ℝ) :
    b.carrier V r t = b.amplitude * ph (b.phase r - b.omega V * t) := by
  have shift : b.phase r - b.omega V * (t + Real.pi / (2 * b.omega V)) =
      b.phase r - b.omega V * t - Real.pi / 2 := by
    field_simp [(b.omega_pos V).ne']
    ring
  rw [carrier, field_eq, field_eq, shift, ph_re, ph_re, Real.cos_sub_pi_div_two]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, ph,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> ring

/-- Signed one-photon Rabi frequency for a real dipole projection d.
The choice Ω = −d A/ħ is the assumed coupling law. -/
noncomputable def rabi (d ħ : ℝ) : ℝ := -d * b.amplitude / ħ

/-- The absorption coefficient retained in the rotating-wave approximation.
Stimulated emission uses its complex conjugate. -/
noncomputable def drive (d ħ t : ℝ) : ℂ :=
  ((-d / (2 * ħ) : ℝ) : ℂ) * b.carrier V r t

/-- The two real samples give precisely the factor Ω exp(i(φ − ωt))/2 in `LambdaAtom`. -/
theorem drive_eq (d ħ t : ℝ) :
    b.drive V r d ħ t = ((b.rabi d ħ / 2 : ℝ) : ℂ) * ph (b.phase r - b.omega V * t) := by
  rw [drive, carrier_eq, rabi]
  push_cast
  ring

/-- Absorption from the first beam and emission into the second give wave number
k₁ − k₂, angular frequency ω₁ − ω₂ and the negative of the Physlib offset difference. -/
theorem carrier_mul_conj (b₂ : HarmonicBeam) (t : ℝ) :
    b.carrier V r t * conj (b₂.carrier V r t) =
      (b.amplitude * b₂.amplitude : ℝ) *
        ph ((b.k - b₂.k) * r 0 - (b.offset - b₂.offset) - (b.omega V - b₂.omega V) * t) := by
  rw [carrier_eq, carrier_eq, map_mul, Complex.conj_ofReal, conj_ph, Complex.ofReal_mul,
    mul_mul_mul_comm, ← ph_add, phase, phase]
  congr 2
  ring

end HarmonicBeam

/-- The five amplitudes of a two-momentum atom with absorption coefficients `u`
and `v`. Emission uses the conjugate coefficients. These equations, the initially
empty excited states and the nonnegative loss rate are hypotheses on a solution. -/
structure DrivenBy (Γ : ℝ) (u v : ℝ → ℂ) (E : Fin 2 → ℝ) (F : Fin 3 → ℝ) (T : ℝ)
    (c : Fin 2 → ℝ → ℂ) (x : Fin 3 → ℝ → ℂ) : Prop where
  c₀ : ∀ t ∈ Icc 0 T, HasDerivAt (c 0)
    (-(I * (E 0 * c 0 t + conj (u t) * x 0 t + conj (v t) * x 1 t))) t
  c₁ : ∀ t ∈ Icc 0 T, HasDerivAt (c 1)
    (-(I * (E 1 * c 1 t + conj (v t) * x 0 t + conj (u t) * x 2 t))) t
  x₀ : ∀ t ∈ Icc 0 T, HasDerivAt (x 0)
    (-(I * ((F 0 - Γ / 2 * I) * x 0 t + u t * c 0 t + v t * c 1 t))) t
  x₁ : ∀ t ∈ Icc 0 T, HasDerivAt (x 1)
    (-(I * ((F 1 - Γ / 2 * I) * x 1 t + v t * c 0 t))) t
  x₂ : ∀ t ∈ Icc 0 T, HasDerivAt (x 2)
    (-(I * ((F 2 - Γ / 2 * I) * x 2 t + u t * c 1 t))) t
  start : ∀ k, x k 0 = 0
  decay : 0 ≤ Γ

variable {Γ d₁ d₂ ħ T : ℝ} {V : FreeSpace} {r : Space 3} {a b : HarmonicBeam}
    {E : Fin 2 → ℝ} {F : Fin 3 → ℝ} {c : Fin 2 → ℝ → ℂ} {x : Fin 3 → ℝ → ℂ}

/-- With the dipole law of `HarmonicBeam.drive`, the field coefficients give
exactly the raising and lowering phases of `LambdaAtom`. -/
theorem DrivenBy.lambdaAtom
    (h : DrivenBy Γ (a.drive V r d₁ ħ) (b.drive V r d₂ ħ) E F T c x) :
    LambdaAtom Γ (a.rabi d₁ ħ) (b.rabi d₂ ħ) (a.phase r) (b.phase r)
      (a.omega V) (b.omega V) E F T c x where
  c₀ t ht := by
    simpa only [HarmonicBeam.drive_eq, map_mul, Complex.conj_ofReal, conj_ph] using h.c₀ t ht
  c₁ t ht := by
    simpa only [HarmonicBeam.drive_eq, map_mul, Complex.conj_ofReal, conj_ph] using h.c₁ t ht
  x₀ t ht := by simpa only [HarmonicBeam.drive_eq] using h.x₀ t ht
  x₁ t ht := by simpa only [HarmonicBeam.drive_eq] using h.x₁ t ht
  x₂ t ht := by simpa only [HarmonicBeam.drive_eq] using h.x₂ t ht
  start := h.start
  decay := h.decay

/-- The two-beam pulse estimate at a fixed phase reference, with the optical
phase difference and beat frequency expressed in wave numbers. We assume the
rotating-wave dynamics, positive ħ, nonzero fields and dipole projections, and
the same four detuning bounds as `LambdaAtom.norm_sub_pulse_le`. The estimate
applies to any such solution during the pulse and asserts no existence result. -/
theorem DrivenBy.norm_sub_pulse_le
    (h : DrivenBy Γ (a.drive V r d₁ ħ) (b.drive V r d₂ ħ) E F T c x)
    (hħ : 0 < ħ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (ha : a.amplitude ≠ 0) (hb : b.amplitude ≠ 0) {Ω₁ Ω₂ D ν w s δ₂ : ℝ}
    (hΩ₁ : Ω₁ = a.rabi d₁ ħ) (hΩ₂ : Ω₂ = b.rabi d₂ ħ)
    (hD : D ≠ 0) (h0 : |D + F 0 - E 0 - a.omega V| ≤ ν)
    (h1 : |D + F 0 - E 1 - b.omega V| ≤ ν) (h2 : |D + F 1 - E 0 - b.omega V| ≤ ν)
    (h3 : |D + F 2 - E 1 - a.omega V| ≤ ν) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hw : w = (|Ω₁| + |Ω₂|) / 2) (hs : s = (ν + w ^ 2 / |D|) * t)
    (hδ₂ : δ₂ = (a.k - b.k) * (V.c : ℝ) - (E 1 - E 0)) {q : State}
    (hq : q = pulse (Ω₁ * Ω₂ / (2 * D)) δ₂ ((a.k - b.k) * r 0 - (a.offset - b.offset)) t
      *ᵥ ![c 0 0, c 1 0]) :
    ‖(!₂[c 0 t - ph (-((E 0 + (Ω₁ ^ 2 + Ω₂ ^ 2) / (4 * D) - δ₂ / 2) * t)) * q 0,
         c 1 t - ph (-((E 1 + (Ω₁ ^ 2 + Ω₂ ^ 2) / (4 * D) + δ₂ / 2) * t)) * q 1]
         : GroundPair)‖ ≤
      (w / |D|) ^ 2 * ((1 + s) * (2 + s) + Γ * t / 2) * ‖(!₂[c 0 0, c 1 0] : GroundPair)‖ := by
  subst Ω₁ Ω₂
  have hA : a.rabi d₁ ħ ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hd₁) ha) hħ.ne'
  have hB : b.rabi d₂ ħ ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hd₂) hb) hħ.ne'
  have hp : a.phase r - b.phase r = (a.k - b.k) * r 0 - (a.offset - b.offset) := by
    unfold HarmonicBeam.phase
    ring
  rw [sub_mul] at hδ₂
  rw [← hp] at hq
  exact h.lambdaAtom.norm_sub_pulse_le hA hB hD h0 h1 h2 h3 ht hw hs hδ₂ hq

-- Two different wave numbers and a quarter-turn offset check both signs.
example (V : FreeSpace) (r : Space 3) (t : ℝ) :
    let a : HarmonicBeam := ⟨2, 3, Real.pi / 2, by norm_num⟩
    let b : HarmonicBeam := ⟨1, 4, 0, by norm_num⟩
    a.carrier V r t * conj (b.carrier V r t) =
      12 * ph (r 0 - Real.pi / 2 - (V.c : ℝ) * t) := by
  dsimp only
  rw [HarmonicBeam.carrier_mul_conj]
  norm_num [HarmonicBeam.omega, two_mul]

end PhyslibQuantumMechanics.Bragg
