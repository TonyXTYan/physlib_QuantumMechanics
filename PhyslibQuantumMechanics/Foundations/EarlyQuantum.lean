/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Early quantum theory: spectra, Compton shift, matter waves, the falling orbit

## Overview

Short results from the start of quantum theory, and the classical waves they are compared with. The
conservation laws, the radiated power of an orbiting charge and the equation of motion of a chain
are inputs.

## Key results

* `tendsto_planck_ratio_zero`, `tendsto_planck_ratio_atTop` : `y/(eʸ-1)`, the ratio of Planck's
  curve to the classical one, tends to `1` as `y → 0` and to `0` as `y → ∞`.
* `classical_energy_diverges` : `f²` is not integrable on `(0, ∞)`.
* `compton_shift` : `λ' - λ = (h/mc)(1 - cos θ)` from energy and momentum conservation.
* `compton_energy_ratio` : `E'/E = 1/(1 + a(1 - cos θ))` with `a = E/mc²`.
* `wavelength_mass`, `wavelength_energy` : `λ = h/√(2mK)` goes as `1/√m`, and four times the energy
  halves it.
* `falling_orbit`, `lifetime` : `r² r' = -A` gives `r³ = rᵢ³ - 3At`, and the orbit ends after
  `rᵢ³/(3A)`.
* `standing_wave` : `sin kx cos ωt` solves the wave equation when `ω = vk`.
* `free_end` : a free end selects `kL = (n + 1/2)π`.
* `chain_wave`, `chain_speed` : a chain of masses slows the wave by `sinc(kd/2)`.
-/

namespace PhyslibQuantumMechanics.EarlyQuantum

open Real Set Filter MeasureTheory
open scoped Topology

/-! ## A. Thermal light -/

/-- `y/(eʸ - 1) → 1` as `y → 0`: at low frequency Planck's curve is the classical one. -/
theorem tendsto_planck_ratio_zero :
    Tendsto (fun y : ℝ => y / (exp y - 1)) (𝓝[≠] 0) (𝓝 1) := by
  have h := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_exp 0)
  rw [exp_zero] at h
  have h2 := h.inv₀ one_ne_zero
  rw [inv_one] at h2
  refine h2.congr fun y => ?_
  simp [slope_def_field]

/-- `y/(eʸ - 1) → 0` as `y → ∞`: at high frequency Planck's curve falls far below the classical
one. -/
theorem tendsto_planck_ratio_atTop :
    Tendsto (fun y : ℝ => y / (exp y - 1)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => y * exp (-y)) atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Tendsto (fun y : ℝ => 1 - exp (-y)) atTop (𝓝 1) := by
    simpa using tendsto_exp_neg_atTop_nhds_zero.const_sub 1
  have h3 := h1.div h2 one_ne_zero
  rw [zero_div] at h3
  refine h3.congr fun y => ?_
  have e : exp y - 1 = exp y * (1 - exp (-y)) := by rw [mul_sub, ← exp_add]; simp
  rw [Pi.div_apply, e, exp_neg, div_mul_eq_div_div, div_eq_mul_inv y]

/-- **The classical spectrum holds infinite energy**: `f²` is not integrable on `(0, ∞)`. -/
theorem classical_energy_diverges : ¬ IntegrableOn (fun f : ℝ => f ^ 2) (Ioi 0) := by
  have h := not_integrableOn_Ioi_rpow (2 : ℕ)
  simpa only [rpow_natCast] using h

/-! ## B. The Compton shift -/

/-- **Compton shift.** A photon of wavelength `l` hits an electron at rest and leaves at angle `θ`
with wavelength `l'`; the electron leaves with momentum `(px, py)`. Conservation of momentum and
energy gives `l' - l = (h/mc)(1 - cos θ)`. -/
theorem compton_shift {h m c l l' θ px py : ℝ} (hh : h ≠ 0) (hm : m ≠ 0) (hc : c ≠ 0) (hl : l ≠ 0)
    (hl' : l' ≠ 0) (hx : h / l = h / l' * cos θ + px) (hy : 0 = h / l' * sin θ + py)
    (hE : h * c / l + m * c ^ 2 = h * c / l' + √((px ^ 2 + py ^ 2) * c ^ 2 + (m * c ^ 2) ^ 2)) :
    l' - l = h / (m * c) * (1 - cos θ) := by
  have h1 : (h * c / l + m * c ^ 2 - h * c / l') ^ 2 =
      (px ^ 2 + py ^ 2) * c ^ 2 + (m * c ^ 2) ^ 2 := by
    rw [hE, add_sub_cancel_left, sq_sqrt (by positivity)]
  have h2 : px = h / l - h / l' * cos θ := by linarith
  have h3 : py = -(h / l' * sin θ) := by linarith
  have h4 := sin_sq_add_cos_sq θ
  rw [h2, h3] at h1
  generalize cos θ = C at *
  generalize sin θ = S at *
  have h5 : 2 * l * l' * h * (m * c * (l' - l) - h * (1 - C)) = 0 := by
    field_simp at h1
    linear_combination h1 + h ^ 2 * l ^ 2 * h4
  have h6 := (mul_eq_zero.mp h5).resolve_left (by positivity)
  field_simp
  linear_combination h6

/-- **Energy left after the collision.** With `E = hc/l`, `E' = hc/l'` and `a = E/mc²`,
`E'/E = 1/(1 + a(1 - cos θ))`. -/
theorem compton_energy_ratio {h m c l l' θ : ℝ} (hh : h ≠ 0) (hm : m ≠ 0) (hc : c ≠ 0) (hl : l ≠ 0)
    (hl' : l' ≠ 0) (hs : l' - l = h / (m * c) * (1 - cos θ)) :
    h * c / l' / (h * c / l) = 1 / (1 + h * c / l / (m * c ^ 2) * (1 - cos θ)) := by
  have h1 : 1 + h * c / l / (m * c ^ 2) * (1 - cos θ) = l' / l := by
    rw [eq_div_iff hl]
    have : h * c / l / (m * c ^ 2) * (1 - cos θ) * l = h / (m * c) * (1 - cos θ) := by field_simp
    linear_combination this + -hs
  rw [h1]; field_simp

/-- A photon with `E = mc²` scattered by 90 degrees keeps half its energy. -/
theorem compton_half : 1 / (1 + 1 * (1 - cos (π / 2))) = 1 / 2 := by
  rw [cos_pi_div_two]; norm_num

/-! ## C. Matter waves -/

/-- The wavelength of a particle of mass `m` and kinetic energy `K`. -/
noncomputable def wavelength (h m K : ℝ) : ℝ := h / √(2 * m * K)

/-- At fixed kinetic energy the wavelength goes as `1/√m`. -/
theorem wavelength_mass {h m M K : ℝ} (hh : h ≠ 0) (hm : 0 < m) (hM : 0 < M) (hK : 0 < K) :
    wavelength h M K / wavelength h m K = √(m / M) := by
  rw [wavelength, wavelength, sqrt_div hm.le, show 2 * M * K = M * (2 * K) by ring,
    show 2 * m * K = m * (2 * K) by ring, sqrt_mul hM.le, sqrt_mul hm.le]
  have h1 := (sqrt_pos.mpr hm).ne'
  have h2 := (sqrt_pos.mpr hM).ne'
  have h3 : √(2 * K) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  field_simp

/-- Four times the kinetic energy halves the wavelength. -/
theorem wavelength_energy (h m K : ℝ) : wavelength h m (4 * K) = wavelength h m K / 2 := by
  rw [wavelength, wavelength, show 2 * m * (4 * K) = 2 ^ 2 * (2 * m * K) by ring,
    sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  rw [div_div, mul_comm]

/-! ## D. The falling orbit -/

/-- **A radiating orbit.** If the radius obeys `r² r' = -A` up to time `T`, then
`r³ = r(0)³ - 3At`. -/
theorem falling_orbit {r r' : ℝ → ℝ} {A T : ℝ} (hc : ContinuousOn r (Icc 0 T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivAt r (r' t) t) (hr : ∀ t ∈ Ico 0 T, r t ^ 2 * r' t = -A) :
    ∀ t ∈ Icc 0 T, r t ^ 3 = r 0 ^ 3 - 3 * A * t := by
  intro t ht
  have h1 : ContinuousOn (fun t => r t ^ 3 + 3 * A * t) (Icc 0 T) :=
    (hc.pow 3).add (continuousOn_const.mul continuousOn_id)
  have h2 : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun t => r t ^ 3 + 3 * A * t) 0 (Ici s) s := by
    intro s hs
    have h3 : HasDerivAt (fun t => 3 * A * t) (3 * A) s := by
      simpa using (hasDerivAt_id s).const_mul (3 * A)
    have h4 : HasDerivAt (fun t => r t ^ 3 + 3 * A * t) (3 * r s ^ 2 * r' s + 3 * A) s := by
      exact (((hd s hs).pow 3).add h3).congr_deriv (by simp)
    exact (h4.congr_deriv (by linear_combination 3 * hr s hs)).hasDerivWithinAt
  have h := constant_of_has_deriv_right_zero h1 h2 t ht
  simp only [mul_zero, add_zero] at h
  linarith

/-- **Its lifetime** is `r(0)³/(3A)`. -/
theorem lifetime {r r' : ℝ → ℝ} {A T : ℝ} (hA : A ≠ 0) (hT : 0 ≤ T) (hc : ContinuousOn r (Icc 0 T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivAt r (r' t) t) (hr : ∀ t ∈ Ico 0 T, r t ^ 2 * r' t = -A)
    (h0 : r T = 0) : T = r 0 ^ 3 / (3 * A) := by
  have h := falling_orbit hc hd hr T ⟨hT, le_refl T⟩
  rw [h0] at h
  rw [eq_div_iff (by simpa using hA)]; linarith

/-- Twice the radius gives eight times the lifetime. -/
theorem lifetime_double (R A : ℝ) : (2 * R) ^ 3 / (3 * A) = 8 * (R ^ 3 / (3 * A)) := by ring

/-! ## E. Classical waves -/

lemma hasDerivAt_sin_mul (k x : ℝ) : HasDerivAt (fun x => sin (k * x)) (k * cos (k * x)) x := by
  have h1 : HasDerivAt (fun x => k * x) k x := by simpa using (hasDerivAt_id x).const_mul k
  exact h1.sin.congr_deriv (by ring)

lemma hasDerivAt_cos_mul (k x : ℝ) : HasDerivAt (fun x => cos (k * x)) (-(k * sin (k * x))) x := by
  have h1 : HasDerivAt (fun x => k * x) k x := by simpa using (hasDerivAt_id x).const_mul k
  exact h1.cos.congr_deriv (by ring)

/-- **A standing wave.** `y = sin kx cos ωt` solves `∂²y/∂t² = v² ∂²y/∂x²` when `ω = vk`. -/
theorem standing_wave (v k x t : ℝ) :
    deriv (deriv fun t => sin (k * x) * cos (v * k * t)) t =
      v ^ 2 * deriv (deriv fun x => sin (k * x) * cos (v * k * t)) x := by
  have h1 : (deriv fun t => sin (k * x) * cos (v * k * t)) = fun t =>
      sin (k * x) * (-(v * k * sin (v * k * t))) :=
    funext fun t => ((hasDerivAt_cos_mul (v * k) t).const_mul _).deriv
  have h2 : (deriv fun x => sin (k * x) * cos (v * k * t)) = fun x =>
      k * cos (k * x) * cos (v * k * t) :=
    funext fun x => ((hasDerivAt_sin_mul k x).mul_const _).deriv
  have h3 : HasDerivAt (fun t => sin (k * x) * (-(v * k * sin (v * k * t))))
      (sin (k * x) * (-(v * k * (v * k * cos (v * k * t))))) t :=
    (((hasDerivAt_sin_mul (v * k) t).const_mul (v * k)).neg).const_mul _
  have h4 : HasDerivAt (fun x => k * cos (k * x) * cos (v * k * t))
      (k * (-(k * sin (k * x))) * cos (v * k * t)) x :=
    ((hasDerivAt_cos_mul k x).const_mul k).mul_const _
  rw [h1, h2, h3.deriv, h4.deriv]; ring

/-- A standing wave is two travelling waves, one each way. -/
theorem standing_eq_travelling (k ω x t : ℝ) :
    sin (k * x - ω * t) + sin (k * x + ω * t) = 2 * (sin (k * x) * cos (ω * t)) := by
  rw [sin_sub, sin_add]; ring

/-- **A free end.** The slope `k cos kL` of `sin kx` vanishes at `x = L > 0`, `k > 0`, exactly when
`kL = (n + 1/2)π` for some `n = 0, 1, …`. -/
theorem free_end {k L : ℝ} (hk : 0 < k) (hL : 0 < L) :
    k * cos (k * L) = 0 ↔ ∃ n : ℕ, k * L = (n + 1 / 2) * π := by
  have hπ := pi_pos
  rw [mul_eq_zero, or_iff_right hk.ne', cos_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    have h0 : 0 < k * L := mul_pos hk hL
    have h1 : (-1 : ℝ) < n := by
      by_contra h; push Not at h; rw [hn] at h0; nlinarith
    have h2 : 0 ≤ n := by have : (-1 : ℤ) < n := by exact_mod_cast h1
                          omega
    lift n to ℕ using h2
    exact ⟨n, by rw [hn]; push_cast; ring⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [hn]; push_cast; ring⟩

/-- **A chain of masses.** With `m uⱼ'' = K (uⱼ₊₁ + uⱼ₋₁ - 2uⱼ)`, the wave `uⱼ = cos(kjd - ωt)`
solves the equation of motion when `ω² = 4 (K/m) sin²(kd/2)`. -/
theorem chain_wave {m K k d ω : ℝ} (hm : m ≠ 0) (hω : ω ^ 2 = 4 * (K / m) * sin (k * d / 2) ^ 2)
    (j t : ℝ) :
    m * deriv (deriv fun t => cos (k * (j * d) - ω * t)) t =
      K * (cos (k * ((j + 1) * d) - ω * t) + cos (k * ((j - 1) * d) - ω * t) -
        2 * cos (k * (j * d) - ω * t)) := by
  have h0 : ∀ t, HasDerivAt (fun t => k * (j * d) - ω * t) (-ω) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul ω).const_sub (k * (j * d))
  have h1 : (deriv fun t => cos (k * (j * d) - ω * t)) = fun t => sin (k * (j * d) - ω * t) * ω :=
    funext fun t => ((h0 t).cos.congr_deriv (by ring)).deriv
  have h2 : HasDerivAt (fun t => sin (k * (j * d) - ω * t) * ω)
      (cos (k * (j * d) - ω * t) * (-ω) * ω) t := (h0 t).sin.mul_const ω
  rw [h1, h2.deriv, show k * ((j + 1) * d) - ω * t = k * (j * d) - ω * t + 2 * (k * d / 2) by ring,
    show k * ((j - 1) * d) - ω * t = k * (j * d) - ω * t - 2 * (k * d / 2) by ring]
  generalize k * (j * d) - ω * t = X
  rw [cos_add, cos_sub, cos_two_mul']
  have h3 := sin_sq_add_cos_sq (k * d / 2)
  generalize cos X = c
  have h4 : m * ω ^ 2 = 4 * K * sin (k * d / 2) ^ 2 := by rw [hω]; field_simp
  linear_combination (-c) * h4 - 2 * K * c * h3

/-- **Its speed.** For `0 < kd/2 < π` the wave moves at `ω/k = v sinc(kd/2)`, where `v = d√(K/m)` is
the speed of long waves. -/
theorem chain_speed {m K k d ω : ℝ} (hk : 0 < k) (hd : 0 < d) (hkd : k * d / 2 < π) (hω0 : 0 ≤ ω)
    (hω : ω ^ 2 = 4 * (K / m) * sin (k * d / 2) ^ 2) :
    ω / k = d * √(K / m) * sinc (k * d / 2) := by
  have h1 : 0 < sin (k * d / 2) := sin_pos_of_pos_of_lt_pi (by positivity) hkd
  have h2 : ω = 2 * √(K / m) * sin (k * d / 2) := by
    rw [← sqrt_sq hω0, hω, show 4 * (K / m) * sin (k * d / 2) ^ 2 =
      (2 * sin (k * d / 2)) ^ 2 * (K / m) by ring, sqrt_mul (by positivity),
      sqrt_sq (by positivity)]; ring
  rw [sinc_of_ne_zero (by positivity : k * d / 2 ≠ 0), h2]
  field_simp

end PhyslibQuantumMechanics.EarlyQuantum
