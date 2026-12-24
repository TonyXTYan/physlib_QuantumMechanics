/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Orbital angular momentum and the first spherical harmonics

## Overview

`Lz = -iħ(x ∂/∂y - y ∂/∂x)` and its cyclic versions act on functions of position. In polar angles
`Lz = -iħ ∂/∂φ` and `L₋ = ħ e^{-iφ}(-∂/∂θ + i cot θ ∂/∂φ)`.

## Key results

* `small_turn` : turning the argument of a wave by a small angle `ε` about `z` multiplies the wave by
  `1 - iεLz/ħ` to first order; `lz_polar` : `Lz = -iħ ∂/∂φ`.
* `single_valued` : `e^{imφ}` has period `2π` exactly when `m` is a whole number.
* `lower_half`, `lower_half_twice` : `√(sin θ) e^{iφ/2}`, a candidate for `l = m = 1/2`, is not sent
  to zero by two steps down.
* `top_state`, `lower_top` : `(x + iy)ˡ` has `Lz = lħ` and `L₊ = 0`; `L₋ (x + iy) = -2ħz`.
* `spinOne_commutators`, `spinOne_total` : the `l = 1` matrices.
* `no_zero_x`, `spinOne_probabilities` : for `l = 1` the state `Lz = 0` never gives `Lx = 0`, and
  the state `Lz = ħ` gives `Lx = ħ, 0, -ħ` with probabilities `1/4, 1/2, 1/4`.
* `harmonics_orthonormal`, `harmonics_sum_rule` : `Y₀₀, Y₁₀, Y₁₁, Y₁₋₁` are orthonormal on the
  sphere, and `∑ₘ |Yₗₘ|² = (2l+1)/4π` for `l = 0, 1`; `harmonics_dipole` : the angular factor
  `1/√3` between `Y₀₀` and `Y₁₀`.
-/

namespace PhyslibQuantumMechanics.Orbital

open Complex MeasureTheory
open scoped ComplexConjugate

/-! ## A. Small turns -/

/-- `Lz ψ = -iħ (x ∂ψ/∂y - y ∂ψ/∂x)` at `(x, y)`, for a wave with derivative `D`. -/
noncomputable def lz (ħ : ℝ) (D : ℝ × ℝ →L[ℝ] ℂ) (x y : ℝ) : ℂ :=
  -(I * ħ) * (x * D (0, 1) - y * D (1, 0))

/-- **A small turn of a wave.** The wave turned by `ε` about `z` has at `(x, y)` the value of the old
wave at the point turned back by `ε`; its derivative in `ε` at `0` is `-(i/ħ) Lz ψ`. -/
theorem small_turn {ħ : ℝ} (hħ : ħ ≠ 0) {ψ : ℝ × ℝ → ℂ} {D : ℝ × ℝ →L[ℝ] ℂ} {x y : ℝ}
    (h : HasFDerivAt ψ D (x, y)) :
    HasDerivAt (fun ε : ℝ => ψ (x * Real.cos ε + y * Real.sin ε, -(x * Real.sin ε) + y * Real.cos ε))
      (-(I / ħ) * lz ħ D x y) 0 := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hp : HasDerivAt (fun ε : ℝ =>
      (x * Real.cos ε + y * Real.sin ε, -(x * Real.sin ε) + y * Real.cos ε)) (y, -x) 0 := by
    have c := Real.hasDerivAt_cos 0
    have s := Real.hasDerivAt_sin 0
    exact (((c.const_mul x).add (s.const_mul y)).prodMk
      (((s.const_mul x).neg).add (c.const_mul y))).congr_deriv (by simp)
  have h' : HasFDerivAt ψ D
      (x * Real.cos 0 + y * Real.sin 0, -(x * Real.sin 0) + y * Real.cos 0) := by simpa using h
  refine (h'.comp_hasDerivAt (0 : ℝ) hp).congr_deriv ?_
  have e : ((y, -x) : ℝ × ℝ) = y • ((1, 0) : ℝ × ℝ) + (-x) • ((0, 1) : ℝ × ℝ) := by simp
  rw [e, map_add, map_smul, map_smul, lz]
  simp only [real_smul]
  push_cast
  field_simp
  linear_combination (-(x : ℂ) * D (0, 1) + y * D (1, 0)) * I_sq

/-- **`Lz = -iħ ∂/∂φ`** in polar coordinates `x = r cos φ`, `y = r sin φ`. -/
theorem lz_polar (ħ : ℝ) {ψ : ℝ × ℝ → ℂ} {D : ℝ × ℝ →L[ℝ] ℂ} {r φ : ℝ}
    (h : HasFDerivAt ψ D (r * Real.cos φ, r * Real.sin φ)) :
    lz ħ D (r * Real.cos φ) (r * Real.sin φ) =
      -(I * ħ) * deriv (fun φ : ℝ => ψ (r * Real.cos φ, r * Real.sin φ)) φ := by
  have hp : HasDerivAt (fun φ : ℝ => (r * Real.cos φ, r * Real.sin φ))
      (r * -Real.sin φ, r * Real.cos φ) φ :=
    ((Real.hasDerivAt_cos φ).const_mul r).prodMk ((Real.hasDerivAt_sin φ).const_mul r)
  have hd : deriv (fun φ : ℝ => ψ (r * Real.cos φ, r * Real.sin φ)) φ =
      D (r * -Real.sin φ, r * Real.cos φ) := (h.comp_hasDerivAt φ hp).deriv
  rw [hd]
  have e : ((r * -Real.sin φ, r * Real.cos φ) : ℝ × ℝ) =
      (r * -Real.sin φ) • ((1, 0) : ℝ × ℝ) + (r * Real.cos φ) • ((0, 1) : ℝ × ℝ) := by simp
  rw [e, map_add, map_smul, map_smul, lz]
  simp only [real_smul]
  push_cast; ring

/-! ## B. Whole numbers -/

/-- **Single-valued waves.** `e^{imφ}` returns to itself after a full turn, for every `φ`, exactly
when `m` is a whole number. -/
theorem single_valued (m : ℝ) :
    (∀ φ : ℝ, exp (I * m * ((φ + 2 * Real.pi : ℝ) : ℂ)) = exp (I * m * φ)) ↔ ∃ k : ℤ, m = k := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : ∀ φ : ℝ, exp (I * m * ((φ + 2 * Real.pi : ℝ) : ℂ)) =
      exp (I * m * φ) * exp (2 * Real.pi * m * I) := fun φ => by
    rw [← exp_add]; congr 1; push_cast; ring
  constructor
  · intro h
    have h0 := h 0
    rw [e] at h0
    have h1 : exp (2 * Real.pi * m * I) = 1 := by simpa using h0
    obtain ⟨k, hk⟩ := exp_eq_one_iff.mp h1
    refine ⟨k, ?_⟩
    have h2 : (2 * Real.pi * I : ℂ) * (m - k) = 0 := by linear_combination hk
    have h3 := (mul_eq_zero.mp h2).resolve_left (by simp [hπ])
    have h4 : (m : ℂ) = ((k : ℝ) : ℂ) := by push_cast; linear_combination h3
    exact_mod_cast h4
  · rintro ⟨k, rfl⟩ φ
    rw [e, show (2 * Real.pi * ((k : ℝ) : ℂ) * I : ℂ) = k * (2 * Real.pi * I) by push_cast; ring,
      exp_int_mul_two_pi_mul_I, mul_one]

/-- `L₋ F = ħ e^{-iφ} (-∂F/∂θ + i cot θ ∂F/∂φ)`. -/
noncomputable def lower (ħ : ℝ) (F : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ :=
  ħ * exp (-(I * φ)) * (-deriv (fun θ => F θ φ) θ +
    I * (Real.cos θ / Real.sin θ : ℝ) * deriv (fun φ => F θ φ) φ)

/-- On `f(θ) e^{imφ}`, one step down gives `ħ (-f' - m cot θ f) e^{i(m-1)φ}`. The wave needs this
form only near `θ`. -/
lemma lower_separated (ħ m : ℝ) {F : ℝ → ℝ → ℂ} {f : ℝ → ℝ} {f' θ : ℝ} (φ : ℝ)
    (hF : ∀ᶠ t in nhds θ, ∀ φ : ℝ, F t φ = (f t : ℂ) * exp (I * m * φ))
    (hf : HasDerivAt f f' θ) :
    lower ħ F θ φ = ((ħ * (-f' - m * (Real.cos θ / Real.sin θ) * f θ) : ℝ) : ℂ) *
      exp (I * ((m - 1 : ℝ) : ℂ) * φ) := by
  have h1 : deriv (fun θ => F θ φ) θ = (f' : ℂ) * exp (I * m * φ) := by
    have h2 : (fun θ => F θ φ) =ᶠ[nhds θ] fun θ => (f θ : ℂ) * exp (I * m * φ) :=
      hF.mono fun t ht => ht φ
    rw [h2.deriv_eq]
    exact (hf.ofReal_comp.mul_const _).deriv
  have h3 : deriv (fun φ => F θ φ) φ = (f θ : ℂ) * (I * m * exp (I * m * φ)) := by
    have h4 : (fun φ : ℝ => F θ φ) = fun φ : ℝ => (f θ : ℂ) * exp (I * m * φ) :=
      funext fun φ => hF.self_of_nhds φ
    rw [h4]
    have h5 : HasDerivAt (fun φ : ℝ => I * (m : ℂ) * (φ : ℂ)) (I * m) φ := by
      simpa using (ofRealCLM.hasDerivAt (x := φ)).const_mul (I * (m : ℂ))
    exact ((h5.cexp.const_mul _).congr_deriv (by ring)).deriv
  have h6 : exp (I * ((m - 1 : ℝ) : ℂ) * φ) = exp (-(I * φ)) * exp (I * m * φ) := by
    rw [← exp_add]; congr 1; push_cast; ring
  rw [lower, h1, h3, h6]
  push_cast
  linear_combination (ħ * exp (-(I * φ)) * (cos θ / sin θ) * f θ * m * exp (I * m * φ)) * I_sq

/-- The candidate `√(sin θ) e^{iφ/2}` for `l = m = 1/2`, one step down:
`-ħ cos θ (sin θ)^{-1/2} e^{-iφ/2}`. -/
theorem lower_half (ħ : ℝ) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) (φ : ℝ) :
    lower ħ (fun θ φ => (√(Real.sin θ) : ℝ) * exp (I * ((1 / 2 : ℝ) : ℂ) * φ)) θ φ =
      ((-(ħ * Real.cos θ / √(Real.sin θ)) : ℝ) : ℂ) * exp (I * ((-(1 / 2) : ℝ) : ℂ) * φ) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hq := Real.sqrt_pos.mpr hs
  have hq2 : √(Real.sin θ) ^ 2 = Real.sin θ := Real.sq_sqrt hs.le
  rw [lower_separated ħ (1 / 2) φ (Filter.Eventually.of_forall fun t φ => rfl)
    ((Real.hasDerivAt_sin θ).sqrt hs.ne')]
  congr 2
  · have hs' := hs.ne'
    have hq' := hq.ne'
    generalize √(Real.sin θ) = q at *
    rw [← hq2]; field_simp; ring
  · norm_num

/-- **Two steps down do not give zero**, as they must for `l = 1/2`: the result is
`-ħ² (sin θ)^{-3/2} e^{-3iφ/2}`. So `√(sin θ) e^{iφ/2}` is not part of an `l = 1/2` pair. -/
theorem lower_half_twice (ħ : ℝ) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) (φ : ℝ) :
    lower ħ (lower ħ fun θ φ => (√(Real.sin θ) : ℝ) * exp (I * ((1 / 2 : ℝ) : ℂ) * φ)) θ φ =
      ((-(ħ ^ 2 / √(Real.sin θ) ^ 3) : ℝ) : ℂ) * exp (I * ((-(1 / 2) - 1 : ℝ) : ℂ) * φ) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hq := Real.sqrt_pos.mpr hs
  have hq2 : √(Real.sin θ) ^ 2 = Real.sin θ := Real.sq_sqrt hs.le
  have hnear : ∀ᶠ t in nhds θ, ∀ φ : ℝ,
      lower ħ (fun θ φ => (√(Real.sin θ) : ℝ) * exp (I * ((1 / 2 : ℝ) : ℂ) * φ)) t φ =
        ((-(ħ * Real.cos t / √(Real.sin t)) : ℝ) : ℂ) * exp (I * ((-(1 / 2) : ℝ) : ℂ) * φ) := by
    filter_upwards [Ioo_mem_nhds h0 hπ] with t ht φ using lower_half ħ ht.1 ht.2 φ
  have hd : HasDerivAt (fun t => -(ħ * Real.cos t / √(Real.sin t)))
      (-((ħ * -Real.sin θ * √(Real.sin θ) - ħ * Real.cos θ * (Real.cos θ / (2 * √(Real.sin θ)))) /
        √(Real.sin θ) ^ 2)) θ :=
    (((Real.hasDerivAt_cos θ).const_mul ħ).div ((Real.hasDerivAt_sin θ).sqrt hs.ne') hq.ne').neg
  rw [lower_separated ħ (-(1 / 2)) φ hnear hd]
  congr 2
  have hc := Real.sin_sq_add_cos_sq θ
  have hq' := hq.ne'
  generalize √(Real.sin θ) = q at *
  rw [← hq2] at hc ⊢
  generalize Real.cos θ = c at *
  field_simp
  linear_combination (-2 * ħ ^ 2) * hc

/-! ## C. The top states `(x + iy)ˡ` -/

/-- `∂f/∂x`, `∂f/∂y`, `∂f/∂z` of a function of position. -/
noncomputable def dx (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : ℂ := deriv (fun s => f s y z) x
/-- `∂f/∂y` -/
noncomputable def dy (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : ℂ := deriv (fun s => f x s z) y
/-- `∂f/∂z` -/
noncomputable def dz (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : ℂ := deriv (fun s => f x y s) z

/-- `Lx = -iħ (y ∂/∂z - z ∂/∂y)`. -/
noncomputable def Lx (ħ : ℝ) (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : ℂ :=
  -(I * ħ) * (y * dz f x y z - z * dy f x y z)
/-- `Ly = -iħ (z ∂/∂x - x ∂/∂z)`. -/
noncomputable def Ly (ħ : ℝ) (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : ℂ :=
  -(I * ħ) * (z * dx f x y z - x * dz f x y z)
/-- `Lz = -iħ (x ∂/∂y - y ∂/∂x)`. -/
noncomputable def Lz (ħ : ℝ) (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : ℂ :=
  -(I * ħ) * (x * dy f x y z - y * dx f x y z)

/-- `(x + iy)ˡ`. -/
noncomputable def top (l : ℕ) (x y _z : ℝ) : ℂ := ((x : ℂ) + I * y) ^ l

lemma dx_top (l : ℕ) (x y z : ℝ) : dx (top l) x y z = l * ((x : ℂ) + I * y) ^ (l - 1) := by
  have h : HasDerivAt (fun s : ℝ => (s : ℂ) + I * y) 1 x := by
    simpa using (ofRealCLM.hasDerivAt (x := x)).add_const (I * (y : ℂ))
  exact ((h.pow l).congr_deriv (by simp)).deriv

lemma dy_top (l : ℕ) (x y z : ℝ) : dy (top l) x y z = l * ((x : ℂ) + I * y) ^ (l - 1) * I := by
  have h : HasDerivAt (fun s : ℝ => (x : ℂ) + I * s) I y := by
    simpa using ((ofRealCLM.hasDerivAt (x := y)).const_mul I).const_add (x : ℂ)
  exact (h.pow l).deriv

lemma dz_top (l : ℕ) (x y z : ℝ) : dz (top l) x y z = 0 := by simp [dz, top]

/-- **`(x + iy)ˡ` has `Lz = lħ` and is sent to zero by `L₊ = Lx + iLy`.** -/
theorem top_state (ħ : ℝ) (l : ℕ) (x y z : ℝ) :
    Lz ħ (top l) x y z = (l * ħ : ℝ) * top l x y z ∧
      Lx ħ (top l) x y z + I * Ly ħ (top l) x y z = 0 := by
  constructor
  · rw [Lz, dx_top, dy_top, top]
    rcases l with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast
      linear_combination (-(ħ : ℂ) * (k + 1) * ((x : ℂ) + I * y) ^ k * x) * I_sq
  · rw [Lx, Ly, dx_top, dy_top, dz_top]; ring

/-- **One step down from `x + iy`** gives `-2ħ z`. -/
theorem lower_top (ħ : ℝ) (x y z : ℝ) :
    Lx ħ (top 1) x y z - I * Ly ħ (top 1) x y z = -2 * ħ * z := by
  rw [Lx, Ly, dx_top, dy_top, dz_top]
  simp only [Nat.cast_one, Nat.sub_self, pow_zero]
  linear_combination (2 * (ħ : ℂ) * z) * I_sq

/-! ## D. The matrices for `l = 1` -/

section Matrices

open Matrix

/-- `Lx/ħ` for `l = 1` in the basis `Lz = ħ, 0, -ħ`. -/
noncomputable def X : Matrix (Fin 3) (Fin 3) ℂ :=
  ((1 / √2 : ℝ) : ℂ) • !![0, 1, 0; 1, 0, 1; 0, 1, 0]
/-- `Ly/ħ` for `l = 1`. -/
noncomputable def Y : Matrix (Fin 3) (Fin 3) ℂ :=
  ((1 / √2 : ℝ) : ℂ) • !![0, -I, 0; I, 0, -I; 0, I, 0]
/-- `Lz/ħ` for `l = 1`. -/
def Z : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 0; 0, 0, -1]

lemma half : ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = 1 / 2 := by
  rw [← ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; push_cast; ring

/-- **The `l = 1` matrices** obey `[Lx, Ly] = iħ Lz` and its cyclic versions. -/
theorem spinOne_commutators :
    X * Y - Y * X = I • Z ∧ Y * Z - Z * Y = I • X ∧ Z * X - X * Z = I • Y := by
  refine ⟨?_, ?_, ?_⟩
  · rw [X, Y, smul_mul_smul_comm, smul_mul_smul_comm, half]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y, Z] <;> ring_nf
  · ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y, Z] <;> ring_nf <;> simp

/-- `Lx² + Ly² + Lz² = l(l+1)ħ² = 2ħ²`. -/
theorem spinOne_total : X * X + Y * Y + Z * Z = (2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [X, Y, smul_mul_smul_comm, smul_mul_smul_comm, half]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Z] <;> norm_num

/-- The states with `Lx = ħ, 0, -ħ`: `(1, √2, 1)/2`, `(1, 0, -1)/√2`, `(1, -√2, 1)/2`. -/
noncomputable def xState : Fin 3 → Fin 3 → ℝ :=
  ![![1 / 2, √2 / 2, 1 / 2], ![1 / √2, 0, -(1 / √2)], ![1 / 2, -(√2 / 2), 1 / 2]]

/-- They are eigenstates of `Lx`, with values `1, 0, -1`. -/
theorem xState_eigen (k : Fin 3) :
    X *ᵥ (fun i => (xState k i : ℂ)) = ((![1, 0, -1] k : ℝ) : ℂ) • fun i => (xState k i : ℂ) := by
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : √2 ≠ (0 : ℝ))
  ext i
  fin_cases k <;> fin_cases i <;>
    simp [X, xState, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> field_simp <;>
      first | linear_combination h2 | linear_combination -h2

/-- **`Lz = 0` never gives `Lx = 0`**, although the mean of `Lx` is zero. -/
theorem no_zero_x : (∑ i, xState 1 i * ![0, 1, 0] i) ^ 2 = 0 := by
  simp [xState, Fin.sum_univ_three]

/-- **From `Lz = ħ`** the results `Lx = ħ, 0, -ħ` have probabilities `1/4, 1/2, 1/4`. -/
theorem spinOne_probabilities :
    (∑ i, xState 0 i * ![1, 0, 0] i) ^ 2 = 1 / 4 ∧ (∑ i, xState 1 i * ![1, 0, 0] i) ^ 2 = 1 / 2 ∧
      (∑ i, xState 2 i * ![1, 0, 0] i) ^ 2 = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [xState, Fin.sum_univ_three] <;> norm_num

/-- **A mean value.** For real amplitudes `(a, b, 0)` on `Lz = ħ, 0, -ħ`, `⟨Lx⟩ = √2 ab ħ`. For
`a = 0.8`, `b = 0.6` it is `0.48 √2 ħ ≈ 0.679 ħ`. -/
theorem mean_x (a b : ℝ) :
    star (![(a : ℂ), (b : ℂ), 0]) ⬝ᵥ (X *ᵥ ![(a : ℂ), (b : ℂ), 0]) = ((√2 * a * b : ℝ) : ℂ) := by
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : √2 ≠ (0 : ℝ))
  simp [X, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  field_simp
  linear_combination (-(a : ℂ) * b) * h2

/-- `0.678 < 0.48 √2 < 0.680`. -/
theorem mean_x_value : 0.678 < √2 * 0.8 * 0.6 ∧ √2 * 0.8 * 0.6 < 0.680 := by
  have h : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √(2 : ℝ) := by positivity
  constructor <;> nlinarith

end Matrices

/-! ## E. The first spherical harmonics -/

/-- The four functions `Y₀₀, Y₁₀, Y₁₁, Y₁₋₁` as `Nₖ Θₖ(θ) e^{imₖφ}`: the constants. -/
noncomputable def N : Fin 4 → ℝ :=
  ![√(1 / (4 * Real.pi)), √(3 / (4 * Real.pi)), -√(3 / (8 * Real.pi)), √(3 / (8 * Real.pi))]
/-- The dependence on `θ`. -/
noncomputable def Θ : Fin 4 → ℝ → ℝ := ![fun _ => 1, Real.cos, Real.sin, Real.sin]
/-- The number `m`. -/
def μ : Fin 4 → ℤ := ![0, 0, 1, -1]

/-- `Y₀₀, Y₁₀, Y₁₁, Y₁₋₁`. -/
noncomputable def harmonic (k : Fin 4) (θ φ : ℝ) : ℂ := (N k * Θ k θ : ℝ) * exp (μ k * φ * I)

/-- `∫₀^{2π} e^{i(m'-m)φ} dφ = 2π δ`. -/
lemma integral_phase (m m' : ℤ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), conj (exp (m * φ * I)) * exp (m' * φ * I) =
      if m = m' then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  have e : ∀ φ : ℝ, conj (exp (m * φ * I)) * exp (m' * φ * I) =
      exp (((m' - m : ℤ) : ℂ) * I * φ) := fun φ => by
    rw [← exp_conj, ← exp_add]; congr 1
    simp only [map_mul, conj_I, conj_ofReal, map_intCast]; push_cast; ring
  simp_rw [e]
  split_ifs with h
  · subst h; simp
  · have hne : ((m' - m : ℤ) : ℂ) * I ≠ 0 :=
      mul_ne_zero (by exact_mod_cast sub_ne_zero.mpr (Ne.symm h)) I_ne_zero
    rw [integral_exp_mul_complex hne]
    rw [show (((m' - m : ℤ) : ℂ) * I * ((2 * Real.pi : ℝ) : ℂ)) = (m' - m : ℤ) * (2 * Real.pi * I) by
      push_cast; ring, exp_int_mul_two_pi_mul_I]
    simp

lemma integral_theta (g G : ℝ → ℝ) (hG : ∀ θ, HasDerivAt G (g θ) θ) (hg : Continuous g) :
    ∫ θ in (0 : ℝ)..Real.pi, g θ = G Real.pi - G 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hG θ) (hg.intervalIntegrable _ _)

/-- The integrals over `θ` that are needed when `m = m'`. -/
lemma integral_theta_values :
    (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ = 2) ∧
    (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.sin θ = 0) ∧
    (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.cos θ * Real.sin θ = 2 / 3) ∧
    (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * Real.sin θ * Real.sin θ = 4 / 3) := by
  have dc := Real.hasDerivAt_cos
  have ds := Real.hasDerivAt_sin
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [integral_theta _ (fun θ => -Real.cos θ) (fun θ => (dc θ).neg.congr_deriv (by ring))
      (by fun_prop)]; simp; norm_num
  · rw [integral_theta _ (fun θ => Real.sin θ ^ 2 / 2)
      (fun θ => (((ds θ).pow 2).div_const 2).congr_deriv (by simp; ring)) (by fun_prop)]; simp
  · rw [integral_theta _ (fun θ => -Real.cos θ ^ 3 / 3)
      (fun θ => ((((dc θ).pow 3).neg).div_const 3).congr_deriv (by simp; ring)) (by fun_prop)]
    simp; norm_num
  · rw [integral_theta _ (fun θ => -Real.cos θ + Real.cos θ ^ 3 / 3)
      (fun θ => (((dc θ).neg).add (((dc θ).pow 3).div_const 3)).congr_deriv (by
        have := Real.sin_sq_add_cos_sq θ
        simp; linear_combination (-Real.sin θ) * this)) (by fun_prop)]
    simp; norm_num

/-- **Orthonormality on the sphere**: `∫₀^π ∫₀^{2π} Yₐ* Y_b sin θ dφ dθ = δ`. -/
theorem harmonics_orthonormal (a b : Fin 4) :
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      conj (harmonic a θ φ) * harmonic b θ φ * Real.sin θ = if a = b then 1 else 0 := by
  have hπ := Real.pi_pos
  have e : ∀ θ : ℝ, ∫ φ in (0 : ℝ)..(2 * Real.pi), conj (harmonic a θ φ) * harmonic b θ φ *
      Real.sin θ = ((N a * N b * (Θ a θ * Θ b θ * Real.sin θ) : ℝ) : ℂ) *
        if μ a = μ b then ((2 * Real.pi : ℝ) : ℂ) else 0 := fun θ => by
    rw [← integral_phase, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    simp only [harmonic, map_mul, conj_ofReal]; push_cast; ring
  simp_rw [e]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul]
  obtain ⟨h1, h2, h3, h4⟩ := integral_theta_values
  have n1 : √(1 / (4 * Real.pi)) * √(1 / (4 * Real.pi)) = 1 / (4 * Real.pi) :=
    Real.mul_self_sqrt (by positivity)
  have n2 : √(3 / (4 * Real.pi)) * √(3 / (4 * Real.pi)) = 3 / (4 * Real.pi) :=
    Real.mul_self_sqrt (by positivity)
  have n3 : √(3 / (8 * Real.pi)) * √(3 / (8 * Real.pi)) = 3 / (8 * Real.pi) :=
    Real.mul_self_sqrt (by positivity)
  have hreal : ∀ r s : ℝ, r = s → (r : ℂ) = (s : ℂ) := fun r s h => by rw [h]
  have done : ∀ (p t : ℝ), p * t * (2 * Real.pi) = 1 →
      ((p * t : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = 1 := fun p t h => by exact_mod_cast h
  fin_cases a <;> fin_cases b <;> simp only [N, Θ, μ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, mul_one]
  · rw [h1, n1]
    simp only [ite_true]; apply done; field_simp; ring
  · rw [h2]; simp
  · simp
  · simp
  · rw [h2]; simp
  · rw [h3, n2]
    simp only [ite_true]; apply done; field_simp; norm_num
  · simp
  · simp
  · simp
  · simp
  · rw [h4, neg_mul_neg, n3]
    simp only [ite_true]; apply done; field_simp; norm_num
  · simp
  · simp
  · simp
  · simp
  · rw [h4, n3]
    simp only [ite_true]; apply done; field_simp; norm_num

/-- **The angular factor of a dipole along `z`**: `∫∫ Y₀₀* cos θ Y₁₀ sin θ dφ dθ = 1/√3`. -/
theorem harmonics_dipole :
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      conj (harmonic 0 θ φ) * Real.cos θ * harmonic 1 θ φ * Real.sin θ = ((1 / √3 : ℝ) : ℂ) := by
  have hπ := Real.pi_pos
  have e : ∀ θ φ : ℝ, conj (harmonic 0 θ φ) * Real.cos θ * harmonic 1 θ φ * Real.sin θ =
      ((√(1 / (4 * Real.pi)) * √(3 / (4 * Real.pi)) *
        (Real.cos θ * Real.cos θ * Real.sin θ) : ℝ) : ℂ) := fun θ φ => by
    simp only [harmonic, N, Θ, μ, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, conj_ofReal]
    simp; ring
  simp_rw [e]
  simp only [intervalIntegral.integral_const, sub_zero, real_smul, ← ofReal_mul]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_theta_values.2.2.1]
  congr 1
  have h1 : √(1 / (4 * Real.pi)) * √(3 / (4 * Real.pi)) = √3 / (4 * Real.pi) := by
    rw [← Real.sqrt_mul (by positivity), show 1 / (4 * Real.pi) * (3 / (4 * Real.pi)) =
      3 / (4 * Real.pi) ^ 2 by ring, Real.sqrt_div (by norm_num), Real.sqrt_sq (by positivity)]
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h4 : √3 ≠ (0 : ℝ) := by positivity
  rw [h1]; field_simp; rw [h3]; norm_num

/-- **Sum rule**: `|Y₀₀|² = 1/4π` and `|Y₁₀|² + |Y₁₁|² + |Y₁₋₁|² = 3/4π` in every direction. -/
theorem harmonics_sum_rule (θ φ : ℝ) :
    ‖harmonic 0 θ φ‖ ^ 2 = 1 / (4 * Real.pi) ∧
      ‖harmonic 1 θ φ‖ ^ 2 + ‖harmonic 2 θ φ‖ ^ 2 + ‖harmonic 3 θ φ‖ ^ 2 = 3 / (4 * Real.pi) := by
  have hπ := Real.pi_pos
  have h : ∀ k, ‖harmonic k θ φ‖ ^ 2 = N k ^ 2 * Θ k θ ^ 2 := fun k => by
    rw [harmonic, norm_mul, show (μ k * φ * I : ℂ) = ((μ k * φ : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  have n1 : √(1 / (4 * Real.pi)) ^ 2 = 1 / (4 * Real.pi) := Real.sq_sqrt (by positivity)
  have n2 : √(3 / (4 * Real.pi)) ^ 2 = 3 / (4 * Real.pi) := Real.sq_sqrt (by positivity)
  have n3 : √(3 / (8 * Real.pi)) ^ 2 = 3 / (8 * Real.pi) := Real.sq_sqrt (by positivity)
  constructor
  · rw [h]; simp only [N, Θ, Matrix.cons_val_zero]; rw [n1]; ring
  · rw [h, h, h]
    rw [show N 1 = √(3 / (4 * Real.pi)) from rfl, show N 2 = -√(3 / (8 * Real.pi)) from rfl,
      show N 3 = √(3 / (8 * Real.pi)) from rfl, show Θ 1 = Real.cos from rfl,
      show Θ 2 = Real.sin from rfl, show Θ 3 = Real.sin from rfl, neg_sq, n2, n3]
    have := Real.sin_sq_add_cos_sq θ
    field_simp
    linear_combination (8 : ℝ) * this

end PhyslibQuantumMechanics.Orbital
