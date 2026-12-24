/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The one-dimensional infinite square well

## Overview

A particle of mass `m` confined to `[0, L]`. Inside the well the time-independent Schrödinger
equation is `-(ħ²/2m) ψ'' = E ψ`, and the walls impose `ψ(0) = ψ(L) = 0`.

## Key results

* `eigenfunction_tise`, `eigenfunction_zero`, `eigenfunction_L` :
  `ψₙ(x) = √(2/L) sin(nπx/L)` solves the equation with `Eₙ = ħ²n²π²/(2mL²)` and vanishes at
  both walls.
* `integral_eigenfunction_mul` : `∫₀ᴸ ψₙ ψₘ = δₙₘ` for `n, m ≥ 1` (orthonormality).
* `quantisation` : **these are all the energies.** Any solution that is `C¹` on `[0, L]`, `C²`
  inside, vanishes at both walls and is not identically zero has `E = Eₙ` for some `n ≥ 1`, and is
  a multiple of `sin(nπx/L)`. In particular there are no bound states with `E ≤ 0`.

## Hypotheses

The quantisation theorem is the ODE statement: `ψ` and `ψ'` are continuous on the closed well,
`ψ` is twice differentiable on the open well, and the equation holds there. Nothing is assumed
about the form of the solution. `ħ ≠ 0`, `m > 0`, `L > 0`.
-/

namespace PhyslibQuantumMechanics.InfiniteSquareWell

open Real Set intervalIntegral

/-! ## A. The eigenfunctions -/

/-- The wave number `kₙ = nπ/L`. -/
noncomputable def wavenumber (L : ℝ) (n : ℕ) : ℝ := n * π / L

/-- The energy `Eₙ = ħ² kₙ² / (2m) = ħ² n² π² / (2 m L²)`. -/
noncomputable def energy (ħ m L : ℝ) (n : ℕ) : ℝ := ħ ^ 2 * wavenumber L n ^ 2 / (2 * m)

/-- The normalised eigenfunction `ψₙ(x) = √(2/L) sin(nπx/L)`. -/
noncomputable def eigenfunction (L : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  √(2 / L) * sin (wavenumber L n * x)

variable {ħ m L : ℝ}

@[simp] lemma eigenfunction_zero (n : ℕ) : eigenfunction L n 0 = 0 := by
  simp [eigenfunction]

lemma eigenfunction_L (hL : L ≠ 0) (n : ℕ) : eigenfunction L n L = 0 := by
  simp [eigenfunction, wavenumber, div_mul_cancel₀ _ hL, sin_nat_mul_pi]

lemma hasDerivAt_eigenfunction (n : ℕ) (x : ℝ) :
    HasDerivAt (eigenfunction L n)
      (√(2 / L) * (wavenumber L n * cos (wavenumber L n * x))) x := by
  have h1 : HasDerivAt (fun y => wavenumber L n * y) (wavenumber L n) x := by
    simpa using (hasDerivAt_id x).const_mul (wavenumber L n)
  exact (h1.sin.const_mul √(2 / L)).congr_deriv (by ring)

lemma hasDerivAt_eigenfunction_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x => √(2 / L) * (wavenumber L n * cos (wavenumber L n * x)))
      (-(wavenumber L n ^ 2) * eigenfunction L n x) x := by
  have h1 : HasDerivAt (fun y => wavenumber L n * y) (wavenumber L n) x := by
    simpa using (hasDerivAt_id x).const_mul (wavenumber L n)
  exact ((h1.cos.const_mul (wavenumber L n)).const_mul √(2 / L)).congr_deriv
    (by simp only [eigenfunction]; ring)

/-- `ψₙ` solves the time-independent Schrödinger equation with energy `Eₙ`. -/
theorem eigenfunction_tise (hm : m ≠ 0) (n : ℕ) (x : ℝ) :
    -(ħ ^ 2 / (2 * m)) * (-(wavenumber L n ^ 2) * eigenfunction L n x) =
      energy ħ m L n * eigenfunction L n x := by
  unfold energy; field_simp

/-! ## B. Orthonormality -/

lemma integral_cos_int_mul (hL : 0 < L) (k : ℤ) :
    ∫ x in (0 : ℝ)..L, cos (k * π / L * x) = if k = 0 then L else 0 := by
  split_ifs with hk
  · simp [hk]
  · have hc : (k : ℝ) * π / L ≠ 0 := by
      have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      positivity
    rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hc, integral_cos]
    simp [div_mul_cancel₀ _ hL.ne', sin_int_mul_pi]

/-- **Orthonormality** of the square-well eigenfunctions: `∫₀ᴸ ψₙ ψₘ = δₙₘ` for `n, m ≥ 1`. -/
theorem integral_eigenfunction_mul (hL : 0 < L) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..L, eigenfunction L n x * eigenfunction L k x = if n = k then 1 else 0 := by
  have hpt : ∀ x, eigenfunction L n x * eigenfunction L k x =
      (1 / L) * (cos (((n : ℤ) - k : ℤ) * π / L * x) - cos (((n : ℤ) + k : ℤ) * π / L * x)) := by
    intro x
    have h2 : √(2 / L) * √(2 / L) = 2 / L := mul_self_sqrt (by positivity)
    simp only [eigenfunction, wavenumber, Int.cast_sub, Int.cast_add, Int.cast_natCast]
    have e₁ : ((n : ℝ) - k) * π / L * x = n * π / L * x - k * π / L * x := by ring
    have e₂ : ((n : ℝ) + k) * π / L * x = n * π / L * x + k * π / L * x := by ring
    rw [e₁, e₂, cos_sub, cos_add]
    calc √(2 / L) * sin (n * π / L * x) * (√(2 / L) * sin (k * π / L * x))
        = (√(2 / L) * √(2 / L)) * (sin (n * π / L * x) * sin (k * π / L * x)) := by ring
      _ = _ := by rw [h2]; ring
  simp_rw [hpt]
  have ci : ∀ j : ℤ, IntervalIntegrable (fun x => cos (j * π / L * x)) MeasureTheory.volume 0 L :=
    fun j => (continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (ci _) (ci _),
    integral_cos_int_mul hL, integral_cos_int_mul hL]
  have hnk : ((n : ℤ) + k) ≠ 0 := by omega
  by_cases h : n = k
  · subst h
    have hn0 : n ≠ 0 := by omega
    simp [hn0, hL.ne']
  · have : ((n : ℤ) - k) ≠ 0 := by omega
    simp [h, this, hnk]

/-! ## C. Quantisation: these are all the energies -/

/-- A function continuous on `[a, b]` with zero derivative inside is constant on `[a, b]`. -/
lemma eqOn_const_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) : ∀ x ∈ Icc a b, f x = f a := by
  have hd' : ∀ x ∈ interior (Icc a b), HasDerivWithinAt f 0 (interior (Icc a b)) x := by
    rw [interior_Icc]; exact fun x hx => (hd x hx).hasDerivWithinAt
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hf hd'
    (fun _ _ => le_rfl)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hf hd'
    (fun _ _ => le_rfl)
  intro x hx
  have hax : a ≤ x := hx.1
  have ha : a ∈ Icc a b := ⟨le_rfl, hax.trans hx.2⟩
  exact le_antisymm (hanti ha hx hax) (hmono ha hx hax)

/-- If `f` vanishes on a neighbourhood-free interval but has derivative `d` at an interior point,
then `d = 0`. -/
lemma deriv_eq_zero_of_eqOn {f : ℝ → ℝ} {a b x d : ℝ} (hx : x ∈ Ioo a b)
    (hz : ∀ y ∈ Ioo a b, f y = 0) (hd : HasDerivAt f d x) : d = 0 := by
  have hev : f =ᶠ[nhds x] fun _ => 0 :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) hz
  exact hd.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev)

/-- **Quantisation in the infinite square well.** Let `ψ` be continuous with continuous derivative
`ψ'` on `[0, L]`, twice differentiable inside, solving `-(ħ²/2m) ψ'' = E ψ` inside and vanishing at
both walls. If `ψ` is not identically zero, then `E = Eₙ` for some `n ≥ 1` and `ψ` is a multiple of
`sin(nπx/L)` on the well. -/
theorem quantisation (hħ : ħ ≠ 0) (hm : 0 < m) (hL : 0 < L) {E : ℝ} {ψ ψ' ψ'' : ℝ → ℝ}
    (cψ : ContinuousOn ψ (Icc 0 L)) (cψ' : ContinuousOn ψ' (Icc 0 L))
    (dψ : ∀ x ∈ Ioo 0 L, HasDerivAt ψ (ψ' x) x) (dψ' : ∀ x ∈ Ioo 0 L, HasDerivAt ψ' (ψ'' x) x)
    (tise : ∀ x ∈ Ioo 0 L, -(ħ ^ 2 / (2 * m)) * ψ'' x = E * ψ x)
    (h0 : ψ 0 = 0) (hL0 : ψ L = 0) (hne : ∃ x ∈ Icc 0 L, ψ x ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧ E = energy ħ m L n ∧
      ∃ A : ℝ, A ≠ 0 ∧ ∀ x ∈ Icc 0 L, ψ x = A * sin (wavenumber L n * x) := by
  set lam := 2 * m * E / ħ ^ 2 with hlam
  have hħ2 : 0 < ħ ^ 2 := by positivity
  have ode : ∀ x ∈ Ioo 0 L, ψ'' x = -lam * ψ x := by
    intro x hx
    have := tise x hx
    rw [hlam]; field_simp at this ⊢; linarith
  -- continuity of `ψ` and `ψ'` on the closed well, derivatives inside
  rcases le_or_gt lam 0 with hlam0 | hlam0
  · -- `E ≤ 0`: no nonzero solution.
    exfalso
    obtain ⟨x₀, hx₀, hψx₀⟩ := hne
    set f : ℝ → ℝ := fun x => ψ x * ψ' x
    have df : ∀ x ∈ Ioo 0 L, HasDerivAt f (ψ' x * ψ' x + ψ x * ψ'' x) x := fun x hx =>
      (dψ x hx).mul (dψ' x hx)
    have cf : ContinuousOn f (Icc 0 L) := cψ.mul cψ'
    have df' : ∀ x ∈ interior (Icc 0 L), HasDerivWithinAt f (ψ' x * ψ' x + ψ x * ψ'' x)
        (interior (Icc 0 L)) x := by
      rw [interior_Icc]; exact fun x hx => (df x hx).hasDerivWithinAt
    have nonneg : ∀ x ∈ interior (Icc 0 L), 0 ≤ ψ' x * ψ' x + ψ x * ψ'' x := by
      rw [interior_Icc]; intro x hx
      rw [ode x hx]; nlinarith [mul_self_nonneg (ψ' x), mul_self_nonneg (ψ x)]
    have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 L) cf df' nonneg
    have hL' : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
    have h0' : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
    have fz : ∀ y ∈ Ioo 0 L, f y = 0 := by
      intro y hy
      have hy' : y ∈ Icc 0 L := Ioo_subset_Icc_self hy
      have a := mono h0' hy' hy.1.le
      have b := mono hy' hL' hy.2.le
      simp only [f, h0, hL0, zero_mul] at a b
      linarith
    -- so `ψ'² - lam ψ² = 0` inside, hence `ψ' = 0` inside
    have dz : ∀ y ∈ Ioo 0 L, HasDerivAt ψ 0 y := by
      intro y hy
      have h := deriv_eq_zero_of_eqOn hy fz (df y hy)
      rw [ode y hy] at h
      have : ψ' y = 0 := by nlinarith [mul_self_nonneg (ψ' y), mul_self_nonneg (ψ y)]
      simpa [this] using dψ y hy
    have := eqOn_const_of_hasDerivAt_zero cψ dz x₀ hx₀
    exact hψx₀ (this.trans h0)
  · -- `E > 0`: write `lam = k²`.
    set k := √lam with hk
    have hk0 : 0 < k := sqrt_pos.mpr hlam0
    have hkk : k * k = lam := mul_self_sqrt hlam0.le
    set A := ψ' 0 / k with hA
    set u : ℝ → ℝ := fun x => ψ x - A * sin (k * x)
    set u' : ℝ → ℝ := fun x => ψ' x - A * (k * cos (k * x))
    have dk : ∀ x, HasDerivAt (fun y => k * y) k x := fun x => by
      simpa using (hasDerivAt_id x).const_mul k
    have dsin : ∀ x, HasDerivAt (fun x => A * sin (k * x)) (A * (k * cos (k * x))) x := by
      intro x
      exact ((dk x).sin.const_mul A).congr_deriv (by ring)
    have dcos : ∀ x, HasDerivAt (fun x => A * (k * cos (k * x))) (-(k * k) * (A * sin (k * x))) x := by
      intro x
      exact (((dk x).cos.const_mul k).const_mul A).congr_deriv (by ring)
    have du : ∀ x ∈ Ioo 0 L, HasDerivAt u (u' x) x := fun x hx => (dψ x hx).sub (dsin x)
    have du' : ∀ x ∈ Ioo 0 L, HasDerivAt u' (-(k * k) * u x) x := by
      intro x hx
      convert (dψ' x hx).sub (dcos x) using 1
      simp only [u]; rw [ode x hx, ← hkk]; ring
    set F : ℝ → ℝ := fun x => u' x * u' x + k * k * (u x * u x)
    have cu : ContinuousOn u (Icc 0 L) :=
      cψ.sub (continuous_const.mul (continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn
    have cu' : ContinuousOn u' (Icc 0 L) :=
      cψ'.sub (continuous_const.mul (continuous_const.mul
        (continuous_cos.comp (continuous_const.mul continuous_id)))).continuousOn
    have cF : ContinuousOn F (Icc 0 L) := (cu'.mul cu').add (continuousOn_const.mul (cu.mul cu))
    have dF : ∀ x ∈ Ioo 0 L, HasDerivAt F 0 x := by
      intro x hx
      convert ((du' x hx).mul (du' x hx)).add (((du x hx).mul (du x hx)).const_mul (k * k))
        using 1
      ring
    have F0 : F 0 = 0 := by simp [F, u, u', h0, hA, hk0.ne']
    have Fz := eqOn_const_of_hasDerivAt_zero cF dF
    have uz : ∀ x ∈ Icc 0 L, u x = 0 := by
      intro x hx
      have h := Fz x hx
      rw [F0] at h
      have hk2 : 0 < k * k := mul_pos hk0 hk0
      have : u x * u x = 0 := by
        nlinarith [mul_self_nonneg (u' x), mul_self_nonneg (u x), mul_nonneg hk2.le
          (mul_self_nonneg (u x))]
      exact mul_self_eq_zero.mp this
    have hψ : ∀ x ∈ Icc 0 L, ψ x = A * sin (k * x) := by
      intro x hx; have := uz x hx; simp only [u] at this; linarith
    have hA0 : A ≠ 0 := by
      rintro hA0
      obtain ⟨x₀, hx₀, hψx₀⟩ := hne
      exact hψx₀ (by rw [hψ x₀ hx₀, hA0, zero_mul])
    have hsin : sin (k * L) = 0 := by
      have := hψ L ⟨hL.le, le_rfl⟩
      rw [hL0] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hA0
    obtain ⟨j, hj⟩ := sin_eq_zero_iff.mp hsin
    have hjpos : 0 < j := by
      have : 0 < (j : ℝ) * π := by rw [hj]; positivity
      have : (0 : ℝ) < j := pos_of_mul_pos_left this pi_pos.le
      exact_mod_cast this
    refine ⟨j.toNat, by omega, ?_, A, hA0, ?_⟩
    · have hkn : k = wavenumber L j.toNat := by
        rw [wavenumber, show ((j.toNat : ℕ) : ℝ) = (j : ℝ) by exact_mod_cast Int.toNat_of_nonneg hjpos.le,
          hj]
        field_simp
      rw [energy, ← hkn, sq k, hkk, hlam]
      field_simp
    · have hkn : k = wavenumber L j.toNat := by
        rw [wavenumber, show ((j.toNat : ℕ) : ℝ) = (j : ℝ) by exact_mod_cast Int.toNat_of_nonneg hjpos.le,
          hj]
        field_simp
      intro x hx; rw [← hkn]; exact hψ x hx

end PhyslibQuantumMechanics.InfiniteSquareWell
