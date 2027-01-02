/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.Ramsey

/-!
# Field tolerance of an internal-state Bell test

Take a Zeeman doublet with opposite linear shifts, or two hyperfine clock
levels whose differential shift about zero field is quadratic. These are
effective spectra in angular frequencies. No atomic species or value of
the magnetic moment is assumed. The field offset and oscillator error
are constant during each free interval. The final pulses are resonant.

For a fixed pair of offsets, `record_score` is exact and the leading loss
at the design angles is quadratic in the total phase error. A uniform bound
on the dark-time detunings gives `robust`. The two readouts may differ.
-/

namespace PhyslibQuantumMechanics.Ramsey

open AtomicBell

noncomputable section

/-- Frequency difference ω₀ − ω₁ of the two labelled internal levels.
The factors of one half belong to each Zeeman energy. -/
inductive Encoding where
  | zeeman (γ : ℝ)
  | hyperfine (gap κ : ℝ)

/-- Angular frequency of an individual level in the effective spectrum. -/
def level (c : Encoding) (B : ℝ) (r : Fin 2) : ℝ :=
  match c with
  | .zeeman γ => if r = 0 then γ * B / 2 else -(γ * B / 2)
  | .hyperfine gap κ => if r = 0 then gap + κ * B ^ 2 else 0

/-- Signed detuning from the microwave oscillator, with its value at
the design field subtracted. d is the oscillator frequency error. -/
def detuning (c : Encoding) (B b d : ℝ) : ℝ :=
  (level c (B + b) 0 - level c (B + b) 1) - ((level c B 0 - level c B 1) + d)

theorem zeeman_detuning (γ B b d : ℝ) :
    detuning (.zeeman γ) B b d = γ * b - d := by
  norm_num [detuning, level]; ring

theorem hyperfine_detuning (gap κ B b d : ℝ) :
    detuning (.hyperfine gap κ) B b d = κ * (2 * B * b + b ^ 2) - d := by
  norm_num [detuning, level]; ring

/-- Linear response at a Zeeman transition. -/
theorem zeeman_bound (γ B b d T : ℝ) :
    |detuning (.zeeman γ) B b d * T| ≤ (|γ| * |b| + |d|) * |T| := by
  rw [abs_mul, zeeman_detuning, ← abs_mul γ b]
  exact mul_le_mul_of_nonneg_right (abs_sub (γ * b) d) (abs_nonneg _)

/-- At zero bias a clock transition only responds quadratically to field error. -/
theorem clock_bound (gap κ b d T : ℝ) :
    |detuning (.hyperfine gap κ) 0 b d * T| ≤ (|κ| * b ^ 2 + |d|) * |T| := by
  rw [abs_mul, hyperfine_detuning, mul_zero, zero_mul, zero_add]
  have h := abs_sub (κ * b ^ 2) d
  rw [abs_mul, abs_of_nonneg (sq_nonneg b)] at h
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

/-- Actual phase α + ε with analysers set at the design phase α. -/
def fringe (α ε : ℝ) (x y : Bool) : ℝ :=
  -Real.cos ((if x then α + Real.pi / 2 else α) +
    (if y then 5 * Real.pi / 4 else 3 * Real.pi / 4) - (α + ε))

/-- Record every atom with the two local discrimination channels. -/
def record (A B : Readout) (α ε : ℝ) : Fine.Table :=
  recorded A B (fringe α ε)

theorem record_law (A B : Readout) (α ε : ℝ) :
    Fine.Valid (record A B α ε) ∧ Fine.NoSignalling (record A B α ε) := by
  refine ⟨recorded_valid A B ?_, recorded_noSignalling _ _ _⟩
  intro x y
  rw [fringe, abs_neg]
  exact Real.abs_cos_le_one _

/-- The recorded table is obtained from the Ramsey probabilities by
two independent local readouts, conditional on the true outcomes. -/
theorem record_eq (A B : Readout) (α ε : ℝ) (x y a b : Bool) :
    record A B α ε x y a b =
      observed A B (prob (if x then α + Real.pi / 2 else α)
        (if y then 5 * Real.pi / 4 else 3 * Real.pi / 4) (α + ε))
        (if a then 1 else 0) (if b then 1 else 0) := by
  rw [pop]
  rfl

/-- The dark-time phase error multiplies the ideal contrast by cos ε.
The readout biases also produce a constant contribution to the score. -/
theorem record_score (A B : Readout) (α ε : ℝ) :
    Fine.score (record A B α ε) false false =
      2 * A.offset * B.offset + 2 * Real.sqrt 2 * A.gain * B.gain * Real.cos ε := by
  rw [record, AtomicBell.score]
  have h₁ : α + 3 * Real.pi / 4 - (α + ε) = (Real.pi - Real.pi / 4) - ε := by ring
  have h₂ : α + 5 * Real.pi / 4 - (α + ε) = (Real.pi / 4 + Real.pi) - ε := by ring
  have h₃ : α + Real.pi / 2 + 3 * Real.pi / 4 - (α + ε) =
      (Real.pi / 4 + Real.pi) - ε := by ring
  have h₄ : α + Real.pi / 2 + 5 * Real.pi / 4 - (α + ε) =
      (2 * Real.pi - Real.pi / 4) - ε := by ring
  simp only [fringe, Bool.false_eq_true, ↓reduceIte, h₁, h₂, h₃, h₄]
  simp [Real.cos_sub, Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi]
  ring

/-- The two integrated detuning errors may have either sign. -/
theorem robust (A B : Readout) (hA : 0 ≤ A.gain) (hB : 0 ≤ B.gain)
    (α δ₁ δ₂ T₁ T₂ e₁ e₂ : ℝ) (h₁ : |δ₁ * T₁| ≤ e₁) (h₂ : |δ₂ * T₂| ≤ e₂) :
    2 * A.offset * B.offset + 2 * Real.sqrt 2 * A.gain * B.gain *
        (1 - (e₁ + e₂) ^ 2 / 2) ≤
      Fine.score (record A B α (δ₁ * T₁ + δ₂ * T₂)) false false := by
  rw [record_score]
  have h := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  have sq : (δ₁ * T₁ + δ₂ * T₂) ^ 2 ≤ (e₁ + e₂) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (le_trans (by linarith) (Real.one_sub_sq_div_two_le_cos
      (x := δ₁ * T₁ + δ₂ * T₂))) (by positivity))

/-- Two 0.1-radian tolerances still give a violation after shelving
errors, leakage and loss at both sites. -/
theorem example_violation (α δ₁ δ₂ T₁ T₂ : ℝ)
    (h₁ : |δ₁ * T₁| ≤ 1 / 10) (h₂ : |δ₂ * T₂| ≤ 1 / 10) :
    2 < Fine.score (record retained retained α (δ₁ * T₁ + δ₂ * T₂)) false false := by
  have h : 0 ≤ retained.gain := by
    norm_num [Readout.gain, retained, calibrated, Readout.impaired]
  refine lt_of_lt_of_le ?_ (robust _ _ h h α _ _ _ _ _ _ h₁ h₂)
  have hs : (7 : ℝ) / 5 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  norm_num [Readout.offset, Readout.gain, retained, calibrated, Readout.impaired]
  linarith

end
end PhyslibQuantumMechanics.Ramsey
