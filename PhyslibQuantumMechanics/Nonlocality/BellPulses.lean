/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.BraggPulse
import PhyslibQuantumMechanics.Nonlocality.CHSH

/-!
# A Bell test with momentum-entangled atoms and Bragg pulses

## Overview

A pair of atoms is in a superposition of two back-to-back momentum pairs,
`(|0⟩|0⟩ + e^{iα}|1⟩|1⟩)/√2`, where `|0⟩, |1⟩` are, on each side, the two momentum states coupled
by that side's Bragg pulse. Each side applies a resonant `π/2` pulse with its own laser phase and
detects which momentum state the atom is in (`+1` for `|0⟩`, `-1` for `|1⟩`).

## Key results

* `corr_splitter`, `corr_pulses` : the correlation is `E(φ_A, φ_B) = -cos(φ_A + φ_B - α)`, from the
  state and the pulse matrices solved in `PhyslibQuantumMechanics.Dynamics.BraggPulse`.
* `chsh_pulses` : with suitable laser phases the CHSH value is `2√2`, Tsirelson's bound.
* `abs_bellS_cos_le`, `exists_violation_iff` : a fringe `-V cos(φ_A + φ_B - α)` gives
  `|S| ≤ 2√2 V`, attained; it violates CHSH for some settings iff `V > 1/√2`.
* **Loss, every trial kept.** Each atom is detected with probability `η_A` or `η_B`,
  independently; a missing atom is given the fixed value `c`. Then
  `E = η_A η_B E₀ + c² (1 - η_A)(1 - η_B)` when the single-side averages vanish
  (`trialCorr_eq`, `trialCorr_splitter`). With equal efficiencies `η`:
  * `c = ±1` : violation iff `η > 2/(1 + √2 V)`, i.e. `η > 2(√2 - 1) ≈ 0.828` at `V = 1`
    (`exists_violation_one_iff`, `threshold_one`);
  * `c = 0` : violation iff `V η² > 1/√2`, i.e. `η > 2^{-1/4} ≈ 0.841` at `V = 1`
    (`exists_violation_zero_iff`).
* **Loss, only coincidences kept.** `coincCorr_eq` : dividing by the number of coincidences removes
  the efficiencies altogether.
* `abs_chsh_intensity_le_two` : the local bound `2` for such normalised correlations (also for
  atom-number products), **under the assumption** that each side's total detected number does not
  depend on that side's setting for any value of the hidden variable (fair sampling).

## Hypotheses

One pair per trial, the two atoms do not interact, each pulse is the ideal two-level one, loss is
independent for each atom and does not depend on the outcome or the setting. For kept trials the
local bound is `CHSH.abs_chsh_correlations_le_two` (outcomes in `[-1, 1]`), with no fair-sampling
assumption. For normalised coincidences the fair-sampling hypothesis is needed.
-/

namespace PhyslibQuantumMechanics.Bell

open Complex Matrix PhyslibQuantumMechanics.Bragg
open scoped Kronecker

/-! ## A. The state, the pulses and the correlation -/

/-- Two atoms, each in one of two momentum states. -/
abbrev PairState := Fin 2 × Fin 2 → ℂ

/-- The momentum-entangled pair `(|0⟩|0⟩ + e^{iα}|1⟩|1⟩)/√2`. -/
noncomputable def momentumPair (α : ℝ) : PairState := fun ij =>
  ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (if ij = (0, 0) then 1 else if ij = (1, 1) then ph α else 0)

/-- Probability of outcome `(i, j)` after pulse `U` on Alice's atom and `V` on Bob's. -/
noncomputable def outProb (U V : Matrix (Fin 2) (Fin 2) ℂ) (Ψ : PairState) (i j : Fin 2) : ℝ :=
  Complex.normSq (((U ⊗ₖ V) *ᵥ Ψ) (i, j))

/-- The correlation `E = P₀₀ + P₁₁ - P₀₁ - P₁₀` of a table of outcome probabilities. -/
def corr (P : Fin 2 → Fin 2 → ℝ) : ℝ := P 0 0 + P 1 1 - P 0 1 - P 1 0

lemma half_sq : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
  have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  linarith

lemma sum_normSq_momentumPair (α : ℝ) : ∑ ij, Complex.normSq (momentumPair α ij) = 1 := by
  simp [momentumPair, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.normSq_mul, normSq_ph,
    -Complex.ofReal_div, Complex.normSq_ofReal, half_sq]
  norm_num

lemma normSq_one_add_ph (θ : ℝ) : Complex.normSq (1 + ph θ) = 2 + 2 * Real.cos θ := by
  rw [Complex.normSq_add, normSq_ph]
  simp [conj_ph, ph_re]
  ring

lemma normSq_one_sub_ph (θ : ℝ) : Complex.normSq (1 - ph θ) = 2 - 2 * Real.cos θ := by
  rw [Complex.normSq_sub, normSq_ph]
  simp [conj_ph, ph_re]
  ring

/-- Outcome amplitudes after the two splitters. -/
lemma amp_splitter (φA φB α : ℝ) (i j : Fin 2) :
    ((splitter φA ⊗ₖ splitter φB) *ᵥ momentumPair α) (i, j) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (splitter φA i 0 * splitter φB j 0 +
        ph α * (splitter φA i 1 * splitter φB j 1)) := by
  simp [Matrix.mulVec, dotProduct, momentumPair, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kroneckerMap_apply]
  ring

/-- The four outcome probabilities: `(1 ∓ cos(φ_A + φ_B - α))/4`. -/
theorem outProb_splitter (φA φB α : ℝ) (i j : Fin 2) :
    outProb (splitter φA) (splitter φB) (momentumPair α) i j =
      (1 - (if i = j then 1 else -1) * Real.cos (φA + φB - α)) / 4 := by
  set s : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ) with hs
  have hss : s * s = 1 / 2 := by
    rw [hs, ← Complex.ofReal_mul, half_sq]; norm_num
  have ns : Complex.normSq (1 / 2 * s) = 1 / 8 := by
    rw [Complex.normSq_mul, hs, Complex.normSq_ofReal, half_sq]; norm_num [Complex.normSq_apply]
  have c1 := normSq_one_sub_ph (-(φA + φB - α))
  have c2 := normSq_one_add_ph (-(φA + φB - α))
  rw [Real.cos_neg] at c1 c2
  have nI : ∀ θ, Complex.normSq (-I * ph θ) = 1 := fun θ => by simp [Complex.normSq_mul, normSq_ph]
  have nP : Complex.normSq (-(ph φA * ph φB)) = 1 := by simp [Complex.normSq_mul, normSq_ph]
  have ea := ph_mul_neg φA
  have eb := ph_mul_neg φB
  have p1 : ph (-(φA + φB - α)) = ph α * ph (-φA) * ph (-φB) := by
    rw [← ph_add, ← ph_add]; congr 1; ring
  rw [outProb, amp_splitter]
  fin_cases i <;> fin_cases j
  · have : s * (splitter φA 0 0 * splitter φB 0 0 + ph α * (splitter φA 0 1 * splitter φB 0 1)) =
        (1 / 2 * s) * (1 - ph (-(φA + φB - α))) := by
      simp only [splitter, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val', Matrix.cons_val_fin_one, ← hs, p1]
      linear_combination (s * (1 - ph α * ph (-φA) * ph (-φB))) * hss +
        (s * s * s * (ph α * ph (-φA) * ph (-φB))) * I_sq
    refine (congrArg Complex.normSq this).trans ?_
    rw [Complex.normSq_mul, ns, c1]
    simp; ring
  · have : s * (splitter φA 0 0 * splitter φB 1 0 + ph α * (splitter φA 0 1 * splitter φB 1 1)) =
        (1 / 2 * s) * (-I * ph φB) * (1 + ph (-(φA + φB - α))) := by
      simp only [splitter, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val', Matrix.cons_val_fin_one, ← hs, p1]
      linear_combination (-(I * s * (ph φB + ph α * ph (-φA)))) * hss +
        (1 / 2 * s * I * ph α * ph (-φA)) * eb
    refine (congrArg Complex.normSq this).trans ?_
    rw [Complex.normSq_mul, Complex.normSq_mul (1 / 2 * s), ns, nI, c2]
    simp; ring
  · have : s * (splitter φA 1 0 * splitter φB 0 0 + ph α * (splitter φA 1 1 * splitter φB 0 1)) =
        (1 / 2 * s) * (-I * ph φA) * (1 + ph (-(φA + φB - α))) := by
      simp only [splitter, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val', Matrix.cons_val_fin_one, ← hs, p1]
      linear_combination (-(I * s * (ph φA + ph α * ph (-φB)))) * hss +
        (1 / 2 * s * I * ph α * ph (-φB)) * ea
    refine (congrArg Complex.normSq this).trans ?_
    rw [Complex.normSq_mul, Complex.normSq_mul (1 / 2 * s), ns, nI, c2]
    simp; ring
  · have : s * (splitter φA 1 0 * splitter φB 1 0 + ph α * (splitter φA 1 1 * splitter φB 1 1)) =
        (1 / 2 * s) * (-(ph φA * ph φB)) * (1 - ph (-(φA + φB - α))) := by
      simp only [splitter, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val', Matrix.cons_val_fin_one, ← hs, p1]
      linear_combination (s * (ph α - ph φA * ph φB)) * hss +
        (s * s * s * ph φA * ph φB) * I_sq - (1 / 2 * s * ph α * (ph φB * ph (-φB))) * ea -
        (1 / 2 * s * ph α) * eb
    refine (congrArg Complex.normSq this).trans ?_
    rw [Complex.normSq_mul, Complex.normSq_mul (1 / 2 * s), ns, nP, c1]
    simp; ring

/-- **The Bell correlation**: `E(φ_A, φ_B) = -cos(φ_A + φ_B - α)`. -/
theorem corr_splitter (φA φB α : ℝ) :
    corr (outProb (splitter φA) (splitter φB) (momentumPair α)) = -Real.cos (φA + φB - α) := by
  simp only [corr, outProb_splitter]
  norm_num
  ring

/-- **The Bell correlation from the dynamics.** Each atom is driven by its own resonant pulse of
area `Ω t = π/2` and laser phase `φ_A`, `φ_B`; the pulse matrices are the solutions of the
Schrödinger equation (`Bragg.evol_apply_eq_pulse`). -/
theorem corr_pulses {ΩA ΩB tA tB : ℝ} (hA : 0 < ΩA) (hB : 0 < ΩB) (hAt : ΩA * tA = Real.pi / 2)
    (hBt : ΩB * tB = Real.pi / 2) (φA φB α : ℝ) :
    corr (outProb (pulse ΩA 0 φA tA) (pulse ΩB 0 φB tB) (momentumPair α)) =
      -Real.cos (φA + φB - α) := by
  rw [pulse_half φA hA hAt, pulse_half φB hB hBt, corr_splitter]

/-! ## B. The CHSH value of a cosine fringe -/

/-- The CHSH combination `E(a₀,b₀) + E(a₀,b₁) + E(a₁,b₀) - E(a₁,b₁)` of a correlation function. -/
def bellS (E : ℝ → ℝ → ℝ) (a₀ a₁ b₀ b₁ : ℝ) : ℝ := E a₀ b₀ + E a₀ b₁ + E a₁ b₀ - E a₁ b₁

/-- **`S = 2√2`** for the momentum-entangled pair, with Alice's laser phases `α, α + π/2` and Bob's
`3π/4, 5π/4`. -/
theorem chsh_pulses (α : ℝ) :
    bellS (fun φA φB => corr (outProb (splitter φA) (splitter φB) (momentumPair α)))
      α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) = 2 * Real.sqrt 2 := by
  simp only [bellS, corr_splitter]
  have h1 : Real.cos (α + 3 * Real.pi / 4 - α) = -(Real.sqrt 2 / 2) := by
    rw [← Real.cos_pi_div_four, ← Real.cos_pi_sub]; congr 1; ring
  have h2 : Real.cos (α + 5 * Real.pi / 4 - α) = -(Real.sqrt 2 / 2) := by
    rw [← Real.cos_pi_div_four, ← Real.cos_add_pi]; congr 1; ring
  have h3 : Real.cos (α + Real.pi / 2 + 3 * Real.pi / 4 - α) = -(Real.sqrt 2 / 2) := by
    rw [← Real.cos_pi_div_four, ← Real.cos_add_pi]; congr 1; ring
  have h4 : Real.cos (α + Real.pi / 2 + 5 * Real.pi / 4 - α) = Real.sqrt 2 / 2 := by
    rw [← Real.cos_pi_div_four, ← Real.cos_two_pi_sub]; congr 1; ring
  rw [h1, h2, h3, h4]; ring

/-- No settings of a full-contrast fringe exceed `2√2`. -/
theorem abs_bellS_cos_le (α a₀ a₁ b₀ b₁ : ℝ) :
    |bellS (fun a b => -Real.cos (a + b - α)) a₀ a₁ b₀ b₁| ≤ 2 * Real.sqrt 2 := by
  set u := a₀ - α + (b₀ + b₁) / 2
  set v := a₁ - α + (b₀ + b₁) / 2
  set d := (b₀ - b₁) / 2
  have e : bellS (fun a b => -Real.cos (a + b - α)) a₀ a₁ b₀ b₁ =
      -(2 * (Real.cos u * Real.cos d - Real.sin v * Real.sin d)) := by
    have e1 : a₀ + b₀ - α = u + d := by simp only [u, d]; ring
    have e2 : a₀ + b₁ - α = u - d := by simp only [u, d]; ring
    have e3 : a₁ + b₀ - α = v + d := by simp only [v, d]; ring
    have e4 : a₁ + b₁ - α = v - d := by simp only [v, d]; ring
    simp only [bellS, e1, e2, e3, e4, Real.cos_add, Real.cos_sub]; ring
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hu := Real.cos_sq_le_one u
  have hv := Real.sin_sq_le_one v
  have hd := Real.cos_sq_add_sin_sq d
  rw [e, abs_neg]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have : (Real.cos u * Real.cos d - Real.sin v * Real.sin d) ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (Real.cos u * Real.sin d + Real.sin v * Real.cos d),
      sq_nonneg (Real.cos u * Real.cos d + Real.sin v * Real.sin d),
      mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (Real.cos d)),
      mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg (Real.sin d))]
  nlinarith

/-- `bellS` of a fringe of visibility `V` plus a constant background `B` (a constant adds `2B`). -/
lemma bellS_affine (V B α a₀ a₁ b₀ b₁ : ℝ) :
    bellS (fun a b => V * -Real.cos (a + b - α) + B) a₀ a₁ b₀ b₁ =
      V * bellS (fun a b => -Real.cos (a + b - α)) a₀ a₁ b₀ b₁ + 2 * B := by
  simp only [bellS]; ring

lemma bellS_cos_max (α : ℝ) : bellS (fun a b => -Real.cos (a + b - α))
    α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) = 2 * Real.sqrt 2 := by
  have := chsh_pulses α
  simpa only [corr_splitter] using this

/-- A fringe of visibility `V ≥ 0` on a background `B ≥ 0` violates `|S| ≤ 2` for some settings iff
`2√2 V + 2B > 2`. -/
theorem exists_violation_affine_iff {V B : ℝ} (hV : 0 ≤ V) (hB : 0 ≤ B) (α : ℝ) :
    (∃ a₀ a₁ b₀ b₁, 2 < |bellS (fun a b => V * -Real.cos (a + b - α) + B) a₀ a₁ b₀ b₁|) ↔
      1 < Real.sqrt 2 * V + B := by
  constructor
  · rintro ⟨a₀, a₁, b₀, b₁, h⟩
    rw [bellS_affine] at h
    have h1 := abs_bellS_cos_le α a₀ a₁ b₀ b₁
    have h2 := abs_add_le (V * bellS (fun a b => -Real.cos (a + b - α)) a₀ a₁ b₀ b₁) (2 * B)
    rw [abs_mul, abs_of_nonneg hV, abs_of_nonneg (by positivity : 0 ≤ 2 * B)] at h2
    nlinarith [mul_le_mul_of_nonneg_left h1 hV]
  · intro h
    refine ⟨α, α + Real.pi / 2, 3 * Real.pi / 4, 5 * Real.pi / 4, ?_⟩
    rw [bellS_affine, bellS_cos_max, abs_of_nonneg (by positivity)]
    linarith

lemma sqrt_two_mul_gt_one_iff (V : ℝ) : 1 < Real.sqrt 2 * V ↔ 1 / Real.sqrt 2 < V := by
  rw [div_lt_iff₀ (by positivity), mul_comm]

/-- **Visibility threshold**: a fringe `-V cos(φ_A + φ_B - α)` violates CHSH for some settings iff
`V > 1/√2`. -/
theorem exists_violation_iff {V : ℝ} (hV : 0 ≤ V) (α : ℝ) :
    (∃ a₀ a₁ b₀ b₁, 2 < |bellS (fun a b => V * -Real.cos (a + b - α)) a₀ a₁ b₀ b₁|) ↔
      1 / Real.sqrt 2 < V := by
  have := exists_violation_affine_iff hV le_rfl α
  simpa only [add_zero, sqrt_two_mul_gt_one_iff] using this

/-! ## C. Loss with every trial kept -/

/-- Outcome of one side in one trial: detected in state `i`, or not detected. -/
abbrev Click := Option (Fin 2)

/-- Outcome probabilities when Alice's atom is detected with probability `ηA`, Bob's with `ηB`,
independently of each other and of the outcome. -/
def lossyProb (ηA ηB : ℝ) (P : Fin 2 → Fin 2 → ℝ) : Click → Click → ℝ
  | some i, some j => ηA * ηB * P i j
  | some i, none => ηA * (1 - ηB) * ∑ j, P i j
  | none, some j => (1 - ηA) * ηB * ∑ i, P i j
  | none, none => (1 - ηA) * (1 - ηB) * ∑ i, ∑ j, P i j

/-- Value given to an outcome: `+1` for `|0⟩`, `-1` for `|1⟩`, `c` for no detection. -/
def value (c : ℝ) : Click → ℝ
  | some 0 => 1
  | some 1 => -1
  | none => c

lemma abs_value_le_one {c : ℝ} (hc : |c| ≤ 1) (x : Click) : |value c x| ≤ 1 := by
  match x with
  | some 0 => simp [value]
  | some 1 => simp [value]
  | none => simpa [value] using hc

/-- The correlation over **all** trials, a missing atom counting as `c`. -/
def trialCorr (ηA ηB c : ℝ) (P : Fin 2 → Fin 2 → ℝ) : ℝ :=
  ∑ x, ∑ y, value c x * value c y * lossyProb ηA ηB P x y

lemma lossyProb_sum (ηA ηB : ℝ) (P : Fin 2 → Fin 2 → ℝ) :
    ∑ x, ∑ y, lossyProb ηA ηB P x y = ∑ i, ∑ j, P i j := by
  simp only [Fintype.sum_option, lossyProb, Fin.sum_univ_two]; ring

/-- General form: with single-side averages `m_A = ∑ⱼ (P₀ⱼ - P₁ⱼ)`, `m_B = ∑ᵢ (Pᵢ₀ - Pᵢ₁)`. -/
theorem trialCorr_eq (ηA ηB c : ℝ) (P : Fin 2 → Fin 2 → ℝ) :
    trialCorr ηA ηB c P = ηA * ηB * corr P +
      c * (ηA * (1 - ηB) * ∑ j, (P 0 j - P 1 j) + (1 - ηA) * ηB * ∑ i, (P i 0 - P i 1)) +
      c ^ 2 * ((1 - ηA) * (1 - ηB) * ∑ i, ∑ j, P i j) := by
  simp only [trialCorr, Fintype.sum_option, lossyProb, Fin.sum_univ_two, value, corr]; ring

/-- For the momentum-entangled pair the single-side averages vanish, so
`E = η_A η_B (-cos(φ_A + φ_B - α)) + c² (1 - η_A)(1 - η_B)`. -/
theorem trialCorr_splitter (ηA ηB c φA φB α : ℝ) :
    trialCorr ηA ηB c (outProb (splitter φA) (splitter φB) (momentumPair α)) =
      ηA * ηB * -Real.cos (φA + φB - α) + c ^ 2 * ((1 - ηA) * (1 - ηB)) := by
  rw [trialCorr_eq, corr_splitter]
  simp only [outProb_splitter, Fin.sum_univ_two, Fin.isValue, ite_true, zero_ne_one, one_ne_zero,
    ite_false]
  ring

/-- **Missing atoms counted as `±1`.** A fringe of visibility `V` seen with efficiency `η` on both
sides, every trial kept, violates CHSH for some settings iff `η > 2/(1 + √2 V)`. -/
theorem exists_violation_one_iff {V η c : ℝ} (hV : 0 ≤ V) (hη : 0 < η) (hc : c ^ 2 = 1)
    (α : ℝ) :
    (∃ a₀ a₁ b₀ b₁, 2 < |bellS (fun a b => η * η * (V * -Real.cos (a + b - α)) +
        c ^ 2 * ((1 - η) * (1 - η))) a₀ a₁ b₀ b₁|) ↔ 2 / (1 + Real.sqrt 2 * V) < η := by
  have hd : 0 < 1 + Real.sqrt 2 * V := by positivity
  have := exists_violation_affine_iff (V := η * η * V) (B := (1 - η) * (1 - η)) (by positivity)
    (mul_self_nonneg _) α
  simp only [hc, one_mul, ← mul_assoc] at this ⊢
  rw [this, div_lt_iff₀ hd]
  constructor
  · intro h
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith [mul_le_mul_of_nonneg_left hcon hη.le]
  · intro h
    nlinarith [mul_lt_mul_of_pos_left h hη]

/-- At full visibility the threshold is `2/(1 + √2) = 2(√2 - 1) ≈ 0.828`. -/
theorem threshold_one : 2 / (1 + Real.sqrt 2 * 1) = 2 * (Real.sqrt 2 - 1) := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [mul_one, div_eq_iff (by positivity)]
  linear_combination (-2) * h2

/-- **Missing atoms counted as `0`.** Violation for some settings iff `V η² > 1/√2`. -/
theorem exists_violation_zero_iff {V η : ℝ} (hV : 0 ≤ V) (α : ℝ) :
    (∃ a₀ a₁ b₀ b₁, 2 < |bellS (fun a b => η * η * (V * -Real.cos (a + b - α)) +
        (0 : ℝ) ^ 2 * ((1 - η) * (1 - η))) a₀ a₁ b₀ b₁|) ↔ 1 / Real.sqrt 2 < V * η ^ 2 := by
  have := exists_violation_iff (V := V * η ^ 2) (by positivity) α
  rw [← this]
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => ?_
  have e : (fun a b => η * η * (V * -Real.cos (a + b - α)) + (0 : ℝ) ^ 2 * ((1 - η) * (1 - η))) =
      fun a b => V * η ^ 2 * -Real.cos (a + b - α) := by funext a b; ring
  rw [e]

/-! ## D. Loss with only coincidences kept, and fair sampling -/

/-- The correlation normalised by the number of coincidences. -/
noncomputable def coincCorr (ηA ηB : ℝ) (P : Fin 2 → Fin 2 → ℝ) : ℝ :=
  corr (fun i j => lossyProb ηA ηB P (some i) (some j)) /
    ∑ i, ∑ j, lossyProb ηA ηB P (some i) (some j)

/-- **Normalised coincidences do not see the efficiency.** This is why a violation claimed from
them rests on fair sampling. -/
theorem coincCorr_eq {ηA ηB : ℝ} (hA : ηA ≠ 0) (hB : ηB ≠ 0) {P : Fin 2 → Fin 2 → ℝ}
    (hP : ∑ i, ∑ j, P i j = 1) : coincCorr ηA ηB P = corr P := by
  have hn : ∑ i, ∑ j, lossyProb ηA ηB P (some i) (some j) = ηA * ηB := by
    simp only [lossyProb, ← Finset.mul_sum, hP, mul_one]
  have hc : corr (fun i j => lossyProb ηA ηB P (some i) (some j)) = ηA * ηB * corr P := by
    simp only [corr, lossyProb]; ring
  rw [coincCorr, hn, hc]
  field_simp

/-- Pointwise CHSH bound for quantities bounded by `P` and `Q` instead of `1`. -/
lemma abs_chsh_le_two_mul {P Q x₀ x₁ y₀ y₁ : ℝ} (hx₀ : |x₀| ≤ P) (hx₁ : |x₁| ≤ P)
    (hy₀ : |y₀| ≤ Q) (hy₁ : |y₁| ≤ Q) : |CHSH.chsh x₀ x₁ y₀ y₁| ≤ 2 * (P * Q) := by
  have hP : 0 ≤ P := (abs_nonneg _).trans hx₀
  have e : CHSH.chsh x₀ x₁ y₀ y₁ = x₀ * (y₀ + y₁) + x₁ * (y₀ - y₁) := by unfold CHSH.chsh; ring
  have h₃ : |y₀ + y₁| + |y₀ - y₁| ≤ 2 * Q := by
    rw [abs_le] at hy₀ hy₁
    rcases le_total 0 (y₀ + y₁) with h | h <;> rcases le_total 0 (y₀ - y₁) with h' | h' <;>
      simp only [abs_of_nonneg, abs_of_nonpos, h, h'] <;> linarith
  have h₁ : |x₀ * (y₀ + y₁)| ≤ P * |y₀ + y₁| := by rw [abs_mul]; gcongr
  have h₂ : |x₁ * (y₀ - y₁)| ≤ P * |y₀ - y₁| := by rw [abs_mul]; gcongr
  rw [e]
  refine (abs_add_le _ _).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left h₃ hP]

open MeasureTheory in
/-- **The local bound for normalised number correlations, under fair sampling.** In a local
hidden-variable model let `p s ω, m s ω ≥ 0` be the numbers Alice detects in her two outputs at
setting `s`, and `p', m'` Bob's. **Fair sampling** (`hA`, `hB`): the total detected on each side,
`I_A ω` and `I_B ω`, does not depend on the setting. Then the correlations
`E(s, t) = ⟨(p - m)(p' - m')⟩ / ⟨(p + m)(p' + m')⟩` satisfy `|S| ≤ 2`. -/
theorem abs_chsh_intensity_le_two {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ)
    {p m p' m' : Fin 2 → Λ → ℝ} {IA IB : Λ → ℝ}
    (mp : ∀ s, AEStronglyMeasurable (p s) μ) (mm : ∀ s, AEStronglyMeasurable (m s) μ)
    (mp' : ∀ s, AEStronglyMeasurable (p' s) μ) (mm' : ∀ s, AEStronglyMeasurable (m' s) μ)
    (hp : ∀ s ω, 0 ≤ p s ω) (hm : ∀ s ω, 0 ≤ m s ω)
    (hp' : ∀ s ω, 0 ≤ p' s ω) (hm' : ∀ s ω, 0 ≤ m' s ω)
    (hA : ∀ s ω, p s ω + m s ω = IA ω) (hB : ∀ s ω, p' s ω + m' s ω = IB ω)
    (hint : Integrable (fun ω => IA ω * IB ω) μ) (hpos : 0 < ∫ ω, IA ω * IB ω ∂μ)
    {E : Fin 2 → Fin 2 → ℝ}
    (hE : ∀ s t, E s t = (∫ ω, (p s ω - m s ω) * (p' t ω - m' t ω) ∂μ) /
      ∫ ω, (p s ω + m s ω) * (p' t ω + m' t ω) ∂μ) :
    |E 0 0 + E 0 1 + E 1 0 - E 1 1| ≤ 2 := by
  have bA : ∀ s ω, |p s ω - m s ω| ≤ IA ω := fun s ω => by
    rw [abs_le]; constructor <;> linarith [hp s ω, hm s ω, hA s ω]
  have bB : ∀ s ω, |p' s ω - m' s ω| ≤ IB ω := fun s ω => by
    rw [abs_le]; constructor <;> linarith [hp' s ω, hm' s ω, hB s ω]
  have int : ∀ s t, Integrable (fun ω => (p s ω - m s ω) * (p' t ω - m' t ω)) μ := fun s t =>
    hint.mono' (((mp s).sub (mm s)).mul ((mp' t).sub (mm' t))) (Filter.Eventually.of_forall
      fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (bA s ω) (bB t ω) (abs_nonneg _) ((abs_nonneg _).trans (bA s ω)))
  have hden : ∀ s t, ∫ ω, (p s ω + m s ω) * (p' t ω + m' t ω) ∂μ = ∫ ω, IA ω * IB ω ∂μ :=
    fun s t => by simp only [hA, hB]
  set D := ∫ ω, IA ω * IB ω ∂μ with hD
  have hsum : ∫ ω, CHSH.chsh (p 0 ω - m 0 ω) (p 1 ω - m 1 ω) (p' 0 ω - m' 0 ω)
      (p' 1 ω - m' 1 ω) ∂μ =
      (∫ ω, (p 0 ω - m 0 ω) * (p' 0 ω - m' 0 ω) ∂μ) + (∫ ω, (p 0 ω - m 0 ω) * (p' 1 ω - m' 1 ω) ∂μ)
        + (∫ ω, (p 1 ω - m 1 ω) * (p' 0 ω - m' 0 ω) ∂μ)
        - ∫ ω, (p 1 ω - m 1 ω) * (p' 1 ω - m' 1 ω) ∂μ := by
    simp only [CHSH.chsh]
    have j₁ : Integrable (fun ω => (p 0 ω - m 0 ω) * (p' 0 ω - m' 0 ω) +
        (p 0 ω - m 0 ω) * (p' 1 ω - m' 1 ω)) μ := (int 0 0).add (int 0 1)
    have j₂ : Integrable (fun ω => (p 0 ω - m 0 ω) * (p' 0 ω - m' 0 ω) +
        (p 0 ω - m 0 ω) * (p' 1 ω - m' 1 ω) + (p 1 ω - m 1 ω) * (p' 0 ω - m' 0 ω)) μ :=
      j₁.add (int 1 0)
    rw [integral_sub j₂ (int 1 1), integral_add j₁ (int 1 0), integral_add (int 0 0) (int 0 1)]
  have hbound : |∫ ω, CHSH.chsh (p 0 ω - m 0 ω) (p 1 ω - m 1 ω) (p' 0 ω - m' 0 ω)
      (p' 1 ω - m' 1 ω) ∂μ| ≤ 2 * D := by
    rw [hD, ← integral_const_mul, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (hint.const_mul 2) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact abs_chsh_le_two_mul (bA 0 ω) (bA 1 ω) (bB 0 ω) (bB 1 ω))
  have e : E 0 0 + E 0 1 + E 1 0 - E 1 1 = (∫ ω, CHSH.chsh (p 0 ω - m 0 ω) (p 1 ω - m 1 ω)
      (p' 0 ω - m' 0 ω) (p' 1 ω - m' 1 ω) ∂μ) / D := by
    rw [hsum]; simp only [hE, hden]; ring
  rw [e, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  exact hbound

end PhyslibQuantumMechanics.Bell
