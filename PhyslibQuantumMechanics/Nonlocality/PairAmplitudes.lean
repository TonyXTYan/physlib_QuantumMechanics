/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.BellPulses

/-!
# The CHSH value of any state from its pair amplitudes

## Overview

Alice has two modes with annihilation operators `A₀, A₁`, Bob two modes with `B₀, B₁`. Each side
mixes its modes on a 50:50 splitter with a phase, and coincidences are counted as
`R i j = ⟨n_{A,i} n_{B,j}⟩`, the mean product of the two particle numbers behind the splitters. The
state `ψ` can be anything: any number of pairs, unpaired particles, or a mixed state (as a vector of
a larger space). All that matters are the four vectors

  `Φ k l = A_k B_l ψ`,

what is left of the state after one particle is taken from Alice's mode `k` and one from Bob's
mode `l` (`pairAmp`).

## Key results

* `mix_pairAmp` : behind any splitters `U`, `V` the amplitudes are `∑ U i k V j l Φ k l`, and
  `R i j` is the squared norm (`pairRate`).
* `pairCorr_splitter` : with splitter phases `φ_A`, `φ_B` and `N = ∑ ‖Φ k l‖²`,
  `E = (2 Re(e^{i(φ_B - φ_A)} ⟨Φ₀₁, Φ₁₀⟩) - 2 Re(e^{-i(φ_A + φ_B)} ⟨Φ₀₀, Φ₁₁⟩)) / N`.
* `bellS_pairCorr` : at the standard phases `S = 2√2 · 2 Re(e^{-iα} ⟨Φ₀₀, Φ₁₁⟩) / N`; the first term
  drops out.
* `two_sqrt_two_sub_bellS` : how far `S` is below `2√2`:
  `2√2 (‖Φ₀₀ - e^{-iα} Φ₁₁‖² + ‖Φ₀₁‖² + ‖Φ₁₀‖²) / N`. So `S = 2√2` only without crossed
  coincidences and with the two pair amplitudes equal up to the phase.
* `exists_bellS_eq` : with the best `α`, `S = 2√2 · 2 |⟨Φ₀₀, Φ₁₁⟩| / N`.
* `pairRate_complex` : for a single pair the vectors are complex numbers and `R i j` is the outcome
  probability `Bell.outProb`; `pairCorr_momentumPair` gives back the known `-cos(φ_A + φ_B - α)`.

## Hypotheses

The operators only have to be linear: the statistics of the particles are not used. Reading
`‖A_i B_j ψ‖²` as the mean product of two particle numbers takes Alice's modes to be different from
Bob's, and detectors that count every particle. `E` is normalised by the coincidences found, so
reading `S > 2` as a violation needs fair sampling (`Bell.abs_chsh_intensity_le_two`).
-/

namespace PhyslibQuantumMechanics.Bell

open Complex Matrix PhyslibQuantumMechanics.Bragg
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-! ## A. Pair amplitudes and coincidence rates -/

/-- The pair amplitudes `Φ k l = A_k B_l ψ` of a state. -/
def pairAmp (A B : Fin 2 → Module.End ℂ E) (ψ : E) (k l : Fin 2) : E := A k (B l ψ)

/-- The pair amplitudes behind the splitters, `∑ U i k V j l Φ k l`. -/
noncomputable def mix (U V : Matrix (Fin 2) (Fin 2) ℂ) (Φ : Fin 2 → Fin 2 → E) (i j : Fin 2) : E :=
  ∑ k, ∑ l, (U i k * V j l) • Φ k l

/-- The splitters act on the operators: `(∑ U i k A_k)(∑ V j l B_l) ψ`. -/
theorem mix_pairAmp (U V : Matrix (Fin 2) (Fin 2) ℂ) (A B : Fin 2 → Module.End ℂ E) (ψ : E)
    (i j : Fin 2) : mix U V (pairAmp A B ψ) i j = (∑ k, U i k • A k) ((∑ l, V j l • B l) ψ) := by
  simp only [mix, pairAmp, Fin.sum_univ_two, LinearMap.add_apply, LinearMap.smul_apply, map_add,
    map_smul]
  module

/-- The coincidence rate `R i j` behind the splitters. -/
noncomputable def pairRate (U V : Matrix (Fin 2) (Fin 2) ℂ) (Φ : Fin 2 → Fin 2 → E)
    (i j : Fin 2) : ℝ := ‖mix U V Φ i j‖ ^ 2

/-- For one pair, with a state in `ℂ² ⊗ ℂ²`, the rates are the outcome probabilities. -/
theorem pairRate_complex (U V : Matrix (Fin 2) (Fin 2) ℂ) (Ψ : PairState) (i j : Fin 2) :
    pairRate U V (fun k l => Ψ (k, l)) i j = outProb U V Ψ i j := by
  rw [pairRate, outProb, Complex.normSq_eq_norm_sq]
  congr 2
  simp [mix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]

/-- All pairs, `N = ∑ ‖Φ k l‖²`. -/
noncomputable def pairTotal (Φ : Fin 2 → Fin 2 → E) : ℝ := ∑ k, ∑ l, ‖Φ k l‖ ^ 2

/-- The correlation normalised by the coincidences found, behind splitters with phases `φA`,
`φB`. -/
noncomputable def pairCorr (Φ : Fin 2 → Fin 2 → E) (φA φB : ℝ) : ℝ :=
  corr (pairRate (splitter φA) (splitter φB) Φ) /
    ∑ i, ∑ j, pairRate (splitter φA) (splitter φB) Φ i j

/-! ## B. The correlation -/

/-- Four vectors added with signs: the sum of the squared norms and the correlation. -/
lemma sum_diff (a b c d : E) :
    ‖(1 / 2 : ℂ) • (a + b + c + d)‖ ^ 2 + ‖(1 / 2 : ℂ) • (a - b + c - d)‖ ^ 2
      + ‖(1 / 2 : ℂ) • (a + b - c - d)‖ ^ 2 + ‖(1 / 2 : ℂ) • (a - b - c + d)‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 ∧
    ‖(1 / 2 : ℂ) • (a + b + c + d)‖ ^ 2 - ‖(1 / 2 : ℂ) • (a - b + c - d)‖ ^ 2
      - ‖(1 / 2 : ℂ) • (a + b - c - d)‖ ^ 2 + ‖(1 / 2 : ℂ) • (a - b - c + d)‖ ^ 2 =
      2 * (⟪a, d⟫_ℂ).re + 2 * (⟪b, c⟫_ℂ).re := by
  have h1 := parallelogram_law_with_norm ℂ (a + d) (b + c)
  have h2 := parallelogram_law_with_norm ℂ (a - d) (b - c)
  have h3 := @norm_add_sq ℂ E _ _ _ a d
  have h4 := @norm_sub_sq ℂ E _ _ _ a d
  have h5 := @norm_add_sq ℂ E _ _ _ b c
  have h6 := @norm_sub_sq ℂ E _ _ _ b c
  change _ = _ + 2 * (⟪a, d⟫_ℂ).re + _ at h3
  change _ = _ - 2 * (⟪a, d⟫_ℂ).re + _ at h4
  change _ = _ + 2 * (⟪b, c⟫_ℂ).re + _ at h5
  change _ = _ - 2 * (⟪b, c⟫_ℂ).re + _ at h6
  have e1 : a + b + c + d = (a + d) + (b + c) := by abel
  have e2 : a - b - c + d = (a + d) - (b + c) := by abel
  have e3 : a + b - c - d = (a - d) + (b - c) := by abel
  have e4 : a - b + c - d = (a - d) - (b - c) := by abel
  have hn : ∀ x : E, ‖(1 / 2 : ℂ) • x‖ ^ 2 = 1 / 4 * ‖x‖ ^ 2 := by
    intro x; rw [norm_smul, mul_pow]; norm_num
  rw [e1, e2, e3, e4]
  simp only [hn]
  constructor <;> nlinarith

/-- The four amplitudes behind the splitters, up to a phase. -/
lemma mix_splitter (Φ : Fin 2 → Fin 2 → E) (φA φB : ℝ) :
    let b := (-I * ph (-φB)) • Φ 0 1
    let c := (-I * ph (-φA)) • Φ 1 0
    let d := (-(ph (-φA) * ph (-φB))) • Φ 1 1
    mix (splitter φA) (splitter φB) Φ 0 0 = (1 / 2 : ℂ) • (Φ 0 0 + b + c + d) ∧
    mix (splitter φA) (splitter φB) Φ 0 1 =
      (-I * ph φB) • (1 / 2 : ℂ) • (Φ 0 0 - b + c - d) ∧
    mix (splitter φA) (splitter φB) Φ 1 0 =
      (-I * ph φA) • (1 / 2 : ℂ) • (Φ 0 0 + b - c - d) ∧
    mix (splitter φA) (splitter φB) Φ 1 1 =
      (-(ph φA * ph φB)) • (1 / 2 : ℂ) • (Φ 0 0 - b - c + d) := by
  have hs : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, half_sq]; norm_num
  have hA := ph_mul_neg φA
  have hB := ph_mul_neg φB
  have hI := Complex.I_mul_I
  simp only [mix, splitter, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
  generalize ((Real.sqrt 2 / 2 : ℝ) : ℂ) = s at hs ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> match_scalars <;> grind

/-- The splitters don't change the number of coincidences. -/
theorem sum_pairRate_splitter (Φ : Fin 2 → Fin 2 → E) (φA φB : ℝ) :
    ∑ i, ∑ j, pairRate (splitter φA) (splitter φB) Φ i j = pairTotal Φ := by
  obtain ⟨h1, h2, h3, h4⟩ := mix_splitter Φ φA φB
  have h := (sum_diff (Φ 0 0) ((-I * ph (-φB)) • Φ 0 1) ((-I * ph (-φA)) • Φ 1 0)
    ((-(ph (-φA) * ph (-φB))) • Φ 1 1)).1
  simp only [pairRate, pairTotal, Fin.sum_univ_two, h1, h2, h3, h4]
  rw [norm_smul (-I * ph φB), norm_smul (-I * ph φA), norm_smul (-(ph φA * ph φB))]
  simp only [norm_neg, norm_mul, norm_ph, Complex.norm_I, one_mul] at h ⊢
  rw [← add_assoc, h]
  simp only [norm_smul, norm_neg, norm_mul, norm_ph, Complex.norm_I, one_mul]
  ring

/-- **The correlation of any state behind two splitters.** The first term comes from the crossed
amplitudes `Φ₀₁`, `Φ₁₀` and is absent for pairs that are only in `(0, 0)` or `(1, 1)`. -/
theorem pairCorr_splitter (Φ : Fin 2 → Fin 2 → E) (φA φB : ℝ) :
    pairCorr Φ φA φB = (2 * (ph (φB - φA) * ⟪Φ 0 1, Φ 1 0⟫_ℂ).re -
      2 * (ph (-(φA + φB)) * ⟪Φ 0 0, Φ 1 1⟫_ℂ).re) / pairTotal Φ := by
  obtain ⟨h1, h2, h3, h4⟩ := mix_splitter Φ φA φB
  have h := (sum_diff (Φ 0 0) ((-I * ph (-φB)) • Φ 0 1) ((-I * ph (-φA)) • Φ 1 0)
    ((-(ph (-φA) * ph (-φB))) • Φ 1 1)).2
  rw [pairCorr, sum_pairRate_splitter]
  congr 1
  simp only [corr, pairRate, h1, h2, h3, h4]
  rw [norm_smul (-I * ph φB), norm_smul (-I * ph φA), norm_smul (-(ph φA * ph φB))]
  simp only [norm_neg, norm_mul, norm_ph, Complex.norm_I, one_mul] at h ⊢
  have e1 : ⟪Φ 0 0, (-(ph (-φA) * ph (-φB))) • Φ 1 1⟫_ℂ =
      -(ph (-(φA + φB)) * ⟪Φ 0 0, Φ 1 1⟫_ℂ) := by
    rw [inner_smul_right, neg_add, ph_add]; ring
  have e2 : ⟪(-I * ph (-φB)) • Φ 0 1, (-I * ph (-φA)) • Φ 1 0⟫_ℂ =
      ph (φB - φA) * ⟪Φ 0 1, Φ 1 0⟫_ℂ := by
    rw [inner_smul_left, inner_smul_right, sub_eq_add_neg, ph_add, map_mul, conj_ph, neg_neg,
      map_neg, Complex.conj_I]
    linear_combination (-(ph φB * ph (-φA) * ⟪Φ 0 1, Φ 1 0⟫_ℂ)) * Complex.I_mul_I
  rw [e1, e2, Complex.neg_re] at h
  linarith

/-- One momentum-entangled pair gives back `E = -cos(φ_A + φ_B - α)`, as in `corr_splitter`. -/
theorem pairCorr_momentumPair (α φA φB : ℝ) :
    pairCorr (fun k l => momentumPair α (k, l)) φA φB = -Real.cos (φA + φB - α) := by
  have h1 : pairTotal (fun k l => momentumPair α (k, l)) = 1 := by
    rw [← sum_normSq_momentumPair α, Fintype.sum_prod_type]
    simp only [pairTotal, Complex.normSq_eq_norm_sq]
  have h2 : pairRate (splitter φA) (splitter φB) (fun k l => momentumPair α (k, l)) =
      outProb (splitter φA) (splitter φB) (momentumPair α) := by
    funext i j; exact pairRate_complex _ _ _ i j
  rw [pairCorr, sum_pairRate_splitter, h1, div_one, h2, corr_splitter]

/-! ## C. The CHSH value -/

lemma re_ph_mul (θ : ℝ) (z : ℂ) : (ph θ * z).re = Real.cos θ * z.re - Real.sin θ * z.im := by
  rw [Complex.mul_re, ph, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- **The CHSH value of any state**, with Alice's phases `α, α + π/2` and Bob's `3π/4, 5π/4`:
`S = 2√2 · 2 Re(e^{-iα} ⟨Φ₀₀, Φ₁₁⟩) / N`. The crossed coincidences enter only through `N`. -/
theorem bellS_pairCorr (Φ : Fin 2 → Fin 2 → E) (α : ℝ) :
    bellS (pairCorr Φ) α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) =
      2 * Real.sqrt 2 * (2 * (ph (-α) * ⟪Φ 0 0, Φ 1 1⟫_ℂ).re / pairTotal Φ) := by
  set z := ⟪Φ 0 0, Φ 1 1⟫_ℂ
  set w := ⟪Φ 0 1, Φ 1 0⟫_ℂ
  -- the pair term, for Bob's or Alice's phase raised by `θ`
  have hz : ∀ φA φB θ : ℝ, φA + φB = α + θ → (ph (-(φA + φB)) * z).re =
      Real.cos θ * (ph (-α) * z).re + Real.sin θ * (ph (-α) * z).im := by
    intro φA φB θ h
    rw [h, neg_add, add_comm, ph_add, mul_assoc, re_ph_mul, Real.cos_neg, Real.sin_neg]; ring
  -- the crossed term, for a phase difference `θ` away from that of the first setting
  have hw : ∀ φA φB θ : ℝ, φB - φA = 3 * Real.pi / 4 - α + θ → (ph (φB - φA) * w).re =
      Real.cos θ * (ph (3 * Real.pi / 4 - α) * w).re -
        Real.sin θ * (ph (3 * Real.pi / 4 - α) * w).im := by
    intro φA φB θ h
    rw [h, add_comm, ph_add, mul_assoc, re_ph_mul]
  have c1 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [← Real.cos_pi_div_four, ← Real.cos_pi_sub]; congr 1; ring
  have s1 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [← Real.sin_pi_div_four, ← Real.sin_pi_sub]; congr 1; ring
  have c2 : Real.cos (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [← Real.cos_pi_div_four, ← Real.cos_add_pi]; congr 1; ring
  have s2 : Real.sin (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [← Real.sin_pi_div_four, ← Real.sin_add_pi]; congr 1; ring
  have c3 : Real.cos (7 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [← Real.cos_pi_div_four, ← Real.cos_two_pi_sub]; congr 1; ring
  have s3 : Real.sin (7 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [← Real.sin_pi_div_four, ← Real.sin_two_pi_sub]; congr 1; ring
  simp only [bellS, pairCorr_splitter]
  rw [hz α (3 * Real.pi / 4) (3 * Real.pi / 4) (by ring),
    hz α (5 * Real.pi / 4) (5 * Real.pi / 4) (by ring),
    hz (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) (by ring),
    hz (α + Real.pi / 2) (5 * Real.pi / 4) (7 * Real.pi / 4) (by ring),
    hw α (3 * Real.pi / 4) 0 (by ring), hw α (5 * Real.pi / 4) (Real.pi / 2) (by ring),
    hw (α + Real.pi / 2) (3 * Real.pi / 4) (-(Real.pi / 2)) (by ring),
    hw (α + Real.pi / 2) (5 * Real.pi / 4) 0 (by ring),
    c1, s1, c2, s2, c3, s3, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.cos_zero, Real.sin_zero]
  ring

/-- **How far `S` is below `2√2`.** Crossed coincidences lower it, and so does any difference
between the two pair amplitudes. -/
theorem two_sqrt_two_sub_bellS (Φ : Fin 2 → Fin 2 → E) (h : pairTotal Φ ≠ 0) (α : ℝ) :
    2 * Real.sqrt 2 - bellS (pairCorr Φ) α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) =
      2 * Real.sqrt 2 * ((‖Φ 0 0 - ph (-α) • Φ 1 1‖ ^ 2 + ‖Φ 0 1‖ ^ 2 + ‖Φ 1 0‖ ^ 2) /
        pairTotal Φ) := by
  have e := @norm_sub_sq ℂ E _ _ _ (Φ 0 0) (ph (-α) • Φ 1 1)
  rw [inner_smul_right, norm_smul, norm_ph, one_mul] at e
  change _ = _ - 2 * (ph (-α) * ⟪Φ 0 0, Φ 1 1⟫_ℂ).re + _ at e
  have : ‖Φ 0 0 - ph (-α) • Φ 1 1‖ ^ 2 + ‖Φ 0 1‖ ^ 2 + ‖Φ 1 0‖ ^ 2 =
      pairTotal Φ - 2 * (ph (-α) * ⟪Φ 0 0, Φ 1 1⟫_ℂ).re := by
    rw [e]; simp only [pairTotal, Fin.sum_univ_two]; ring
  rw [bellS_pairCorr, this, sub_div, div_self h]; ring

omit [InnerProductSpace ℂ E] in
lemma pairTotal_nonneg (Φ : Fin 2 → Fin 2 → E) : 0 ≤ pairTotal Φ := by
  unfold pairTotal; positivity

/-- At these phases no state exceeds `2√2`, however many particles it has. -/
theorem bellS_pairCorr_le (Φ : Fin 2 → Fin 2 → E) (α : ℝ) :
    bellS (pairCorr Φ) α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) ≤
      2 * Real.sqrt 2 := by
  by_cases h : pairTotal Φ = 0
  · rw [bellS_pairCorr, h, div_zero, mul_zero]; positivity
  · have h1 := two_sqrt_two_sub_bellS Φ h α
    have h2 := pairTotal_nonneg Φ
    have : 0 ≤ 2 * Real.sqrt 2 * ((‖Φ 0 0 - ph (-α) • Φ 1 1‖ ^ 2 + ‖Φ 0 1‖ ^ 2 + ‖Φ 1 0‖ ^ 2) /
      pairTotal Φ) := by positivity
    linarith

/-- With Alice's phase matched to the state, `S = 2√2 · 2 |⟨Φ₀₀, Φ₁₁⟩| / N`. -/
theorem exists_bellS_eq (Φ : Fin 2 → Fin 2 → E) :
    ∃ α, bellS (pairCorr Φ) α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) =
      2 * Real.sqrt 2 * (2 * ‖⟪Φ 0 0, Φ 1 1⟫_ℂ‖ / pairTotal Φ) := by
  refine ⟨(⟪Φ 0 0, Φ 1 1⟫_ℂ).arg, ?_⟩
  rw [bellS_pairCorr]
  have h : ph (-(⟪Φ 0 0, Φ 1 1⟫_ℂ).arg) * ⟪Φ 0 0, Φ 1 1⟫_ℂ = ((‖⟪Φ 0 0, Φ 1 1⟫_ℂ‖ : ℝ) : ℂ) := by
    nth_rewrite 2 [← Complex.norm_mul_exp_arg_mul_I ⟪Φ 0 0, Φ 1 1⟫_ℂ]
    rw [mul_left_comm]
    change _ * (ph _ * ph _) = _
    rw [ph_neg_mul, mul_one]
  rw [h, Complex.ofReal_re]

end PhyslibQuantumMechanics.Bell
