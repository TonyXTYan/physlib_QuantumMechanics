# A Bell test with momentum-entangled atoms and Bragg pulses

Module `PhyslibQuantumMechanics.Nonlocality.BellPulses`, source [`PhyslibQuantumMechanics/Nonlocality/BellPulses.lean`](../../../PhyslibQuantumMechanics/Nonlocality/BellPulses.lean).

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

## A. The state, the pulses and the correlation

### `PhyslibQuantumMechanics.Bell.PairState`

Two atoms, each in one of two momentum states.

```lean
abbrev PhyslibQuantumMechanics.Bell.PairState : Type
```

Definition:

```lean
abbrev PairState := Fin 2 × Fin 2 → ℂ
```

### `PhyslibQuantumMechanics.Bell.momentumPair`

The momentum-entangled pair `(|0⟩|0⟩ + e^{iα}|1⟩|1⟩)/√2`.

```lean
def PhyslibQuantumMechanics.Bell.momentumPair (α : ℝ) : PhyslibQuantumMechanics.Bell.PairState
```

Definition:

```lean
noncomputable def momentumPair (α : ℝ) : PairState := fun ij =>
  ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (if ij = (0, 0) then 1 else if ij = (1, 1) then ph α else 0)
```

### `PhyslibQuantumMechanics.Bell.outProb`

Probability of outcome `(i, j)` after pulse `U` on Alice's atom and `V` on Bob's.

```lean
def PhyslibQuantumMechanics.Bell.outProb (U V : Matrix (Fin 2) (Fin 2) ℂ)
  (Ψ : PhyslibQuantumMechanics.Bell.PairState) (i j : Fin 2) : ℝ
```

Definition:

```lean
noncomputable def outProb (U V : Matrix (Fin 2) (Fin 2) ℂ) (Ψ : PairState) (i j : Fin 2) : ℝ :=
  Complex.normSq (((U ⊗ₖ V) *ᵥ Ψ) (i, j))
```

### `PhyslibQuantumMechanics.Bell.corr`

The correlation `E = P₀₀ + P₁₁ - P₀₁ - P₁₀` of a table of outcome probabilities.

```lean
def PhyslibQuantumMechanics.Bell.corr (P : Fin 2 → Fin 2 → ℝ) : ℝ
```

Definition:

```lean
def corr (P : Fin 2 → Fin 2 → ℝ) : ℝ := P 0 0 + P 1 1 - P 0 1 - P 1 0
```

### `PhyslibQuantumMechanics.Bell.half_sq`

```lean
theorem PhyslibQuantumMechanics.Bell.half_sq : √2 / 2 * (√2 / 2) = 1 / 2
```

### `PhyslibQuantumMechanics.Bell.sum_normSq_momentumPair`

```lean
theorem PhyslibQuantumMechanics.Bell.sum_normSq_momentumPair (α : ℝ) :
  ∑ ij, Complex.normSq (PhyslibQuantumMechanics.Bell.momentumPair α ij) = 1
```

### `PhyslibQuantumMechanics.Bell.normSq_one_add_ph`

```lean
theorem PhyslibQuantumMechanics.Bell.normSq_one_add_ph (θ : ℝ) :
  Complex.normSq (1 + PhyslibQuantumMechanics.Bragg.ph θ) = 2 + 2 * Real.cos θ
```

### `PhyslibQuantumMechanics.Bell.normSq_one_sub_ph`

```lean
theorem PhyslibQuantumMechanics.Bell.normSq_one_sub_ph (θ : ℝ) :
  Complex.normSq (1 - PhyslibQuantumMechanics.Bragg.ph θ) = 2 - 2 * Real.cos θ
```

### `PhyslibQuantumMechanics.Bell.amp_splitter`

Outcome amplitudes after the two splitters.

```lean
theorem PhyslibQuantumMechanics.Bell.amp_splitter (φA φB α : ℝ) (i j : Fin 2) :
  (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (PhyslibQuantumMechanics.Bragg.splitter φA)
          (PhyslibQuantumMechanics.Bragg.splitter φB)).mulVec
      (PhyslibQuantumMechanics.Bell.momentumPair α) (i, j) =
    ↑(√2 / 2) *
      (PhyslibQuantumMechanics.Bragg.splitter φA i 0 *
          PhyslibQuantumMechanics.Bragg.splitter φB j 0 +
        PhyslibQuantumMechanics.Bragg.ph α *
          (PhyslibQuantumMechanics.Bragg.splitter φA i 1 *
            PhyslibQuantumMechanics.Bragg.splitter φB j 1))
```

### `PhyslibQuantumMechanics.Bell.outProb_splitter`

The four outcome probabilities: `(1 ∓ cos(φ_A + φ_B - α))/4`.

```lean
theorem PhyslibQuantumMechanics.Bell.outProb_splitter (φA φB α : ℝ) (i j : Fin 2) :
  PhyslibQuantumMechanics.Bell.outProb (PhyslibQuantumMechanics.Bragg.splitter φA)
      (PhyslibQuantumMechanics.Bragg.splitter φB) (PhyslibQuantumMechanics.Bell.momentumPair α) i
      j =
    (1 - (if i = j then 1 else -1) * Real.cos (φA + φB - α)) / 4
```

### `PhyslibQuantumMechanics.Bell.corr_splitter`

**The Bell correlation**: `E(φ_A, φ_B) = -cos(φ_A + φ_B - α)`.

```lean
theorem PhyslibQuantumMechanics.Bell.corr_splitter (φA φB α : ℝ) :
  PhyslibQuantumMechanics.Bell.corr
      (PhyslibQuantumMechanics.Bell.outProb (PhyslibQuantumMechanics.Bragg.splitter φA)
        (PhyslibQuantumMechanics.Bragg.splitter φB) (PhyslibQuantumMechanics.Bell.momentumPair α)) =
    -Real.cos (φA + φB - α)
```

### `PhyslibQuantumMechanics.Bell.corr_pulses`

**The Bell correlation from the dynamics.** Each atom is driven by its own resonant pulse of
area `Ω t = π/2` and laser phase `φ_A`, `φ_B`; the pulse matrices are the solutions of the
Schrödinger equation (`Bragg.evol_apply_eq_pulse`).

```lean
theorem PhyslibQuantumMechanics.Bell.corr_pulses {ΩA ΩB tA tB : ℝ} (hA : 0 < ΩA) (hB : 0 < ΩB)
  (hAt : ΩA * tA = Real.pi / 2) (hBt : ΩB * tB = Real.pi / 2) (φA φB α : ℝ) :
  PhyslibQuantumMechanics.Bell.corr
      (PhyslibQuantumMechanics.Bell.outProb (PhyslibQuantumMechanics.Bragg.pulse ΩA 0 φA tA)
        (PhyslibQuantumMechanics.Bragg.pulse ΩB 0 φB tB)
        (PhyslibQuantumMechanics.Bell.momentumPair α)) =
    -Real.cos (φA + φB - α)
```

Hypotheses:

- `hA : 0 < ΩA`
- `hB : 0 < ΩB`
- `hAt : ΩA * tA = Real.pi / 2`
- `hBt : ΩB * tB = Real.pi / 2`

## B. The CHSH value of a cosine fringe

### `PhyslibQuantumMechanics.Bell.bellS`

The CHSH combination `E(a₀,b₀) + E(a₀,b₁) + E(a₁,b₀) - E(a₁,b₁)` of a correlation function.

```lean
def PhyslibQuantumMechanics.Bell.bellS (E : ℝ → ℝ → ℝ) (a₀ a₁ b₀ b₁ : ℝ) : ℝ
```

Definition:

```lean
def bellS (E : ℝ → ℝ → ℝ) (a₀ a₁ b₀ b₁ : ℝ) : ℝ := E a₀ b₀ + E a₀ b₁ + E a₁ b₀ - E a₁ b₁
```

### `PhyslibQuantumMechanics.Bell.chsh_pulses`

**`S = 2√2`** for the momentum-entangled pair, with Alice's laser phases `α, α + π/2` and Bob's
`3π/4, 5π/4`.

```lean
theorem PhyslibQuantumMechanics.Bell.chsh_pulses (α : ℝ) :
  PhyslibQuantumMechanics.Bell.bellS
      (fun φA φB =>
        PhyslibQuantumMechanics.Bell.corr
          (PhyslibQuantumMechanics.Bell.outProb (PhyslibQuantumMechanics.Bragg.splitter φA)
            (PhyslibQuantumMechanics.Bragg.splitter φB)
            (PhyslibQuantumMechanics.Bell.momentumPair α)))
      α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) =
    2 * √2
```

### `PhyslibQuantumMechanics.Bell.abs_bellS_cos_le`

No settings of a full-contrast fringe exceed `2√2`.

```lean
theorem PhyslibQuantumMechanics.Bell.abs_bellS_cos_le (α a₀ a₁ b₀ b₁ : ℝ) :
  |PhyslibQuantumMechanics.Bell.bellS (fun a b => -Real.cos (a + b - α)) a₀ a₁ b₀ b₁| ≤ 2 * √2
```

### `PhyslibQuantumMechanics.Bell.bellS_affine`

`bellS` of a fringe of visibility `V` plus a constant background `B` (a constant adds `2B`).

```lean
theorem PhyslibQuantumMechanics.Bell.bellS_affine (V B α a₀ a₁ b₀ b₁ : ℝ) :
  PhyslibQuantumMechanics.Bell.bellS (fun a b => V * -Real.cos (a + b - α) + B) a₀ a₁ b₀ b₁ =
    V * PhyslibQuantumMechanics.Bell.bellS (fun a b => -Real.cos (a + b - α)) a₀ a₁ b₀ b₁ + 2 * B
```

### `PhyslibQuantumMechanics.Bell.bellS_cos_max`

```lean
theorem PhyslibQuantumMechanics.Bell.bellS_cos_max (α : ℝ) :
  PhyslibQuantumMechanics.Bell.bellS (fun a b => -Real.cos (a + b - α)) α (α + Real.pi / 2)
      (3 * Real.pi / 4) (5 * Real.pi / 4) =
    2 * √2
```

### `PhyslibQuantumMechanics.Bell.exists_violation_affine_iff`

A fringe of visibility `V ≥ 0` on a background `B ≥ 0` violates `|S| ≤ 2` for some settings iff
`2√2 V + 2B > 2`.

```lean
theorem PhyslibQuantumMechanics.Bell.exists_violation_affine_iff {V B : ℝ} (hV : 0 ≤ V) (hB : 0 ≤ B)
  (α : ℝ) :
  (∃ a₀ a₁ b₀ b₁,
      2 <
        |PhyslibQuantumMechanics.Bell.bellS (fun a b => V * -Real.cos (a + b - α) + B) a₀ a₁ b₀
            b₁|) ↔
    1 < √2 * V + B
```

Hypotheses:

- `hV : 0 ≤ V`
- `hB : 0 ≤ B`

### `PhyslibQuantumMechanics.Bell.sqrt_two_mul_gt_one_iff`

```lean
theorem PhyslibQuantumMechanics.Bell.sqrt_two_mul_gt_one_iff (V : ℝ) : 1 < √2 * V ↔ 1 / √2 < V
```

### `PhyslibQuantumMechanics.Bell.exists_violation_iff`

**Visibility threshold**: a fringe `-V cos(φ_A + φ_B - α)` violates CHSH for some settings iff
`V > 1/√2`.

```lean
theorem PhyslibQuantumMechanics.Bell.exists_violation_iff {V : ℝ} (hV : 0 ≤ V) (α : ℝ) :
  (∃ a₀ a₁ b₀ b₁,
      2 < |PhyslibQuantumMechanics.Bell.bellS (fun a b => V * -Real.cos (a + b - α)) a₀ a₁ b₀ b₁|) ↔
    1 / √2 < V
```

Hypotheses:

- `hV : 0 ≤ V`

## C. Loss with every trial kept

### `PhyslibQuantumMechanics.Bell.Click`

Outcome of one side in one trial: detected in state `i`, or not detected.

```lean
abbrev PhyslibQuantumMechanics.Bell.Click : Type
```

Definition:

```lean
abbrev Click := Option (Fin 2)
```

### `PhyslibQuantumMechanics.Bell.lossyProb`

Outcome probabilities when Alice's atom is detected with probability `ηA`, Bob's with `ηB`,
independently of each other and of the outcome.

```lean
def PhyslibQuantumMechanics.Bell.lossyProb (ηA ηB : ℝ) (P : Fin 2 → Fin 2 → ℝ) :
  PhyslibQuantumMechanics.Bell.Click → PhyslibQuantumMechanics.Bell.Click → ℝ
```

Definition:

```lean
def lossyProb (ηA ηB : ℝ) (P : Fin 2 → Fin 2 → ℝ) : Click → Click → ℝ
  | some i, some j => ηA * ηB * P i j
  | some i, none => ηA * (1 - ηB) * ∑ j, P i j
  | none, some j => (1 - ηA) * ηB * ∑ i, P i j
  | none, none => (1 - ηA) * (1 - ηB) * ∑ i, ∑ j, P i j
```

### `PhyslibQuantumMechanics.Bell.value`

Value given to an outcome: `+1` for `|0⟩`, `-1` for `|1⟩`, `c` for no detection.

```lean
def PhyslibQuantumMechanics.Bell.value (c : ℝ) : PhyslibQuantumMechanics.Bell.Click → ℝ
```

Definition:

```lean
def value (c : ℝ) : Click → ℝ
  | some 0 => 1
  | some 1 => -1
  | none => c
```

### `PhyslibQuantumMechanics.Bell.abs_value_le_one`

```lean
theorem PhyslibQuantumMechanics.Bell.abs_value_le_one {c : ℝ} (hc : |c| ≤ 1)
  (x : PhyslibQuantumMechanics.Bell.Click) : |PhyslibQuantumMechanics.Bell.value c x| ≤ 1
```

Hypotheses:

- `hc : |c| ≤ 1`

### `PhyslibQuantumMechanics.Bell.trialCorr`

The correlation over **all** trials, a missing atom counting as `c`.

```lean
def PhyslibQuantumMechanics.Bell.trialCorr (ηA ηB c : ℝ) (P : Fin 2 → Fin 2 → ℝ) : ℝ
```

Definition:

```lean
def trialCorr (ηA ηB c : ℝ) (P : Fin 2 → Fin 2 → ℝ) : ℝ :=
  ∑ x, ∑ y, value c x * value c y * lossyProb ηA ηB P x y
```

### `PhyslibQuantumMechanics.Bell.lossyProb_sum`

```lean
theorem PhyslibQuantumMechanics.Bell.lossyProb_sum (ηA ηB : ℝ) (P : Fin 2 → Fin 2 → ℝ) :
  ∑ x, ∑ y, PhyslibQuantumMechanics.Bell.lossyProb ηA ηB P x y = ∑ i, ∑ j, P i j
```

### `PhyslibQuantumMechanics.Bell.trialCorr_eq`

General form: with single-side averages `m_A = ∑ⱼ (P₀ⱼ - P₁ⱼ)`, `m_B = ∑ᵢ (Pᵢ₀ - Pᵢ₁)`.

```lean
theorem PhyslibQuantumMechanics.Bell.trialCorr_eq (ηA ηB c : ℝ) (P : Fin 2 → Fin 2 → ℝ) :
  PhyslibQuantumMechanics.Bell.trialCorr ηA ηB c P =
    ηA * ηB * PhyslibQuantumMechanics.Bell.corr P +
        c * (ηA * (1 - ηB) * ∑ j, (P 0 j - P 1 j) + (1 - ηA) * ηB * ∑ i, (P i 0 - P i 1)) +
      c ^ 2 * ((1 - ηA) * (1 - ηB) * ∑ i, ∑ j, P i j)
```

### `PhyslibQuantumMechanics.Bell.trialCorr_splitter`

For the momentum-entangled pair the single-side averages vanish, so
`E = η_A η_B (-cos(φ_A + φ_B - α)) + c² (1 - η_A)(1 - η_B)`.

```lean
theorem PhyslibQuantumMechanics.Bell.trialCorr_splitter (ηA ηB c φA φB α : ℝ) :
  PhyslibQuantumMechanics.Bell.trialCorr ηA ηB c
      (PhyslibQuantumMechanics.Bell.outProb (PhyslibQuantumMechanics.Bragg.splitter φA)
        (PhyslibQuantumMechanics.Bragg.splitter φB) (PhyslibQuantumMechanics.Bell.momentumPair α)) =
    ηA * ηB * -Real.cos (φA + φB - α) + c ^ 2 * ((1 - ηA) * (1 - ηB))
```

### `PhyslibQuantumMechanics.Bell.exists_violation_one_iff`

**Missing atoms counted as `±1`.** A fringe of visibility `V` seen with efficiency `η` on both
sides, every trial kept, violates CHSH for some settings iff `η > 2/(1 + √2 V)`.

```lean
theorem PhyslibQuantumMechanics.Bell.exists_violation_one_iff {V η c : ℝ} (hV : 0 ≤ V) (hη : 0 < η)
  (hc : c ^ 2 = 1) (α : ℝ) :
  (∃ a₀ a₁ b₀ b₁,
      2 <
        |PhyslibQuantumMechanics.Bell.bellS
            (fun a b => η * η * (V * -Real.cos (a + b - α)) + c ^ 2 * ((1 - η) * (1 - η))) a₀ a₁ b₀
            b₁|) ↔
    2 / (1 + √2 * V) < η
```

Hypotheses:

- `hV : 0 ≤ V`
- `hη : 0 < η`
- `hc : c ^ 2 = 1`

### `PhyslibQuantumMechanics.Bell.threshold_one`

At full visibility the threshold is `2/(1 + √2) = 2(√2 - 1) ≈ 0.828`.

```lean
theorem PhyslibQuantumMechanics.Bell.threshold_one : 2 / (1 + √2 * 1) = 2 * (√2 - 1)
```

### `PhyslibQuantumMechanics.Bell.exists_violation_zero_iff`

**Missing atoms counted as `0`.** Violation for some settings iff `V η² > 1/√2`.

```lean
theorem PhyslibQuantumMechanics.Bell.exists_violation_zero_iff {V η : ℝ} (hV : 0 ≤ V) (α : ℝ) :
  (∃ a₀ a₁ b₀ b₁,
      2 <
        |PhyslibQuantumMechanics.Bell.bellS
            (fun a b => η * η * (V * -Real.cos (a + b - α)) + 0 ^ 2 * ((1 - η) * (1 - η))) a₀ a₁ b₀
            b₁|) ↔
    1 / √2 < V * η ^ 2
```

Hypotheses:

- `hV : 0 ≤ V`

## D. Loss with only coincidences kept, and fair sampling

### `PhyslibQuantumMechanics.Bell.coincCorr`

The correlation normalised by the number of coincidences.

```lean
def PhyslibQuantumMechanics.Bell.coincCorr (ηA ηB : ℝ) (P : Fin 2 → Fin 2 → ℝ) : ℝ
```

Definition:

```lean
noncomputable def coincCorr (ηA ηB : ℝ) (P : Fin 2 → Fin 2 → ℝ) : ℝ :=
  corr (fun i j => lossyProb ηA ηB P (some i) (some j)) /
    ∑ i, ∑ j, lossyProb ηA ηB P (some i) (some j)
```

### `PhyslibQuantumMechanics.Bell.coincCorr_eq`

**Normalised coincidences do not see the efficiency.** This is why a violation claimed from
them rests on fair sampling.

```lean
theorem PhyslibQuantumMechanics.Bell.coincCorr_eq {ηA ηB : ℝ} (hA : ηA ≠ 0) (hB : ηB ≠ 0)
  {P : Fin 2 → Fin 2 → ℝ} (hP : ∑ i, ∑ j, P i j = 1) :
  PhyslibQuantumMechanics.Bell.coincCorr ηA ηB P = PhyslibQuantumMechanics.Bell.corr P
```

Hypotheses:

- `hA : ηA ≠ 0`
- `hB : ηB ≠ 0`
- `hP : ∑ i, ∑ j, P i j = 1`

### `PhyslibQuantumMechanics.Bell.abs_chsh_le_two_mul`

Pointwise CHSH bound for quantities bounded by `P` and `Q` instead of `1`.

```lean
theorem PhyslibQuantumMechanics.Bell.abs_chsh_le_two_mul {P Q x₀ x₁ y₀ y₁ : ℝ} (hx₀ : |x₀| ≤ P)
  (hx₁ : |x₁| ≤ P) (hy₀ : |y₀| ≤ Q) (hy₁ : |y₁| ≤ Q) :
  |PhyslibQuantumMechanics.CHSH.chsh x₀ x₁ y₀ y₁| ≤ 2 * (P * Q)
```

Hypotheses:

- `hx₀ : |x₀| ≤ P`
- `hx₁ : |x₁| ≤ P`
- `hy₀ : |y₀| ≤ Q`
- `hy₁ : |y₁| ≤ Q`

### `PhyslibQuantumMechanics.Bell.abs_chsh_intensity_le_two`

**The local bound for normalised number correlations, under fair sampling.** In a local
hidden-variable model let `p s ω, m s ω ≥ 0` be the numbers Alice detects in her two outputs at
setting `s`, and `p', m'` Bob's. **Fair sampling** (`hA`, `hB`): the total detected on each side,
`I_A ω` and `I_B ω`, does not depend on the setting. Then the correlations
`E(s, t) = ⟨(p - m)(p' - m')⟩ / ⟨(p + m)(p' + m')⟩` satisfy `|S| ≤ 2`.

```lean
theorem PhyslibQuantumMechanics.Bell.abs_chsh_intensity_le_two.{u_1} {Λ : Type u_1} [MeasurableSpace Λ]
  (μ : MeasureTheory.Measure Λ) {p m p' m' : Fin 2 → Λ → ℝ} {IA IB : Λ → ℝ}
  (mp : ∀ (s : Fin 2), MeasureTheory.AEStronglyMeasurable (p s) μ)
  (mm : ∀ (s : Fin 2), MeasureTheory.AEStronglyMeasurable (m s) μ)
  (mp' : ∀ (s : Fin 2), MeasureTheory.AEStronglyMeasurable (p' s) μ)
  (mm' : ∀ (s : Fin 2), MeasureTheory.AEStronglyMeasurable (m' s) μ)
  (hp : ∀ (s : Fin 2) (ω : Λ), 0 ≤ p s ω) (hm : ∀ (s : Fin 2) (ω : Λ), 0 ≤ m s ω)
  (hp' : ∀ (s : Fin 2) (ω : Λ), 0 ≤ p' s ω) (hm' : ∀ (s : Fin 2) (ω : Λ), 0 ≤ m' s ω)
  (hA : ∀ (s : Fin 2) (ω : Λ), p s ω + m s ω = IA ω)
  (hB : ∀ (s : Fin 2) (ω : Λ), p' s ω + m' s ω = IB ω)
  (hint : MeasureTheory.Integrable (fun ω => IA ω * IB ω) μ) (hpos : 0 < ∫ (ω : Λ), IA ω * IB ω ∂μ)
  {E : Fin 2 → Fin 2 → ℝ}
  (hE :
    ∀ (s t : Fin 2),
      E s t =
        (∫ (ω : Λ), (p s ω - m s ω) * (p' t ω - m' t ω) ∂μ) /
          ∫ (ω : Λ), (p s ω + m s ω) * (p' t ω + m' t ω) ∂μ) :
  |E 0 0 + E 0 1 + E 1 0 - E 1 1| ≤ 2
```

Hypotheses:

- `mp : ∀ (s : Fin 2), MeasureTheory.AEStronglyMeasurable (p s) μ`
- `mm : ∀ (s : Fin 2), MeasureTheory.AEStronglyMeasurable (m s) μ`
- `mp' : ∀ (s : Fin 2), MeasureTheory.AEStronglyMeasurable (p' s) μ`
- `mm' : ∀ (s : Fin 2), MeasureTheory.AEStronglyMeasurable (m' s) μ`
- `hp : ∀ (s : Fin 2) (ω : Λ), 0 ≤ p s ω`
- `hm : ∀ (s : Fin 2) (ω : Λ), 0 ≤ m s ω`
- `hp' : ∀ (s : Fin 2) (ω : Λ), 0 ≤ p' s ω`
- `hm' : ∀ (s : Fin 2) (ω : Λ), 0 ≤ m' s ω`
- `hA : ∀ (s : Fin 2) (ω : Λ), p s ω + m s ω = IA ω`
- `hB : ∀ (s : Fin 2) (ω : Λ), p' s ω + m' s ω = IB ω`
- `hint : MeasureTheory.Integrable (fun ω => IA ω * IB ω) μ`
- `hpos : 0 < ∫ (ω : Λ), IA ω * IB ω ∂μ`
- `hE : ∀ (s t : Fin 2), E s t = (∫ (ω : Λ), (p s ω - m s ω) * (p' t ω - m' t ω) ∂μ) / ∫ (ω : Λ), (p s ω + m s ω) * (p' t ω + m' t ω) ∂μ`
