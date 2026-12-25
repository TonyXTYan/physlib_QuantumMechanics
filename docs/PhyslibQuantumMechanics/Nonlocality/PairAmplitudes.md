# The CHSH value of any state from its pair amplitudes

Module `PhyslibQuantumMechanics.Nonlocality.PairAmplitudes`, source [`PhyslibQuantumMechanics/Nonlocality/PairAmplitudes.lean`](../../../PhyslibQuantumMechanics/Nonlocality/PairAmplitudes.lean).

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

## A. Pair amplitudes and coincidence rates

### `PhyslibQuantumMechanics.Bell.pairAmp`

The pair amplitudes `Φ k l = A_k B_l ψ` of a state.

```lean
def PhyslibQuantumMechanics.Bell.pairAmp.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (A B : Fin 2 → Module.End ℂ E) (ψ : E) (k l : Fin 2) : E
```

Definition:

```lean
def pairAmp (A B : Fin 2 → Module.End ℂ E) (ψ : E) (k l : Fin 2) : E := A k (B l ψ)
```

### `PhyslibQuantumMechanics.Bell.mix`

The pair amplitudes behind the splitters, `∑ U i k V j l Φ k l`.

```lean
def PhyslibQuantumMechanics.Bell.mix.{u_1} {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (U V : Matrix (Fin 2) (Fin 2) ℂ) (Φ : Fin 2 → Fin 2 → E) (i j : Fin 2) : E
```

Definition:

```lean
noncomputable def mix (U V : Matrix (Fin 2) (Fin 2) ℂ) (Φ : Fin 2 → Fin 2 → E) (i j : Fin 2) : E :=
  ∑ k, ∑ l, (U i k * V j l) • Φ k l
```

### `PhyslibQuantumMechanics.Bell.mix_pairAmp`

The splitters act on the operators: `(∑ U i k A_k)(∑ V j l B_l) ψ`.

```lean
theorem PhyslibQuantumMechanics.Bell.mix_pairAmp.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (U V : Matrix (Fin 2) (Fin 2) ℂ) (A B : Fin 2 → Module.End ℂ E) (ψ : E)
  (i j : Fin 2) :
  PhyslibQuantumMechanics.Bell.mix U V (PhyslibQuantumMechanics.Bell.pairAmp A B ψ) i j =
    (∑ k, U i k • A k) ((∑ l, V j l • B l) ψ)
```

### `PhyslibQuantumMechanics.Bell.pairRate`

The coincidence rate `R i j` behind the splitters.

```lean
def PhyslibQuantumMechanics.Bell.pairRate.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (U V : Matrix (Fin 2) (Fin 2) ℂ) (Φ : Fin 2 → Fin 2 → E) (i j : Fin 2) : ℝ
```

Definition:

```lean
noncomputable def pairRate (U V : Matrix (Fin 2) (Fin 2) ℂ) (Φ : Fin 2 → Fin 2 → E)
    (i j : Fin 2) : ℝ := ‖mix U V Φ i j‖ ^ 2
```

### `PhyslibQuantumMechanics.Bell.pairRate_complex`

For one pair, with a state in `ℂ² ⊗ ℂ²`, the rates are the outcome probabilities.

```lean
theorem PhyslibQuantumMechanics.Bell.pairRate_complex (U V : Matrix (Fin 2) (Fin 2) ℂ)
  (Ψ : PhyslibQuantumMechanics.Bell.PairState) (i j : Fin 2) :
  PhyslibQuantumMechanics.Bell.pairRate U V (fun k l => Ψ (k, l)) i j =
    PhyslibQuantumMechanics.Bell.outProb U V Ψ i j
```

### `PhyslibQuantumMechanics.Bell.pairTotal`

All pairs, `N = ∑ ‖Φ k l‖²`.

```lean
def PhyslibQuantumMechanics.Bell.pairTotal.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  (Φ : Fin 2 → Fin 2 → E) : ℝ
```

Definition:

```lean
noncomputable def pairTotal (Φ : Fin 2 → Fin 2 → E) : ℝ := ∑ k, ∑ l, ‖Φ k l‖ ^ 2
```

### `PhyslibQuantumMechanics.Bell.pairCorr`

The correlation normalised by the coincidences found, behind splitters with phases `φA`,
`φB`.

```lean
def PhyslibQuantumMechanics.Bell.pairCorr.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (Φ : Fin 2 → Fin 2 → E) (φA φB : ℝ) : ℝ
```

Definition:

```lean
noncomputable def pairCorr (Φ : Fin 2 → Fin 2 → E) (φA φB : ℝ) : ℝ :=
  corr (pairRate (splitter φA) (splitter φB) Φ) /
    ∑ i, ∑ j, pairRate (splitter φA) (splitter φB) Φ i j
```

## B. The correlation

### `PhyslibQuantumMechanics.Bell.sum_diff`

Four vectors added with signs: the sum of the squared norms and the correlation.

```lean
theorem PhyslibQuantumMechanics.Bell.sum_diff.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (a b c d : E) :
  ‖(1 / 2) • (a + b + c + d)‖ ^ 2 + ‖(1 / 2) • (a - b + c - d)‖ ^ 2 +
          ‖(1 / 2) • (a + b - c - d)‖ ^ 2 +
        ‖(1 / 2) • (a - b - c + d)‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 ∧
    ‖(1 / 2) • (a + b + c + d)‖ ^ 2 - ‖(1 / 2) • (a - b + c - d)‖ ^ 2 -
          ‖(1 / 2) • (a + b - c - d)‖ ^ 2 +
        ‖(1 / 2) • (a - b - c + d)‖ ^ 2 =
      2 * (inner ℂ a d).re + 2 * (inner ℂ b c).re
```

### `PhyslibQuantumMechanics.Bell.mix_splitter`

The four amplitudes behind the splitters, up to a phase.

```lean
theorem PhyslibQuantumMechanics.Bell.mix_splitter.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (Φ : Fin 2 → Fin 2 → E) (φA φB : ℝ) :
  have b := (-Complex.I * PhyslibQuantumMechanics.Bragg.ph (-φB)) • Φ 0 1;
  have c := (-Complex.I * PhyslibQuantumMechanics.Bragg.ph (-φA)) • Φ 1 0;
  have d :=
    -(PhyslibQuantumMechanics.Bragg.ph (-φA) * PhyslibQuantumMechanics.Bragg.ph (-φB)) • Φ 1 1;
  PhyslibQuantumMechanics.Bell.mix (PhyslibQuantumMechanics.Bragg.splitter φA)
        (PhyslibQuantumMechanics.Bragg.splitter φB) Φ 0 0 =
      (1 / 2) • (Φ 0 0 + b + c + d) ∧
    PhyslibQuantumMechanics.Bell.mix (PhyslibQuantumMechanics.Bragg.splitter φA)
          (PhyslibQuantumMechanics.Bragg.splitter φB) Φ 0 1 =
        (-Complex.I * PhyslibQuantumMechanics.Bragg.ph φB) • (1 / 2) • (Φ 0 0 - b + c - d) ∧
      PhyslibQuantumMechanics.Bell.mix (PhyslibQuantumMechanics.Bragg.splitter φA)
            (PhyslibQuantumMechanics.Bragg.splitter φB) Φ 1 0 =
          (-Complex.I * PhyslibQuantumMechanics.Bragg.ph φA) • (1 / 2) • (Φ 0 0 + b - c - d) ∧
        PhyslibQuantumMechanics.Bell.mix (PhyslibQuantumMechanics.Bragg.splitter φA)
            (PhyslibQuantumMechanics.Bragg.splitter φB) Φ 1 1 =
          -(PhyslibQuantumMechanics.Bragg.ph φA * PhyslibQuantumMechanics.Bragg.ph φB) •
            (1 / 2) • (Φ 0 0 - b - c + d)
```

### `PhyslibQuantumMechanics.Bell.sum_pairRate_splitter`

The splitters don't change the number of coincidences.

```lean
theorem PhyslibQuantumMechanics.Bell.sum_pairRate_splitter.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (Φ : Fin 2 → Fin 2 → E) (φA φB : ℝ) :
  ∑ i,
      ∑ j,
        PhyslibQuantumMechanics.Bell.pairRate (PhyslibQuantumMechanics.Bragg.splitter φA)
          (PhyslibQuantumMechanics.Bragg.splitter φB) Φ i j =
    PhyslibQuantumMechanics.Bell.pairTotal Φ
```

### `PhyslibQuantumMechanics.Bell.pairCorr_splitter`

**The correlation of any state behind two splitters.** The first term comes from the crossed
amplitudes `Φ₀₁`, `Φ₁₀` and is absent for pairs that are only in `(0, 0)` or `(1, 1)`.

```lean
theorem PhyslibQuantumMechanics.Bell.pairCorr_splitter.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (Φ : Fin 2 → Fin 2 → E) (φA φB : ℝ) :
  PhyslibQuantumMechanics.Bell.pairCorr Φ φA φB =
    (2 * (PhyslibQuantumMechanics.Bragg.ph (φB - φA) * inner ℂ (Φ 0 1) (Φ 1 0)).re -
        2 * (PhyslibQuantumMechanics.Bragg.ph (-(φA + φB)) * inner ℂ (Φ 0 0) (Φ 1 1)).re) /
      PhyslibQuantumMechanics.Bell.pairTotal Φ
```

### `PhyslibQuantumMechanics.Bell.pairCorr_momentumPair`

One momentum-entangled pair gives back `E = -cos(φ_A + φ_B - α)`, as in `corr_splitter`.

```lean
theorem PhyslibQuantumMechanics.Bell.pairCorr_momentumPair (α φA φB : ℝ) :
  PhyslibQuantumMechanics.Bell.pairCorr
      (fun k l => PhyslibQuantumMechanics.Bell.momentumPair α (k, l)) φA φB =
    -Real.cos (φA + φB - α)
```

## C. The CHSH value

### `PhyslibQuantumMechanics.Bell.re_ph_mul`

```lean
theorem PhyslibQuantumMechanics.Bell.re_ph_mul (θ : ℝ) (z : ℂ) :
  (PhyslibQuantumMechanics.Bragg.ph θ * z).re = Real.cos θ * z.re - Real.sin θ * z.im
```

### `PhyslibQuantumMechanics.Bell.bellS_pairCorr`

**The CHSH value of any state**, with Alice's phases `α, α + π/2` and Bob's `3π/4, 5π/4`:
`S = 2√2 · 2 Re(e^{-iα} ⟨Φ₀₀, Φ₁₁⟩) / N`. The crossed coincidences enter only through `N`.

```lean
theorem PhyslibQuantumMechanics.Bell.bellS_pairCorr.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (Φ : Fin 2 → Fin 2 → E) (α : ℝ) :
  PhyslibQuantumMechanics.Bell.bellS (PhyslibQuantumMechanics.Bell.pairCorr Φ) α (α + Real.pi / 2)
      (3 * Real.pi / 4) (5 * Real.pi / 4) =
    2 * √2 *
      (2 * (PhyslibQuantumMechanics.Bragg.ph (-α) * inner ℂ (Φ 0 0) (Φ 1 1)).re /
        PhyslibQuantumMechanics.Bell.pairTotal Φ)
```

### `PhyslibQuantumMechanics.Bell.two_sqrt_two_sub_bellS`

**How far `S` is below `2√2`.** Crossed coincidences lower it, and so does any difference
between the two pair amplitudes.

```lean
theorem PhyslibQuantumMechanics.Bell.two_sqrt_two_sub_bellS.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (Φ : Fin 2 → Fin 2 → E) (h : PhyslibQuantumMechanics.Bell.pairTotal Φ ≠ 0)
  (α : ℝ) :
  2 * √2 -
      PhyslibQuantumMechanics.Bell.bellS (PhyslibQuantumMechanics.Bell.pairCorr Φ) α
        (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) =
    2 * √2 *
      ((‖Φ 0 0 - PhyslibQuantumMechanics.Bragg.ph (-α) • Φ 1 1‖ ^ 2 + ‖Φ 0 1‖ ^ 2 + ‖Φ 1 0‖ ^ 2) /
        PhyslibQuantumMechanics.Bell.pairTotal Φ)
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Bell.pairTotal Φ ≠ 0`

### `PhyslibQuantumMechanics.Bell.pairTotal_nonneg`

```lean
theorem PhyslibQuantumMechanics.Bell.pairTotal_nonneg.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  (Φ : Fin 2 → Fin 2 → E) : 0 ≤ PhyslibQuantumMechanics.Bell.pairTotal Φ
```

### `PhyslibQuantumMechanics.Bell.bellS_pairCorr_le`

At these phases no state exceeds `2√2`, however many particles it has.

```lean
theorem PhyslibQuantumMechanics.Bell.bellS_pairCorr_le.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (Φ : Fin 2 → Fin 2 → E) (α : ℝ) :
  PhyslibQuantumMechanics.Bell.bellS (PhyslibQuantumMechanics.Bell.pairCorr Φ) α (α + Real.pi / 2)
      (3 * Real.pi / 4) (5 * Real.pi / 4) ≤
    2 * √2
```

### `PhyslibQuantumMechanics.Bell.exists_bellS_eq`

With Alice's phase matched to the state, `S = 2√2 · 2 |⟨Φ₀₀, Φ₁₁⟩| / N`.

```lean
theorem PhyslibQuantumMechanics.Bell.exists_bellS_eq.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (Φ : Fin 2 → Fin 2 → E) :
  ∃ α,
    PhyslibQuantumMechanics.Bell.bellS (PhyslibQuantumMechanics.Bell.pairCorr Φ) α (α + Real.pi / 2)
        (3 * Real.pi / 4) (5 * Real.pi / 4) =
      2 * √2 * (2 * ‖inner ℂ (Φ 0 0) (Φ 1 1)‖ / PhyslibQuantumMechanics.Bell.pairTotal Φ)
```
