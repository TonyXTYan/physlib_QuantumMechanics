# A Bell test with unresolved modes

Module `PhyslibQuantumMechanics.Nonlocality.MultimodeBell`, source [`PhyslibQuantumMechanics/Nonlocality/MultimodeBell.lean`](../../../PhyslibQuantumMechanics/Nonlocality/MultimodeBell.lean).

## Overview

A pair of detectors can register many distinguishable modes without recording
which one fired. Add their coincidence counts in each output, then form the
correlation. The resulting CHSH value is a mean over modes weighted by the
number of detected coincidences. Averaging the correlations with equal weights
can give a different answer.

## Key results

* `total_pos`, `sum_counts` give a positive, setting-independent total as soon
  as one populated mode is accepted.
* `observed_average`, `bellS_average` derive the mean from the four output
  counts. Dark modes have zero weight.
* `observed_scale` shows that a common change of efficiency cancels.
* `abs_bellS_le_of_modes` transfers a uniform bound to the measured value.
* `local_bound` proves the local bound under fair sampling for a finite
  mixture of local intensities.
* `bellS_coherence`, `exists_phase` give the value at standard settings and
  the effect of matching a common phase to the sum of the coherences.
* `opposite_cancel`, `unweighted_cancel`, `unequal_violation` compare two
  modes of opposite phase. Their unweighted mean is zero when both are
  bright. When the first mode gives nine times as many counts as the second,
  the standard settings give S > 2.

## Hypotheses

The two splitters are balanced. Each unresolved mode has four input pair
amplitudes, in the sense of `Bell.pairAmp`. The finite set of modes adds
incoherently. The response η is nonnegative, may vary with the mode and
is the same for all settings and output ports. A physical correlation needs
a positive total. The four settings are common to all modes.

This is a coincidence-conditioned test. A local bound of two requires fair
sampling. In the local intensity model of `Bell.abs_chsh_intensity_le_two`,
each side's detected total must be independent of its setting for each hidden
variable. A constant mean coincidence total alone does not establish this.

### `PhyslibQuantumMechanics.Bell.Unresolved.counts`

Detected coincidence counts in the output ports `i` and `j`.

```lean
def PhyslibQuantumMechanics.Bell.Unresolved.counts.{u_1, u_2} {ι : Type u_1} {E : Type u_2} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] (η : ι → ℝ) (Φ : ι → Fin 2 → Fin 2 → E) (a b : ℝ)
  (i j : Fin 2) : ℝ
```

Definition:

```lean
def counts (a b : ℝ) (i j : Fin 2) : ℝ :=
  ∑ k, η k * pairRate (splitter a) (splitter b) (Φ k) i j
```

### `PhyslibQuantumMechanics.Bell.Unresolved.total`

Total accepted intensity, expressed in terms of the incoming modes.

```lean
def PhyslibQuantumMechanics.Bell.Unresolved.total.{u_1, u_2} {ι : Type u_1} {E : Type u_2} [Fintype ι]
  [NormedAddCommGroup E] (η : ι → ℝ) (Φ : ι → Fin 2 → Fin 2 → E) : ℝ
```

Definition:

```lean
def total : ℝ := ∑ k, η k * pairTotal (Φ k)
```

### `PhyslibQuantumMechanics.Bell.Unresolved.observed`

Correlation of the four accumulated counts.

```lean
def PhyslibQuantumMechanics.Bell.Unresolved.observed.{u_1, u_2} {ι : Type u_1} {E : Type u_2}
  [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E] (η : ι → ℝ) (Φ : ι → Fin 2 → Fin 2 → E)
  (a b : ℝ) : ℝ
```

Definition:

```lean
def observed (a b : ℝ) : ℝ :=
  corr (counts η Φ a b) / ∑ i, ∑ j, counts η Φ a b i j
```

### `PhyslibQuantumMechanics.Bell.Unresolved.weight`

Fraction of all detected coincidences due to a particular mode.

```lean
def PhyslibQuantumMechanics.Bell.Unresolved.weight.{u_1, u_2} {ι : Type u_1} {E : Type u_2} [Fintype ι]
  [NormedAddCommGroup E] (η : ι → ℝ) (Φ : ι → Fin 2 → Fin 2 → E) (k : ι) : ℝ
```

Definition:

```lean
def weight (k : ι) : ℝ := η k * pairTotal (Φ k) / total η Φ
```

### `PhyslibQuantumMechanics.Bell.Unresolved.sum_counts`

Both splitters conserve total intensity, so the denominator is independent
of the two phases.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.sum_counts.{u_1, u_2} {ι : Type u_1} {E : Type u_2}
  [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E] (η : ι → ℝ) (Φ : ι → Fin 2 → Fin 2 → E)
  (a b : ℝ) :
  ∑ i, ∑ j, PhyslibQuantumMechanics.Bell.Unresolved.counts η Φ a b i j =
    PhyslibQuantumMechanics.Bell.Unresolved.total η Φ
```

### `PhyslibQuantumMechanics.Bell.Unresolved.total_nonneg`

Nonnegative mode responses give a nonnegative total count.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.total_nonneg.{u_1, u_2} {ι : Type u_1} {E : Type u_2}
  [Fintype ι] [NormedAddCommGroup E] {η : ι → ℝ} (hη : ∀ (k : ι), 0 ≤ η k)
  (Φ : ι → Fin 2 → Fin 2 → E) : 0 ≤ PhyslibQuantumMechanics.Bell.Unresolved.total η Φ
```

Hypotheses:

- `hη : ∀ (k : ι), 0 ≤ η k`

### `PhyslibQuantumMechanics.Bell.Unresolved.total_pos`

A single accepted mode of positive intensity suffices for a positive
normalisation. The other modes may have zero intensity.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.total_pos.{u_1, u_2} {ι : Type u_1} {E : Type u_2}
  [Fintype ι] [NormedAddCommGroup E] {η : ι → ℝ} {Φ : ι → Fin 2 → Fin 2 → E}
  (hη : ∀ (k : ι), 0 ≤ η k) {k : ι} (hk : 0 < η k)
  (hΦ : 0 < PhyslibQuantumMechanics.Bell.pairTotal (Φ k)) :
  0 < PhyslibQuantumMechanics.Bell.Unresolved.total η Φ
```

Hypotheses:

- `hη : ∀ (k : ι), 0 ≤ η k`
- `hk : 0 < η k`
- `hΦ : 0 < PhyslibQuantumMechanics.Bell.pairTotal (Φ k)`

### `PhyslibQuantumMechanics.Bell.Unresolved.weight_nonneg`

Each mode contributes a nonnegative fraction of the coincidences.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.weight_nonneg.{u_1, u_2} {ι : Type u_1} {E : Type u_2}
  [Fintype ι] [NormedAddCommGroup E] {η : ι → ℝ} (hη : ∀ (k : ι), 0 ≤ η k)
  (Φ : ι → Fin 2 → Fin 2 → E) (k : ι) : 0 ≤ PhyslibQuantumMechanics.Bell.Unresolved.weight η Φ k
```

Hypotheses:

- `hη : ∀ (k : ι), 0 ≤ η k`

### `PhyslibQuantumMechanics.Bell.Unresolved.sum_weight`

The mode weights sum to one in a populated sample.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.sum_weight.{u_1, u_2} {ι : Type u_1} {E : Type u_2}
  [Fintype ι] [NormedAddCommGroup E] {η : ι → ℝ} {Φ : ι → Fin 2 → Fin 2 → E}
  (hT : 0 < PhyslibQuantumMechanics.Bell.Unresolved.total η Φ) :
  ∑ k, PhyslibQuantumMechanics.Bell.Unresolved.weight η Φ k = 1
```

Hypotheses:

- `hT : 0 < PhyslibQuantumMechanics.Bell.Unresolved.total η Φ`

### `PhyslibQuantumMechanics.Bell.Unresolved.observed_average`

The observed correlation is the mean with coincidence weights, including
when some modes are dark.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.observed_average.{u_1, u_2} {ι : Type u_1} {E : Type u_2}
  [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E] (η : ι → ℝ) (Φ : ι → Fin 2 → Fin 2 → E)
  (a b : ℝ) :
  PhyslibQuantumMechanics.Bell.Unresolved.observed η Φ a b =
    ∑ k,
      PhyslibQuantumMechanics.Bell.Unresolved.weight η Φ k *
        PhyslibQuantumMechanics.Bell.pairCorr (Φ k) a b
```

### `PhyslibQuantumMechanics.Bell.Unresolved.bellS_average`

The weights do not change with the settings, so the same average applies
to the whole CHSH combination for any four phases.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.bellS_average.{u_1, u_2} {ι : Type u_1} {E : Type u_2}
  [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E] (η : ι → ℝ) (Φ : ι → Fin 2 → Fin 2 → E)
  (a₀ a₁ b₀ b₁ : ℝ) :
  PhyslibQuantumMechanics.Bell.bellS (PhyslibQuantumMechanics.Bell.Unresolved.observed η Φ) a₀ a₁ b₀
      b₁ =
    ∑ k,
      PhyslibQuantumMechanics.Bell.Unresolved.weight η Φ k *
        PhyslibQuantumMechanics.Bell.bellS (PhyslibQuantumMechanics.Bell.pairCorr (Φ k)) a₀ a₁ b₀ b₁
```

### `PhyslibQuantumMechanics.Bell.Unresolved.observed_scale`

Scaling every acceptance by one positive factor leaves the correlation
unchanged. Independent uniform efficiencies enter through their product.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.observed_scale.{u_1, u_2} {ι : Type u_1} {E : Type u_2}
  [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E] (η : ι → ℝ) (Φ : ι → Fin 2 → Fin 2 → E)
  {r : ℝ} (hr : 0 < r) :
  PhyslibQuantumMechanics.Bell.Unresolved.observed (fun k => r * η k) Φ =
    PhyslibQuantumMechanics.Bell.Unresolved.observed η Φ
```

Hypotheses:

- `hr : 0 < r`

### `PhyslibQuantumMechanics.Bell.Unresolved.abs_bellS_le_of_modes`

In particular, modes with `|S| ≤ 2` at the chosen settings cannot yield a
violation by pooling their counts with a fixed nonnegative response.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.abs_bellS_le_of_modes.{u_1, u_2} {ι : Type u_1}
  {E : Type u_2} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E] {η : ι → ℝ}
  {Φ : ι → Fin 2 → Fin 2 → E} (hη : ∀ (k : ι), 0 ≤ η k)
  (hT : 0 < PhyslibQuantumMechanics.Bell.Unresolved.total η Φ) {a₀ a₁ b₀ b₁ c : ℝ}
  (h :
    ∀ (k : ι),
      0 < PhyslibQuantumMechanics.Bell.Unresolved.weight η Φ k →
        |PhyslibQuantumMechanics.Bell.bellS (PhyslibQuantumMechanics.Bell.pairCorr (Φ k)) a₀ a₁ b₀
              b₁| ≤
          c) :
  |PhyslibQuantumMechanics.Bell.bellS (PhyslibQuantumMechanics.Bell.Unresolved.observed η Φ) a₀ a₁
        b₀ b₁| ≤
    c
```

Hypotheses:

- `hη : ∀ (k : ι), 0 ≤ η k`
- `hT : 0 < PhyslibQuantumMechanics.Bell.Unresolved.total η Φ`
- `h : ∀ (k : ι), 0 < PhyslibQuantumMechanics.Bell.Unresolved.weight η Φ k → |PhyslibQuantumMechanics.Bell.bellS (PhyslibQuantumMechanics.Bell.pairCorr (Φ k)) a₀ a₁ b₀ b₁| ≤ c`

## Fair sampling

### `PhyslibQuantumMechanics.Bell.Unresolved.local_bound`

**Local bound for a finite mixture.** Suppose that the four observed
tables arise from local nonnegative intensities with fixed weights. A label
can specify both a hidden variable and an unresolved mode. For each label,
the sum of the two outputs on each side is assumed to be independent of
the local setting. No normalisation of the mixture weights is needed.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.local_bound.{u_1, u_2, u_3} {ι : Type u_1} {E : Type u_2}
  [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E] {η : ι → ℝ} {Φ : ι → Fin 2 → Fin 2 → E}
  (hT : 0 < PhyslibQuantumMechanics.Bell.Unresolved.total η Φ) (a b : Fin 2 → ℝ) {Λ : Type u_3}
  [Fintype Λ] (w : Λ → ℝ) (A B : Λ → Fin 2 → Fin 2 → ℝ) (hw : ∀ (k : Λ), 0 ≤ w k)
  (hA : ∀ (k : Λ) (s i : Fin 2), 0 ≤ A k s i) (hB : ∀ (k : Λ) (s i : Fin 2), 0 ≤ B k s i)
  {P Q : Λ → ℝ} (hp : ∀ (k : Λ) (s : Fin 2), A k s 0 + A k s 1 = P k)
  (hq : ∀ (k : Λ) (s : Fin 2), B k s 0 + B k s 1 = Q k)
  (hmodel :
    ∀ (s t i j : Fin 2),
      PhyslibQuantumMechanics.Bell.Unresolved.counts η Φ (a s) (b t) i j =
        ∑ k, w k * (A k s i * B k t j)) :
  |PhyslibQuantumMechanics.Bell.bellS (PhyslibQuantumMechanics.Bell.Unresolved.observed η Φ) (a 0)
        (a 1) (b 0) (b 1)| ≤
    2
```

Hypotheses:

- `hT : 0 < PhyslibQuantumMechanics.Bell.Unresolved.total η Φ`
- `hw : ∀ (k : Λ), 0 ≤ w k`
- `hA : ∀ (k : Λ) (s i : Fin 2), 0 ≤ A k s i`
- `hB : ∀ (k : Λ) (s i : Fin 2), 0 ≤ B k s i`
- `hp : ∀ (k : Λ) (s : Fin 2), A k s 0 + A k s 1 = P k`
- `hq : ∀ (k : Λ) (s : Fin 2), B k s 0 + B k s 1 = Q k`
- `hmodel : ∀ (s t i j : Fin 2), PhyslibQuantumMechanics.Bell.Unresolved.counts η Φ (a s) (b t) i j = ∑ k, w k * (A k s i * B k t j)`

## The same experiment in a direct sum

### `PhyslibQuantumMechanics.Bell.Unresolved.ensemble`

Keep the unresolved label as an orthogonal component of the wave.
Multiplication by √η gives each component the correct count weight.

```lean
def PhyslibQuantumMechanics.Bell.Unresolved.ensemble.{u_1, u_2} {ι : Type u_1} {E : Type u_2}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] (η : ι → ℝ) (Φ : ι → Fin 2 → Fin 2 → E)
  (i j : Fin 2) : PiLp 2 fun x => E
```

Definition:

```lean
def ensemble (i j : Fin 2) : PiLp 2 (fun _ : ι => E) :=
  WithLp.toLp 2 fun k => ((√(η k) : ℝ) : ℂ) • Φ k i j
```

### `PhyslibQuantumMechanics.Bell.Unresolved.mix_ensemble`

Mixing commutes with retaining the label as an orthogonal component.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.mix_ensemble.{u_1, u_2} {ι : Type u_1} {E : Type u_2}
  [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E] (η : ι → ℝ) (Φ : ι → Fin 2 → Fin 2 → E)
  (a b : ℝ) (i j : Fin 2) (k : ι) :
  (PhyslibQuantumMechanics.Bell.mix (PhyslibQuantumMechanics.Bragg.splitter a)
          (PhyslibQuantumMechanics.Bragg.splitter b)
          (PhyslibQuantumMechanics.Bell.Unresolved.ensemble η Φ) i j).ofLp
      k =
    ↑√(η k) •
      PhyslibQuantumMechanics.Bell.mix (PhyslibQuantumMechanics.Bragg.splitter a)
        (PhyslibQuantumMechanics.Bragg.splitter b) (Φ k) i j
```

### `PhyslibQuantumMechanics.Bell.Unresolved.ensemble_rate`

Incoherent addition of the measured counts equals the squared norm
of the vector with its orthogonal labels.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.ensemble_rate.{u_1, u_2} {ι : Type u_1} {E : Type u_2}
  [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E] {η : ι → ℝ} (Φ : ι → Fin 2 → Fin 2 → E)
  (hη : ∀ (k : ι), 0 ≤ η k) (a b : ℝ) (i j : Fin 2) :
  PhyslibQuantumMechanics.Bell.pairRate (PhyslibQuantumMechanics.Bragg.splitter a)
      (PhyslibQuantumMechanics.Bragg.splitter b)
      (PhyslibQuantumMechanics.Bell.Unresolved.ensemble η Φ) i j =
    PhyslibQuantumMechanics.Bell.Unresolved.counts η Φ a b i j
```

Hypotheses:

- `hη : ∀ (k : ι), 0 ≤ η k`

### `PhyslibQuantumMechanics.Bell.Unresolved.ensemble_total`

The squared norm summed over the four incoming channels gives the total
accepted intensity.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.ensemble_total.{u_1, u_2} {ι : Type u_1} {E : Type u_2}
  [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E] {η : ι → ℝ} (Φ : ι → Fin 2 → Fin 2 → E)
  (hη : ∀ (k : ι), 0 ≤ η k) :
  PhyslibQuantumMechanics.Bell.pairTotal (PhyslibQuantumMechanics.Bell.Unresolved.ensemble η Φ) =
    PhyslibQuantumMechanics.Bell.Unresolved.total η Φ
```

Hypotheses:

- `hη : ∀ (k : ι), 0 ≤ η k`

### `PhyslibQuantumMechanics.Bell.Unresolved.observed_eq_pairCorr`

The correlation can therefore be evaluated with the ordinary pair
amplitude formula, even if several modes contribute to one output count.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.observed_eq_pairCorr.{u_1, u_2} {ι : Type u_1}
  {E : Type u_2} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E] {η : ι → ℝ}
  (Φ : ι → Fin 2 → Fin 2 → E) (hη : ∀ (k : ι), 0 ≤ η k) :
  PhyslibQuantumMechanics.Bell.Unresolved.observed η Φ =
    PhyslibQuantumMechanics.Bell.pairCorr (PhyslibQuantumMechanics.Bell.Unresolved.ensemble η Φ)
```

Hypotheses:

- `hη : ∀ (k : ι), 0 ≤ η k`

### `PhyslibQuantumMechanics.Bell.Unresolved.coherence`

Overlap of the two direct channels, summed over all accepted labels.

```lean
def PhyslibQuantumMechanics.Bell.Unresolved.coherence.{u_1, u_2} {ι : Type u_1} {E : Type u_2}
  [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E] (η : ι → ℝ)
  (Φ : ι → Fin 2 → Fin 2 → E) : ℂ
```

Definition:

```lean
def coherence (η : ι → ℝ) (Φ : ι → Fin 2 → Fin 2 → E) : ℂ :=
  ∑ k, (η k : ℂ) * ⟪Φ k 0 0, Φ k 1 1⟫_ℂ
```

### `PhyslibQuantumMechanics.Bell.Unresolved.ensemble_inner`

Only contributions with the same unresolved label enter the overlap.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.ensemble_inner.{u_1, u_2} {ι : Type u_1} {E : Type u_2}
  [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E] {η : ι → ℝ} (Φ : ι → Fin 2 → Fin 2 → E)
  (hη : ∀ (k : ι), 0 ≤ η k) :
  inner ℂ (PhyslibQuantumMechanics.Bell.Unresolved.ensemble η Φ 0 0)
      (PhyslibQuantumMechanics.Bell.Unresolved.ensemble η Φ 1 1) =
    PhyslibQuantumMechanics.Bell.Unresolved.coherence η Φ
```

Hypotheses:

- `hη : ∀ (k : ι), 0 ≤ η k`

### `PhyslibQuantumMechanics.Bell.Unresolved.bellS_coherence`

At the standard settings the real part of the total coherence controls
the signal. Crossed channels contribute to the denominator.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.bellS_coherence.{u_1, u_2} {ι : Type u_1} {E : Type u_2}
  [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E] {η : ι → ℝ} (Φ : ι → Fin 2 → Fin 2 → E)
  (hη : ∀ (k : ι), 0 ≤ η k) (α : ℝ) :
  PhyslibQuantumMechanics.Bell.bellS (PhyslibQuantumMechanics.Bell.Unresolved.observed η Φ) α
      (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) =
    2 * √2 *
      (2 *
          (PhyslibQuantumMechanics.Bragg.ph (-α) *
              PhyslibQuantumMechanics.Bell.Unresolved.coherence η Φ).re /
        PhyslibQuantumMechanics.Bell.Unresolved.total η Φ)
```

Hypotheses:

- `hη : ∀ (k : ι), 0 ≤ η k`

### `PhyslibQuantumMechanics.Bell.Unresolved.exists_phase`

One phase choice aligns the analyser with the combined coherence.
Coherences of different phases can cancel even for bright individual modes.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.exists_phase.{u_1, u_2} {ι : Type u_1} {E : Type u_2}
  [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E] {η : ι → ℝ} (Φ : ι → Fin 2 → Fin 2 → E)
  (hη : ∀ (k : ι), 0 ≤ η k) :
  ∃ α,
    PhyslibQuantumMechanics.Bell.bellS (PhyslibQuantumMechanics.Bell.Unresolved.observed η Φ) α
        (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) =
      2 * √2 *
        (2 * ‖PhyslibQuantumMechanics.Bell.Unresolved.coherence η Φ‖ /
          PhyslibQuantumMechanics.Bell.Unresolved.total η Φ)
```

Hypotheses:

- `hη : ∀ (k : ι), 0 ≤ η k`

## Two Bell pairs with opposite phases

### `PhyslibQuantumMechanics.Bell.Unresolved.opposite`

Two modes with direct amplitudes `(u,u)` and `(v,−v)`. Their incoming
coincidence rates are proportional to `u²` and `v²`.

```lean
def PhyslibQuantumMechanics.Bell.Unresolved.opposite (u v : ℝ) (k : Bool) (i j : Fin 2) : ℂ
```

Definition:

```lean
def opposite (u v : ℝ) (k : Bool) (i j : Fin 2) : ℂ :=
  if i = j then (if k then u else if i = 0 then v else -v) else 0
```

### `PhyslibQuantumMechanics.Bell.Unresolved.opposite_rates`

Each mode contributes twice the square of its amplitude to the counts.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.opposite_rates (u v : ℝ) :
  PhyslibQuantumMechanics.Bell.pairTotal
        (PhyslibQuantumMechanics.Bell.Unresolved.opposite u v true) =
      2 * u ^ 2 ∧
    PhyslibQuantumMechanics.Bell.pairTotal
        (PhyslibQuantumMechanics.Bell.Unresolved.opposite u v false) =
      2 * v ^ 2
```

### `PhyslibQuantumMechanics.Bell.Unresolved.opposite_total`

The total rate of two opposite phases is the sum of their intensities.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.opposite_total (u v : ℝ) :
  PhyslibQuantumMechanics.Bell.Unresolved.total (fun x => 1)
      (PhyslibQuantumMechanics.Bell.Unresolved.opposite u v) =
    2 * (u ^ 2 + v ^ 2)
```

### `PhyslibQuantumMechanics.Bell.Unresolved.opposite_coherence`

The same two intensities enter the coherence with opposite signs.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.opposite_coherence (u v : ℝ) :
  PhyslibQuantumMechanics.Bell.Unresolved.coherence (fun x => 1)
      (PhyslibQuantumMechanics.Bell.Unresolved.opposite u v) =
    ↑(u ^ 2 - v ^ 2)
```

### `PhyslibQuantumMechanics.Bell.Unresolved.opposite_cancel`

With equal intensities the entire fringe disappears, for every pair
of phase settings.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.opposite_cancel (u a b : ℝ) :
  PhyslibQuantumMechanics.Bell.Unresolved.observed (fun x => 1)
      (PhyslibQuantumMechanics.Bell.Unresolved.opposite u u) a b =
    0
```

### `PhyslibQuantumMechanics.Bell.Unresolved.unweighted_cancel`

Taking the arithmetic mean of the two normalised correlations would
give zero for every pair of settings, regardless of the count ratio.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.unweighted_cancel {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
  (a b : ℝ) :
  (PhyslibQuantumMechanics.Bell.pairCorr (PhyslibQuantumMechanics.Bell.Unresolved.opposite u v true)
          a b +
        PhyslibQuantumMechanics.Bell.pairCorr
          (PhyslibQuantumMechanics.Bell.Unresolved.opposite u v false) a b) /
      2 =
    0
```

Hypotheses:

- `hu : u ≠ 0`
- `hv : v ≠ 0`

### `PhyslibQuantumMechanics.Bell.Unresolved.unequal_violation`

With a nine-to-one ratio of intensities and identical efficiencies,
both modes are counted and the normalised CHSH value exceeds two.

```lean
theorem PhyslibQuantumMechanics.Bell.Unresolved.unequal_violation :
  0 <
      PhyslibQuantumMechanics.Bell.Unresolved.total (fun x => 1)
        (PhyslibQuantumMechanics.Bell.Unresolved.opposite 3 1) ∧
    2 <
      PhyslibQuantumMechanics.Bell.bellS
        (PhyslibQuantumMechanics.Bell.Unresolved.observed (fun x => 1)
          (PhyslibQuantumMechanics.Bell.Unresolved.opposite 3 1))
        0 (Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4)
```
