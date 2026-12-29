# Watching a test throughout an experiment

Module `PhyslibQuantumMechanics.Nonlocality.Ville`, source [`PhyslibQuantumMechanics/Nonlocality/Ville.lean`](../../../PhyslibQuantumMechanics/Nonlocality/Ville.lean).

A nonnegative supermartingale starting at one ever reaches a positive
threshold c with probability at most 1/c. First stop on the first crossing
or at a deterministic horizon, whichever comes first. Apply the bounded
optional stopping theorem to the negative process. Finally take the union
over horizons. A finite family of tests can share a prescribed error
budget even when the observer reports the most favourable crossing.

### `PhyslibQuantumMechanics.ville_finite`

A uniform bound on the probability of any crossing by a fixed horizon.

```lean
theorem PhyslibQuantumMechanics.ville_finite.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {F : MeasureTheory.Filtration ℕ m} {M : ℕ → Ω → ℝ} {c : ℝ}
  (h : MeasureTheory.Supermartingale M F μ) (h₀ : ∀ (ω : Ω), M 0 ω = 1)
  (hn : ∀ (n : ℕ) (ω : Ω), 0 ≤ M n ω) (hc : 0 < c) (N : ℕ) : μ.real {ω | ∃ n ≤ N, c ≤ M n ω} ≤ 1 / c
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `h : MeasureTheory.Supermartingale M F μ`
- `h₀ : ∀ (ω : Ω), M 0 ω = 1`
- `hn : ∀ (n : ℕ) (ω : Ω), 0 ≤ M n ω`
- `hc : 0 < c`

### `PhyslibQuantumMechanics.ville`

Ville's inequality for all discrete times, with no terminal horizon.
Inspecting the evidence after every trial needs no correction for the number
of inspections.

```lean
theorem PhyslibQuantumMechanics.ville.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {F : MeasureTheory.Filtration ℕ m} {M : ℕ → Ω → ℝ} {c : ℝ}
  (h : MeasureTheory.Supermartingale M F μ) (h₀ : ∀ (ω : Ω), M 0 ω = 1)
  (hn : ∀ (n : ℕ) (ω : Ω), 0 ≤ M n ω) (hc : 0 < c) : μ.real {ω | ∃ n, c ≤ M n ω} ≤ 1 / c
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `h : MeasureTheory.Supermartingale M F μ`
- `h₀ : ∀ (ω : Ω), M 0 ω = 1`
- `hn : ∀ (n : ℕ) (ω : Ω), 0 ≤ M n ω`
- `hc : 0 < c`

### `PhyslibQuantumMechanics.ville_family`

Preallocate error levels to a finite family. Reporting any crossing,
even one selected from the data, costs at most their sum. No independence
between tests is used.

```lean
theorem PhyslibQuantumMechanics.ville_family.{u_1, u_2} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {F : MeasureTheory.Filtration ℕ m} {ι : Type u_2} [Fintype ι] (M : ι → ℕ → Ω → ℝ)
  (h : ∀ (i : ι), MeasureTheory.Supermartingale (M i) F μ) (h₀ : ∀ (i : ι) (ω : Ω), M i 0 ω = 1)
  (hn : ∀ (i : ι) (n : ℕ) (ω : Ω), 0 ≤ M i n ω) {α : ι → ℝ} (ha : ∀ (i : ι), 0 < α i) :
  μ.real {ω | ∃ i n, 1 / α i ≤ M i n ω} ≤ ∑ i, α i
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `h : ∀ (i : ι), MeasureTheory.Supermartingale (M i) F μ`
- `h₀ : ∀ (i : ι) (ω : Ω), M i 0 ω = 1`
- `hn : ∀ (i : ι) (n : ℕ) (ω : Ω), 0 ≤ M i n ω`
- `ha : ∀ (i : ι), 0 < α i`
