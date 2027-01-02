# Power of a monitored Bell test

Module `PhyslibQuantumMechanics.Nonlocality.CHSHPower`, source [`PhyslibQuantumMechanics/Nonlocality/CHSHPower.lean`](../../../PhyslibQuantumMechanics/Nonlocality/CHSHPower.lean).

This part concerns an alternative source law, with a single fixed stake
strictly below one. No independence of the trials is needed if at every
step the conditional mean reciprocal factor is at most r. A missed signal
by n requires a small product at n, so its probability is at most c rⁿ.

For independent inputs with a fixed readout this reduces to one integral
under the one-trial law. No alternative assumptions enter the false-alarm
bound.

### `PhyslibQuantumMechanics.CHSH.factor_lower`

Every factor is at least 1 − b, strictly positive for b below one.

```lean
theorem PhyslibQuantumMechanics.CHSH.factor_lower {X : PhyslibQuantumMechanics.CHSH.Record → ℝ} {b : ℝ}
  (hx : ∀ (z : PhyslibQuantumMechanics.CHSH.Record), |X z| ≤ 1) (hb : 0 ≤ b)
  (z : PhyslibQuantumMechanics.CHSH.Record) : 1 - b ≤ 1 + b * X z
```

Hypotheses:

- `hx : ∀ (z : PhyslibQuantumMechanics.CHSH.Record), |X z| ≤ 1`
- `hb : 0 ≤ b`

### `PhyslibQuantumMechanics.CHSH.Run.power`

The probability of no crossing by n, under a conditional bound on
the reciprocal of the next factor. The score and fraction are fixed.
The distribution of records may change with the past.

```lean
theorem PhyslibQuantumMechanics.CHSH.Run.power.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {F : MeasureTheory.Filtration ℕ m} {μ : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure μ] {X : PhyslibQuantumMechanics.CHSH.Record → ℝ} {b c r : ℝ}
  (R : PhyslibQuantumMechanics.CHSH.Run F)
  (hx : ∀ (z : PhyslibQuantumMechanics.CHSH.Record), |X z| ≤ 1) (hb : b ∈ Set.Ico 0 1) (hc : 0 < c)
  (hr : 0 ≤ r) (h : ∀ (i : ℕ), μ[fun ω => (1 + b * X (R.read i ω))⁻¹ | ↑F i] ≤ᵐ[μ] fun x => r)
  (n : ℕ) :
  μ.real {ω | ∀ i ≤ n, R.evidence (PhyslibQuantumMechanics.CHSH.constantStake F b ⋯) X i ω < c} ≤
    c * r ^ n
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hx : ∀ (z : PhyslibQuantumMechanics.CHSH.Record), |X z| ≤ 1`
- `hb : b ∈ Set.Ico 0 1`
- `hc : 0 < c`
- `hr : 0 ≤ r`
- `h : ∀ (i : ℕ), μ[fun ω => (1 + b * X (R.read i ω))⁻¹ | ↑F i] ≤ᵐ[μ] fun x => r`

### `PhyslibQuantumMechanics.CHSH.readStream`

Apply the same local readout to each new input.

```lean
def PhyslibQuantumMechanics.CHSH.readStream.{u_2} {α : Type u_2} [MeasurableSpace α]
  {g : α → PhyslibQuantumMechanics.CHSH.Record} (hg : Measurable g) :
  PhyslibQuantumMechanics.CHSH.Run (PhyslibQuantumMechanics.CHSH.past α)
```

Definition:

```lean
def readStream {g : α → Record} (hg : Measurable g) : Run (past α) where
  read i u := g (u i)
  known i := hg.comp (past_measurable (Nat.lt_succ_self i))
```

### `PhyslibQuantumMechanics.CHSH.stream_power`

Independent trials need only a bound on one integral. This specialises
the monitored test to a stationary source and a fixed readout.

```lean
theorem PhyslibQuantumMechanics.CHSH.stream_power.{u_2} {X : PhyslibQuantumMechanics.CHSH.Record → ℝ}
  {b c r : ℝ} {α : Type u_2} [MeasurableSpace α] (ν : MeasureTheory.Measure α)
  [MeasureTheory.IsProbabilityMeasure ν] {g : α → PhyslibQuantumMechanics.CHSH.Record}
  (hg : Measurable g) (hx : ∀ (z : PhyslibQuantumMechanics.CHSH.Record), |X z| ≤ 1)
  (hb : b ∈ Set.Ico 0 1) (hc : 0 < c) (hr : 0 ≤ r) (h : ∫ (a : α), (1 + b * X (g a))⁻¹ ∂ν ≤ r)
  (n : ℕ) :
  (MeasureTheory.Measure.infinitePi fun x => ν).real
      {ω |
        ∀ i ≤ n,
          (PhyslibQuantumMechanics.CHSH.readStream hg).evidence
              (PhyslibQuantumMechanics.CHSH.constantStake (PhyslibQuantumMechanics.CHSH.past α) b ⋯)
              X i ω <
            c} ≤
    c * r ^ n
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hg : Measurable g`
- `hx : ∀ (z : PhyslibQuantumMechanics.CHSH.Record), |X z| ≤ 1`
- `hb : b ∈ Set.Ico 0 1`
- `hc : 0 < c`
- `hr : 0 ≤ r`
- `h : ∫ (a : α), (1 + b * X (g a))⁻¹ ∂ν ≤ r`
