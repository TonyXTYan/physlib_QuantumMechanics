# Independent inputs to a Bell experiment with memory

Module `PhyslibQuantumMechanics.Nonlocality.CHSHStream`, source [`PhyslibQuantumMechanics/Nonlocality/CHSHStream.lean`](../../../PhyslibQuantumMechanics/Nonlocality/CHSHStream.lean).

The past at step n contains exactly the inputs with index less than n.
With independent uniform setting pairs, both stations can remember every
earlier pair. As an example, each reports the first bit of the last pair
and ignores its current setting. Both responses change with the shared
past. Fresh settings still give a win probability of three quarters.

Independence is used to construct the example. The conditional bound in
`CHSHConditional` also applies to sources with biased or dependent settings
when they satisfy the conditional floor.

### `PhyslibQuantumMechanics.CHSH.past`

Information strictly before trial n, numbering trials from zero.

```lean
def PhyslibQuantumMechanics.CHSH.past.{u_1} (α : Type u_1) [m : MeasurableSpace α] :
  MeasureTheory.Filtration ℕ inferInstance
```

Definition:

```lean
def past (α : Type*) [m : MeasurableSpace α] :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → α)) where
  seq n := ⨆ k < n, MeasurableSpace.comap (fun u : ℕ → α => u k) m
  mono' _ _ h := iSup₂_le fun k hk => le_iSup₂_of_le k (lt_of_lt_of_le hk h) le_rfl
  le' _ := iSup₂_le fun k _ => (measurable_pi_apply k).comap_le
```

### `PhyslibQuantumMechanics.CHSH.past_measurable`

Earlier inputs are available to the devices and the observer.

```lean
theorem PhyslibQuantumMechanics.CHSH.past_measurable.{u_1} {α : Type u_1} [m : MeasurableSpace α] {i n : ℕ}
  (hi : i < n) : Measurable fun u => u i
```

Hypotheses:

- `hi : i < n`

### `PhyslibQuantumMechanics.CHSH.fresh_mean`

For an independent stream the conditional mean of any integrable
real function of the next input is its one-trial mean.

```lean
theorem PhyslibQuantumMechanics.CHSH.fresh_mean.{u_1} {α : Type u_1} [m : MeasurableSpace α]
  (ν : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure ν] (n : ℕ) {f : α → ℝ}
  (hf : Measurable f) :
  (MeasureTheory.Measure.infinitePi fun x => ν)[fun u => f (u n) |
      ↑(PhyslibQuantumMechanics.CHSH.past α) n] =ᵐ[MeasureTheory.Measure.infinitePi fun x => ν]
    fun x => ∫ (a : α), f a ∂ν
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hf : Measurable f`

### `PhyslibQuantumMechanics.CHSH.fairPair`

The uniform law on all four pairs.

```lean
def PhyslibQuantumMechanics.CHSH.fairPair : MeasureTheory.Measure (Bool × Bool)
```

Definition:

```lean
def fairPair : Measure (Bool × Bool) := Measure.uniformOfFinset Finset.univ
```

### `PhyslibQuantumMechanics.CHSH.fairPair_probability`

The four equally likely pairs have total mass one.

```lean
instance PhyslibQuantumMechanics.CHSH.fairPair_probability :
  MeasureTheory.IsProbabilityMeasure PhyslibQuantumMechanics.CHSH.fairPair
```

### `PhyslibQuantumMechanics.CHSH.memoryBit`

A device can remember the last setting pair. Its output at trial zero
is false, then it repeats the first setting bit of the previous trial.

```lean
def PhyslibQuantumMechanics.CHSH.memoryBit : ℕ → (ℕ → Bool × Bool) → Bool
```

Definition:

```lean
def memoryBit : ℕ → (ℕ → Bool × Bool) → Bool
  | 0, _ => false
  | n+1, u => (u n).1
```

### `PhyslibQuantumMechanics.CHSH.memoryTrial`

Both stations use the shared past, so their reported bits agree.

```lean
def PhyslibQuantumMechanics.CHSH.memoryTrial (n : ℕ) (u : ℕ → Bool × Bool) :
  PhyslibQuantumMechanics.CHSH.Record
```

Definition:

```lean
def memoryTrial (n : ℕ) (u : ℕ → Bool × Bool) : Record :=
  (u n, memoryBit n u, memoryBit n u)
```

### `PhyslibQuantumMechanics.CHSH.memoryBit_known`

Both stations can determine the shared bit before the next input.

```lean
theorem PhyslibQuantumMechanics.CHSH.memoryBit_known (n : ℕ) :
  Measurable (PhyslibQuantumMechanics.CHSH.memoryBit n)
```

### `PhyslibQuantumMechanics.CHSH.memoryTrial_known`

Once the settings arrive the observer knows the full record.

```lean
theorem PhyslibQuantumMechanics.CHSH.memoryTrial_known (n : ℕ) :
  Measurable (PhyslibQuantumMechanics.CHSH.memoryTrial n)
```

### `PhyslibQuantumMechanics.CHSH.memoryTrial_local`

The example satisfies the full conditional floor at every trial index.

```lean
theorem PhyslibQuantumMechanics.CHSH.memoryTrial_local (n : ℕ) :
  PhyslibQuantumMechanics.CHSH.LocalAt
    (MeasureTheory.Measure.infinitePi fun x => PhyslibQuantumMechanics.CHSH.fairPair)
    (↑(PhyslibQuantumMechanics.CHSH.past (Bool × Bool)) n) (1 / 4)
    (PhyslibQuantumMechanics.CHSH.memoryTrial n)
```

### `PhyslibQuantumMechanics.CHSH.memoryTrial_sharp`

Shared memory can attain the conditional bound, even as the two bits
change from trial to trial.

```lean
theorem PhyslibQuantumMechanics.CHSH.memoryTrial_sharp (n : ℕ) :
  (MeasureTheory.Measure.infinitePi fun x =>
        PhyslibQuantumMechanics.CHSH.fairPair)[PhyslibQuantumMechanics.CHSH.score ∘
        PhyslibQuantumMechanics.CHSH.memoryTrial n |
      ↑(PhyslibQuantumMechanics.CHSH.past (Bool × Bool))
        n] =ᵐ[MeasureTheory.Measure.infinitePi fun x => PhyslibQuantumMechanics.CHSH.fairPair]
    fun x => 3 / 4
```

### `PhyslibQuantumMechanics.CHSH.leaked_settings`

If the hidden state reveals the pair of settings in advance, locally
preassigned responses can win every trial despite uniform observed settings.
Here the hidden state is the pair itself.

```lean
theorem PhyslibQuantumMechanics.CHSH.leaked_settings :
  have z := fun s => (s, false, s.1 && s.2);
  PhyslibQuantumMechanics.CHSH.LocalAt PhyslibQuantumMechanics.CHSH.fairPair ⊥ 0 z ∧
    (∀ (s : Bool × Bool),
        ∫ (u : Bool × Bool),
            PhyslibQuantumMechanics.CHSH.selected s (z u) ∂PhyslibQuantumMechanics.CHSH.fairPair =
          1 / 4) ∧
      ∀ (s : Bool × Bool), PhyslibQuantumMechanics.CHSH.score (z s) = 1
```
