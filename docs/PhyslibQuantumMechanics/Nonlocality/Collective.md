# A two-body Bell inequality for any number of particles

Module `PhyslibQuantumMechanics.Nonlocality.Collective`, source [`PhyslibQuantumMechanics/Nonlocality/Collective.lean`](../../../PhyslibQuantumMechanics/Nonlocality/Collective.lean).

The Tura inequality uses one single-particle sum and three sums over
ordered pairs of *distinct* particles. The two settings give binary
signs. Conditional on the hidden variable each particle has one answer
per setting, independent of the other particles' settings.

`local_bound` allows the number of particles to fluctuate, even in
correlation with their responses. The same hidden law applies to all
the sums. The count in the score is then the mean number of particles.
`weighted_bound` also permits unnormalised nonnegative weights.

`station_counterexample` separates this locality assumption from
locality between two laboratories containing three particles in total.

### `PhyslibQuantumMechanics.Collective.score`

Tura's two-body Bell expression, shifted to a local lower bound of zero.

```lean
def PhyslibQuantumMechanics.Collective.score (N S0 S00 S01 S11 : ℝ) : ℝ
```

Definition:

```lean
def score (N S0 S00 S01 S11 : ℝ) : ℝ :=
  -2 * S0 + S00 / 2 - S01 + S11 / 2 + 2 * N
```

### `PhyslibQuantumMechanics.Collective.ordered`

Both orders of each pair occur, with no diagonal terms.

```lean
def PhyslibQuantumMechanics.Collective.ordered.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (E : ι → ι → ℝ) : ℝ
```

Definition:

```lean
def ordered (E : ι → ι → ℝ) : ℝ := ∑ i, ∑ j ∈ Finset.univ.erase i, E i j
```

### `PhyslibQuantumMechanics.Collective.ordered_eq`

Recover the ordered sum from the full square by subtracting the diagonal.

```lean
theorem PhyslibQuantumMechanics.Collective.ordered_eq.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (E : ι → ι → ℝ) : PhyslibQuantumMechanics.Collective.ordered E = ∑ i, ∑ j, E i j - ∑ i, E i i
```

### `PhyslibQuantumMechanics.Collective.ordered_const`

The number of ordered pairs is N(N−1), including for zero and one particle.

```lean
theorem PhyslibQuantumMechanics.Collective.ordered_const.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (r : ℝ) :
  (PhyslibQuantumMechanics.Collective.ordered fun x x_1 => r) =
    ↑(Fintype.card ι) * (↑(Fintype.card ι) - 1) * r
```

### `PhyslibQuantumMechanics.Collective.singles`

Sum of the single-site signs, with false denoting +1.

```lean
def PhyslibQuantumMechanics.Collective.singles.{u_1} {ι : Type u_1} [Fintype ι] (a : ι → Bool) : ℝ
```

Definition:

```lean
def singles (a : ι → Bool) : ℝ := ∑ i, sign (a i)
```

### `PhyslibQuantumMechanics.Collective.pairs`

Conditional pair sum when each particle's answer depends on its own setting.

```lean
def PhyslibQuantumMechanics.Collective.pairs.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (a b : ι → Bool) : ℝ
```

Definition:

```lean
def pairs (a b : ι → Bool) : ℝ := ordered fun i j => sign (a i) * sign (b j)
```

### `PhyslibQuantumMechanics.Collective.pairs_eq`

```lean
theorem PhyslibQuantumMechanics.Collective.pairs_eq.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (a b : ι → Bool) :
  PhyslibQuantumMechanics.Collective.pairs a b =
    PhyslibQuantumMechanics.Collective.singles a * PhyslibQuantumMechanics.Collective.singles b -
      ∑ i, PhyslibQuantumMechanics.TwoQubit.sign (a i) * PhyslibQuantumMechanics.TwoQubit.sign (b i)
```

### `PhyslibQuantumMechanics.Collective.pairs_self`

```lean
theorem PhyslibQuantumMechanics.Collective.pairs_self.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (a : ι → Bool) :
  PhyslibQuantumMechanics.Collective.pairs a a =
    PhyslibQuantumMechanics.Collective.singles a ^ 2 - ↑(Fintype.card ι)
```

### `PhyslibQuantumMechanics.Collective.imbalance`

The excess of (+,−) particles over (−,+) particles is an integer.

```lean
def PhyslibQuantumMechanics.Collective.imbalance.{u_1} {ι : Type u_1} [Fintype ι] (a b : ι → Bool) : ℤ
```

Definition:

```lean
def imbalance (a b : ι → Bool) : ℤ :=
  ∑ i, ((if b i then 1 else 0) - (if a i then 1 else 0) : ℤ)
```

### `PhyslibQuantumMechanics.Collective.twice_imbalance`

```lean
theorem PhyslibQuantumMechanics.Collective.twice_imbalance.{u_1} {ι : Type u_1} [Fintype ι]
  (a b : ι → Bool) :
  2 * ↑(PhyslibQuantumMechanics.Collective.imbalance a b) =
    PhyslibQuantumMechanics.Collective.singles a - PhyslibQuantumMechanics.Collective.singles b
```

### `PhyslibQuantumMechanics.Collective.score_eq`

Exact slack. A particle answering −1 at both settings contributes four
to the final sum. The first term vanishes at imbalance zero and one.

```lean
theorem PhyslibQuantumMechanics.Collective.score_eq.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (a b : ι → Bool) :
  PhyslibQuantumMechanics.Collective.score (↑(Fintype.card ι))
      (PhyslibQuantumMechanics.Collective.singles a) (PhyslibQuantumMechanics.Collective.pairs a a)
      (PhyslibQuantumMechanics.Collective.pairs a b)
      (PhyslibQuantumMechanics.Collective.pairs b b) =
    2 * ↑(PhyslibQuantumMechanics.Collective.imbalance a b) *
        (↑(PhyslibQuantumMechanics.Collective.imbalance a b) - 1) +
      ∑ i,
        (1 - PhyslibQuantumMechanics.TwoQubit.sign (a i)) *
          (1 - PhyslibQuantumMechanics.TwoQubit.sign (b i))
```

### `PhyslibQuantumMechanics.Collective.deterministic_bound`

Deterministic particle-local bound. No exchange symmetry is required.

```lean
theorem PhyslibQuantumMechanics.Collective.deterministic_bound.{u_1} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] (a b : ι → Bool) :
  0 ≤
    PhyslibQuantumMechanics.Collective.score (↑(Fintype.card ι))
      (PhyslibQuantumMechanics.Collective.singles a) (PhyslibQuantumMechanics.Collective.pairs a a)
      (PhyslibQuantumMechanics.Collective.pairs a b) (PhyslibQuantumMechanics.Collective.pairs b b)
```

### `PhyslibQuantumMechanics.Collective.ParticleLocal`

One law of hidden instructions, including the number of particles.
Only the five reported statistics must be integrable. The two answers
of every particle are specified on every trial, also for varying count.

```lean
def PhyslibQuantumMechanics.Collective.ParticleLocal (N S0 S00 S01 S11 : ℝ) : Prop
```

Definition:

```lean
def ParticleLocal (N S0 S00 S01 S11 : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (n : Ω → ℕ) (a b : ∀ ω, Fin (n ω) → Bool),
    Integrable (fun ω => (n ω : ℝ)) μ ∧
    Integrable (fun ω => singles (a ω)) μ ∧
    Integrable (fun ω => pairs (a ω) (a ω)) μ ∧
    Integrable (fun ω => pairs (a ω) (b ω)) μ ∧
    Integrable (fun ω => pairs (b ω) (b ω)) μ ∧
    N = (∫ ω, (n ω : ℝ) ∂μ) ∧ S0 = (∫ ω, singles (a ω) ∂μ) ∧
    S00 = (∫ ω, pairs (a ω) (a ω) ∂μ) ∧ S01 = (∫ ω, pairs (a ω) (b ω) ∂μ) ∧
    S11 = ∫ ω, pairs (b ω) (b ω) ∂μ
```

### `PhyslibQuantumMechanics.Collective.local_bound`

Particle-local Bell bound on the five separately averaged statistics.

```lean
theorem PhyslibQuantumMechanics.Collective.local_bound {N S0 S00 S01 S11 : ℝ}
  (h : PhyslibQuantumMechanics.Collective.ParticleLocal N S0 S00 S01 S11) :
  0 ≤ PhyslibQuantumMechanics.Collective.score N S0 S00 S01 S11
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Collective.ParticleLocal N S0 S00 S01 S11`

### `PhyslibQuantumMechanics.Collective.weighted_bound`

A common nonnegative reweighting preserves the bound without
normalisation. In particular the count term receives the same weights.

```lean
theorem PhyslibQuantumMechanics.Collective.weighted_bound.{u_1} {Ω : Type u_1} [Fintype Ω] (w : Ω → ℝ)
  (hw : ∀ (ω : Ω), 0 ≤ w ω) (n : Ω → ℕ) (a b : (ω : Ω) → Fin (n ω) → Bool) :
  0 ≤
    PhyslibQuantumMechanics.Collective.score (∑ ω, w ω * ↑(n ω))
      (∑ ω, w ω * PhyslibQuantumMechanics.Collective.singles (a ω))
      (∑ ω, w ω * PhyslibQuantumMechanics.Collective.pairs (a ω) (a ω))
      (∑ ω, w ω * PhyslibQuantumMechanics.Collective.pairs (a ω) (b ω))
      (∑ ω, w ω * PhyslibQuantumMechanics.Collective.pairs (b ω) (b ω))
```

Hypotheses:

- `hw : ∀ (ω : Ω), 0 ≤ w ω`

### `PhyslibQuantumMechanics.Collective.sharp`

The all-positive strategy attains the bound for every count.

```lean
theorem PhyslibQuantumMechanics.Collective.sharp (n : ℕ) :
  ∃ S0 S00 S01 S11,
    PhyslibQuantumMechanics.Collective.ParticleLocal (↑n) S0 S00 S01 S11 ∧
      PhyslibQuantumMechanics.Collective.score (↑n) S0 S00 S01 S11 = 0
```

## A station may process two settings jointly

### `PhyslibQuantumMechanics.Collective.stationResponse`

The first station returns both bits using both of its settings.
The second station returns one bit using just its own setting.

```lean
def PhyslibQuantumMechanics.Collective.stationResponse (A : Bool → Bool → Bool × Bool) (B : Bool → Bool)
  (x : Fin 3 → Bool) : Fin 3 → Bool
```

Definition:

```lean
def stationResponse (A : Bool → Bool → Bool × Bool) (B : Bool → Bool)
    (x : Fin 3 → Bool) : Fin 3 → Bool :=
  ![(A (x 0) (x 1)).1, (A (x 0) (x 1)).2, B (x 2)]
```

### `PhyslibQuantumMechanics.Collective.stationPairs`

To measure one ordered pair, set its spectator to setting zero.

```lean
def PhyslibQuantumMechanics.Collective.stationPairs (R : (Fin 3 → Bool) → Fin 3 → Bool) (x y : Bool) : ℝ
```

Definition:

```lean
def stationPairs (R : (Fin 3 → Bool) → Fin 3 → Bool) (x y : Bool) : ℝ :=
  ordered fun i j =>
    let r := R fun k => if k = i then x else if k = j then y else false
    sign (r i) * sign (r j)
```

### `PhyslibQuantumMechanics.Collective.station_counterexample`

Two separate laboratories can beat the particle-local bound. The
first laboratory flips its second sign precisely at local settings 11.
No setting crosses laboratories. There is signalling within the first.

```lean
theorem PhyslibQuantumMechanics.Collective.station_counterexample :
  ∃ A B,
    have R := PhyslibQuantumMechanics.Collective.stationResponse A B;
    PhyslibQuantumMechanics.Collective.score 3
        (PhyslibQuantumMechanics.Collective.singles (R fun x => false))
        (PhyslibQuantumMechanics.Collective.stationPairs R false false)
        (PhyslibQuantumMechanics.Collective.stationPairs R false true)
        (PhyslibQuantumMechanics.Collective.stationPairs R true true) =
      -2
```
