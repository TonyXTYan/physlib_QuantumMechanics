# A Bell violation from two copies of a delocalised particle

Module `PhyslibQuantumMechanics.Nonlocality.Activation`, source [`PhyslibQuantumMechanics/Nonlocality/Activation.lean`](../../../PhyslibQuantumMechanics/Nonlocality/Activation.lean).

Both copies have probability p of occupying Alice's mode. In the
one-at-each-station sector, a fixed local phase correction removes
the exchange sign. The two alternatives differ by the relative
source phase. A common phase has no effect at any analyser settings.

The other two sectors contribute their full Born weights to (+1,+1).
For equal splitting and equal phases, the all-trial score is 1 + √2.
The optimisation is over all polar angles and azimuths of the local
one-particle analysers, with the stated assignment in the other sectors.

### `PhyslibQuantumMechanics.Activation.weight`

Probability of local numbers (1,1) for two equally split copies,
allowing a common bias p towards Alice.

```lean
def PhyslibQuantumMechanics.Activation.weight (p : ℝ) : ℝ
```

Definition:

```lean
def weight (p : ℝ) : ℝ := 2 * p * (1 - p)
```

### `PhyslibQuantumMechanics.Activation.weight_bounds`

```lean
theorem PhyslibQuantumMechanics.Activation.weight_bounds {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
  PhyslibQuantumMechanics.Activation.weight p ∈ Set.Icc 0 1
```

Hypotheses:

- `hp : p ∈ Set.Icc 0 1`

### `PhyslibQuantumMechanics.Activation.normalised`

The coefficients of the incoming Fock state have total weight one.

```lean
theorem PhyslibQuantumMechanics.Activation.normalised (s : PhyslibQuantumMechanics.Activation.Statistics)
  {p : ℝ} (hp : p ∈ Set.Icc 0 1) (α β : ℝ) :
  ∑ u, Complex.normSq (PhyslibQuantumMechanics.Activation.input s p α β u) = 1
```

Hypotheses:

- `hp : p ∈ Set.Icc 0 1`

### `PhyslibQuantumMechanics.Activation.paths`

Sum of the two indistinguishable alternatives in the (1,1) block.
The first term fills A₀,B₁ and the second fills A₁,B₀.

```lean
def PhyslibQuantumMechanics.Activation.paths (α β : ℝ) (U V : PhyslibQuantumMechanics.Circuit.Gate)
  (i j : Fin 2) : ℂ
```

Definition:

```lean
def paths (α β : ℝ) (U V : Circuit.Gate) (i j : Fin 2) : ℂ :=
  U i 0 * V j 0 * ph β + U i 1 * V j 1 * ph α
```

### `PhyslibQuantumMechanics.Activation.one_each`

Full cell law in the (1,1) block, before any normalisation.

```lean
theorem PhyslibQuantumMechanics.Activation.one_each (s : PhyslibQuantumMechanics.Activation.Statistics)
  {p : ℝ} (hp : p ∈ Set.Icc 0 1) (α β θ φ η ψ : ℝ) (a b : Bool) :
  Complex.normSq
      (PhyslibQuantumMechanics.Activation.output s p α β θ φ η ψ
        (Sum.inr (PhyslibQuantumMechanics.Circuit.index a),
          Sum.inr (PhyslibQuantumMechanics.Circuit.index b))) =
    PhyslibQuantumMechanics.Activation.weight p *
      PhyslibQuantumMechanics.Activation.middle 1 θ φ η (ψ + (β - α)) a b
```

Hypotheses:

- `hp : p ∈ Set.Icc 0 1`

### `PhyslibQuantumMechanics.Activation.extremes`

The outer sectors have unchanged probabilities for all settings.

```lean
theorem PhyslibQuantumMechanics.Activation.extremes (s : PhyslibQuantumMechanics.Activation.Statistics)
  {p : ℝ} (hp : p ∈ Set.Icc 0 1) (α β θ φ η ψ : ℝ) :
  Complex.normSq
        (PhyslibQuantumMechanics.Activation.output s p α β θ φ η ψ (Sum.inl true, Sum.inl false)) =
      p ^ 2 ∧
    Complex.normSq
        (PhyslibQuantumMechanics.Activation.output s p α β θ φ η ψ (Sum.inl false, Sum.inl true)) =
      (1 - p) ^ 2
```

Hypotheses:

- `hp : p ∈ Set.Icc 0 1`

### `PhyslibQuantumMechanics.Activation.one_each_ideal`

At equal phases the middle contribution is precisely the weight
of that sector times each cell of the ideal circuit.

```lean
theorem PhyslibQuantumMechanics.Activation.one_each_ideal
  (s : PhyslibQuantumMechanics.Activation.Statistics) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (α : ℝ)
  (x y a b : Bool) :
  Complex.normSq
      (PhyslibQuantumMechanics.Activation.output s p α α (PhyslibQuantumMechanics.Circuit.alice x) 0
        (PhyslibQuantumMechanics.Circuit.bob y) 0
        (Sum.inr (PhyslibQuantumMechanics.Circuit.index a),
          Sum.inr (PhyslibQuantumMechanics.Circuit.index b))) =
    PhyslibQuantumMechanics.Activation.weight p * PhyslibQuantumMechanics.Circuit.ideal x y a b
```

Hypotheses:

- `hp : p ∈ Set.Icc 0 1`

### `PhyslibQuantumMechanics.Activation.experiment`

The unconditional table is the trace of the two local effects.

```lean
def PhyslibQuantumMechanics.Activation.experiment (s : PhyslibQuantumMechanics.Activation.Statistics)
  (p α β : ℝ) (θ φ η ψ : Bool → ℝ) : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def experiment (s : Statistics) (p α β : ℝ) (θ φ η ψ : Bool → ℝ) : Fine.Table :=
  NumberSSR.table (vecMulVec (input s p α β) (star (input s p α β)))
    (test .bose θ φ) (test s η ψ)
```

### `PhyslibQuantumMechanics.Activation.experiment_eq`

The phase difference is an azimuth offset. This expression includes
every record and is valid even when the (1,1) sector has zero weight.

```lean
theorem PhyslibQuantumMechanics.Activation.experiment_eq (s : PhyslibQuantumMechanics.Activation.Statistics)
  {p : ℝ} (hp : p ∈ Set.Icc 0 1) (α β : ℝ) (θ φ η ψ : Bool → ℝ) :
  PhyslibQuantumMechanics.Activation.experiment s p α β θ φ η ψ =
    PhyslibQuantumMechanics.Activation.table (PhyslibQuantumMechanics.Activation.weight p) 1 θ φ η
      fun y => ψ y + (β - α)
```

Hypotheses:

- `hp : p ∈ Set.Icc 0 1`

### `PhyslibQuantumMechanics.Activation.common_phase`

A shared phase, even if unknown, cancels before averaging.

```lean
theorem PhyslibQuantumMechanics.Activation.common_phase (s : PhyslibQuantumMechanics.Activation.Statistics)
  {p : ℝ} (hp : p ∈ Set.Icc 0 1) (α : ℝ) (θ φ η ψ : Bool → ℝ) :
  PhyslibQuantumMechanics.Activation.experiment s p α α θ φ η ψ =
    PhyslibQuantumMechanics.Activation.table (PhyslibQuantumMechanics.Activation.weight p) 1 θ φ η ψ
```

Hypotheses:

- `hp : p ∈ Set.Icc 0 1`

### `PhyslibQuantumMechanics.Activation.balanced`

Balanced inputs and bisectors give a strict all-trial violation.

```lean
theorem PhyslibQuantumMechanics.Activation.balanced (s : PhyslibQuantumMechanics.Activation.Statistics)
  (α : ℝ) :
  PhyslibQuantumMechanics.Fine.score
        (PhyslibQuantumMechanics.Activation.experiment s (1 / 2) α α
          PhyslibQuantumMechanics.Circuit.alice 0 PhyslibQuantumMechanics.Circuit.bob 0)
        false false =
      1 + √2 ∧
    2 < 1 + √2
```

### `PhyslibQuantumMechanics.Activation.balanced_maximum`

No other polar angles or azimuths improve the balanced result
under this local readout rule.

```lean
theorem PhyslibQuantumMechanics.Activation.balanced_maximum
  (s : PhyslibQuantumMechanics.Activation.Statistics) (α : ℝ) :
  IsGreatest
    {r |
      ∃ θ φ η ψ,
        |PhyslibQuantumMechanics.Fine.score
              (PhyslibQuantumMechanics.Activation.experiment s (1 / 2) α α θ φ η ψ) false false| =
          r}
    (1 + √2)
```
