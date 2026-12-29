# CHSH wins, setting weights and measurement independence

Module `PhyslibQuantumMechanics.Nonlocality.CHSHWeights`, source [`PhyslibQuantumMechanics/Nonlocality/CHSHWeights.lean`](../../../PhyslibQuantumMechanics/Nonlocality/CHSHWeights.lean).

The win rate averages four conditional win probabilities with the actual
setting weights. The signed CHSH score S uses all four pairs equally.

* `Settings.uniform_iff` characterises when the conversion to 1/2 + S/8
  holds on every local table.
* `Settings.game_diff_le` and `Settings.variation_attained` bound the
  effect of changing the weights with the output table held fixed.
  A no-signalling table attains the full total variation distance.
* `Mixture.score_le` bounds the observed score when settings are uniform
  in aggregate but depend on the hidden state. The conditional floor ℓ
  gives the sharp upper bound 4 − 8ℓ.
* `Mixture.bragg_iff` finds exactly how much setting dependence suffices
  to simulate the ideal Bragg pair, including every output probability.

All probabilities refer to complete binary trials. The mixture uses a
finite hidden state and local response tables. Its observed conditional
output table need not admit a setting-independent local model.

### `PhyslibQuantumMechanics.CHSH.chance`

Probability of winning conditional on the setting pair s.

```lean
def PhyslibQuantumMechanics.CHSH.chance (P : PhyslibQuantumMechanics.Fine.Table) (s : Bool × Bool) : ℝ
```

Definition:

```lean
def chance (P : Table) (s : Bool × Bool) : ℝ :=
  ∑ a, ∑ b, if win s.1 s.2 a b then P s.1 s.2 a b else 0
```

### `PhyslibQuantumMechanics.CHSH.chance_mem`

The win probability at any one setting pair belongs to [0,1].

```lean
theorem PhyslibQuantumMechanics.CHSH.chance_mem {P : PhyslibQuantumMechanics.Fine.Table}
  (h : PhyslibQuantumMechanics.Fine.Valid P) (s : Bool × Bool) :
  PhyslibQuantumMechanics.CHSH.chance P s ∈ Set.Icc 0 1
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Fine.Valid P`

### `PhyslibQuantumMechanics.CHSH.Settings.game`

Game win probability, using the actual distribution of setting pairs.

```lean
def PhyslibQuantumMechanics.CHSH.Settings.game (p : PhyslibQuantumMechanics.CHSH.Settings)
  (P : PhyslibQuantumMechanics.Fine.Table) : ℝ
```

Definition:

```lean
def game (p : Settings) (P : Table) : ℝ := ∑ s, p.mass s * chance P s
```

### `PhyslibQuantumMechanics.CHSH.Settings.game_deterministic`

On deterministic local tables the weighted game is the original trial score.

```lean
theorem PhyslibQuantumMechanics.CHSH.Settings.game_deterministic (p : PhyslibQuantumMechanics.CHSH.Settings)
  (q : PhyslibQuantumMechanics.Fine.Plan) :
  p.game (PhyslibQuantumMechanics.Fine.deterministic q) =
    p.winProb (PhyslibQuantumMechanics.Fine.answer q.1) (PhyslibQuantumMechanics.Fine.answer q.2)
```

### `PhyslibQuantumMechanics.CHSH.Settings.uniform`

Independent fair setting bits.

```lean
def PhyslibQuantumMechanics.CHSH.Settings.uniform : PhyslibQuantumMechanics.CHSH.Settings
```

Definition:

```lean
def uniform : Settings where
  mass _ := 1 / 4
  nonneg _ := by norm_num
  total := by norm_num
```

### `PhyslibQuantumMechanics.CHSH.Settings.uniform_game`

The usual conversion from the signed CHSH score uses uniform weights.
The output table need only be valid.

```lean
theorem PhyslibQuantumMechanics.CHSH.Settings.uniform_game {P : PhyslibQuantumMechanics.Fine.Table}
  (h : PhyslibQuantumMechanics.Fine.Valid P) :
  PhyslibQuantumMechanics.CHSH.Settings.uniform.game P =
    1 / 2 + PhyslibQuantumMechanics.Fine.score P false false / 8
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Fine.Valid P`

### `PhyslibQuantumMechanics.CHSH.Settings.variation`

Total variation distance between two laws on the four setting pairs.

```lean
def PhyslibQuantumMechanics.CHSH.Settings.variation (p q : PhyslibQuantumMechanics.CHSH.Settings) : ℝ
```

Definition:

```lean
def variation (p q : Settings) : ℝ := (∑ s, |p.mass s - q.mass s|) / 2
```

### `PhyslibQuantumMechanics.CHSH.Settings.game_diff_le`

Changing the setting weights with the same conditional outputs changes
the win probability by at most the total variation distance.

```lean
theorem PhyslibQuantumMechanics.CHSH.Settings.game_diff_le (p q : PhyslibQuantumMechanics.CHSH.Settings)
  {P : PhyslibQuantumMechanics.Fine.Table} (h : PhyslibQuantumMechanics.Fine.Valid P) :
  |p.game P - q.game P| ≤ p.variation q
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Fine.Valid P`

### `PhyslibQuantumMechanics.CHSH.Settings.game_bias_le`

Sharp error in using the usual conversion under biased settings.

```lean
theorem PhyslibQuantumMechanics.CHSH.Settings.game_bias_le (p : PhyslibQuantumMechanics.CHSH.Settings)
  {P : PhyslibQuantumMechanics.Fine.Table} (h : PhyslibQuantumMechanics.Fine.Valid P) :
  |p.game P - (1 / 2 + PhyslibQuantumMechanics.Fine.score P false false / 8)| ≤
    p.variation PhyslibQuantumMechanics.CHSH.Settings.uniform
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Fine.Valid P`

### `PhyslibQuantumMechanics.CHSH.Settings.variation_attained`

Even restricting to no-signalling tables, the variation bound is exact.
At settings gaining weight, use fair bits of the winning parity. At all
other settings use fair bits of the losing parity.

```lean
theorem PhyslibQuantumMechanics.CHSH.Settings.variation_attained
  (p q : PhyslibQuantumMechanics.CHSH.Settings) :
  ∃ P,
    PhyslibQuantumMechanics.Fine.Valid P ∧
      PhyslibQuantumMechanics.Fine.NoSignalling P ∧ p.game P - q.game P = p.variation q
```

### `PhyslibQuantumMechanics.CHSH.oneLoss`

A local plan with a single loss, at t. The shared bit f can flip both
outputs without changing which settings win.

```lean
def PhyslibQuantumMechanics.CHSH.oneLoss (t : Bool × Bool) (f : Bool) :
  PhyslibQuantumMechanics.Fine.Plan
```

Definition:

```lean
def oneLoss (t : Bool × Bool) (f : Bool) : Plan :=
  let a x := (x && !t.2) ^^ f
  let b y := (y && !t.1) ^^ (!t.1 && !t.2) ^^ f
  ((a false, a true), (b false, b true))
```

### `PhyslibQuantumMechanics.CHSH.oneLoss_win`

Each of the four setting pairs can be the sole loss.

```lean
theorem PhyslibQuantumMechanics.CHSH.oneLoss_win (t : Bool × Bool) (f : Bool) (s : Bool × Bool) :
  PhyslibQuantumMechanics.CHSH.win s.1 s.2
        (PhyslibQuantumMechanics.Fine.answer (PhyslibQuantumMechanics.CHSH.oneLoss t f).1 s.1)
        (PhyslibQuantumMechanics.Fine.answer (PhyslibQuantumMechanics.CHSH.oneLoss t f).2 s.2) =
      true ↔
    s ≠ t
```

### `PhyslibQuantumMechanics.CHSH.Settings.game_oneLoss`

The actual win probability of this local plan is one minus the
weight of its losing pair.

```lean
theorem PhyslibQuantumMechanics.CHSH.Settings.game_oneLoss (p : PhyslibQuantumMechanics.CHSH.Settings)
  (t : Bool × Bool) (f : Bool) :
  p.game (PhyslibQuantumMechanics.Fine.deterministic (PhyslibQuantumMechanics.CHSH.oneLoss t f)) =
    1 - p.mass t
```

### `PhyslibQuantumMechanics.CHSH.oneLoss_score`

The unweighted CHSH score of each one-loss plan is two.

```lean
theorem PhyslibQuantumMechanics.CHSH.oneLoss_score (t : Bool × Bool) (f : Bool) :
  PhyslibQuantumMechanics.Fine.score
      (PhyslibQuantumMechanics.Fine.deterministic (PhyslibQuantumMechanics.CHSH.oneLoss t f)) false
      false =
    2
```

### `PhyslibQuantumMechanics.CHSH.Settings.uniform_iff`

The conversion formula holds for every local binary table exactly
when the four setting pairs have equal probability.

```lean
theorem PhyslibQuantumMechanics.CHSH.Settings.uniform_iff (p : PhyslibQuantumMechanics.CHSH.Settings) :
  (∀ P ∈ PhyslibQuantumMechanics.Fine.localPolytope,
      p.game P = 1 / 2 + PhyslibQuantumMechanics.Fine.score P false false / 8) ↔
    ∀ (s : Bool × Bool), p.mass s = 1 / 4
```

### `PhyslibQuantumMechanics.CHSH.Mixture`

A finite hidden state drawn before the settings. It fixes both local
response tables and a conditional law for the pair of settings.

```lean
structure PhyslibQuantumMechanics.CHSH.Mixture.{u_1} (ι : Type u_1) [Fintype ι] : Type u_1
```

Definition:

```lean
structure Mixture (ι : Type*) [Fintype ι] where
  /-- Hidden-state probabilities. -/
  weight : ι → ℝ
  /-- Each state has nonnegative weight. -/
  nonneg : ∀ i, 0 ≤ weight i
  /-- Total probability one. -/
  total : ∑ i, weight i = 1
  /-- Conditional distribution of the setting pair. -/
  inputs : ι → Settings
  /-- Both stations' local answers for each setting. -/
  plan : ι → Plan
```

### `PhyslibQuantumMechanics.CHSH.Mixture.Yields`

Equality of the full joint laws, before and after averaging over
the hidden variable. No division by a zero setting probability is needed.

```lean
def PhyslibQuantumMechanics.CHSH.Mixture.Yields.{u_1} {ι : Type u_1} [Fintype ι]
  (M : PhyslibQuantumMechanics.CHSH.Mixture ι) (p : PhyslibQuantumMechanics.CHSH.Settings)
  (P : PhyslibQuantumMechanics.Fine.Table) : Prop
```

Definition:

```lean
def Yields (p : Settings) (P : Table) : Prop :=
  ∀ s : Bool × Bool, ∀ a b, (∑ i, M.weight i * (M.inputs i).mass s *
    deterministic (M.plan i) s.1 s.2 a b) = p.mass s * P s.1 s.2 a b
```

### `PhyslibQuantumMechanics.CHSH.Mixture.setting_mass`

Summing out both answers recovers the observed setting probabilities.

```lean
theorem PhyslibQuantumMechanics.CHSH.Mixture.setting_mass.{u_1} {ι : Type u_1} [Fintype ι]
  (M : PhyslibQuantumMechanics.CHSH.Mixture ι) {p : PhyslibQuantumMechanics.CHSH.Settings}
  {P : PhyslibQuantumMechanics.Fine.Table} (h : M.Yields p P)
  (hv : PhyslibQuantumMechanics.Fine.Valid P) (s : Bool × Bool) :
  ∑ i, M.weight i * (M.inputs i).mass s = p.mass s
```

Hypotheses:

- `h : M.Yields p P`
- `hv : PhyslibQuantumMechanics.Fine.Valid P`

### `PhyslibQuantumMechanics.CHSH.Mixture.game_eq`

The observed win probability is the average of the local win rates
under the corresponding conditional setting laws.

```lean
theorem PhyslibQuantumMechanics.CHSH.Mixture.game_eq.{u_1} {ι : Type u_1} [Fintype ι]
  (M : PhyslibQuantumMechanics.CHSH.Mixture ι) {p : PhyslibQuantumMechanics.CHSH.Settings}
  {P : PhyslibQuantumMechanics.Fine.Table} (h : M.Yields p P) :
  p.game P =
    ∑ i,
      M.weight i *
        (M.inputs i).winProb (PhyslibQuantumMechanics.Fine.answer (M.plan i).1)
          (PhyslibQuantumMechanics.Fine.answer (M.plan i).2)
```

Hypotheses:

- `h : M.Yields p P`

### `PhyslibQuantumMechanics.CHSH.Mixture.score_le`

For uniform observed settings, a conditional floor ℓ implies the
signed CHSH bound 4 − 8ℓ. It reduces to two at ℓ = 1/4.

```lean
theorem PhyslibQuantumMechanics.CHSH.Mixture.score_le.{u_1} {ι : Type u_1} [Fintype ι]
  (M : PhyslibQuantumMechanics.CHSH.Mixture ι) {P : PhyslibQuantumMechanics.Fine.Table}
  (h : M.Yields PhyslibQuantumMechanics.CHSH.Settings.uniform P)
  (hv : PhyslibQuantumMechanics.Fine.Valid P) {ℓ : ℝ}
  (hf : ∀ (i : ι) (s : Bool × Bool), ℓ ≤ (M.inputs i).mass s) :
  PhyslibQuantumMechanics.Fine.score P false false ≤ 4 - 8 * ℓ
```

Hypotheses:

- `h : M.Yields PhyslibQuantumMechanics.CHSH.Settings.uniform P`
- `hv : PhyslibQuantumMechanics.Fine.Valid P`
- `hf : ∀ (i : ι) (s : Bool × Bool), ℓ ≤ (M.inputs i).mass s`

## A setting source that avoids a plan's losing pair

### `PhyslibQuantumMechanics.CHSH.Settings.biased`

Give setting pair t probability ℓ and split the rest equally.

```lean
def PhyslibQuantumMechanics.CHSH.Settings.biased {ℓ : ℝ} (h : ℓ ∈ Set.Icc 0 (1 / 4)) (t : Bool × Bool) :
  PhyslibQuantumMechanics.CHSH.Settings
```

Definition:

```lean
def Settings.biased (h : ℓ ∈ Set.Icc (0 : ℝ) (1 / 4)) (t : Bool × Bool) : Settings where
  mass s := if s = t then ℓ else (1 - ℓ) / 3
  nonneg s := by split <;> linarith [h.1, h.2]
  total := by rcases t with ⟨_|_, _|_⟩ <;> simp [Fintype.sum_prod_type] <;> ring
```

### `PhyslibQuantumMechanics.CHSH.Settings.biased_floor`

All four probabilities respect the specified floor.

```lean
theorem PhyslibQuantumMechanics.CHSH.Settings.biased_floor {ℓ : ℝ} (h : ℓ ∈ Set.Icc 0 (1 / 4))
  (t s : Bool × Bool) : ℓ ≤ (PhyslibQuantumMechanics.CHSH.Settings.biased h t).mass s
```

Hypotheses:

- `h : ℓ ∈ Set.Icc 0 (1 / 4)`

### `PhyslibQuantumMechanics.CHSH.constant_example`

With the last pair sampled one time in eight, two constant answers
win seven times in eight while their unweighted CHSH score remains two.

```lean
theorem PhyslibQuantumMechanics.CHSH.constant_example :
  have p := PhyslibQuantumMechanics.CHSH.Settings.biased ⋯ (true, true);
  have P := PhyslibQuantumMechanics.Fine.deterministic ((false, false), false, false);
  (∀ (s : Bool × Bool), 1 / 8 ≤ p.mass s) ∧
    p.mass (true, true) = 1 / 8 ∧
      p.game P = 7 / 8 ∧ PhyslibQuantumMechanics.Fine.score P false false = 2
```

### `PhyslibQuantumMechanics.CHSH.Mixture.dependent`

Draw a losing pair and shared flip uniformly. Given these hidden bits,
sample settings with the least weight on this plan's losing pair.

```lean
def PhyslibQuantumMechanics.CHSH.Mixture.dependent {ℓ : ℝ} (h : ℓ ∈ Set.Icc 0 (1 / 4)) :
  PhyslibQuantumMechanics.CHSH.Mixture ((Bool × Bool) × Bool)
```

Definition:

```lean
def dependent (h : ℓ ∈ Set.Icc (0 : ℝ) (1 / 4)) : Mixture ((Bool × Bool) × Bool) where
  weight _ := 1 / 8
  nonneg _ := by norm_num
  total := by norm_num
  inputs i := Settings.biased h i.1
  plan i := oneLoss i.1 i.2
```

### `PhyslibQuantumMechanics.CHSH.Mixture.dependent_yields`

The setting frequencies are uniform, and every observed output cell
matches the isotropic table of visibility 1 − 2ℓ.

```lean
theorem PhyslibQuantumMechanics.CHSH.Mixture.dependent_yields {ℓ : ℝ} (h : ℓ ∈ Set.Icc 0 (1 / 4)) :
  (PhyslibQuantumMechanics.CHSH.Mixture.dependent h).Yields
    PhyslibQuantumMechanics.CHSH.Settings.uniform
    (PhyslibQuantumMechanics.Fine.isotropic (1 - 2 * ℓ))
```

Hypotheses:

- `h : ℓ ∈ Set.Icc 0 (1 / 4)`

### `PhyslibQuantumMechanics.CHSH.Mixture.attains`

The score bound is sharp at every feasible conditional floor, even
with uniform observed settings and no-signalling outputs.

```lean
theorem PhyslibQuantumMechanics.CHSH.Mixture.attains {ℓ : ℝ} (h : ℓ ∈ Set.Icc 0 (1 / 4)) :
  have M := PhyslibQuantumMechanics.CHSH.Mixture.dependent h;
  have P := PhyslibQuantumMechanics.Fine.isotropic (1 - 2 * ℓ);
  (∀ (i : (Bool × Bool) × Bool) (s : Bool × Bool), ℓ ≤ (M.inputs i).mass s) ∧
    M.Yields PhyslibQuantumMechanics.CHSH.Settings.uniform P ∧
      PhyslibQuantumMechanics.Fine.Valid P ∧
        PhyslibQuantumMechanics.Fine.NoSignalling P ∧
          PhyslibQuantumMechanics.Fine.score P false false = 4 - 8 * ℓ
```

Hypotheses:

- `h : ℓ ∈ Set.Icc 0 (1 / 4)`

### `PhyslibQuantumMechanics.CHSH.Mixture.positive_floor`

With every conditional probability at least one eighth, the observed
settings are uniform and the score is three. No setting-independent
local mixture can reproduce this same conditional output table.

```lean
theorem PhyslibQuantumMechanics.CHSH.Mixture.positive_floor :
  have M := PhyslibQuantumMechanics.CHSH.Mixture.dependent ⋯;
  have P := PhyslibQuantumMechanics.Fine.isotropic (3 / 4);
  (∀ (i : (Bool × Bool) × Bool) (s : Bool × Bool), 1 / 8 ≤ (M.inputs i).mass s) ∧
    (∀ (s : Bool × Bool), ∑ i, M.weight i * (M.inputs i).mass s = 1 / 4) ∧
      M.Yields PhyslibQuantumMechanics.CHSH.Settings.uniform P ∧
        PhyslibQuantumMechanics.Fine.Valid P ∧
          PhyslibQuantumMechanics.Fine.NoSignalling P ∧
            PhyslibQuantumMechanics.Fine.score P false false = 3 ∧
              P ∉ PhyslibQuantumMechanics.Fine.localPolytope
```

### `PhyslibQuantumMechanics.CHSH.Mixture.bragg_iff`

Exactly when a finite hidden mixture with local answers can simulate
the full ideal Bragg table at the phases in `Fine.isotropic_bragg`. The
observed setting pairs are uniform. The required conditional floor may
be as high as (2 − √2)/4.

```lean
theorem PhyslibQuantumMechanics.CHSH.Mixture.bragg_iff (α ℓ : ℝ) :
  (∃ ι x M,
      (∀ (i : ι) (s : Bool × Bool), ℓ ≤ (M.inputs i).mass s) ∧
        M.Yields PhyslibQuantumMechanics.CHSH.Settings.uniform fun x y a b =>
          PhyslibQuantumMechanics.Bell.outProb
            (PhyslibQuantumMechanics.Bragg.splitter (if x = true then α + Real.pi / 2 else α))
            (PhyslibQuantumMechanics.Bragg.splitter
              (if y = true then 5 * Real.pi / 4 else 3 * Real.pi / 4))
            (PhyslibQuantumMechanics.Bell.momentumPair α) (if a = true then 1 else 0)
            (if b = true then 1 else 0)) ↔
    ℓ ≤ (2 - √2) / 4
```
