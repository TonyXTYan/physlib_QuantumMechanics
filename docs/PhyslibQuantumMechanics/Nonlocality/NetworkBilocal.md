# A Bell inequality for two independent sources

Module `PhyslibQuantumMechanics.Nonlocality.NetworkBilocal`, source [`PhyslibQuantumMechanics/Nonlocality/NetworkBilocal.lean`](../../../PhyslibQuantumMechanics/Nonlocality/NetworkBilocal.lean).

Alice and Charlie choose settings `x,z` and return bits `a,c`. The middle
station receives one system from each source and returns a *single* pair
of bits `b`, with no setting. For each of the middle bits form a three-party
correlation, scoring bit zero as +1. Average the first over all settings to
get `I`. Alternate signs on the second to get `J`.

With independent source variables and local response laws,
`√|I| + √|J| ≤ 1`. The argument factors the two independent averages after
bounding the central response by one. All hidden spaces are finite with
arbitrary probability weights. The responses may be stochastic, including
any correlation between the two middle bits. The same source weights apply
at each pair of settings and every trial returns all four bits.

The normalisation follows Branciard, Rosset, Gisin and Pironio,
*Bilocal versus nonbilocal correlations in entanglement-swapping
experiments*, Phys. Rev. A 85, 032119 (2012), scenario with four
possible results at the middle station.

### `PhyslibQuantumMechanics.Network.Bit`

A binary setting or outcome.

```lean
abbrev PhyslibQuantumMechanics.Network.Bit : Type
```

Definition:

```lean
abbrev Bit := Fin 2
```

### `PhyslibQuantumMechanics.Network.Bits`

Two bits reported together.

```lean
abbrev PhyslibQuantumMechanics.Network.Bits : Type
```

Definition:

```lean
abbrev Bits := Bit × Bit
```

### `PhyslibQuantumMechanics.Network.Table`

Tables indexed by settings `x,z` and outcomes `a,b,c`, in that order.

```lean
abbrev PhyslibQuantumMechanics.Network.Table : Type
```

Definition:

```lean
abbrev Table := Bit → Bit → Bit → Bits → Bit → ℝ
```

### `PhyslibQuantumMechanics.Network.sign`

Assign +1 to zero and −1 to one.

```lean
def PhyslibQuantumMechanics.Network.sign (a : PhyslibQuantumMechanics.Network.Bit) : ℝ
```

Definition:

```lean
def sign (a : Bit) : ℝ := if a = 0 then 1 else -1
```

### `PhyslibQuantumMechanics.Network.sign_zero`

Bit zero has positive sign.

```lean
theorem PhyslibQuantumMechanics.Network.sign_zero : PhyslibQuantumMechanics.Network.sign 0 = 1
```

### `PhyslibQuantumMechanics.Network.sign_one`

Bit one has negative sign.

```lean
theorem PhyslibQuantumMechanics.Network.sign_one : PhyslibQuantumMechanics.Network.sign 1 = -1
```

### `PhyslibQuantumMechanics.Network.abs_sign`

Both binary values have magnitude one.

```lean
theorem PhyslibQuantumMechanics.Network.abs_sign (a : PhyslibQuantumMechanics.Network.Bit) :
  |PhyslibQuantumMechanics.Network.sign a| = 1
```

### `PhyslibQuantumMechanics.Network.sign_sq`

Squaring removes the sign.

```lean
theorem PhyslibQuantumMechanics.Network.sign_sq (a : PhyslibQuantumMechanics.Network.Bit) :
  PhyslibQuantumMechanics.Network.sign a ^ 2 = 1
```

### `PhyslibQuantumMechanics.Network.middle`

Select one of the two bits in the middle record.

```lean
def PhyslibQuantumMechanics.Network.middle (b : PhyslibQuantumMechanics.Network.Bits)
  (k : PhyslibQuantumMechanics.Network.Bit) : PhyslibQuantumMechanics.Network.Bit
```

Definition:

```lean
def middle (b : Bits) (k : Bit) : Bit := if k = 0 then b.1 else b.2
```

### `PhyslibQuantumMechanics.Network.IsLaw`

Each setting pair has a normalised nonnegative outcome table.

```lean
def PhyslibQuantumMechanics.Network.IsLaw (P : PhyslibQuantumMechanics.Network.Table) : Prop
```

Definition:

```lean
def IsLaw (P : Table) : Prop :=
  (∀ x z a b c, 0 ≤ P x z a b c) ∧ ∀ x z, ∑ a, ∑ b, ∑ c, P x z a b c = 1
```

### `PhyslibQuantumMechanics.Network.NoSignalling`

Neither edge setting affects the remote joint marginal. There is no
setting at the middle station.

```lean
def PhyslibQuantumMechanics.Network.NoSignalling (P : PhyslibQuantumMechanics.Network.Table) : Prop
```

Definition:

```lean
def NoSignalling (P : Table) : Prop :=
  (∀ x z z' a b, ∑ c, P x z a b c = ∑ c, P x z' a b c) ∧
  (∀ x x' z b c, ∑ a, P x z a b c = ∑ a, P x' z a b c)
```

### `PhyslibQuantumMechanics.Network.corr`

Three-party correlator formed with middle bit `k`.

```lean
def PhyslibQuantumMechanics.Network.corr (P : PhyslibQuantumMechanics.Network.Table)
  (k x z : PhyslibQuantumMechanics.Network.Bit) : ℝ
```

Definition:

```lean
def corr (P : Table) (k x z : Bit) : ℝ :=
  ∑ a, ∑ b, ∑ c, P x z a b c * (sign a * sign (middle b k) * sign c)
```

### `PhyslibQuantumMechanics.Network.score`

One of the two signed averages of three-party correlations.

```lean
def PhyslibQuantumMechanics.Network.score (P : PhyslibQuantumMechanics.Network.Table)
  (k : PhyslibQuantumMechanics.Network.Bit) : ℝ
```

Definition:

```lean
def score (P : Table) (k : Bit) : ℝ :=
  (corr P k 0 0 + sign k * corr P k 0 1 + sign k * corr P k 1 0 + corr P k 1 1) / 4
```

### `PhyslibQuantumMechanics.Network.witness`

The nonlinear bilocality witness `√|I| + √|J|`.

```lean
def PhyslibQuantumMechanics.Network.witness (P : PhyslibQuantumMechanics.Network.Table) : ℝ
```

Definition:

```lean
def witness (P : Table) : ℝ := √|score P 0| + √|score P 1|
```

### `PhyslibQuantumMechanics.Network.Weights`

A finite probability law, allowing zero weights.

```lean
structure PhyslibQuantumMechanics.Network.Weights.{u_1} (ι : Type u_1) [Fintype ι] : Type u_1
```

Definition:

```lean
structure Weights (ι : Type*) [Fintype ι] where
  /-- Probability of an elementary result. -/
  mass : ι → ℝ
  /-- Every weight is nonnegative. -/
  nonneg : ∀ i, 0 ≤ mass i
  /-- The weights add to one. -/
  total : ∑ i, mass i = 1
```

### `PhyslibQuantumMechanics.Network.Weights.mean`

Average over the given weights.

```lean
def PhyslibQuantumMechanics.Network.Weights.mean.{u_1} {ι : Type u_1} [Fintype ι]
  (w : PhyslibQuantumMechanics.Network.Weights ι) (f : ι → ℝ) : ℝ
```

Definition:

```lean
def mean (f : ι → ℝ) : ℝ := ∑ i, w.mass i * f i
```

### `PhyslibQuantumMechanics.Network.Weights.mean_const`

The expectation of a constant.

```lean
theorem PhyslibQuantumMechanics.Network.Weights.mean_const.{u_1} {ι : Type u_1} [Fintype ι]
  (w : PhyslibQuantumMechanics.Network.Weights ι) (r : ℝ) : (w.mean fun x => r) = r
```

### `PhyslibQuantumMechanics.Network.Weights.mean_mono`

Monotonicity of the finite average.

```lean
theorem PhyslibQuantumMechanics.Network.Weights.mean_mono.{u_1} {ι : Type u_1} [Fintype ι]
  (w : PhyslibQuantumMechanics.Network.Weights ι) {f g : ι → ℝ} (h : ∀ (i : ι), f i ≤ g i) :
  w.mean f ≤ w.mean g
```

Hypotheses:

- `h : ∀ (i : ι), f i ≤ g i`

### `PhyslibQuantumMechanics.Network.Weights.abs_mean_le`

The absolute mean is at most the mean absolute value.

```lean
theorem PhyslibQuantumMechanics.Network.Weights.abs_mean_le.{u_1} {ι : Type u_1} [Fintype ι]
  (w : PhyslibQuantumMechanics.Network.Weights ι) (f : ι → ℝ) : |w.mean f| ≤ w.mean fun i => |f i|
```

### `PhyslibQuantumMechanics.Network.Weights.abs_mean_sign`

A stochastic response with scores ±1 has a mean in [−1,1].

```lean
theorem PhyslibQuantumMechanics.Network.Weights.abs_mean_sign.{u_1} {ι : Type u_1} [Fintype ι]
  (w : PhyslibQuantumMechanics.Network.Weights ι) (f : ι → PhyslibQuantumMechanics.Network.Bit) :
  |w.mean fun i => PhyslibQuantumMechanics.Network.sign (f i)| ≤ 1
```

### `PhyslibQuantumMechanics.Network.Weights.mean_sum`

Finite sums of observables commute with a weighted mean.

```lean
theorem PhyslibQuantumMechanics.Network.Weights.mean_sum.{u_1, u_3} {ι : Type u_1} [Fintype ι]
  (w : PhyslibQuantumMechanics.Network.Weights ι) {T : Type u_3} [Fintype T] (f : T → ι → ℝ) :
  ∑ t, w.mean (f t) = w.mean fun i => ∑ t, f t i
```

### `PhyslibQuantumMechanics.Network.Weights.mean_mul`

A constant right factor may be brought inside a weighted mean.

```lean
theorem PhyslibQuantumMechanics.Network.Weights.mean_mul.{u_1} {ι : Type u_1} [Fintype ι]
  (w : PhyslibQuantumMechanics.Network.Weights ι) (f : ι → ℝ) (r : ℝ) :
  w.mean f * r = w.mean fun i => f i * r
```

### `PhyslibQuantumMechanics.Network.Weights.mul_mean`

A constant left factor may be brought inside a weighted mean.

```lean
theorem PhyslibQuantumMechanics.Network.Weights.mul_mean.{u_1} {ι : Type u_1} [Fintype ι]
  (w : PhyslibQuantumMechanics.Network.Weights ι) (r : ℝ) (f : ι → ℝ) :
  r * w.mean f = w.mean fun i => r * f i
```

### `PhyslibQuantumMechanics.Network.Weights.mean_add`

Weighted means are additive.

```lean
theorem PhyslibQuantumMechanics.Network.Weights.mean_add.{u_1} {ι : Type u_1} [Fintype ι]
  (w : PhyslibQuantumMechanics.Network.Weights ι) (f g : ι → ℝ) :
  w.mean f + w.mean g = w.mean fun i => f i + g i
```

### `PhyslibQuantumMechanics.Network.Model`

Two independent hidden variables and the three conditional response laws.
The middle station may use *both* variables to generate its pair of bits.

```lean
structure PhyslibQuantumMechanics.Network.Model.{u_3, u_4} (ι : Type u_3) (κ : Type u_4) [Fintype ι]
  [Fintype κ] : Type (max u_3 u_4)
```

Definition:

```lean
structure Model (ι κ : Type*) [Fintype ι] [Fintype κ] where
  /-- Law of the left source. -/
  left : Weights ι
  /-- Law of the right source. -/
  right : Weights κ
  /-- Alice sees only her setting and the left variable. -/
  alice : Bit → ι → Weights Bit
  /-- The central response is a joint law of two bits. -/
  bob : ι → κ → Weights Bits
  /-- Charlie sees only his setting and the right variable. -/
  charlie : Bit → κ → Weights Bit
```

### `PhyslibQuantumMechanics.Network.Model.table`

Conditional independence of station responses and independent source weights.

```lean
def PhyslibQuantumMechanics.Network.Model.table.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [Fintype κ] (M : PhyslibQuantumMechanics.Network.Model ι κ) :
  PhyslibQuantumMechanics.Network.Table
```

Definition:

```lean
def table : Table := fun x z a b c =>
  M.left.mean fun i => M.right.mean fun j =>
    (M.alice x i).mass a * (M.bob i j).mass b * (M.charlie z j).mass c
```

### `PhyslibQuantumMechanics.Network.Model.isLaw`

The hidden-variable construction gives a probability distribution at each setting.

```lean
theorem PhyslibQuantumMechanics.Network.Model.isLaw.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [Fintype κ] (M : PhyslibQuantumMechanics.Network.Model ι κ) :
  PhyslibQuantumMechanics.Network.IsLaw M.table
```

### `PhyslibQuantumMechanics.Network.Model.noSignalling`

The same construction respects no-signalling.

```lean
theorem PhyslibQuantumMechanics.Network.Model.noSignalling.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [Fintype κ] (M : PhyslibQuantumMechanics.Network.Model ι κ) :
  PhyslibQuantumMechanics.Network.NoSignalling M.table
```

### `PhyslibQuantumMechanics.Network.Model.corr_fixed`

For fixed source values the three local responses factorise.

```lean
theorem PhyslibQuantumMechanics.Network.Model.corr_fixed
  (A : PhyslibQuantumMechanics.Network.Weights PhyslibQuantumMechanics.Network.Bit)
  (B : PhyslibQuantumMechanics.Network.Weights PhyslibQuantumMechanics.Network.Bits)
  (C : PhyslibQuantumMechanics.Network.Weights PhyslibQuantumMechanics.Network.Bit)
  (k : PhyslibQuantumMechanics.Network.Bit) :
  ∑ a,
      ∑ b,
        ∑ c,
          A.mass a * B.mass b * C.mass c *
            (PhyslibQuantumMechanics.Network.sign a *
                PhyslibQuantumMechanics.Network.sign (PhyslibQuantumMechanics.Network.middle b k) *
              PhyslibQuantumMechanics.Network.sign c) =
    (A.mean PhyslibQuantumMechanics.Network.sign *
        B.mean fun b =>
          PhyslibQuantumMechanics.Network.sign (PhyslibQuantumMechanics.Network.middle b k)) *
      C.mean PhyslibQuantumMechanics.Network.sign
```

### `PhyslibQuantumMechanics.Network.Model.corr_eq`

Condition on both sources. The three local signed means then multiply.

```lean
theorem PhyslibQuantumMechanics.Network.Model.corr_eq.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [Fintype κ] (M : PhyslibQuantumMechanics.Network.Model ι κ)
  (k x z : PhyslibQuantumMechanics.Network.Bit) :
  PhyslibQuantumMechanics.Network.corr M.table k x z =
    M.left.mean fun i =>
      M.right.mean fun j =>
        ((M.alice x i).mean PhyslibQuantumMechanics.Network.sign *
            (M.bob i j).mean fun b =>
              PhyslibQuantumMechanics.Network.sign (PhyslibQuantumMechanics.Network.middle b k)) *
          (M.charlie z j).mean PhyslibQuantumMechanics.Network.sign
```

### `PhyslibQuantumMechanics.Network.Model.split`

Half-sum (k = 0) or half-difference (k = 1) of the two local means.

```lean
def PhyslibQuantumMechanics.Network.Model.split
  (A :
    PhyslibQuantumMechanics.Network.Bit →
      PhyslibQuantumMechanics.Network.Weights PhyslibQuantumMechanics.Network.Bit)
  (k : PhyslibQuantumMechanics.Network.Bit) : ℝ
```

Definition:

```lean
def split (A : Bit → Weights Bit) (k : Bit) : ℝ :=
  ((A 0).mean sign + sign k * (A 1).mean sign) / 2
```

### `PhyslibQuantumMechanics.Network.Model.split_le`

The two absolute half-combinations of a local response sum to at most one.

```lean
theorem PhyslibQuantumMechanics.Network.Model.split_le
  (A :
    PhyslibQuantumMechanics.Network.Bit →
      PhyslibQuantumMechanics.Network.Weights PhyslibQuantumMechanics.Network.Bit) :
  |PhyslibQuantumMechanics.Network.Model.split A 0| +
      |PhyslibQuantumMechanics.Network.Model.split A 1| ≤
    1
```

### `PhyslibQuantumMechanics.Network.Model.split_mean_le`

The split bound also holds after averaging over a source.

```lean
theorem PhyslibQuantumMechanics.Network.Model.split_mean_le.{u_3} {α : Type u_3} [Fintype α]
  (w : PhyslibQuantumMechanics.Network.Weights α)
  (A :
    PhyslibQuantumMechanics.Network.Bit →
      α → PhyslibQuantumMechanics.Network.Weights PhyslibQuantumMechanics.Network.Bit) :
  ((w.mean fun i => |PhyslibQuantumMechanics.Network.Model.split (fun x => A x i) 0|) +
      w.mean fun i => |PhyslibQuantumMechanics.Network.Model.split (fun x => A x i) 1|) ≤
    1
```

### `PhyslibQuantumMechanics.Network.Model.bilocal`

**Bilocal inequality.** The two square roots add to at most one.
Independence of the source variables is used when bounding the central
response by one and separating the two remaining averages.

```lean
theorem PhyslibQuantumMechanics.Network.Model.bilocal.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [Fintype κ] (M : PhyslibQuantumMechanics.Network.Model ι κ) :
  PhyslibQuantumMechanics.Network.witness M.table ≤ 1
```

### `PhyslibQuantumMechanics.Network.IsBilocal`

A finite bilocal model exists, with no specified bound on the two
numbers of hidden states.

```lean
def PhyslibQuantumMechanics.Network.IsBilocal (P : PhyslibQuantumMechanics.Network.Table) : Prop
```

Definition:

```lean
def IsBilocal (P : Table) : Prop :=
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (M : Model ι κ), M.table = P
```

### `PhyslibQuantumMechanics.Network.IsBilocal.witness_le`

Exceeding the threshold rules out *every* finite independent-source model.

```lean
theorem PhyslibQuantumMechanics.Network.IsBilocal.witness_le {P : PhyslibQuantumMechanics.Network.Table}
  (h : PhyslibQuantumMechanics.Network.IsBilocal P) : PhyslibQuantumMechanics.Network.witness P ≤ 1
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Network.IsBilocal P`
