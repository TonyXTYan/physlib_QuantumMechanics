# From three-party probabilities to full correlations

Module `PhyslibQuantumMechanics.Nonlocality.MultipartiteLaw`, source [`PhyslibQuantumMechanics/Nonlocality/MultipartiteLaw.lean`](../../../PhyslibQuantumMechanics/Nonlocality/MultipartiteLaw.lean).

Each of the eight setting triples has eight outcome probabilities.
A local law mixes products of three binary laws. A hybrid law mixes
products between a single station and a joint pair. The joint distribution
of the pair may depend arbitrarily on its two settings.

* `LocalLaw.local_corr` and `HybridLaw.hybrid_corr` transfer the two
  models to full correlations by linearity.
* `balanced` fills out a correlation table with uniform pair marginals.
  For a finite uniform model, `local_balanced` and `hybrid_balanced`
  recover the entire outcome law by shared random sign flips whose
  product is one.

No loss or selection is modelled here. Misses would need a local
assignment to one of the two output signs before using these results.

### `PhyslibQuantumMechanics.Multipartite.Table`

Three settings followed by three outcomes.

```lean
abbrev PhyslibQuantumMechanics.Multipartite.Table : Type
```

Definition:

```lean
abbrev Table := Bool → Bool → Bool → Bool → Bool → Bool → ℝ
```

### `PhyslibQuantumMechanics.Multipartite.sign`

False encodes +1 and true encodes −1.

```lean
def PhyslibQuantumMechanics.Multipartite.sign (a : Bool) : ℝ
```

Definition:

```lean
def sign (a : Bool) : ℝ := if a then -1 else 1
```

### `PhyslibQuantumMechanics.Multipartite.parity`

Product of three reported signs.

```lean
def PhyslibQuantumMechanics.Multipartite.parity (a b c : Bool) : ℝ
```

Definition:

```lean
def parity (a b c : Bool) : ℝ := sign a * sign b * sign c
```

### `PhyslibQuantumMechanics.Multipartite.abs_parity`

The triple sign has unit magnitude.

```lean
theorem PhyslibQuantumMechanics.Multipartite.abs_parity (a b c : Bool) :
  |PhyslibQuantumMechanics.Multipartite.parity a b c| = 1
```

### `PhyslibQuantumMechanics.Multipartite.binary`

The law of one sign with mean m.

```lean
def PhyslibQuantumMechanics.Multipartite.binary (m : ℝ) (a : Bool) : ℝ
```

Definition:

```lean
def binary (m : ℝ) (a : Bool) : ℝ := (1 + m * sign a) / 2
```

### `PhyslibQuantumMechanics.Multipartite.binary_valid`

A valid binary response for every mean between −1 and 1.

```lean
theorem PhyslibQuantumMechanics.Multipartite.binary_valid {m : ℝ} (h : |m| ≤ 1) :
  (∀ (a : Bool), 0 ≤ PhyslibQuantumMechanics.Multipartite.binary m a) ∧
    ∑ a, PhyslibQuantumMechanics.Multipartite.binary m a = 1
```

Hypotheses:

- `h : |m| ≤ 1`

### `PhyslibQuantumMechanics.Multipartite.productLaw`

The product law for three stations with given conditional means.

```lean
def PhyslibQuantumMechanics.Multipartite.productLaw (f g h : Bool → ℝ) :
  PhyslibQuantumMechanics.Multipartite.Table
```

Definition:

```lean
def productLaw (f g h : Bool → ℝ) : Table := fun x y z a b c =>
  binary (f x) a * binary (g y) b * binary (h z) c
```

### `PhyslibQuantumMechanics.Multipartite.Independent`

A conditionally independent law with each response depending
only on its own setting.

```lean
def PhyslibQuantumMechanics.Multipartite.Independent (P : PhyslibQuantumMechanics.Multipartite.Table) :
  Prop
```

Definition:

```lean
def Independent (P : Table) : Prop :=
  ∃ f g h : Bool → ℝ, (∀ x, |f x| ≤ 1) ∧ (∀ y, |g y| ≤ 1) ∧
    (∀ z, |h z| ≤ 1) ∧ P = productLaw f g h
```

### `PhyslibQuantumMechanics.Multipartite.LocalLaw`

Full outcome laws admitting a fully local model.

```lean
def PhyslibQuantumMechanics.Multipartite.LocalLaw (P : PhyslibQuantumMechanics.Multipartite.Table) :
  Prop
```

Definition:

```lean
def LocalLaw (P : Table) : Prop := Mixture Independent P
```

### `PhyslibQuantumMechanics.Multipartite.Joint`

A joint distribution of two outputs at each setting pair.
Within the pair no independence or no-signalling condition is imposed.

```lean
def PhyslibQuantumMechanics.Multipartite.Joint (d : Bool → Bool → Bool → Bool → ℝ) : Prop
```

Definition:

```lean
def Joint (d : Bool → Bool → Bool → Bool → ℝ) : Prop :=
  (∀ x y a b, 0 ≤ d x y a b) ∧ ∀ x y, ∑ a, ∑ b, d x y a b = 1
```

### `PhyslibQuantumMechanics.Multipartite.Cut.law`

The isolated sign has mean f and the two other signs have joint law d.

```lean
def PhyslibQuantumMechanics.Multipartite.Cut.law (k : PhyslibQuantumMechanics.Multipartite.Cut)
  (f : Bool → ℝ) (d : Bool → Bool → Bool → Bool → ℝ) : PhyslibQuantumMechanics.Multipartite.Table
```

Definition:

```lean
def Cut.law (k : Cut) (f : Bool → ℝ) (d : Bool → Bool → Bool → Bool → ℝ) : Table :=
  match k with
  | .alice => fun x y z a b c => binary (f x) a * d y z b c
  | .bob => fun x y z a b c => binary (f y) b * d x z a c
  | .charlie => fun x y z a b c => binary (f z) c * d x y a b
```

### `PhyslibQuantumMechanics.Multipartite.Separated`

The three-outcome law factors across one of the three cuts.

```lean
def PhyslibQuantumMechanics.Multipartite.Separated (P : PhyslibQuantumMechanics.Multipartite.Table) :
  Prop
```

Definition:

```lean
def Separated (P : Table) : Prop :=
  ∃ (k : Cut) (f : Bool → ℝ) (d : Bool → Bool → Bool → Bool → ℝ),
    (∀ x, |f x| ≤ 1) ∧ Joint d ∧ P = k.law f d
```

### `PhyslibQuantumMechanics.Multipartite.HybridLaw`

Mixture over the possible cuts, with one common hidden-state law.

```lean
def PhyslibQuantumMechanics.Multipartite.HybridLaw (P : PhyslibQuantumMechanics.Multipartite.Table) :
  Prop
```

Definition:

```lean
def HybridLaw (P : Table) : Prop := Mixture Separated P
```

### `PhyslibQuantumMechanics.Multipartite.corr`

Averaging the product of the three signs is linear in the table.

```lean
def PhyslibQuantumMechanics.Multipartite.corr :
  PhyslibQuantumMechanics.Multipartite.Table →L[ℝ] PhyslibQuantumMechanics.Multipartite.Corr
```

Definition:

```lean
def corr : Table →L[ℝ] Corr :=
  { toFun := fun P x y z => ∑ a, ∑ b, ∑ c, parity a b c * P x y z a b c
    map_add' := by
      intro P Q
      funext x y z
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro r P
      funext x y z
      simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
    cont := by fun_prop }
```

### `PhyslibQuantumMechanics.Multipartite.corr_eq`

The eight-term formula for a single setting triple.

```lean
theorem PhyslibQuantumMechanics.Multipartite.corr_eq (P : PhyslibQuantumMechanics.Multipartite.Table)
  (x y z : Bool) :
  PhyslibQuantumMechanics.Multipartite.corr P x y z =
    ∑ a, ∑ b, ∑ c, PhyslibQuantumMechanics.Multipartite.parity a b c * P x y z a b c
```

### `PhyslibQuantumMechanics.Multipartite.LocalLaw.local_corr`

A fully local model for all the outputs gives a local model for
the eight product expectations.

```lean
theorem PhyslibQuantumMechanics.Multipartite.LocalLaw.local_corr
  {P : PhyslibQuantumMechanics.Multipartite.Table}
  (hp : PhyslibQuantumMechanics.Multipartite.LocalLaw P) :
  PhyslibQuantumMechanics.Multipartite.Local (PhyslibQuantumMechanics.Multipartite.corr P)
```

Hypotheses:

- `hp : PhyslibQuantumMechanics.Multipartite.LocalLaw P`

### `PhyslibQuantumMechanics.Multipartite.Joint.bound`

A joint binary distribution gives a bounded product expectation.

```lean
theorem PhyslibQuantumMechanics.Multipartite.Joint.bound {d : Bool → Bool → Bool → Bool → ℝ}
  (h : PhyslibQuantumMechanics.Multipartite.Joint d) (x y : Bool) :
  |∑ a,
        ∑ b,
          PhyslibQuantumMechanics.Multipartite.sign a *
              PhyslibQuantumMechanics.Multipartite.sign b *
            d x y a b| ≤
    1
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Multipartite.Joint d`

### `PhyslibQuantumMechanics.Multipartite.HybridLaw.hybrid_corr`

A hidden-state law over possibly different cuts also yields a
hybrid model for the full correlations.

```lean
theorem PhyslibQuantumMechanics.Multipartite.HybridLaw.hybrid_corr
  {P : PhyslibQuantumMechanics.Multipartite.Table}
  (hp : PhyslibQuantumMechanics.Multipartite.HybridLaw P) :
  PhyslibQuantumMechanics.Multipartite.Hybrid (PhyslibQuantumMechanics.Multipartite.corr P)
```

Hypotheses:

- `hp : PhyslibQuantumMechanics.Multipartite.HybridLaw P`

### `PhyslibQuantumMechanics.Multipartite.balanced`

The outcome table with full correlations E and uniform pair marginals.

```lean
def PhyslibQuantumMechanics.Multipartite.balanced (E : PhyslibQuantumMechanics.Multipartite.Corr) :
  PhyslibQuantumMechanics.Multipartite.Table
```

Definition:

```lean
def balanced (E : Corr) : Table := fun x y z a b c => (1 + parity a b c * E x y z) / 8
```

### `PhyslibQuantumMechanics.Multipartite.balanced_nonneg`

Every entry is nonnegative when the correlations are in range.

```lean
theorem PhyslibQuantumMechanics.Multipartite.balanced_nonneg {E : PhyslibQuantumMechanics.Multipartite.Corr}
  (h : ∀ (x y z : Bool), |E x y z| ≤ 1) (x y z a b c : Bool) :
  0 ≤ PhyslibQuantumMechanics.Multipartite.balanced E x y z a b c
```

Hypotheses:

- `h : ∀ (x y z : Bool), |E x y z| ≤ 1`

### `PhyslibQuantumMechanics.Multipartite.balanced_pairs`

The three pair marginals are uniform at every setting triple.

```lean
theorem PhyslibQuantumMechanics.Multipartite.balanced_pairs (E : PhyslibQuantumMechanics.Multipartite.Corr)
  (x y z a b c : Bool) :
  ∑ i, PhyslibQuantumMechanics.Multipartite.balanced E x y z i b c = 1 / 4 ∧
    ∑ j, PhyslibQuantumMechanics.Multipartite.balanced E x y z a j c = 1 / 4 ∧
      ∑ k, PhyslibQuantumMechanics.Multipartite.balanced E x y z a b k = 1 / 4
```

### `PhyslibQuantumMechanics.Multipartite.balanced_total`

The eight output probabilities at each setting triple sum to one.

```lean
theorem PhyslibQuantumMechanics.Multipartite.balanced_total (E : PhyslibQuantumMechanics.Multipartite.Corr)
  (x y z : Bool) : ∑ a, ∑ b, ∑ c, PhyslibQuantumMechanics.Multipartite.balanced E x y z a b c = 1
```

### `PhyslibQuantumMechanics.Multipartite.corr_balanced`

Computing the full correlations recovers the original table of means.

```lean
theorem PhyslibQuantumMechanics.Multipartite.corr_balanced (E : PhyslibQuantumMechanics.Multipartite.Corr) :
  PhyslibQuantumMechanics.Multipartite.corr (PhyslibQuantumMechanics.Multipartite.balanced E) = E
```

## Lifting finite correlation models to all the outcomes

### `PhyslibQuantumMechanics.Multipartite.average`

Uniform average of a finite list of tables indexed by a finite type.

```lean
def PhyslibQuantumMechanics.Multipartite.average {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {ι : Type} [Fintype ι] (P : ι → X) : X
```

Definition:

```lean
def average {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ι : Type} [Fintype ι] (P : ι → X) : X :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i, P i
```

### `PhyslibQuantumMechanics.Multipartite.local_balanced`

Two shared mask bits reproduce all eight output probabilities
from any finite uniform mixture of local correlation tables.

```lean
theorem PhyslibQuantumMechanics.Multipartite.local_balanced {ι : Type} [Fintype ι] [Nonempty ι]
  (T : ι → PhyslibQuantumMechanics.Multipartite.Corr)
  (ht : ∀ (i : ι), PhyslibQuantumMechanics.Multipartite.Product (T i)) :
  PhyslibQuantumMechanics.Multipartite.LocalLaw
    (PhyslibQuantumMechanics.Multipartite.balanced (PhyslibQuantumMechanics.Multipartite.average T))
```

Hypotheses:

- `[Nonempty ι]`
- `ht : ∀ (i : ι), PhyslibQuantumMechanics.Multipartite.Product (T i)`

### `PhyslibQuantumMechanics.Multipartite.hybrid_balanced`

One shared mask bit between the isolated station and the joint
pair suffices for a finite uniform hybrid mixture.

```lean
theorem PhyslibQuantumMechanics.Multipartite.hybrid_balanced {ι : Type} [Fintype ι] [Nonempty ι]
  (T : ι → PhyslibQuantumMechanics.Multipartite.Corr)
  (ht : ∀ (i : ι), PhyslibQuantumMechanics.Multipartite.Split (T i)) :
  PhyslibQuantumMechanics.Multipartite.HybridLaw
    (PhyslibQuantumMechanics.Multipartite.balanced (PhyslibQuantumMechanics.Multipartite.average T))
```

Hypotheses:

- `[Nonempty ι]`
- `ht : ∀ (i : ι), PhyslibQuantumMechanics.Multipartite.Split (T i)`
