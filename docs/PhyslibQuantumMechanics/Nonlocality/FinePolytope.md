# The binary local polytope

Module `PhyslibQuantumMechanics.Nonlocality.FinePolytope`, source [`PhyslibQuantumMechanics/Nonlocality/FinePolytope.lean`](../../../PhyslibQuantumMechanics/Nonlocality/FinePolytope.lean).

Each of two stations has two settings and two possible outputs. A table
gives all sixteen conditional probabilities, including the local marginals.
A local plan fixes the answers to both settings at both stations. A joint
distribution on plans gives a point in the convex hull of the sixteen
deterministic tables.

* `HasJoint.mem_localPolytope` sends a joint law to this convex hull.
* `local_constraints` proves positivity, normalisation, no signalling
  and all eight CHSH inequalities for every point in it.

The same mixing weights are used at every setting pair. No trials are
discarded. The converse is Fine's theorem, proved in `Fine.lean`.

### `PhyslibQuantumMechanics.Fine.Table`

`p x y a b` is the probability of outputs `a,b` for settings `x,y`.

```lean
abbrev PhyslibQuantumMechanics.Fine.Table : Type
```

Definition:

```lean
abbrev Table := Bool → Bool → Bool → Bool → ℝ
```

### `PhyslibQuantumMechanics.Fine.Valid`

Nonnegative, normalised probabilities separately at each setting pair.

```lean
def PhyslibQuantumMechanics.Fine.Valid (p : PhyslibQuantumMechanics.Fine.Table) : Prop
```

Definition:

```lean
def Valid (p : Table) : Prop :=
  (∀ x y a b, 0 ≤ p x y a b) ∧ ∀ x y, ∑ a, ∑ b, p x y a b = 1
```

### `PhyslibQuantumMechanics.Fine.NoSignalling`

Each station's output distribution is independent of the remote setting.

```lean
def PhyslibQuantumMechanics.Fine.NoSignalling (p : PhyslibQuantumMechanics.Fine.Table) : Prop
```

Definition:

```lean
def NoSignalling (p : Table) : Prop :=
  (∀ x y z a, ∑ b, p x y a b = ∑ b, p x z a b) ∧
  (∀ x z y b, ∑ a, p x y a b = ∑ a, p z y a b)
```

### `PhyslibQuantumMechanics.Fine.corr`

Expected product of the signs obtained by assigning +1 to false and −1 to true.

```lean
def PhyslibQuantumMechanics.Fine.corr (p : PhyslibQuantumMechanics.Fine.Table) (x y : Bool) : ℝ
```

Definition:

```lean
def corr (p : Table) (x y : Bool) : ℝ :=
  p x y false false + p x y true true - p x y false true - p x y true false
```

### `PhyslibQuantumMechanics.Fine.score`

Signed CHSH expression with the minus sign at `(!x,!y)`.

```lean
def PhyslibQuantumMechanics.Fine.score (p : PhyslibQuantumMechanics.Fine.Table) (x y : Bool) : ℝ
```

Definition:

```lean
def score (p : Table) (x y : Bool) : ℝ :=
  corr p x y + corr p x (!y) + corr p (!x) y - corr p (!x) (!y)
```

### `PhyslibQuantumMechanics.Fine.Facets`

The four choices of the negative term and the two overall signs.

```lean
def PhyslibQuantumMechanics.Fine.Facets (p : PhyslibQuantumMechanics.Fine.Table) : Prop
```

Definition:

```lean
def Facets (p : Table) : Prop := ∀ x y, |score p x y| ≤ 2
```

### `PhyslibQuantumMechanics.Fine.Answers`

Ordered pair of answers at settings false, true.

```lean
abbrev PhyslibQuantumMechanics.Fine.Answers : Type
```

Definition:

```lean
abbrev Answers := Bool × Bool
```

### `PhyslibQuantumMechanics.Fine.answer`

Read one of the two prescribed answers.

```lean
def PhyslibQuantumMechanics.Fine.answer (i : PhyslibQuantumMechanics.Fine.Answers) (x : Bool) : Bool
```

Definition:

```lean
def answer (i : Answers) (x : Bool) : Bool := if x then i.2 else i.1
```

### `PhyslibQuantumMechanics.Fine.Plan`

The four answers `((A₀,A₁),(B₀,B₁))` fixing a deterministic local strategy.

```lean
abbrev PhyslibQuantumMechanics.Fine.Plan : Type
```

Definition:

```lean
abbrev Plan := Answers × Answers
```

### `PhyslibQuantumMechanics.Fine.deterministic`

The conditional probability table of one local strategy.

```lean
def PhyslibQuantumMechanics.Fine.deterministic (q : PhyslibQuantumMechanics.Fine.Plan) :
  PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def deterministic (q : Plan) : Table := fun x y a b =>
  if answer q.1 x = a ∧ answer q.2 y = b then 1 else 0
```

### `PhyslibQuantumMechanics.Fine.localPolytope`

Convex hull in the space of full conditional probabilities.

```lean
def PhyslibQuantumMechanics.Fine.localPolytope : Set PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def localPolytope : Set Table := convexHull ℝ (Set.range deterministic)
```

### `PhyslibQuantumMechanics.Fine.HasJoint`

A single joint probability law on all four answers has exactly the
four given pair marginals.

```lean
def PhyslibQuantumMechanics.Fine.HasJoint (p : PhyslibQuantumMechanics.Fine.Table) : Prop
```

Definition:

```lean
def HasJoint (p : Table) : Prop :=
  ∃ w : Plan → ℝ, (∀ q, 0 ≤ w q) ∧ ∑ q, w q = 1 ∧
    ∀ x y a b, p x y a b =
      ∑ q, if answer q.1 x = a ∧ answer q.2 y = b then w q else 0
```

### `PhyslibQuantumMechanics.Fine.HasJoint.mem_localPolytope`

A joint distribution is a convex mixture of deterministic local strategies.

```lean
theorem PhyslibQuantumMechanics.Fine.HasJoint.mem_localPolytope {p : PhyslibQuantumMechanics.Fine.Table}
  (h : PhyslibQuantumMechanics.Fine.HasJoint p) : p ∈ PhyslibQuantumMechanics.Fine.localPolytope
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Fine.HasJoint p`

### `PhyslibQuantumMechanics.Fine.deterministic_law`

Every deterministic strategy has a valid no-signalling table.

```lean
theorem PhyslibQuantumMechanics.Fine.deterministic_law (q : PhyslibQuantumMechanics.Fine.Plan) :
  PhyslibQuantumMechanics.Fine.Valid (PhyslibQuantumMechanics.Fine.deterministic q) ∧
    PhyslibQuantumMechanics.Fine.NoSignalling (PhyslibQuantumMechanics.Fine.deterministic q)
```

### `PhyslibQuantumMechanics.Fine.deterministic_facets`

Each local strategy satisfies every CHSH inequality.

```lean
theorem PhyslibQuantumMechanics.Fine.deterministic_facets (q : PhyslibQuantumMechanics.Fine.Plan) :
  PhyslibQuantumMechanics.Fine.Facets (PhyslibQuantumMechanics.Fine.deterministic q)
```

### `PhyslibQuantumMechanics.Fine.local_constraints`

Necessary conditions for membership in the binary local polytope.

```lean
theorem PhyslibQuantumMechanics.Fine.local_constraints {p : PhyslibQuantumMechanics.Fine.Table}
  (h : p ∈ PhyslibQuantumMechanics.Fine.localPolytope) :
  PhyslibQuantumMechanics.Fine.Valid p ∧
    PhyslibQuantumMechanics.Fine.NoSignalling p ∧ PhyslibQuantumMechanics.Fine.Facets p
```

Hypotheses:

- `h : p ∈ PhyslibQuantumMechanics.Fine.localPolytope`
