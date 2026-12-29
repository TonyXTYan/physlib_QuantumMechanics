# CHSH self-testing with quantitative state and observable bounds

Module `PhyslibQuantumMechanics.Nonlocality.Rigidity`, source [`PhyslibQuantumMechanics/Nonlocality/Rigidity.lean`](../../../PhyslibQuantumMechanics/Nonlocality/Rigidity.lean).

Let a unit vector give signed CHSH score at least `2√2 − ε`. With
`δ = √(√2 ε)`, one fixed local isometry sends the state to within `3δ` of
a Bell pair tensor a unit auxiliary vector. With the same isometry and
auxiliary vector, applying either measured observable, or a product of one
per arm, gives error at most `6δ` from the corresponding ideal vectors.
The two errors vanish at saturation.

The assumptions are commuting binary projective measurements on a complex
inner product space. Locality here means that each station appends a qubit
using its own operators, with commuting branches. No dimension bound or
tensor decomposition of the original space is required. The conclusions
concern actions on the tested state. They place no operator norm constraint
on a subspace outside its support. Experimental data still require a
statistical lower bound on the population score.

### `PhyslibQuantumMechanics.CHSH.Rigidity.Arm.op`

The two measurements indexed by `false` and `true`, with `none` for the identity.

```lean
def PhyslibQuantumMechanics.CHSH.Rigidity.Arm.op.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (A : PhyslibQuantumMechanics.CHSH.Rigidity.Arm E) :
  Option Bool → E →ₗᵢ[ℂ] E
```

Definition:

```lean
def Arm.op (A : Arm E) : Option Bool → E →ₗᵢ[ℂ] E
  | none => LinearIsometry.id
  | some false => A.first
  | some true => A.second
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.Test.stabiliser_bound`

Alignment of the output qubits in the two Pauli bases.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.Test.stabiliser_bound.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] (D : PhyslibQuantumMechanics.CHSH.Rigidity.Test E)
  (u : E) :
  ‖PhyslibQuantumMechanics.CHSH.Rigidity.za (D.extract u) -
            PhyslibQuantumMechanics.CHSH.Rigidity.zb (D.extract u)‖ ^
        2 +
      ‖PhyslibQuantumMechanics.CHSH.Rigidity.xa (D.extract u) -
            PhyslibQuantumMechanics.CHSH.Rigidity.xb (D.extract u)‖ ^
        2 ≤
    44 / 3 * (√2 * (2 * √2 * ‖u‖ ^ 2 - D.score u))
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.Test.act`

Apply at most one observable at each station.

```lean
def PhyslibQuantumMechanics.CHSH.Rigidity.Test.act.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (D : PhyslibQuantumMechanics.CHSH.Rigidity.Test E) (i j : Option Bool) :
  E →ₗᵢ[ℂ] E
```

Definition:

```lean
def act (i j : Option Bool) : E →ₗᵢ[ℂ] E := (D.a.op i).comp (D.b.op j)
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.Test.act_bound`

Error from moving either or both local operations across the extraction.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.Test.act_bound.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (D : PhyslibQuantumMechanics.CHSH.Rigidity.Test E) (i j : Option Bool)
  (u : E) :
  ‖D.extract ((D.act i j) u) -
          (PhyslibQuantumMechanics.CHSH.Rigidity.ideal.act i j) (D.extract u)‖ ^
      2 ≤
    8 * (√2 * (2 * √2 * ‖u‖ ^ 2 - D.score u))
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.Test.selfTest`

**Robust CHSH self-test.** A single local isometry and unit auxiliary
vector work for the input, the four observable actions and all four
two-station products. The bounds are in vector norm.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.Test.selfTest.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (D : PhyslibQuantumMechanics.CHSH.Rigidity.Test E) {u : E} (hu : ‖u‖ = 1)
  {ε : ℝ} (h : 2 * √2 - ε ≤ D.score u) :
  ∃ e,
    ‖e‖ = 1 ∧
      ‖D.extract u - PhyslibQuantumMechanics.CHSH.Rigidity.target e‖ ≤ 3 * √(√2 * ε) ∧
        ∀ (i j : Option Bool),
          ‖D.extract ((D.act i j) u) -
                (PhyslibQuantumMechanics.CHSH.Rigidity.ideal.act i j)
                  (PhyslibQuantumMechanics.CHSH.Rigidity.target e)‖ ≤
            6 * √(√2 * ε)
```

Hypotheses:

- `hu : ‖u‖ = 1`
- `h : 2 * √2 - ε ≤ D.score u`

### `PhyslibQuantumMechanics.CHSH.Rigidity.Test.exact_selfTest`

**Exact rigidity.** At the positive Tsirelson bound the extracted state
is a Bell pair up to a unit auxiliary vector. The same equality holds
after applying any of the nine choices of local operations.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.Test.exact_selfTest.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] (D : PhyslibQuantumMechanics.CHSH.Rigidity.Test E)
  {u : E} (hu : ‖u‖ = 1) (h : D.score u = 2 * √2) :
  ∃ e,
    ‖e‖ = 1 ∧
      D.extract u = PhyslibQuantumMechanics.CHSH.Rigidity.target e ∧
        ∀ (i j : Option Bool),
          D.extract ((D.act i j) u) =
            (PhyslibQuantumMechanics.CHSH.Rigidity.ideal.act i j)
              (PhyslibQuantumMechanics.CHSH.Rigidity.target e)
```

Hypotheses:

- `hu : ‖u‖ = 1`
- `h : D.score u = 2 * √2`

### `PhyslibQuantumMechanics.CHSH.Rigidity.Test.score_of_image`

Conversely, the isometric image of the state and its four products
determines the score. This direction works for any linear isometry.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.Test.score_of_image.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] (D : PhyslibQuantumMechanics.CHSH.Rigidity.Test E)
  {F : Type u_2} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  (V : E →ₗᵢ[ℂ] PhyslibQuantumMechanics.CHSH.Rigidity.Output F) {e : F} (he : ‖e‖ = 1) {u : E}
  (hu : V u = PhyslibQuantumMechanics.CHSH.Rigidity.target e)
  (hh :
    ∀ (i j : Bool),
      V ((D.act (some i) (some j)) u) =
        (PhyslibQuantumMechanics.CHSH.Rigidity.ideal.act (some i) (some j))
          (PhyslibQuantumMechanics.CHSH.Rigidity.target e)) :
  D.score u = 2 * √2
```

Hypotheses:

- `he : ‖e‖ = 1`
- `hu : V u = PhyslibQuantumMechanics.CHSH.Rigidity.target e`
- `hh : ∀ (i j : Bool), V ((D.act (some i) (some j)) u) = (PhyslibQuantumMechanics.CHSH.Rigidity.ideal.act (some i) (some j)) (PhyslibQuantumMechanics.CHSH.Rigidity.target e)`

### `PhyslibQuantumMechanics.CHSH.Rigidity.Test.score_eq_iff`

Saturation is equivalent to matching the Bell state and local actions
under the explicit isometry, with the same auxiliary state in all nine cases.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.Test.score_eq_iff.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (D : PhyslibQuantumMechanics.CHSH.Rigidity.Test E) {u : E}
  (hu : ‖u‖ = 1) :
  D.score u = 2 * √2 ↔
    ∃ e,
      ‖e‖ = 1 ∧
        D.extract u = PhyslibQuantumMechanics.CHSH.Rigidity.target e ∧
          ∀ (i j : Option Bool),
            D.extract ((D.act i j) u) =
              (PhyslibQuantumMechanics.CHSH.Rigidity.ideal.act i j)
                (PhyslibQuantumMechanics.CHSH.Rigidity.target e)
```

Hypotheses:

- `hu : ‖u‖ = 1`

### `PhyslibQuantumMechanics.CHSH.Rigidity.Test.relabel`

Swapping Alice’s binary outcome labels at both settings.

```lean
def PhyslibQuantumMechanics.CHSH.Rigidity.Test.relabel.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (D : PhyslibQuantumMechanics.CHSH.Rigidity.Test E) :
  PhyslibQuantumMechanics.CHSH.Rigidity.Test E
```

Definition:

```lean
def relabel : Test E where
  a := ⟨reverse D.a.first, reverse D.a.second, fun u => by
    change -D.a.first (-D.a.first u) = _
    rw [map_neg, neg_neg, D.a.first_sq], fun u => by
    change -D.a.second (-D.a.second u) = _
    rw [map_neg, neg_neg, D.a.second_sq]⟩
  b := D.b
  ff u := by change -D.a.first (D.b.first u) = D.b.first (-D.a.first u); rw [map_neg, D.ff]
  fs u := by change -D.a.first (D.b.second u) = D.b.second (-D.a.first u); rw [map_neg, D.fs]
  sf u := by change -D.a.second (D.b.first u) = D.b.first (-D.a.second u); rw [map_neg, D.sf]
  ss u := by change -D.a.second (D.b.second u) = D.b.second (-D.a.second u); rw [map_neg, D.ss]
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.Test.relabel_score`

A large negative score becomes a large positive score by a local relabelling.
Consequently the same self-test applies to the other extremum.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.Test.relabel_score.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (D : PhyslibQuantumMechanics.CHSH.Rigidity.Test E) (u : E) :
  D.relabel.score u = -D.score u
```
