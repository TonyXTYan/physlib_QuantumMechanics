# Exactly when pure mode entanglement can violate CHSH

Module `PhyslibQuantumMechanics.Nonlocality.SchmidtAccess`, source [`PhyslibQuantumMechanics/Nonlocality/SchmidtAccess.lean`](../../../PhyslibQuantumMechanics/Nonlocality/SchmidtAccess.lean).

Take a Schmidt expansion in local number eigenbases. In a fixed-total
state this amounts to choosing Schmidt bases separately in each pair of
complementary sectors. The expansion is input data.

A pair of nonzero coefficients in one joint number sector suffices.
Conversely, without such a pair every allowed binary POVM gives a local
table. The witness uses all trials, even for arbitrarily small pair weight.

### `PhyslibQuantumMechanics.NumberSSR.Schmidt.probability`

The two-dimensional contribution and the deterministic complement
exhaust each cell of the original Born table.

```lean
theorem PhyslibQuantumMechanics.NumberSSR.Schmidt.probability.{u_1} {ι : Type u_1} [DecidableEq ι]
  [Fintype ι] {c : ι → ℝ} {i j : ι} {n m : ι → ℕ} (hc : ∑ r, c r ^ 2 = 1) (h : i ≠ j)
  (hn : n i = n j) (hm : m i = m j) (hp : 0 < c i ^ 2 + c j ^ 2)
  {A B : Bool → PhyslibQuantumMechanics.TwoQubit.Axis} (ha : ∀ (x : Bool), ‖A x‖ = 1)
  (hb : ∀ (y : Bool), ‖B y‖ = 1) (x y a b : Bool) :
  PhyslibQuantumMechanics.NumberSSR.table (PhyslibQuantumMechanics.NumberSSR.Schmidt.pure c)
      (PhyslibQuantumMechanics.NumberSSR.Schmidt.test h hn A ha)
      (PhyslibQuantumMechanics.NumberSSR.Schmidt.test h hm B hb) x y a b =
    (c i ^ 2 + c j ^ 2) *
        PhyslibQuantumMechanics.TwoQubit.table
          (PhyslibQuantumMechanics.NumberSSR.Schmidt.pair (c i) (c j) hp).state A B x y a b +
      if a = false ∧ b = false then 1 - (c i ^ 2 + c j ^ 2) else 0
```

Hypotheses:

- `hc : ∑ r, c r ^ 2 = 1`
- `h : i ≠ j`
- `hn : n i = n j`
- `hm : m i = m j`
- `hp : 0 < c i ^ 2 + c j ^ 2`
- `ha : ∀ (x : Bool), ‖A x‖ = 1`
- `hb : ∀ (y : Bool), ‖B y‖ = 1`

### `PhyslibQuantumMechanics.NumberSSR.Schmidt.score`

```lean
theorem PhyslibQuantumMechanics.NumberSSR.Schmidt.score.{u_1} {ι : Type u_1} [DecidableEq ι] [Fintype ι]
  {c : ι → ℝ} {i j : ι} {n m : ι → ℕ} (hc : ∑ r, c r ^ 2 = 1) (h : i ≠ j) (hn : n i = n j)
  (hm : m i = m j) (hp : 0 < c i ^ 2 + c j ^ 2) {A B : Bool → PhyslibQuantumMechanics.TwoQubit.Axis}
  (ha : ∀ (x : Bool), ‖A x‖ = 1) (hb : ∀ (y : Bool), ‖B y‖ = 1) :
  PhyslibQuantumMechanics.Fine.score
      (PhyslibQuantumMechanics.NumberSSR.table (PhyslibQuantumMechanics.NumberSSR.Schmidt.pure c)
        (PhyslibQuantumMechanics.NumberSSR.Schmidt.test h hn A ha)
        (PhyslibQuantumMechanics.NumberSSR.Schmidt.test h hm B hb))
      false false =
    2 +
      (c i ^ 2 + c j ^ 2) *
        (PhyslibQuantumMechanics.Fine.score
            (PhyslibQuantumMechanics.TwoQubit.table
              (PhyslibQuantumMechanics.NumberSSR.Schmidt.pair (c i) (c j) hp).state A B)
            false false -
          2)
```

Hypotheses:

- `hc : ∑ r, c r ^ 2 = 1`
- `h : i ≠ j`
- `hn : n i = n j`
- `hm : m i = m j`
- `hp : 0 < c i ^ 2 + c j ^ 2`
- `ha : ∀ (x : Bool), ‖A x‖ = 1`
- `hb : ∀ (y : Bool), ‖B y‖ = 1`

### `PhyslibQuantumMechanics.NumberSSR.Schmidt.attaining`

Orient the two-qubit optimiser to give a positive signed score.
This matters because the unused states already contribute +2.

```lean
theorem PhyslibQuantumMechanics.NumberSSR.Schmidt.attaining (v : PhyslibQuantumMechanics.TwoQubit.Ket) :
  ∃ A B,
    (∀ (x : Bool), ‖A x‖ = 1) ∧
      (∀ (y : Bool), ‖B y‖ = 1) ∧
        PhyslibQuantumMechanics.Fine.score (PhyslibQuantumMechanics.TwoQubit.table v.state A B)
            false false =
          2 * √(1 + v.tangle)
```

### `PhyslibQuantumMechanics.NumberSSR.Schmidt.witness`

Any pair in a common sector can be tested. This is an attained
score, with no claim of global optimality in higher Schmidt rank.

```lean
theorem PhyslibQuantumMechanics.NumberSSR.Schmidt.witness.{u_1} {ι : Type u_1} [DecidableEq ι] [Fintype ι]
  {c : ι → ℝ} {i j : ι} {n m : ι → ℕ} (hc : ∑ r, c r ^ 2 = 1) (h : i ≠ j) (hn : n i = n j)
  (hm : m i = m j) (hp : 0 < c i ^ 2 + c j ^ 2) :
  ∃ A B,
    PhyslibQuantumMechanics.Fine.score
        (PhyslibQuantumMechanics.NumberSSR.table (PhyslibQuantumMechanics.NumberSSR.Schmidt.pure c)
          A B)
        false false =
      2 +
        (c i ^ 2 + c j ^ 2) *
          (2 * √(1 + (PhyslibQuantumMechanics.NumberSSR.Schmidt.pair (c i) (c j) hp).tangle) - 2)
```

Hypotheses:

- `hc : ∑ r, c r ^ 2 = 1`
- `h : i ≠ j`
- `hn : n i = n j`
- `hm : m i = m j`
- `hp : 0 < c i ^ 2 + c j ^ 2`

### `PhyslibQuantumMechanics.NumberSSR.Schmidt.accessible`

A repeated joint number label on the nonzero Schmidt support.

```lean
def PhyslibQuantumMechanics.NumberSSR.Schmidt.accessible.{u_1} {ι : Type u_1} (c : ι → ℝ)
  (n m : ι → ℕ) : Prop
```

Definition:

```lean
def accessible (c : ι → ℝ) (n m : ι → ℕ) : Prop :=
  ∃ i j, i ≠ j ∧ n i = n j ∧ m i = m j ∧ c i ≠ 0 ∧ c j ≠ 0
```

### `PhyslibQuantumMechanics.NumberSSR.Schmidt.local_of_inaccessible`

```lean
theorem PhyslibQuantumMechanics.NumberSSR.Schmidt.local_of_inaccessible.{u_1} {ι : Type u_1} [DecidableEq ι]
  [Fintype ι] {c : ι → ℝ} {n m : ι → ℕ} (hc : ∑ r, c r ^ 2 = 1)
  (h : ¬PhyslibQuantumMechanics.NumberSSR.Schmidt.accessible c n m)
  (A : PhyslibQuantumMechanics.NumberSSR.Test n) (B : PhyslibQuantumMechanics.NumberSSR.Test m) :
  PhyslibQuantumMechanics.NumberSSR.table (PhyslibQuantumMechanics.NumberSSR.Schmidt.pure c) A B ∈
    PhyslibQuantumMechanics.Fine.localPolytope
```

Hypotheses:

- `hc : ∑ r, c r ^ 2 = 1`
- `h : ¬PhyslibQuantumMechanics.NumberSSR.Schmidt.accessible c n m`

### `PhyslibQuantumMechanics.NumberSSR.Schmidt.violation_iff`

Sharp existence criterion over *all* local binary measurements
commuting with the number operators.

```lean
theorem PhyslibQuantumMechanics.NumberSSR.Schmidt.violation_iff.{u_1} {ι : Type u_1} [DecidableEq ι]
  [Fintype ι] {c : ι → ℝ} (hc : ∑ r, c r ^ 2 = 1) (n m : ι → ℕ) :
  (∃ A B,
      2 <
        PhyslibQuantumMechanics.Fine.score
          (PhyslibQuantumMechanics.NumberSSR.table
            (PhyslibQuantumMechanics.NumberSSR.Schmidt.pure c) A B)
          false false) ↔
    PhyslibQuantumMechanics.NumberSSR.Schmidt.accessible c n m
```

Hypotheses:

- `hc : ∑ r, c r ^ 2 = 1`
