# Analysing two Schmidt modes without discarding the others

Module `PhyslibQuantumMechanics.Nonlocality.SchmidtBlock`, source [`PhyslibQuantumMechanics/Nonlocality/SchmidtBlock.lean`](../../../PhyslibQuantumMechanics/Nonlocality/SchmidtBlock.lean).

In a pair of orthogonal local modes with the same particle number we can
realise a qubit measurement. The orthogonal complement always reports +1.
Both outcomes are effects on the *full* space and commute with local number.

### `PhyslibQuantumMechanics.NumberSSR.Schmidt.lift`

Extend a two-dimensional matrix by scalar multiplication on the complement.

```lean
def PhyslibQuantumMechanics.NumberSSR.Schmidt.lift.{u_1} {ι : Type u_1} [DecidableEq ι] (i j : ι)
  (M : PhyslibQuantumMechanics.TwoQubit.Q) (c : ℂ) : Matrix ι ι ℂ
```

Definition:

```lean
def lift (i j : ι) (M : Q) (c : ℂ) : Matrix ι ι ℂ :=
  of fun r s =>
    if r = i then (if s = i then M 0 0 else 0) + (if s = j then M 0 1 else 0)
    else if r = j then (if s = i then M 1 0 else 0) + (if s = j then M 1 1 else 0)
    else if r = s then c else 0
```

### `PhyslibQuantumMechanics.NumberSSR.Schmidt.lift_star`

```lean
theorem PhyslibQuantumMechanics.NumberSSR.Schmidt.lift_star.{u_1} {ι : Type u_1} [DecidableEq ι] {i j : ι}
  (h : i ≠ j) (M : PhyslibQuantumMechanics.TwoQubit.Q) (c : ℂ) :
  (PhyslibQuantumMechanics.NumberSSR.Schmidt.lift i j M c).conjTranspose =
    PhyslibQuantumMechanics.NumberSSR.Schmidt.lift i j (Matrix.conjTranspose M) (star c)
```

Hypotheses:

- `h : i ≠ j`

### `PhyslibQuantumMechanics.NumberSSR.Schmidt.row`

```lean
theorem PhyslibQuantumMechanics.NumberSSR.Schmidt.row.{u_1} {ι : Type u_1} [DecidableEq ι] {i j : ι}
  [Fintype ι] (h : i ≠ j) (M : PhyslibQuantumMechanics.TwoQubit.Q) (c : ℂ) (r : ι) (f : ι → ℂ) :
  ∑ s, PhyslibQuantumMechanics.NumberSSR.Schmidt.lift i j M c r s * f s =
    if r = i then M 0 0 * f i + M 0 1 * f j
    else if r = j then M 1 0 * f i + M 1 1 * f j else c * f r
```

Hypotheses:

- `h : i ≠ j`

### `PhyslibQuantumMechanics.NumberSSR.Schmidt.lift_mul`

```lean
theorem PhyslibQuantumMechanics.NumberSSR.Schmidt.lift_mul.{u_1} {ι : Type u_1} [DecidableEq ι] {i j : ι}
  [Fintype ι] (h : i ≠ j) (M N : PhyslibQuantumMechanics.TwoQubit.Q) (c d : ℂ) :
  PhyslibQuantumMechanics.NumberSSR.Schmidt.lift i j M c *
      PhyslibQuantumMechanics.NumberSSR.Schmidt.lift i j N d =
    PhyslibQuantumMechanics.NumberSSR.Schmidt.lift i j (M * N) (c * d)
```

Hypotheses:

- `h : i ≠ j`

### `PhyslibQuantumMechanics.NumberSSR.Schmidt.outside`

The complement's deterministic answer has sign +1.

```lean
def PhyslibQuantumMechanics.NumberSSR.Schmidt.outside (a : Bool) : ℂ
```

Definition:

```lean
def outside (a : Bool) : ℂ := if a then 0 else 1
```

### `PhyslibQuantumMechanics.NumberSSR.Schmidt.test`

Use arbitrary unit Bloch directions on a pair in one number sector.

```lean
def PhyslibQuantumMechanics.NumberSSR.Schmidt.test.{u_1} {ι : Type u_1} [DecidableEq ι] {i j : ι}
  [Fintype ι] {n : ι → ℕ} (h : i ≠ j) (hn : n i = n j)
  (A : Bool → PhyslibQuantumMechanics.TwoQubit.Axis) (ha : ∀ (x : Bool), ‖A x‖ = 1) :
  PhyslibQuantumMechanics.NumberSSR.Test n
```

Definition:

```lean
def test {n : ι → ℕ} (h : i ≠ j) (hn : n i = n j)
    (A : Bool → Axis) (ha : ∀ x, ‖A x‖ = 1) : Test n where
  effect x a := lift i j (projector (A x) a) (outside a)
  positive x a := by
    have he := posSemidef_conjTranspose_mul_self (lift i j (projector (A x) a) (outside a))
    rw [lift_star h, projector_star, lift_mul h, projector_square (ha x)] at he
    cases a <;> simpa [outside] using he
  complete x := by
    rw [Fintype.sum_bool]
    have e : projector (A x) true + projector (A x) false = 1 := by
      simp only [projector, TwoQubit.sign, Bool.false_eq_true, ↓reduceIte]
      module
    ext r s
    have entry (u v : Fin 2) := congrArg (fun M : Q => M u v) e
    simp only [Matrix.add_apply, Matrix.one_apply] at entry
    simp only [Matrix.add_apply, lift, of_apply, Matrix.one_apply, outside]
    split_ifs <;> first | contradiction | grind
  conserves x a := by
    apply commute_iff.mpr
    intro r s hrs
    simp only [lift, of_apply]
    split_ifs <;> grind
```
