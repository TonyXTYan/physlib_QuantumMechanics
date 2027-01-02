# A two-mode witness in a number-resolved Schmidt basis

Module `PhyslibQuantumMechanics.Nonlocality.SchmidtPair`, source [`PhyslibQuantumMechanics/Nonlocality/SchmidtPair.lean`](../../../PhyslibQuantumMechanics/Nonlocality/SchmidtPair.lean).

The input is a finite pure state in Schmidt form. Local basis phases
absorb the phases of the coefficients, so real coefficients suffice.
For any two indices the tested mass is the sum of their squared
coefficients. The rest of the state contributes a deterministic table.

### `PhyslibQuantumMechanics.NumberSSR.Schmidt.amplitude`

In these local bases only matched indices have nonzero amplitude.

```lean
def PhyslibQuantumMechanics.NumberSSR.Schmidt.amplitude.{u_1} {ι : Type u_1} [DecidableEq ι] (c : ι → ℝ)
  (p : ι × ι) : ℂ
```

Definition:

```lean
def amplitude (c : ι → ℝ) (p : ι × ι) : ℂ := if p.1 = p.2 then c p.1 else 0
```

### `PhyslibQuantumMechanics.NumberSSR.Schmidt.pure`

```lean
def PhyslibQuantumMechanics.NumberSSR.Schmidt.pure.{u_1} {ι : Type u_1} [DecidableEq ι] (c : ι → ℝ) :
  Matrix (ι × ι) (ι × ι) ℂ
```

Definition:

```lean
def pure (c : ι → ℝ) := vecMulVec (amplitude c) (star (amplitude c))
```

### `PhyslibQuantumMechanics.NumberSSR.Schmidt.positive`

```lean
theorem PhyslibQuantumMechanics.NumberSSR.Schmidt.positive.{u_1} {ι : Type u_1} [DecidableEq ι]
  (c : ι → ℝ) : (PhyslibQuantumMechanics.NumberSSR.Schmidt.pure c).PosSemidef
```

### `PhyslibQuantumMechanics.NumberSSR.Schmidt.normalised`

```lean
theorem PhyslibQuantumMechanics.NumberSSR.Schmidt.normalised.{u_1} {ι : Type u_1} [DecidableEq ι]
  [Fintype ι] {c : ι → ℝ} (hc : ∑ r, c r ^ 2 = 1) :
  (PhyslibQuantumMechanics.NumberSSR.Schmidt.pure c).trace = 1
```

Hypotheses:

- `hc : ∑ r, c r ^ 2 = 1`

### `PhyslibQuantumMechanics.NumberSSR.Schmidt.mean`

```lean
theorem PhyslibQuantumMechanics.NumberSSR.Schmidt.mean.{u_1} {ι : Type u_1} [DecidableEq ι] [Fintype ι]
  (c : ι → ℝ) (X Y : Matrix ι ι ℂ) :
  (PhyslibQuantumMechanics.NumberSSR.Schmidt.pure c *
        Matrix.kroneckerMap (fun x1 x2 => x1 * x2) X Y).trace =
    ∑ r, ∑ s, X r s * (↑(c r) * (↑(c s) * Y r s))
```

### `PhyslibQuantumMechanics.NumberSSR.Schmidt.block`

Polynomial form avoids dividing by the tested mass.

```lean
def PhyslibQuantumMechanics.NumberSSR.Schmidt.block (a b : ℝ)
  (X Y : PhyslibQuantumMechanics.TwoQubit.Q) : ℂ
```

Definition:

```lean
def block (a b : ℝ) (X Y : Q) : ℂ :=
  X 0 0 * (a * (a * Y 0 0)) + X 0 1 * (a * (b * Y 0 1)) +
  X 1 0 * (b * (a * Y 1 0)) + X 1 1 * (b * (b * Y 1 1))
```

### `PhyslibQuantumMechanics.NumberSSR.Schmidt.lift_mean`

```lean
theorem PhyslibQuantumMechanics.NumberSSR.Schmidt.lift_mean.{u_1} {ι : Type u_1} [DecidableEq ι] [Fintype ι]
  {c : ι → ℝ} {i j : ι} (hc : ∑ r, c r ^ 2 = 1) (h : i ≠ j)
  (X Y : PhyslibQuantumMechanics.TwoQubit.Q) (u v : ℂ) :
  (PhyslibQuantumMechanics.NumberSSR.Schmidt.pure c *
        Matrix.kroneckerMap (fun x1 x2 => x1 * x2)
          (PhyslibQuantumMechanics.NumberSSR.Schmidt.lift i j X u)
          (PhyslibQuantumMechanics.NumberSSR.Schmidt.lift i j Y v)).trace =
    PhyslibQuantumMechanics.NumberSSR.Schmidt.block (c i) (c j) X Y +
      (1 - ↑(c i) ^ 2 - ↑(c j) ^ 2) * u * v
```

Hypotheses:

- `hc : ∑ r, c r ^ 2 = 1`
- `h : i ≠ j`

### `PhyslibQuantumMechanics.NumberSSR.Schmidt.pair`

The normalised ket on the selected modes, used only to choose axes.

```lean
def PhyslibQuantumMechanics.NumberSSR.Schmidt.pair (a b : ℝ) (hp : 0 < a ^ 2 + b ^ 2) :
  PhyslibQuantumMechanics.TwoQubit.Ket
```

Definition:

```lean
def pair (a b : ℝ) (hp : 0 < a ^ 2 + b ^ 2) : Ket where
  C := !![(a / √(a ^ 2 + b ^ 2) : ℝ), 0; 0, (b / √(a ^ 2 + b ^ 2) : ℝ)]
  unit := by
    simp only [trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
    simp
    have ha := Real.sq_sqrt hp.le
    have hb := Real.sqrt_pos.mpr hp
    field_simp
    exact_mod_cast ha.symm
```

### `PhyslibQuantumMechanics.NumberSSR.Schmidt.block_mean`

```lean
theorem PhyslibQuantumMechanics.NumberSSR.Schmidt.block_mean (a b : ℝ) (hp : 0 < a ^ 2 + b ^ 2)
  (X Y : PhyslibQuantumMechanics.TwoQubit.Q) :
  PhyslibQuantumMechanics.NumberSSR.Schmidt.block a b X Y =
    ↑(a ^ 2 + b ^ 2) *
      ((PhyslibQuantumMechanics.NumberSSR.Schmidt.pair a b hp).state.ρ *
          Matrix.kroneckerMap (fun x1 x2 => x1 * x2) X Y).trace
```

Hypotheses:

- `hp : 0 < a ^ 2 + b ^ 2`
