# Fitting charge radii to many lines

Module `PhyslibQuantumMechanics.NuclearSize.RadiusFit`, source [`PhyslibQuantumMechanics/NuclearSize/RadiusFit.lean`](../../../PhyslibQuantumMechanics/NuclearSize/RadiusFit.lean).

## Overview

Several measured lines `y` depend linearly on a few unknowns `x`, such as the squared charge radii of
two isotopes: `y = A x + ε`. The entry `A i j` is the size coefficient of line `i` for radius `j`, once the
theory for point nuclei has been subtracted. The errors `ε` of measurement and theory have mean zero and
the covariance matrix `S`, which may link different lines.

## Key results

* `gls_mul`, `gls_covariance` : generalised least squares is unbiased, with covariance `(Aᵀ S⁻¹ A)⁻¹`.
* `mean_error`, `mean_error_mul` : the mean and the covariance of the error of any unbiased linear estimate.
* `gaussMarkov` : no unbiased linear estimate does better.
* `more_lines` : adding lines never makes the fit worse, whatever the correlations.
* `budget` : the covariance splits into one part for each independent source of error.
* `shared_error`, `shared_floor` : an error common to all lines that looks like a change of the radii
  passes to the radii in full and sets a floor, however many lines there are.
* `information_one` : for one radius and independent lines the information is `∑ Fᵢ²/σᵢ²`.
* `shared_cancel` : it drops out of every combination of the radii that it leaves alone, such as the
  difference between two isotopes.

The matrix `S` is an input. Nothing here says that quoted uncertainties are right.

## A. Generalised least squares

### `PhyslibQuantumMechanics.NuclearSize.information`

The information matrix `Aᵀ S⁻¹ A` of the lines.

```lean
def PhyslibQuantumMechanics.NuclearSize.information.{u_1, u_2} {m : Type u_1} {n : Type u_2} [Fintype m]
  [DecidableEq m] (A : Matrix m n ℝ) (S : Matrix m m ℝ) : Matrix n n ℝ
```

Definition:

```lean
noncomputable def information (A : Matrix m n ℝ) (S : Matrix m m ℝ) : Matrix n n ℝ := Aᵀ * S⁻¹ * A
```

### `PhyslibQuantumMechanics.NuclearSize.gls`

The matrix that takes the lines to the generalised least-squares estimate.

```lean
def PhyslibQuantumMechanics.NuclearSize.gls.{u_1, u_2} {m : Type u_1} {n : Type u_2} [Fintype m]
  [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (S : Matrix m m ℝ) : Matrix n m ℝ
```

Definition:

```lean
noncomputable def gls (A : Matrix m n ℝ) (S : Matrix m m ℝ) : Matrix n m ℝ :=
  (information A S)⁻¹ * Aᵀ * S⁻¹
```

### `PhyslibQuantumMechanics.NuclearSize.transpose_inv_of_posDef`

```lean
theorem PhyslibQuantumMechanics.NuclearSize.transpose_inv_of_posDef.{u_1} {m : Type u_1} [Fintype m]
  [DecidableEq m] {S : Matrix m m ℝ} (hS : S.PosDef) : S⁻¹.transpose = S⁻¹
```

Hypotheses:

- `hS : S.PosDef`

### `PhyslibQuantumMechanics.NuclearSize.information_posDef`

If the lines tell the unknowns apart, the information matrix is positive definite.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.information_posDef.{u_1, u_2} {m : Type u_1} {n : Type u_2}
  [Fintype m] [Fintype n] [DecidableEq m] {A : Matrix m n ℝ} {S : Matrix m m ℝ} (hS : S.PosDef)
  (hA : Function.Injective A.mulVec) : (PhyslibQuantumMechanics.NuclearSize.information A S).PosDef
```

Hypotheses:

- `hS : S.PosDef`
- `hA : Function.Injective A.mulVec`

### `PhyslibQuantumMechanics.NuclearSize.gls_mul`

**Unbiased.** `G A = 1`, so lines without errors give back the unknowns.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.gls_mul.{u_1, u_2} {m : Type u_1} {n : Type u_2} [Fintype m]
  [Fintype n] [DecidableEq m] [DecidableEq n] {A : Matrix m n ℝ} {S : Matrix m m ℝ} (hS : S.PosDef)
  (hA : Function.Injective A.mulVec) : PhyslibQuantumMechanics.NuclearSize.gls A S * A = 1
```

Hypotheses:

- `hS : S.PosDef`
- `hA : Function.Injective A.mulVec`

### `PhyslibQuantumMechanics.NuclearSize.gls_mul_transpose`

The covariance between the estimate and any other unbiased linear estimate `L y`.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.gls_mul_transpose.{u_1, u_2} {m : Type u_1} {n : Type u_2}
  [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {A : Matrix m n ℝ} {S : Matrix m m ℝ}
  (hS : S.PosDef) {L : Matrix n m ℝ} (hL : L * A = 1) :
  PhyslibQuantumMechanics.NuclearSize.gls A S * S * L.transpose =
    (PhyslibQuantumMechanics.NuclearSize.information A S)⁻¹
```

Hypotheses:

- `hS : S.PosDef`
- `hL : L * A = 1`

### `PhyslibQuantumMechanics.NuclearSize.gls_covariance`

**Its covariance** is the inverse of the information matrix.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.gls_covariance.{u_1, u_2} {m : Type u_1} {n : Type u_2}
  [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {A : Matrix m n ℝ} {S : Matrix m m ℝ}
  (hS : S.PosDef) (hA : Function.Injective A.mulVec) :
  PhyslibQuantumMechanics.NuclearSize.gls A S * S *
      (PhyslibQuantumMechanics.NuclearSize.gls A S).transpose =
    (PhyslibQuantumMechanics.NuclearSize.information A S)⁻¹
```

Hypotheses:

- `hS : S.PosDef`
- `hA : Function.Injective A.mulVec`

## B. What the covariance means

### `PhyslibQuantumMechanics.NuclearSize.mean_error`

**No bias.** With errors of mean zero the estimate `L y` has the mean `x` if `L A = 1`. The error of the
estimate is `L ε`.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.mean_error.{u_1, u_2, u_3} {m : Type u_1} {n : Type u_2}
  [Fintype m] {Ω : Type u_3} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} {ε : m → Ω → ℝ}
  (hi : ∀ (i : m), MeasureTheory.Integrable (ε i) P) (h0 : ∀ (i : m), ∫ (ω : Ω), ε i ω ∂P = 0)
  (L : Matrix n m ℝ) (j : n) : ∫ (ω : Ω), L.mulVec (fun i => ε i ω) j ∂P = 0
```

Hypotheses:

- `hi : ∀ (i : m), MeasureTheory.Integrable (ε i) P`
- `h0 : ∀ (i : m), ∫ (ω : Ω), ε i ω ∂P = 0`

### `PhyslibQuantumMechanics.NuclearSize.mean_error_mul`

**Covariance of the estimate.** If `⟨εᵢ εₖ⟩ = S i k`, the errors `L ε` of the estimate have the
covariance `L S Lᵀ`.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.mean_error_mul.{u_1, u_2, u_3} {m : Type u_1} {n : Type u_2}
  [Fintype m] {S : Matrix m m ℝ} {Ω : Type u_3} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
  {ε : m → Ω → ℝ} (hi : ∀ (i k : m), MeasureTheory.Integrable (fun ω => ε i ω * ε k ω) P)
  (hS : ∀ (i k : m), ∫ (ω : Ω), ε i ω * ε k ω ∂P = S i k) (L : Matrix n m ℝ) (j l : n) :
  ∫ (ω : Ω), L.mulVec (fun i => ε i ω) j * L.mulVec (fun i => ε i ω) l ∂P =
    (L * S * L.transpose) j l
```

Hypotheses:

- `hi : ∀ (i k : m), MeasureTheory.Integrable (fun ω => ε i ω * ε k ω) P`
- `hS : ∀ (i k : m), ∫ (ω : Ω), ε i ω * ε k ω ∂P = S i k`

## C. The best estimate

### `PhyslibQuantumMechanics.NuclearSize.gaussMarkov`

**Gauss-Markov.** The covariance of any unbiased linear estimate `L y` exceeds that of generalised least
squares by a positive semidefinite matrix.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.gaussMarkov.{u_1, u_2} {m : Type u_1} {n : Type u_2} [Fintype m]
  [Fintype n] [DecidableEq m] [DecidableEq n] {A : Matrix m n ℝ} {S : Matrix m m ℝ} (hS : S.PosDef)
  (hA : Function.Injective A.mulVec) {L : Matrix n m ℝ} (hL : L * A = 1) :
  (L * S * L.transpose - (PhyslibQuantumMechanics.NuclearSize.information A S)⁻¹).PosSemidef
```

Hypotheses:

- `hS : S.PosDef`
- `hA : Function.Injective A.mulVec`
- `hL : L * A = 1`

### `PhyslibQuantumMechanics.NuclearSize.gaussMarkov_variance`

**For each unknown**: no unbiased linear estimate has a smaller variance.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.gaussMarkov_variance.{u_1, u_2} {m : Type u_1} {n : Type u_2}
  [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {A : Matrix m n ℝ} {S : Matrix m m ℝ}
  (hS : S.PosDef) (hA : Function.Injective A.mulVec) {L : Matrix n m ℝ} (hL : L * A = 1) (j : n) :
  (PhyslibQuantumMechanics.NuclearSize.information A S)⁻¹ j j ≤ (L * S * L.transpose) j j
```

Hypotheses:

- `hS : S.PosDef`
- `hA : Function.Injective A.mulVec`
- `hL : L * A = 1`

### `PhyslibQuantumMechanics.NuclearSize.more_lines`

**More lines never hurt.** Take further lines `B`, with errors that may be correlated with each other and
with the first ones. No unknown gets a larger variance.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.more_lines.{u_1, u_2, u_3} {m : Type u_1} {n : Type u_2}
  [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {A : Matrix m n ℝ} {S : Matrix m m ℝ}
  {k : Type u_3} [Fintype k] [DecidableEq k] (hS : S.PosDef) (hA : Function.Injective A.mulVec)
  {B : Matrix k n ℝ} {X : Matrix m k ℝ} {T : Matrix k k ℝ}
  (hT : (Matrix.fromBlocks S X X.transpose T).PosDef) (j : n) :
  (PhyslibQuantumMechanics.NuclearSize.information (A.fromRows B)
          (Matrix.fromBlocks S X X.transpose T))⁻¹
      j j ≤
    (PhyslibQuantumMechanics.NuclearSize.information A S)⁻¹ j j
```

Hypotheses:

- `hS : S.PosDef`
- `hA : Function.Injective A.mulVec`
- `hT : (Matrix.fromBlocks S X X.transpose T).PosDef`

## D. The error budget

### `PhyslibQuantumMechanics.NuclearSize.budget`

**Budget.** If the errors come from independent sources with covariances `N s`, the covariance of the
estimate is the sum of one part for each source.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.budget.{u_1, u_2, u_3} {m : Type u_1} {n : Type u_2} [Fintype m]
  {ι : Type u_3} (σ : Finset ι) (N : ι → Matrix m m ℝ) (L : Matrix n m ℝ) :
  (L * ∑ s ∈ σ, N s) * L.transpose = ∑ s ∈ σ, L * N s * L.transpose
```

### `PhyslibQuantumMechanics.NuclearSize.shared_error`

**A shared error.** Let all lines share an error that acts like a change of the unknowns along `u`, with
variance `t`. Any unbiased linear estimate hands it on in full: it adds `t u uᵀ`.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.shared_error.{u_1, u_2} {m : Type u_1} {n : Type u_2}
  [Fintype m] [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {L : Matrix n m ℝ} (hL : L * A = 1)
  (N : Matrix m m ℝ) (t : ℝ) (u : n → ℝ) :
  L * (N + t • Matrix.vecMulVec (A.mulVec u) (A.mulVec u)) * L.transpose =
    L * N * L.transpose + t • Matrix.vecMulVec u u
```

Hypotheses:

- `hL : L * A = 1`

### `PhyslibQuantumMechanics.NuclearSize.shared_floor`

**The floor.** So no number of lines brings the variance of unknown `j` below `t uⱼ²`.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.shared_floor.{u_1, u_2} {m : Type u_1} {n : Type u_2}
  [Fintype m] [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {L : Matrix n m ℝ} (hL : L * A = 1)
  {N : Matrix m m ℝ} (hN : N.PosSemidef) (t : ℝ) (u : n → ℝ) (j : n) :
  t * u j ^ 2 ≤ (L * (N + t • Matrix.vecMulVec (A.mulVec u) (A.mulVec u)) * L.transpose) j j
```

Hypotheses:

- `hL : L * A = 1`
- `hN : N.PosSemidef`

### `PhyslibQuantumMechanics.NuclearSize.shared_cancel`

**Where it cancels.** A combination `c · x` of the unknowns that does not change along `u` is free of the
shared error. For two isotopes with the same shared error, `u = (1, 1)`, this is the difference.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.shared_cancel.{u_1, u_2} {m : Type u_1} {n : Type u_2}
  [Fintype m] [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {L : Matrix n m ℝ} (hL : L * A = 1)
  (N : Matrix m m ℝ) (t : ℝ) {u c : n → ℝ} (hc : c ⬝ᵥ u = 0) :
  c ⬝ᵥ (L * (N + t • Matrix.vecMulVec (A.mulVec u) (A.mulVec u)) * L.transpose).mulVec c =
    c ⬝ᵥ (L * N * L.transpose).mulVec c
```

Hypotheses:

- `hL : L * A = 1`
- `hc : c ⬝ᵥ u = 0`

### `PhyslibQuantumMechanics.NuclearSize.information_one`

**One radius from independent lines.** With size coefficients `Fᵢ` and variances `vᵢ` the information adds
up to `∑ Fᵢ²/vᵢ`. A line counts by its size coefficient in units of its error.

```lean
theorem PhyslibQuantumMechanics.NuclearSize.information_one.{u_1} {m : Type u_1} [Fintype m] [DecidableEq m]
  (F : m → ℝ) {v : m → ℝ} (hv : ∀ (i : m), v i ≠ 0) :
  PhyslibQuantumMechanics.NuclearSize.information (Matrix.of fun i x => F i) (Matrix.diagonal v) ()
      () =
    ∑ i, F i ^ 2 / v i
```

Hypotheses:

- `hv : ∀ (i : m), v i ≠ 0`
