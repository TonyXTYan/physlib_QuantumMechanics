# White noise, Werner states and controls

Module `PhyslibQuantumMechanics.Nonlocality.Werner`, source [`PhyslibQuantumMechanics/Nonlocality/Werner.lean`](../../../PhyslibQuantumMechanics/Nonlocality/Werner.lean).

Depolarisation retains a fraction v of the input pair and otherwise
prepares the maximally mixed state. The optimal absolute score scales
by v for projective spin measurements. The singlet mixture violates CHSH
precisely above 1/√2. At equality the maximum is two.

### `PhyslibQuantumMechanics.TwoQubit.white`

The maximally mixed pair.

```lean
def PhyslibQuantumMechanics.TwoQubit.white : PhyslibQuantumMechanics.TwoQubit.State
```

Definition:

```lean
def white : State where
  ρ := (1/4 : ℝ) • 1
  positive := PosSemidef.one.smul (by norm_num)
  normalised := by norm_num [trace_smul, trace_one, Pair, Complex.real_smul]
```

### `PhyslibQuantumMechanics.TwoQubit.depolarise`

Global depolarising channel, parameterised by the retained fraction.

```lean
def PhyslibQuantumMechanics.TwoQubit.depolarise (D : PhyslibQuantumMechanics.TwoQubit.State)
  (v : ↑(Set.Icc 0 1)) : PhyslibQuantumMechanics.TwoQubit.State
```

Definition:

```lean
def depolarise (D : State) (v : Set.Icc (0 : ℝ) 1) : State where
  ρ := v.val • D.ρ + (1-v.val) • white.ρ
  positive := (D.positive.smul v.property.1).add
    (white.positive.smul (sub_nonneg.mpr v.property.2))
  normalised := by rw [trace_add, trace_smul, trace_smul, D.normalised, white.normalised,
    ← add_smul, add_sub_cancel, one_smul]
```

### `PhyslibQuantumMechanics.TwoQubit.white_mean`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.white_mean (A B : PhyslibQuantumMechanics.TwoQubit.Q) :
  PhyslibQuantumMechanics.TwoQubit.expect PhyslibQuantumMechanics.TwoQubit.white A B =
    (Matrix.trace A * Matrix.trace B).re / 4
```

### `PhyslibQuantumMechanics.TwoQubit.white_prob`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.white_prob (a b : PhyslibQuantumMechanics.TwoQubit.Axis)
  (s t : Bool) :
  PhyslibQuantumMechanics.TwoQubit.prob PhyslibQuantumMechanics.TwoQubit.white a b s t = 1 / 4
```

### `PhyslibQuantumMechanics.TwoQubit.depolarise_mean`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.depolarise_mean (D : PhyslibQuantumMechanics.TwoQubit.State)
  (v : ↑(Set.Icc 0 1)) (A B : PhyslibQuantumMechanics.TwoQubit.Q) :
  PhyslibQuantumMechanics.TwoQubit.expect (PhyslibQuantumMechanics.TwoQubit.depolarise D v) A B =
    ↑v * PhyslibQuantumMechanics.TwoQubit.expect D A B +
      (1 - ↑v) * PhyslibQuantumMechanics.TwoQubit.expect PhyslibQuantumMechanics.TwoQubit.white A B
```

### `PhyslibQuantumMechanics.TwoQubit.depolarise_prob`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.depolarise_prob (D : PhyslibQuantumMechanics.TwoQubit.State)
  (v : ↑(Set.Icc 0 1)) (a b : PhyslibQuantumMechanics.TwoQubit.Axis) (s t : Bool) :
  PhyslibQuantumMechanics.TwoQubit.prob (PhyslibQuantumMechanics.TwoQubit.depolarise D v) a b s t =
    ↑v * PhyslibQuantumMechanics.TwoQubit.prob D a b s t + (1 - ↑v) / 4
```

### `PhyslibQuantumMechanics.TwoQubit.depolarise_dot`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.depolarise_dot (D : PhyslibQuantumMechanics.TwoQubit.State)
  (v : ↑(Set.Icc 0 1)) (a b : PhyslibQuantumMechanics.TwoQubit.Axis) :
  inner ℝ a
      ((PhyslibQuantumMechanics.TwoQubit.tensor (PhyslibQuantumMechanics.TwoQubit.depolarise D v))
        b) =
    ↑v * inner ℝ a ((PhyslibQuantumMechanics.TwoQubit.tensor D) b)
```

### `PhyslibQuantumMechanics.TwoQubit.score_scale`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.score_scale (D : PhyslibQuantumMechanics.TwoQubit.State)
  (v : ↑(Set.Icc 0 1)) (a c b d : PhyslibQuantumMechanics.TwoQubit.Axis) :
  |PhyslibQuantumMechanics.TwoQubit.score
        (PhyslibQuantumMechanics.TwoQubit.tensor (PhyslibQuantumMechanics.TwoQubit.depolarise D v))
        a c b d| =
    ↑v *
      |PhyslibQuantumMechanics.TwoQubit.score (PhyslibQuantumMechanics.TwoQubit.tensor D) a c b d|
```

### `PhyslibQuantumMechanics.TwoQubit.depolarise_max`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.depolarise_max {D : PhyslibQuantumMechanics.TwoQubit.State} {s : ℝ}
  (h :
    IsGreatest (PhyslibQuantumMechanics.TwoQubit.scores (PhyslibQuantumMechanics.TwoQubit.tensor D))
      s)
  (v : ↑(Set.Icc 0 1)) :
  IsGreatest
    (PhyslibQuantumMechanics.TwoQubit.scores
      (PhyslibQuantumMechanics.TwoQubit.tensor (PhyslibQuantumMechanics.TwoQubit.depolarise D v)))
    (↑v * s)
```

Hypotheses:

- `h : IsGreatest (PhyslibQuantumMechanics.TwoQubit.scores (PhyslibQuantumMechanics.TwoQubit.tensor D)) s`

### `PhyslibQuantumMechanics.TwoQubit.depolarise_iff`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.depolarise_iff (D : PhyslibQuantumMechanics.TwoQubit.State)
  (v : ↑(Set.Icc 0 1)) :
  (∃
      s ∈
        PhyslibQuantumMechanics.TwoQubit.scores
          (PhyslibQuantumMechanics.TwoQubit.tensor
            (PhyslibQuantumMechanics.TwoQubit.depolarise D v)),
      2 < s) ↔
    1 <
      ↑v *
        √(PhyslibQuantumMechanics.TwoQubit.squaredGain (PhyslibQuantumMechanics.TwoQubit.tensor D)
              0 +
            PhyslibQuantumMechanics.TwoQubit.squaredGain (PhyslibQuantumMechanics.TwoQubit.tensor D)
              1)
```

### `PhyslibQuantumMechanics.TwoQubit.zeroPair`

```lean
def PhyslibQuantumMechanics.TwoQubit.zeroPair : PhyslibQuantumMechanics.TwoQubit.Ket
```

Definition:

```lean
def zeroPair : Ket where
  C := !![1,0;0,0]
  unit := by simp only [trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_two]; simp
```

### `PhyslibQuantumMechanics.TwoQubit.zeroPair_max`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.zeroPair_max :
  IsGreatest
    (PhyslibQuantumMechanics.TwoQubit.scores
      (PhyslibQuantumMechanics.TwoQubit.tensor PhyslibQuantumMechanics.TwoQubit.zeroPair.state))
    2
```

### `PhyslibQuantumMechanics.TwoQubit.zeroPair_corr`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.zeroPair_corr (a b : PhyslibQuantumMechanics.TwoQubit.Axis) :
  inner ℝ a
      ((PhyslibQuantumMechanics.TwoQubit.tensor PhyslibQuantumMechanics.TwoQubit.zeroPair.state)
        b) =
    a.ofLp 2 * b.ofLp 2
```

### `PhyslibQuantumMechanics.TwoQubit.singlet`

Antisymmetric pure state (|01⟩ − |10⟩)/√2.

```lean
def PhyslibQuantumMechanics.TwoQubit.singlet : PhyslibQuantumMechanics.TwoQubit.Ket
```

Definition:

```lean
def singlet : Ket where
  C := !![0, ↑(√2 / 2); -↑(√2 / 2), 0]
  unit := by
    simp only [trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
    apply Complex.ext <;> simp; nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
```

### `PhyslibQuantumMechanics.TwoQubit.singlet_steer`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.singlet_steer (b : PhyslibQuantumMechanics.TwoQubit.Axis) :
  PhyslibQuantumMechanics.TwoQubit.singlet.steer (PhyslibQuantumMechanics.TwoQubit.pauli b) =
    -(1 / 2) • PhyslibQuantumMechanics.TwoQubit.pauli b
```

### `PhyslibQuantumMechanics.TwoQubit.singlet_tensor`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.singlet_tensor (b : PhyslibQuantumMechanics.TwoQubit.Axis) :
  (PhyslibQuantumMechanics.TwoQubit.tensor PhyslibQuantumMechanics.TwoQubit.singlet.state) b = -b
```

### `PhyslibQuantumMechanics.TwoQubit.werner`

Werner mixture of the singlet and the maximally mixed pair.

```lean
def PhyslibQuantumMechanics.TwoQubit.werner (v : ↑(Set.Icc 0 1)) :
  PhyslibQuantumMechanics.TwoQubit.State
```

Definition:

```lean
def werner (v : Set.Icc (0 : ℝ) 1) := depolarise singlet.state v
```

### `PhyslibQuantumMechanics.TwoQubit.werner_tensor`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.werner_tensor (v : ↑(Set.Icc 0 1))
  (b : PhyslibQuantumMechanics.TwoQubit.Axis) :
  (PhyslibQuantumMechanics.TwoQubit.tensor (PhyslibQuantumMechanics.TwoQubit.werner v)) b =
    -(↑v • b)
```

### `PhyslibQuantumMechanics.TwoQubit.werner_max`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.werner_max (v : ↑(Set.Icc 0 1)) :
  IsGreatest
    (PhyslibQuantumMechanics.TwoQubit.scores
      (PhyslibQuantumMechanics.TwoQubit.tensor (PhyslibQuantumMechanics.TwoQubit.werner v)))
    (2 * √2 * ↑v)
```

### `PhyslibQuantumMechanics.TwoQubit.werner_iff`

The boundary v = 1/√2 does not suffice for strict violation.

```lean
theorem PhyslibQuantumMechanics.TwoQubit.werner_iff (v : ↑(Set.Icc 0 1)) :
  (∃
      s ∈
        PhyslibQuantumMechanics.TwoQubit.scores
          (PhyslibQuantumMechanics.TwoQubit.tensor (PhyslibQuantumMechanics.TwoQubit.werner v)),
      2 < s) ↔
    1 / √2 < ↑v
```

### `PhyslibQuantumMechanics.TwoQubit.white_max`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.white_max :
  IsGreatest
    (PhyslibQuantumMechanics.TwoQubit.scores
      (PhyslibQuantumMechanics.TwoQubit.tensor PhyslibQuantumMechanics.TwoQubit.white))
    0
```

### `PhyslibQuantumMechanics.TwoQubit.singlet_cell`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.singlet_cell (a b : PhyslibQuantumMechanics.TwoQubit.Axis)
  (s t : Bool) :
  PhyslibQuantumMechanics.TwoQubit.prob PhyslibQuantumMechanics.TwoQubit.singlet.state a b s t =
    (1 -
        PhyslibQuantumMechanics.TwoQubit.sign s * PhyslibQuantumMechanics.TwoQubit.sign t *
          inner ℝ a b) /
      4
```

### `PhyslibQuantumMechanics.TwoQubit.werner_cell`

```lean
theorem PhyslibQuantumMechanics.TwoQubit.werner_cell (v : ↑(Set.Icc 0 1))
  (a b : PhyslibQuantumMechanics.TwoQubit.Axis) (s t : Bool) :
  PhyslibQuantumMechanics.TwoQubit.prob (PhyslibQuantumMechanics.TwoQubit.werner v) a b s t =
    (1 -
        ↑v * PhyslibQuantumMechanics.TwoQubit.sign s * PhyslibQuantumMechanics.TwoQubit.sign t *
          inner ℝ a b) /
      4
```
