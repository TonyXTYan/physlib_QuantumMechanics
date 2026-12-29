# CHSH thresholds after swapping independent Werner links

Module `PhyslibQuantumMechanics.Nonlocality.RepeaterBell`, source [`PhyslibQuantumMechanics/Nonlocality/RepeaterBell.lean`](../../../PhyslibQuantumMechanics/Nonlocality/RepeaterBell.lean).

For a chain of visibility product v, the corrected score 2√2 v
attains the optimum over non-degenerate spin measurements. The positive
CHSH orientation agrees with the circuit implementation. Locality
here refers to the two-input endpoint table, conditional on a ready
pair. The two-setting threshold does not test source independence.

The four-link example has 97% visibility on each ready link, with
no additional memory or swap errors and no endpoint losses.

### `PhyslibQuantumMechanics.Repeater.werner_correlation`

```lean
theorem PhyslibQuantumMechanics.Repeater.werner_correlation (v : ↑(Set.Icc 0 1)) (θ φ η ψ : ℝ) :
  PhyslibQuantumMechanics.Repeater.correlation (PhyslibQuantumMechanics.Repeater.werner v) θ φ η ψ =
    ↑v * PhyslibQuantumMechanics.SpinBell.E PhyslibQuantumMechanics.SpinBell.Kind.phiPlus θ φ η ψ
```

### `PhyslibQuantumMechanics.Repeater.singlet_frame`

Rotating the right analyser by π about the y axis translates to
the singlet convention of `TwoQubit.werner`.

```lean
theorem PhyslibQuantumMechanics.Repeater.singlet_frame (v : ↑(Set.Icc 0 1)) (θ φ η ψ : Bool → ℝ) :
  PhyslibQuantumMechanics.Repeater.settings (PhyslibQuantumMechanics.Repeater.werner v) θ φ η ψ =
    PhyslibQuantumMechanics.TwoQubit.table (PhyslibQuantumMechanics.TwoQubit.werner v)
      (fun x => PhyslibQuantumMechanics.SpinBell.axis (θ x) (φ x)) fun y =>
      PhyslibQuantumMechanics.SpinBell.axis (Real.pi - η y) (Real.pi - ψ y)
```

### `PhyslibQuantumMechanics.Repeater.werner_table`

```lean
theorem PhyslibQuantumMechanics.Repeater.werner_table (v : ↑(Set.Icc 0 1)) :
  PhyslibQuantumMechanics.Repeater.table (PhyslibQuantumMechanics.Repeater.werner v) =
    PhyslibQuantumMechanics.Fine.isotropic (↑v * (√2 / 2))
```

### `PhyslibQuantumMechanics.Repeater.ideal_eq`

```lean
theorem PhyslibQuantumMechanics.Repeater.ideal_eq :
  PhyslibQuantumMechanics.Repeater.table PhyslibQuantumMechanics.Repeater.perfect =
    PhyslibQuantumMechanics.Circuit.ideal
```

### `PhyslibQuantumMechanics.Repeater.werner_score`

```lean
theorem PhyslibQuantumMechanics.Repeater.werner_score (v : ↑(Set.Icc 0 1)) :
  PhyslibQuantumMechanics.Fine.score
      (PhyslibQuantumMechanics.Repeater.table (PhyslibQuantumMechanics.Repeater.werner v)) false
      false =
    2 * √2 * ↑v
```

### `PhyslibQuantumMechanics.Repeater.optimal`

No other four projective directions improve on the chosen bisectors.

```lean
theorem PhyslibQuantumMechanics.Repeater.optimal (v : ↑(Set.Icc 0 1)) (θ φ η ψ : Bool → ℝ) :
  |PhyslibQuantumMechanics.Fine.score
        (PhyslibQuantumMechanics.Repeater.settings (PhyslibQuantumMechanics.Repeater.werner v) θ φ η
          ψ)
        false false| ≤
    PhyslibQuantumMechanics.Fine.score
      (PhyslibQuantumMechanics.Repeater.table (PhyslibQuantumMechanics.Repeater.werner v)) false
      false
```

### `PhyslibQuantumMechanics.Repeater.werner_local`

```lean
theorem PhyslibQuantumMechanics.Repeater.werner_local (v : ↑(Set.Icc 0 1)) :
  PhyslibQuantumMechanics.Repeater.table (PhyslibQuantumMechanics.Repeater.werner v) ∈
      PhyslibQuantumMechanics.Fine.localPolytope ↔
    ↑v ≤ √2 / 2
```

### `PhyslibQuantumMechanics.Repeater.chain_nonlocal`

The strict violation threshold in terms of final pair fidelity.

```lean
theorem PhyslibQuantumMechanics.Repeater.chain_nonlocal (vs : List ↑(Set.Icc 0 1)) :
  PhyslibQuantumMechanics.Repeater.table
        (PhyslibQuantumMechanics.Repeater.chain
          (List.map PhyslibQuantumMechanics.Repeater.werner vs)) ∉
      PhyslibQuantumMechanics.Fine.localPolytope ↔
    (1 + 3 * (√2 / 2)) / 4 <
      PhyslibQuantumMechanics.Repeater.fidelity
        (PhyslibQuantumMechanics.Repeater.chain
          (List.map PhyslibQuantumMechanics.Repeater.werner vs))
```

### `PhyslibQuantumMechanics.Repeater.visibility`

Visibility on each elementary link, conditional on its herald.

```lean
def PhyslibQuantumMechanics.Repeater.visibility : ↑(Set.Icc 0 1)
```

Definition:

```lean
def visibility : Set.Icc (0 : ℝ) 1 := ⟨0.97, by norm_num⟩
```

### `PhyslibQuantumMechanics.Repeater.run`

A homogeneous chain of n such links.

```lean
def PhyslibQuantumMechanics.Repeater.run (n : ℕ) : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def run (n : ℕ) := table (chain (List.replicate n (werner visibility)))
```

### `PhyslibQuantumMechanics.Repeater.run_eq`

```lean
theorem PhyslibQuantumMechanics.Repeater.run_eq (n : ℕ) :
  PhyslibQuantumMechanics.Repeater.run n =
    PhyslibQuantumMechanics.Repeater.table
      (PhyslibQuantumMechanics.Repeater.werner (PhyslibQuantumMechanics.Repeater.visibility ^ n))
```

### `PhyslibQuantumMechanics.Repeater.cutoff`

Eleven such links violate CHSH, twelve or more give a local table.

```lean
theorem PhyslibQuantumMechanics.Repeater.cutoff (n : ℕ) :
  PhyslibQuantumMechanics.Repeater.run n ∈ PhyslibQuantumMechanics.Fine.localPolytope ↔ 12 ≤ n
```

### `PhyslibQuantumMechanics.Repeater.design`

Four links with three perfect Pauli corrections.

```lean
def PhyslibQuantumMechanics.Repeater.design : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def design : Fine.Table := run 4
```

### `PhyslibQuantumMechanics.Repeater.design_valid`

```lean
theorem PhyslibQuantumMechanics.Repeater.design_valid :
  PhyslibQuantumMechanics.Fine.Valid PhyslibQuantumMechanics.Repeater.design
```

### `PhyslibQuantumMechanics.Repeater.design_win`

```lean
theorem PhyslibQuantumMechanics.Repeater.design_win :
  81 / 100 ≤
    PhyslibQuantumMechanics.CHSH.Settings.uniform.game PhyslibQuantumMechanics.Repeater.design
```
