# The best plane for a pair of superconducting qubits

Module `PhyslibQuantumMechanics.Nonlocality.TransmonAxes`, source [`PhyslibQuantumMechanics/Nonlocality/TransmonAxes.lean`](../../../PhyslibQuantumMechanics/Nonlocality/TransmonAxes.lean).

The tensor for Φ⁺ after two independent idles is diagonal with entries
(h, −h, k). The optimum uses the X and Z axes when k ≥ h and the X and
Y axes otherwise. The comparison includes the symmetric readout errors.
It is an optimisation over unit Bloch axes, with no filtering.

### `PhyslibQuantumMechanics.Transmon.Idle.tensor`

The tensor of recorded correlations, ordered X, Y, Z.

```lean
def PhyslibQuantumMechanics.Transmon.Idle.tensor (A B : PhyslibQuantumMechanics.Transmon.Idle) :
  PhyslibQuantumMechanics.TwoQubit.Tensor
```

Definition:

```lean
def tensor : Tensor where
  toFun b := !₂[A.xx B * b 0, -A.xx B * b 1, A.zz B * b 2]
  map_add' := by intros; ext i; fin_cases i <;> simp [mul_add]
  map_smul' := by intros; ext i; fin_cases i <;> simp <;> ring
```

### `PhyslibQuantumMechanics.Transmon.Idle.tensor_fringe`

All polar and azimuthal angles, with the local responses included.

```lean
theorem PhyslibQuantumMechanics.Transmon.Idle.tensor_fringe (A B : PhyslibQuantumMechanics.Transmon.Idle)
  (θ φ η ψ : ℝ) :
  A.wire.fringe B.wire θ φ η ψ =
    inner ℝ (PhyslibQuantumMechanics.SpinBell.axis θ φ)
      ((A.tensor B) (PhyslibQuantumMechanics.SpinBell.axis η ψ))
```

### `PhyslibQuantumMechanics.Transmon.Idle.settings`

The four analysers are given by polar and azimuthal angles.

```lean
def PhyslibQuantumMechanics.Transmon.Idle.settings (A B : PhyslibQuantumMechanics.Transmon.Idle)
  (θ φ η ψ : Bool → ℝ) : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def settings (θ φ η ψ : Bool → ℝ) : Fine.Table := fun x y a b =>
  A.wire.prob B.wire (θ x) (φ x) (η y) (ψ y) a b
```

### `PhyslibQuantumMechanics.Transmon.Idle.valid`

```lean
theorem PhyslibQuantumMechanics.Transmon.Idle.valid (A B : PhyslibQuantumMechanics.Transmon.Idle)
  (θ φ η ψ : Bool → ℝ) : PhyslibQuantumMechanics.Fine.Valid (A.settings B θ φ η ψ)
```

### `PhyslibQuantumMechanics.Transmon.Idle.corr`

```lean
theorem PhyslibQuantumMechanics.Transmon.Idle.corr (A B : PhyslibQuantumMechanics.Transmon.Idle)
  (θ φ η ψ : Bool → ℝ) (x y : Bool) :
  PhyslibQuantumMechanics.Fine.corr (A.settings B θ φ η ψ) x y =
    A.wire.fringe B.wire (θ x) (φ x) (η y) (ψ y)
```

### `PhyslibQuantumMechanics.Transmon.Idle.realised`

Every score realised by the rotation gates is included in the
tensor optimisation, even though the single-bit means may be biased.

```lean
theorem PhyslibQuantumMechanics.Transmon.Idle.realised (A B : PhyslibQuantumMechanics.Transmon.Idle)
  (θ φ η ψ : Bool → ℝ) :
  |PhyslibQuantumMechanics.Fine.score (A.settings B θ φ η ψ) false false| ∈
    PhyslibQuantumMechanics.TwoQubit.scores (A.tensor B)
```

### `PhyslibQuantumMechanics.Transmon.Idle.tuned`

Use opposite tilts for Bob in the ZX plane, or use four equatorial
axes. The Z axis is dropped when the transverse response is stronger.

```lean
def PhyslibQuantumMechanics.Transmon.Idle.tuned (A B : PhyslibQuantumMechanics.Transmon.Idle) :
  PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def tuned : Fine.Table :=
  if A.zz B ≤ A.xx B then
    A.settings B (fun _ => π/2) alice (fun _ => π/2) (fun y => -bob y)
  else
    let β := arctan (A.xx B / A.zz B)
    A.settings B alice 0 (fun y => if y then -β else β) 0
```

### `PhyslibQuantumMechanics.Transmon.Idle.tuned_valid`

```lean
theorem PhyslibQuantumMechanics.Transmon.Idle.tuned_valid (A B : PhyslibQuantumMechanics.Transmon.Idle) :
  PhyslibQuantumMechanics.Fine.Valid (A.tuned B)
```

### `PhyslibQuantumMechanics.Transmon.Idle.tuned_score`

Score attained by the two explicit pairs of rotations.

```lean
theorem PhyslibQuantumMechanics.Transmon.Idle.tuned_score (A B : PhyslibQuantumMechanics.Transmon.Idle) :
  PhyslibQuantumMechanics.Fine.score (A.tuned B) false false =
    2 * √(A.xx B ^ 2 + max (A.xx B ^ 2) (A.zz B ^ 2))
```

### `PhyslibQuantumMechanics.Transmon.Idle.optimal`

Global optimum with the given noise and symmetric readout.

```lean
theorem PhyslibQuantumMechanics.Transmon.Idle.optimal (A B : PhyslibQuantumMechanics.Transmon.Idle) :
  IsGreatest (PhyslibQuantumMechanics.TwoQubit.scores (A.tensor B))
    (PhyslibQuantumMechanics.Fine.score (A.tuned B) false false)
```

### `PhyslibQuantumMechanics.Transmon.Idle.violation_iff`

Necessary and sufficient condition for a violation with free axes.

```lean
theorem PhyslibQuantumMechanics.Transmon.Idle.violation_iff (A B : PhyslibQuantumMechanics.Transmon.Idle) :
  (∃ s ∈ PhyslibQuantumMechanics.TwoQubit.scores (A.tensor B), 2 < s) ↔
    1 < A.xx B ^ 2 + max (A.xx B ^ 2) (A.zz B ^ 2)
```
