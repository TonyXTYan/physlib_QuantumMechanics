# Bell measurements and Pauli feedforward at a repeater

Module `PhyslibQuantumMechanics.Nonlocality.RepeaterSwap`, source [`PhyslibQuantumMechanics/Nonlocality/RepeaterSwap.lean`](../../../PhyslibQuantumMechanics/Nonlocality/RepeaterSwap.lean).

Each elementary pair is labelled by parity and phase bits, in the
convention of the four projectors in `Network.Swap`. A Bell measurement
on the inner qubits broadcasts the two bits before endpoint analysis.
Apply Z on the left endpoint for phase one and X on the right endpoint
for parity one. These operations may instead be tracked in a Pauli frame.

* `feedforward` calculates the corrected vector including its global sign.
* `branch_weight` shows that every middle outcome has probability 1/4
  for every pair of input labels.
* `transition` computes the joint probability of the announced bits
  and the corrected Bell label.

This is the ideal four-outcome instrument. A separate success flag can
be used if conditioning on success leaves the assumed link distribution
and this instrument unchanged.

### `PhyslibQuantumMechanics.Repeater.branch`

Unnormalised outer vector after taking the partial inner product
with the announced Bell ket on the two middle qubits.

```lean
def PhyslibQuantumMechanics.Repeater.branch (u v b ac : PhyslibQuantumMechanics.Network.Bits) : ℝ
```

Definition:

```lean
def branch (u v b : Bits) (ac : Bits) : ℝ :=
  ∑ i : Bit, ket u (ac.1,i) * ∑ j : Bit, ket b (i,j) * ket v (j,ac.2)
```

### `PhyslibQuantumMechanics.Repeater.correct`

Z on Alice and X on Charlie, both determined by the one public
Bell result. Addition on a bit is modulo two.

```lean
def PhyslibQuantumMechanics.Repeater.correct (b : PhyslibQuantumMechanics.Network.Bits)
  (f : PhyslibQuantumMechanics.Network.Bits → ℝ) (ac : PhyslibQuantumMechanics.Network.Bits) : ℝ
```

Definition:

```lean
def correct (b : Bits) (f : Bits → ℝ) (ac : Bits) : ℝ :=
  sign (b.2 * ac.1) * f (ac.1, ac.2 + b.1)
```

### `PhyslibQuantumMechanics.Repeater.feedforward`

The measurement bits disappear after the two local corrections.
Only the parity and phase sums of the unknown input errors remain.
The global sign has no effect on probabilities.

```lean
theorem PhyslibQuantumMechanics.Repeater.feedforward (u v b ac : PhyslibQuantumMechanics.Network.Bits) :
  PhyslibQuantumMechanics.Repeater.correct b (PhyslibQuantumMechanics.Repeater.branch u v b) ac =
    PhyslibQuantumMechanics.Network.sign (b.2 * u.1 + v.2 * (u.1 + b.1)) *
        PhyslibQuantumMechanics.Network.Swap.ket (u + v) ac /
      2
```

### `PhyslibQuantumMechanics.Repeater.correct_norm`

Feedforward preserves the norm of a branch.

```lean
theorem PhyslibQuantumMechanics.Repeater.correct_norm (b : PhyslibQuantumMechanics.Network.Bits)
  (f : PhyslibQuantumMechanics.Network.Bits → ℝ) :
  PhyslibQuantumMechanics.Repeater.correct b f ⬝ᵥ PhyslibQuantumMechanics.Repeater.correct b f =
    f ⬝ᵥ f
```

### `PhyslibQuantumMechanics.Repeater.branch_weight`

A middle result cannot prefer one input error over another.

```lean
theorem PhyslibQuantumMechanics.Repeater.branch_weight (u v b : PhyslibQuantumMechanics.Network.Bits) :
  PhyslibQuantumMechanics.Repeater.branch u v b ⬝ᵥ PhyslibQuantumMechanics.Repeater.branch u v b =
    1 / 4
```

### `PhyslibQuantumMechanics.Repeater.transition`

Squared projection on any output Bell ket. This joint law sums to
one over all four possible middle outcomes for the label u + v.

```lean
theorem PhyslibQuantumMechanics.Repeater.transition (u v b e : PhyslibQuantumMechanics.Network.Bits) :
  (PhyslibQuantumMechanics.Network.Swap.ket e ⬝ᵥ
        PhyslibQuantumMechanics.Repeater.correct b
          (PhyslibQuantumMechanics.Repeater.branch u v b)) ^
      2 =
    if e = u + v then 1 / 4 else 0
```
