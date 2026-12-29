# Werner links and the role of independence

Module `PhyslibQuantumMechanics.Nonlocality.RepeaterWerner`, source [`PhyslibQuantumMechanics/Nonlocality/RepeaterWerner.lean`](../../../PhyslibQuantumMechanics/Nonlocality/RepeaterWerner.lean).

Use the Werner family in the Φ⁺ convention, related to the singlet
convention by a fixed local half-turn. The white component is uniform
over all four labels. The visibility is therefore (4F − 1)/3 for
squared-overlap fidelity F. Independent swapping multiplies the
visibilities rather than the fidelities.

The `same_marginals` control shows why checking each elementary
link in isolation does not certify the product law.

### `PhyslibQuantumMechanics.Repeater.werner`

White replacement with probability 1−v. In this Bell frame the
distinguished state is Φ⁺.

```lean
def PhyslibQuantumMechanics.Repeater.werner (v : ↑(Set.Icc 0 1)) : PhyslibQuantumMechanics.Repeater.Law
```

Definition:

```lean
def werner (v : Set.Icc (0 : ℝ) 1) : Law where
  mass e := (if e = 0 then v.val else 0) + (1 - v.val) / 4
  nonneg _ := add_nonneg (by split; exact v.property.1; exact le_rfl)
    (div_nonneg (sub_nonneg.mpr v.property.2) (by norm_num))
  total := by
    rw [Finset.sum_add_distrib]
    norm_num [Bits, Bit]
    ring
```

### `PhyslibQuantumMechanics.Repeater.werner_fidelity`

```lean
theorem PhyslibQuantumMechanics.Repeater.werner_fidelity (v : ↑(Set.Icc 0 1)) :
  PhyslibQuantumMechanics.Repeater.fidelity (PhyslibQuantumMechanics.Repeater.werner v) =
    (1 + 3 * ↑v) / 4
```

### `PhyslibQuantumMechanics.Repeater.werner_one`

```lean
theorem PhyslibQuantumMechanics.Repeater.werner_one :
  PhyslibQuantumMechanics.Repeater.werner 1 = PhyslibQuantumMechanics.Repeater.perfect
```

### `PhyslibQuantumMechanics.Repeater.join_werner`

The announced bits are corrected before measurements at the ends.
The two input label draws are independent.

```lean
theorem PhyslibQuantumMechanics.Repeater.join_werner (v w : ↑(Set.Icc 0 1)) :
  PhyslibQuantumMechanics.Repeater.join (PhyslibQuantumMechanics.Repeater.werner v)
      (PhyslibQuantumMechanics.Repeater.werner w) =
    PhyslibQuantumMechanics.Repeater.werner (v * w)
```

### `PhyslibQuantumMechanics.Repeater.chain_werner`

Output law for any finite list of independent, possibly unequal
links. Empty products give the error-free channel.

```lean
theorem PhyslibQuantumMechanics.Repeater.chain_werner (vs : List ↑(Set.Icc 0 1)) :
  PhyslibQuantumMechanics.Repeater.chain (List.map PhyslibQuantumMechanics.Repeater.werner vs) =
    PhyslibQuantumMechanics.Repeater.werner vs.prod
```

### `PhyslibQuantumMechanics.Repeater.fidelity_product`

Explicit fidelity in terms of the individual link fidelities.

```lean
theorem PhyslibQuantumMechanics.Repeater.fidelity_product (vs : List ↑(Set.Icc 0 1)) :
  PhyslibQuantumMechanics.Repeater.fidelity
      (PhyslibQuantumMechanics.Repeater.chain
        (List.map PhyslibQuantumMechanics.Repeater.werner vs)) =
    (1 +
        3 *
          (List.map
              (fun v =>
                (4 *
                      PhyslibQuantumMechanics.Repeater.fidelity
                        (PhyslibQuantumMechanics.Repeater.werner v) -
                    1) /
                  3)
              vs).prod) /
      4
```

### `PhyslibQuantumMechanics.Repeater.same_marginals`

The same two individually white links can yield a white pair, or
a perfect pair if both errors are copied from the same random label.

```lean
theorem PhyslibQuantumMechanics.Repeater.same_marginals :
  (∀ (u : PhyslibQuantumMechanics.Network.Bits),
      ∑ v,
            (PhyslibQuantumMechanics.Repeater.tied (PhyslibQuantumMechanics.Repeater.werner 0)).mass
              (u, v) =
          (PhyslibQuantumMechanics.Repeater.werner 0).mass u ∧
        ∑ v,
            (PhyslibQuantumMechanics.Repeater.tied (PhyslibQuantumMechanics.Repeater.werner 0)).mass
              (v, u) =
          (PhyslibQuantumMechanics.Repeater.werner 0).mass u) ∧
    PhyslibQuantumMechanics.Repeater.fidelity
          (PhyslibQuantumMechanics.Repeater.join (PhyslibQuantumMechanics.Repeater.werner 0)
            (PhyslibQuantumMechanics.Repeater.werner 0)) =
        1 / 4 ∧
      PhyslibQuantumMechanics.Repeater.fidelity
          (PhyslibQuantumMechanics.Repeater.swapped
            (PhyslibQuantumMechanics.Repeater.tied (PhyslibQuantumMechanics.Repeater.werner 0))) =
        1
```
