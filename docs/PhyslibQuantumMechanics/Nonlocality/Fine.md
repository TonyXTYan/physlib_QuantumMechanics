# Fine's theorem for two binary settings on each side

Module `PhyslibQuantumMechanics.Nonlocality.Fine`, source [`PhyslibQuantumMechanics/Nonlocality/Fine.lean`](../../../PhyslibQuantumMechanics/Nonlocality/Fine.lean).

For each setting y of Bob, first construct a triple law for both of
Alice's answers and Bob's answer to y. Its two measured marginals are
fixed. Its remaining free parameter after summing over Bob is the chance
that both of Alice's answers are true.

The two feasible intervals for this chance overlap by the eight CHSH
inequalities. Pick a common value, then conditionally couple Bob's two
answers given Alice's pair. Zero-probability slices are allowed throughout.
The resulting four-answer law recovers every measured probability, even
with biased one-station marginals.

## Bounds on the unobserved overlap

## Two compatible triples

## Coupling the two triples

### `PhyslibQuantumMechanics.Fine.joint_of_facets`

The eight CHSH inequalities suffice to extend a consistent family
of binary pair distributions to a joint distribution of four answers.

```lean
theorem PhyslibQuantumMechanics.Fine.joint_of_facets {p : PhyslibQuantumMechanics.Fine.Table}
  (hv : PhyslibQuantumMechanics.Fine.Valid p) (hn : PhyslibQuantumMechanics.Fine.NoSignalling p)
  (hf : PhyslibQuantumMechanics.Fine.Facets p) : PhyslibQuantumMechanics.Fine.HasJoint p
```

Hypotheses:

- `hv : PhyslibQuantumMechanics.Fine.Valid p`
- `hn : PhyslibQuantumMechanics.Fine.NoSignalling p`
- `hf : PhyslibQuantumMechanics.Fine.Facets p`

### `PhyslibQuantumMechanics.Fine.fine`

**Fine's theorem.** With valid pair distributions and compatible
one-station marginals, a joint law exists exactly when every CHSH
inequality holds. No condition is placed on the biases of the outputs.

```lean
theorem PhyslibQuantumMechanics.Fine.fine {p : PhyslibQuantumMechanics.Fine.Table}
  (hv : PhyslibQuantumMechanics.Fine.Valid p) (hn : PhyslibQuantumMechanics.Fine.NoSignalling p) :
  PhyslibQuantumMechanics.Fine.HasJoint p ↔ PhyslibQuantumMechanics.Fine.Facets p
```

Hypotheses:

- `hv : PhyslibQuantumMechanics.Fine.Valid p`
- `hn : PhyslibQuantumMechanics.Fine.NoSignalling p`

### `PhyslibQuantumMechanics.Fine.mem_localPolytope_iff`

A full description of the local polytope by linear constraints.

```lean
theorem PhyslibQuantumMechanics.Fine.mem_localPolytope_iff {p : PhyslibQuantumMechanics.Fine.Table} :
  p ∈ PhyslibQuantumMechanics.Fine.localPolytope ↔
    PhyslibQuantumMechanics.Fine.Valid p ∧
      PhyslibQuantumMechanics.Fine.NoSignalling p ∧ PhyslibQuantumMechanics.Fine.Facets p
```

### `PhyslibQuantumMechanics.Fine.local_iff_joint`

Membership in the convex hull and extension to a single joint
distribution on the four possible answers coincide.

```lean
theorem PhyslibQuantumMechanics.Fine.local_iff_joint {p : PhyslibQuantumMechanics.Fine.Table} :
  p ∈ PhyslibQuantumMechanics.Fine.localPolytope ↔ PhyslibQuantumMechanics.Fine.HasJoint p
```
