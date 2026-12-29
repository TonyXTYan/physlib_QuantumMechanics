# Exactly which quadrature fringes admit local and hybrid models?

Module `PhyslibQuantumMechanics.Nonlocality.MultipartiteFringe`, source [`PhyslibQuantumMechanics/Nonlocality/MultipartiteFringe.lean`](../../../PhyslibQuantumMechanics/Nonlocality/MultipartiteFringe.lean).

With orthogonal equatorial settings at every station, a GHZ fringe has
full correlations u, v, −u, −v as the number of second settings goes
from zero to three. Every pair of outputs is uniform.

For this entire two-parameter family, the Mermin and Svetlichny bounds
characterise the respective sets of models. Each converse constructs
a finite model for the full output distribution.

* `fringe_local_iff` gives the square |u| ≤ 1/2 and |v| ≤ 1/2.
  Two shared bits choose the sign patterns at Alice and Bob. A stochastic
  response at Charlie produces the required product expectation.
* `fringe_hybrid_iff` gives the diamond |u| + |v| ≤ 1.
  One shared bit selects Charlie's sign pattern and a joint response
  at Alice and Bob. Even allowing arbitrary mixtures of cuts cannot
  enlarge this region.

The shared sign masks in `MultipartiteLaw` remove all the one-site and
two-site biases of these models while leaving their triple products intact.

### `PhyslibQuantumMechanics.Multipartite.fringe`

Full correlation at a phase offset with a quarter turn per second setting.

```lean
def PhyslibQuantumMechanics.Multipartite.fringe (u v : ℝ) : PhyslibQuantumMechanics.Multipartite.Corr
```

Definition:

```lean
def fringe (u v : ℝ) : Corr
  | false, false, false => u
  | false, false, true | false, true, false | true, false, false => v
  | false, true, true | true, false, true | true, true, false => -u
  | true, true, true => -v
```

### `PhyslibQuantumMechanics.Multipartite.fringe_scores`

Even and odd tests pick out the two quadratures.

```lean
theorem PhyslibQuantumMechanics.Multipartite.fringe_scores (u v : ℝ) :
  PhyslibQuantumMechanics.Multipartite.mermin (PhyslibQuantumMechanics.Multipartite.fringe u v) =
      4 * u ∧
    PhyslibQuantumMechanics.Multipartite.odd (PhyslibQuantumMechanics.Multipartite.fringe u v) =
        4 * v ∧
      PhyslibQuantumMechanics.Multipartite.svetlichny
          (PhyslibQuantumMechanics.Multipartite.fringe u v) =
        4 * (u + v)
```

### `PhyslibQuantumMechanics.Multipartite.fringe_local_corr_iff`

The exact fully local region for the eight product expectations.

```lean
theorem PhyslibQuantumMechanics.Multipartite.fringe_local_corr_iff (u v : ℝ) :
  PhyslibQuantumMechanics.Multipartite.Local (PhyslibQuantumMechanics.Multipartite.fringe u v) ↔
    |u| ≤ 1 / 2 ∧ |v| ≤ 1 / 2
```

### `PhyslibQuantumMechanics.Multipartite.fringe_hybrid_corr_iff`

The exact hybrid region for the eight product expectations.

```lean
theorem PhyslibQuantumMechanics.Multipartite.fringe_hybrid_corr_iff (u v : ℝ) :
  PhyslibQuantumMechanics.Multipartite.Hybrid (PhyslibQuantumMechanics.Multipartite.fringe u v) ↔
    |u| + |v| ≤ 1
```

### `PhyslibQuantumMechanics.Multipartite.fringe_local_iff`

A local model for all sixty-four conditional probabilities exists
precisely inside the Mermin square, including its boundary.

```lean
theorem PhyslibQuantumMechanics.Multipartite.fringe_local_iff (u v : ℝ) :
  PhyslibQuantumMechanics.Multipartite.LocalLaw
      (PhyslibQuantumMechanics.Multipartite.balanced
        (PhyslibQuantumMechanics.Multipartite.fringe u v)) ↔
    |u| ≤ 1 / 2 ∧ |v| ≤ 1 / 2
```

### `PhyslibQuantumMechanics.Multipartite.fringe_hybrid_iff`

A hybrid model for the entire distribution exists precisely inside
the Svetlichny diamond, including its boundary.

```lean
theorem PhyslibQuantumMechanics.Multipartite.fringe_hybrid_iff (u v : ℝ) :
  PhyslibQuantumMechanics.Multipartite.HybridLaw
      (PhyslibQuantumMechanics.Multipartite.balanced
        (PhyslibQuantumMechanics.Multipartite.fringe u v)) ↔
    |u| + |v| ≤ 1
```
