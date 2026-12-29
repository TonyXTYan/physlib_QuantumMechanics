# How much dependence between two sources can the swapping test tolerate?

Module `PhyslibQuantumMechanics.Nonlocality.NetworkDependence`, source [`PhyslibQuantumMechanics/Nonlocality/NetworkDependence.lean`](../../../PhyslibQuantumMechanics/Nonlocality/NetworkDependence.lean).

Keep the three station responses local but allow the two finite sources
to have a joint law p. Its distance d from the product of its own
marginals is measured in total variation. The two marginal constraints
are essential. Centring each end response at 1/2 costs d/2 in a product
average, rather than the d available for a general bounded observable.

* `product_bound` gives the centred bound.
* `balanced_bound` gives 2 min(|I|, |J|) ≤ 1/2 + d for every such model.

Use the full four-output experiment with the same joint source law for
all settings. No central result is selected. This bound concerns the
unobserved source law, not the distance between measured marginals.

### `PhyslibQuantumMechanics.Network.Model.Marginals`

The reference sources must be the two marginals of the joint law.

```lean
def PhyslibQuantumMechanics.Network.Model.Marginals.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [Fintype κ] (M : PhyslibQuantumMechanics.Network.Model ι κ)
  (p : PhyslibQuantumMechanics.Network.Weights (ι × κ)) : Prop
```

Definition:

```lean
def Marginals : Prop :=
  (∀ i, ∑ j, p.mass (i,j) = M.left.mass i) ∧
  (∀ j, ∑ i, p.mass (i,j) = M.right.mass j)
```

### `PhyslibQuantumMechanics.Network.Model.dependence`

Total variation from the product source weights.

```lean
def PhyslibQuantumMechanics.Network.Model.dependence.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [Fintype κ] (M : PhyslibQuantumMechanics.Network.Model ι κ)
  (p : PhyslibQuantumMechanics.Network.Weights (ι × κ)) : ℝ
```

Definition:

```lean
def dependence : ℝ :=
  (∑ ij, |p.mass ij - (M.left.product M.right).mass ij|) / 2
```

### `PhyslibQuantumMechanics.Network.Model.product_marginals`

```lean
theorem PhyslibQuantumMechanics.Network.Model.product_marginals.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [Fintype κ] (M : PhyslibQuantumMechanics.Network.Model ι κ) :
  M.Marginals (M.left.product M.right)
```

### `PhyslibQuantumMechanics.Network.Model.product_zero`

```lean
theorem PhyslibQuantumMechanics.Network.Model.product_zero.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [Fintype κ] (M : PhyslibQuantumMechanics.Network.Model ι κ) :
  M.dependence (M.left.product M.right) = 0
```

### `PhyslibQuantumMechanics.Network.Model.product_bound`

Bound a product expectation by centring both factors.

```lean
theorem PhyslibQuantumMechanics.Network.Model.product_bound.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [Fintype κ] (M : PhyslibQuantumMechanics.Network.Model ι κ)
  (p : PhyslibQuantumMechanics.Network.Weights (ι × κ)) (hp : M.Marginals p) (f : ι → ℝ) (g : κ → ℝ)
  (hf : ∀ (i : ι), f i ∈ Set.Icc 0 1) (hg : ∀ (j : κ), g j ∈ Set.Icc 0 1) :
  (p.mean fun ij => f ij.1 * g ij.2) ≤ M.left.mean f * M.right.mean g + M.dependence p / 2
```

Hypotheses:

- `hp : M.Marginals p`
- `hf : ∀ (i : ι), f i ∈ Set.Icc 0 1`
- `hg : ∀ (j : κ), g j ∈ Set.Icc 0 1`

### `PhyslibQuantumMechanics.Network.Model.coupled_score`

The two signed averages still factor conditionally on both hidden
variables even though their joint weights need not factor.

```lean
theorem PhyslibQuantumMechanics.Network.Model.coupled_score.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [Fintype κ] (M : PhyslibQuantumMechanics.Network.Model ι κ)
  (p : PhyslibQuantumMechanics.Network.Weights (ι × κ)) (k : PhyslibQuantumMechanics.Network.Bit) :
  PhyslibQuantumMechanics.Network.score (M.coupled p) k =
    p.mean fun ij =>
      (PhyslibQuantumMechanics.Network.Model.split (fun x => M.alice x ij.1) k *
          (M.bob ij.1 ij.2).mean fun b =>
            PhyslibQuantumMechanics.Network.sign (PhyslibQuantumMechanics.Network.middle b k)) *
        PhyslibQuantumMechanics.Network.Model.split (fun z => M.charlie z ij.2) k
```

### `PhyslibQuantumMechanics.Network.Model.component_bound`

One witness component is bounded by the two marginal budgets and
half the allowed dependence.

```lean
theorem PhyslibQuantumMechanics.Network.Model.component_bound.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [Fintype κ] (M : PhyslibQuantumMechanics.Network.Model ι κ)
  (p : PhyslibQuantumMechanics.Network.Weights (ι × κ)) (hp : M.Marginals p)
  (k : PhyslibQuantumMechanics.Network.Bit) :
  |PhyslibQuantumMechanics.Network.score (M.coupled p) k| ≤
    ((M.left.mean fun i => |PhyslibQuantumMechanics.Network.Model.split (fun x => M.alice x i) k|) *
        M.right.mean fun j =>
          |PhyslibQuantumMechanics.Network.Model.split (fun z => M.charlie z j) k|) +
      M.dependence p / 2
```

Hypotheses:

- `hp : M.Marginals p`

### `PhyslibQuantumMechanics.Network.Model.balanced_bound`

Test the weaker of the two correlations. This linear bound in
dependence is tight on the symmetric swapping family.

```lean
theorem PhyslibQuantumMechanics.Network.Model.balanced_bound.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [Fintype κ] (M : PhyslibQuantumMechanics.Network.Model ι κ)
  (p : PhyslibQuantumMechanics.Network.Weights (ι × κ)) (hp : M.Marginals p) :
  2 *
      min |PhyslibQuantumMechanics.Network.score (M.coupled p) 0|
        |PhyslibQuantumMechanics.Network.score (M.coupled p) 1| ≤
    1 / 2 + M.dependence p
```

Hypotheses:

- `hp : M.Marginals p`
