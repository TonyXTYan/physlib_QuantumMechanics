# Independent links and corrected Bell errors

Module `PhyslibQuantumMechanics.Nonlocality.RepeaterChain`, source [`PhyslibQuantumMechanics/Nonlocality/RepeaterChain.lean`](../../../PhyslibQuantumMechanics/Nonlocality/RepeaterChain.lean).

A Bell-diagonal state is a classical mixture over the four parity and
phase labels. Each independent connection convolves the two label laws.
The three nontrivial binary characters multiply under this operation,
so all three contrasts are products along a repeater chain.

* `announced` follows from the Bell projections with feedforward.
* `chain_contrast` and `chain_fidelity` allow different errors on every link.
* `tied_cancel` gives a control with perfectly correlated errors.

The link laws describe ready pairs. Conditional independence of their
errors is an input, including after any herald and memory delay. A
separate independent Pauli error in a swap or memory can be included
as a further label in the list.

### `PhyslibQuantumMechanics.Repeater.Law`

Bell-diagonal mixture weights. The target Φ⁺ has label zero.

```lean
abbrev PhyslibQuantumMechanics.Repeater.Law : Type
```

Definition:

```lean
abbrev Law := Weights Bits
```

### `PhyslibQuantumMechanics.Repeater.fidelity`

Squared-overlap fidelity to Φ⁺, averaged over the mixture.

```lean
def PhyslibQuantumMechanics.Repeater.fidelity (P : PhyslibQuantumMechanics.Repeater.Law) : ℝ
```

Definition:

```lean
def fidelity (P : Law) : ℝ := P.mean fun e => (ket 0 ⬝ᵥ ket e)^2
```

### `PhyslibQuantumMechanics.Repeater.fidelity_eq`

```lean
theorem PhyslibQuantumMechanics.Repeater.fidelity_eq (P : PhyslibQuantumMechanics.Repeater.Law) :
  PhyslibQuantumMechanics.Repeater.fidelity P = P.mass 0
```

### `PhyslibQuantumMechanics.Repeater.swapped`

Corrected output of the two-link instrument for a general joint
input label law, adding the two parity bits and the two phase bits.

```lean
def PhyslibQuantumMechanics.Repeater.swapped
  (W :
    PhyslibQuantumMechanics.Network.Weights
      (PhyslibQuantumMechanics.Network.Bits × PhyslibQuantumMechanics.Network.Bits)) :
  PhyslibQuantumMechanics.Repeater.Law
```

Definition:

```lean
def swapped (W : Weights (Bits × Bits)) : Law where
  mass e := ∑ z, if e = z.1 + z.2 then W.mass z else 0
  nonneg _ := Finset.sum_nonneg fun z _ => by split; exact W.nonneg _; exact le_rfl
  total := by rw [Finset.sum_comm]; simp [W.total]
```

### `PhyslibQuantumMechanics.Repeater.announced`

Joint weight of the announced result and the residual label.
Consequently, keeping any one of the four announcements and dividing by
its probability gives the same corrected law as keeping all four.

```lean
theorem PhyslibQuantumMechanics.Repeater.announced
  (W :
    PhyslibQuantumMechanics.Network.Weights
      (PhyslibQuantumMechanics.Network.Bits × PhyslibQuantumMechanics.Network.Bits))
  (b e : PhyslibQuantumMechanics.Network.Bits) :
  ∑ z,
      W.mass z *
        (PhyslibQuantumMechanics.Network.Swap.ket e ⬝ᵥ
            PhyslibQuantumMechanics.Repeater.correct b
              (PhyslibQuantumMechanics.Repeater.branch z.1 z.2 b)) ^
          2 =
    (PhyslibQuantumMechanics.Repeater.swapped W).mass e / 4
```

### `PhyslibQuantumMechanics.Repeater.join`

An independent pair of links at a swap station.

```lean
def PhyslibQuantumMechanics.Repeater.join (P Q : PhyslibQuantumMechanics.Repeater.Law) :
  PhyslibQuantumMechanics.Repeater.Law
```

Definition:

```lean
def join (P Q : Law) : Law := swapped (Weights.product P Q)
```

### `PhyslibQuantumMechanics.Repeater.perfect`

Perfect Φ⁺. Also the neutral element for extra Pauli errors.

```lean
def PhyslibQuantumMechanics.Repeater.perfect : PhyslibQuantumMechanics.Repeater.Law
```

Definition:

```lean
def perfect : Law where
  mass e := if e = 0 then 1 else 0
  nonneg _ := by split <;> norm_num
  total := by simp
```

### `PhyslibQuantumMechanics.Repeater.chain`

A chain of links. The empty list represents the identity channel.

```lean
def PhyslibQuantumMechanics.Repeater.chain :
  List PhyslibQuantumMechanics.Repeater.Law → PhyslibQuantumMechanics.Repeater.Law
```

Definition:

```lean
def chain : List Law → Law
  | [] => perfect
  | p :: ps => join p (chain ps)
```

### `PhyslibQuantumMechanics.Repeater.character`

Characters selected by a pair of bits. The selectors (1,0),
(0,1) and (1,1) measure the Z, X and negative Y correlations.

```lean
def PhyslibQuantumMechanics.Repeater.character (k e : PhyslibQuantumMechanics.Network.Bits) : ℝ
```

Definition:

```lean
def character (k e : Bits) : ℝ := sign (k.1 * e.1 + k.2 * e.2)
```

### `PhyslibQuantumMechanics.Repeater.contrast`

Mean character of the error on a link.

```lean
def PhyslibQuantumMechanics.Repeater.contrast (k : PhyslibQuantumMechanics.Network.Bits)
  (P : PhyslibQuantumMechanics.Repeater.Law) : ℝ
```

Definition:

```lean
def contrast (k : Bits) (P : Law) : ℝ := P.mean (character k)
```

### `PhyslibQuantumMechanics.Repeater.join_contrast`

```lean
theorem PhyslibQuantumMechanics.Repeater.join_contrast (k : PhyslibQuantumMechanics.Network.Bits)
  (P Q : PhyslibQuantumMechanics.Repeater.Law) :
  PhyslibQuantumMechanics.Repeater.contrast k (PhyslibQuantumMechanics.Repeater.join P Q) =
    PhyslibQuantumMechanics.Repeater.contrast k P * PhyslibQuantumMechanics.Repeater.contrast k Q
```

### `PhyslibQuantumMechanics.Repeater.chain_contrast`

For arbitrary independently prepared Bell-diagonal links.

```lean
theorem PhyslibQuantumMechanics.Repeater.chain_contrast (k : PhyslibQuantumMechanics.Network.Bits)
  (links : List PhyslibQuantumMechanics.Repeater.Law) :
  PhyslibQuantumMechanics.Repeater.contrast k (PhyslibQuantumMechanics.Repeater.chain links) =
    (List.map (PhyslibQuantumMechanics.Repeater.contrast k) links).prod
```

### `PhyslibQuantumMechanics.Repeater.fidelity_contrast`

```lean
theorem PhyslibQuantumMechanics.Repeater.fidelity_contrast (P : PhyslibQuantumMechanics.Repeater.Law) :
  PhyslibQuantumMechanics.Repeater.fidelity P =
    (1 + PhyslibQuantumMechanics.Repeater.contrast (1, 0) P +
          PhyslibQuantumMechanics.Repeater.contrast (0, 1) P +
        PhyslibQuantumMechanics.Repeater.contrast (1, 1) P) /
      4
```

### `PhyslibQuantumMechanics.Repeater.chain_fidelity`

Three products suffice for the final fidelity.

```lean
theorem PhyslibQuantumMechanics.Repeater.chain_fidelity
  (links : List PhyslibQuantumMechanics.Repeater.Law) :
  PhyslibQuantumMechanics.Repeater.fidelity (PhyslibQuantumMechanics.Repeater.chain links) =
    (1 + (List.map (PhyslibQuantumMechanics.Repeater.contrast (1, 0)) links).prod +
          (List.map (PhyslibQuantumMechanics.Repeater.contrast (0, 1)) links).prod +
        (List.map (PhyslibQuantumMechanics.Repeater.contrast (1, 1)) links).prod) /
      4
```

### `PhyslibQuantumMechanics.Repeater.tied`

One Pauli label used at both sources, with the given marginal.

```lean
def PhyslibQuantumMechanics.Repeater.tied (P : PhyslibQuantumMechanics.Repeater.Law) :
  PhyslibQuantumMechanics.Network.Weights
    (PhyslibQuantumMechanics.Network.Bits × PhyslibQuantumMechanics.Network.Bits)
```

Definition:

```lean
def tied (P : Law) : Weights (Bits × Bits) where
  mass z := if z.1 = z.2 then P.mass z.1 else 0
  nonneg _ := by split; exact P.nonneg _; exact le_rfl
  total := by simp [Fintype.sum_prod_type (α₁ := Bits) (α₂ := Bits), P.total]
```

### `PhyslibQuantumMechanics.Repeater.tied_marginals`

```lean
theorem PhyslibQuantumMechanics.Repeater.tied_marginals (P : PhyslibQuantumMechanics.Repeater.Law)
  (u : PhyslibQuantumMechanics.Network.Bits) :
  ∑ v, (PhyslibQuantumMechanics.Repeater.tied P).mass (u, v) = P.mass u ∧
    ∑ v, (PhyslibQuantumMechanics.Repeater.tied P).mass (v, u) = P.mass u
```

### `PhyslibQuantumMechanics.Repeater.law_ext`

A Bell diagonal mixture is determined by its four label weights.

```lean
theorem PhyslibQuantumMechanics.Repeater.law_ext {P Q : PhyslibQuantumMechanics.Repeater.Law}
  (h : ∀ (e : PhyslibQuantumMechanics.Network.Bits), P.mass e = Q.mass e) : P = Q
```

Hypotheses:

- `h : ∀ (e : PhyslibQuantumMechanics.Network.Bits), P.mass e = Q.mass e`

### `PhyslibQuantumMechanics.Repeater.tied_cancel`

The same random Pauli error on both links always cancels. Single
link fidelities alone therefore do not determine the swapped fidelity.

```lean
theorem PhyslibQuantumMechanics.Repeater.tied_cancel (P : PhyslibQuantumMechanics.Repeater.Law) :
  PhyslibQuantumMechanics.Repeater.swapped (PhyslibQuantumMechanics.Repeater.tied P) =
    PhyslibQuantumMechanics.Repeater.perfect
```
