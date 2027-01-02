# A delocalised particle and the NOON family

Module `PhyslibQuantumMechanics.Nonlocality.NumberNOON`, source [`PhyslibQuantumMechanics/Nonlocality/NumberNOON.lean`](../../../PhyslibQuantumMechanics/Nonlocality/NumberNOON.lean).

Use |0⟩ and |N⟩ as a two-state local occupation basis. The singlet
coefficient matrix now describes (|0,N⟩ − |N,0⟩)/√2, a superposition
with N particles in total. The minus sign is a relative phase between
mode configurations. The two tensor factors denote the stations.

For N = 1 the state describes a single shared particle. More generally
N can be any positive occupation supported by the mode. Without a phase
reference every number-conserving binary POVM sees the incoherent
mixture. The unrestricted qubit measurement giving |S| = 2√2 uses an
effect that fails the commutation test.

### `PhyslibQuantumMechanics.NumberSSR.NOON.occupation`

Occupation labels of the vacuum and the N-particle level.

```lean
def PhyslibQuantumMechanics.NumberSSR.NOON.occupation (N : ℕ) (i : Fin 2) : ℕ
```

Definition:

```lean
def occupation (N : ℕ) (i : Fin 2) : ℕ := N * i.val
```

### `PhyslibQuantumMechanics.NumberSSR.NOON.injective`

```lean
theorem PhyslibQuantumMechanics.NumberSSR.NOON.injective {N : ℕ} (hN : 0 < N) :
  Function.Injective (PhyslibQuantumMechanics.NumberSSR.NOON.occupation N)
```

Hypotheses:

- `hN : 0 < N`

### `PhyslibQuantumMechanics.NumberSSR.NOON.fixed_total`

Every nonzero amplitude has exactly N particles in total.

```lean
theorem PhyslibQuantumMechanics.NumberSSR.NOON.fixed_total (N : ℕ) (i j : Fin 2)
  (h : PhyslibQuantumMechanics.TwoQubit.singlet.C i j ≠ 0) :
  PhyslibQuantumMechanics.NumberSSR.NOON.occupation N i +
      PhyslibQuantumMechanics.NumberSSR.NOON.occupation N j =
    N
```

Hypotheses:

- `h : PhyslibQuantumMechanics.TwoQubit.singlet.C i j ≠ 0`

### `PhyslibQuantumMechanics.NumberSSR.NOON.entangled`

This is entanglement across the mode partition.

```lean
theorem PhyslibQuantumMechanics.NumberSSR.NOON.entangled : ¬PhyslibQuantumMechanics.TwoQubit.singlet.Product
```

### `PhyslibQuantumMechanics.NumberSSR.NOON.mixture`

Equal classical weights on |0,N⟩ and |N,0⟩.

```lean
def PhyslibQuantumMechanics.NumberSSR.NOON.mixture : PhyslibQuantumMechanics.TwoQubit.PairOp
```

Definition:

```lean
def mixture : PairOp :=
  diagonal (fun i => if i.1 = i.2 then 0 else 1 / 2)
```

### `PhyslibQuantumMechanics.NumberSSR.NOON.dephased`

```lean
theorem PhyslibQuantumMechanics.NumberSSR.NOON.dephased {N : ℕ} (hN : 0 < N) :
  PhyslibQuantumMechanics.NumberSSR.dephase (PhyslibQuantumMechanics.NumberSSR.NOON.occupation N)
      (PhyslibQuantumMechanics.NumberSSR.NOON.occupation N)
      PhyslibQuantumMechanics.TwoQubit.singlet.state.ρ =
    PhyslibQuantumMechanics.NumberSSR.NOON.mixture
```

Hypotheses:

- `hN : 0 < N`

### `PhyslibQuantumMechanics.NumberSSR.NOON.indistinguishable`

All joint probabilities, including biased readouts, coincide with
those of a classical mixture.

```lean
theorem PhyslibQuantumMechanics.NumberSSR.NOON.indistinguishable {N : ℕ} (hN : 0 < N)
  (A B :
    PhyslibQuantumMechanics.NumberSSR.Test (PhyslibQuantumMechanics.NumberSSR.NOON.occupation N)) :
  PhyslibQuantumMechanics.NumberSSR.table PhyslibQuantumMechanics.TwoQubit.singlet.state.ρ A B =
    PhyslibQuantumMechanics.NumberSSR.table PhyslibQuantumMechanics.NumberSSR.NOON.mixture A B
```

Hypotheses:

- `hN : 0 < N`

### `PhyslibQuantumMechanics.NumberSSR.NOON.local_table`

```lean
theorem PhyslibQuantumMechanics.NumberSSR.NOON.local_table {N : ℕ} (hN : 0 < N)
  (A B :
    PhyslibQuantumMechanics.NumberSSR.Test (PhyslibQuantumMechanics.NumberSSR.NOON.occupation N)) :
  PhyslibQuantumMechanics.NumberSSR.table PhyslibQuantumMechanics.TwoQubit.singlet.state.ρ A B ∈
    PhyslibQuantumMechanics.Fine.localPolytope
```

Hypotheses:

- `hN : 0 < N`

### `PhyslibQuantumMechanics.NumberSSR.NOON.unrestricted`

Without the number restriction, these unit qubit axes have signed
score −2√2 on the very same amplitudes.

```lean
theorem PhyslibQuantumMechanics.NumberSSR.NOON.unrestricted :
  PhyslibQuantumMechanics.Fine.score
      (PhyslibQuantumMechanics.TwoQubit.table PhyslibQuantumMechanics.TwoQubit.singlet.state
        PhyslibQuantumMechanics.SpinBell.leftAxis PhyslibQuantumMechanics.SpinBell.rightAxis)
      false false =
    -(2 * √2)
```

### `PhyslibQuantumMechanics.NumberSSR.NOON.forbidden`

The X readout used in the unrestricted experiment mixes vacuum and
nonzero occupation, so cannot act on the isolated mode under the rule.

```lean
theorem PhyslibQuantumMechanics.NumberSSR.NOON.forbidden {N : ℕ} (hN : 0 < N) :
  ¬Commute
      (PhyslibQuantumMechanics.NumberSSR.number
        (PhyslibQuantumMechanics.NumberSSR.NOON.occupation N))
      (PhyslibQuantumMechanics.TwoQubit.projector (PhyslibQuantumMechanics.SpinBell.leftAxis true)
        false)
```

Hypotheses:

- `hN : 0 < N`
