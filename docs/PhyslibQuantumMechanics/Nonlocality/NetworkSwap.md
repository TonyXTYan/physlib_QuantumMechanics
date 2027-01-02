# Two Bell pairs and entanglement swapping

Module `PhyslibQuantumMechanics.Nonlocality.NetworkSwap`, source [`PhyslibQuantumMechanics/Nonlocality/NetworkSwap.lean`](../../../PhyslibQuantumMechanics/Nonlocality/NetworkSwap.lean).

The sources independently emit `Φ⁺` on qubits 1,2 and 3,4. The middle
station measures qubits 2,3 in the Bell basis. Its output bits record
parity and phase. Each branch leaves the corresponding Bell state
on qubits 1,4 with amplitude factor 1/2. The two outer stations
measure `(Z + X)/√2` or `(Z − X)/√2` on their separate systems.

All amplitudes here are real. We calculate the joint probabilities from
projectors on the four-qubit product state, with every middle result kept.

### `PhyslibQuantumMechanics.Network.Swap.incoming`

Product of the two input Bell states, indexed by qubit pairs 12 and 34.

```lean
def PhyslibQuantumMechanics.Network.Swap.incoming
  (p : PhyslibQuantumMechanics.Network.Bits × PhyslibQuantumMechanics.Network.Bits) : ℝ
```

Definition:

```lean
def incoming (p : Bits × Bits) : ℝ := bell p.1 * bell p.2
```

### `PhyslibQuantumMechanics.Network.Swap.incoming_norm`

The independent input state has unit squared norm.

```lean
theorem PhyslibQuantumMechanics.Network.Swap.incoming_norm :
  PhyslibQuantumMechanics.Network.Swap.incoming ⬝ᵥ PhyslibQuantumMechanics.Network.Swap.incoming = 1
```

### `PhyslibQuantumMechanics.Network.Swap.ket`

Bell basis indexed by parity then phase. The parity bit selects
equal or opposite computational indices. The phase bit chooses the sign.

```lean
def PhyslibQuantumMechanics.Network.Swap.ket (b ij : PhyslibQuantumMechanics.Network.Bits) : ℝ
```

Definition:

```lean
def ket (b : Bits) (ij : Bits) : ℝ :=
  if ij.1 = 0 then (if ij.2 = b.1 then s else 0)
  else if ij.2 = b.1 then 0 else sign b.2 * s
```

### `PhyslibQuantumMechanics.Network.Swap.ket_dot`

The middle station has four orthonormal measurement vectors.

```lean
theorem PhyslibQuantumMechanics.Network.Swap.ket_dot (b b' : PhyslibQuantumMechanics.Network.Bits) :
  PhyslibQuantumMechanics.Network.Swap.ket b ⬝ᵥ PhyslibQuantumMechanics.Network.Swap.ket b' =
    if b = b' then 1 else 0
```

### `PhyslibQuantumMechanics.Network.Swap.projector`

One Bell measurement projector.

```lean
def PhyslibQuantumMechanics.Network.Swap.projector (b : PhyslibQuantumMechanics.Network.Bits) :
  Matrix PhyslibQuantumMechanics.Network.Bits PhyslibQuantumMechanics.Network.Bits ℝ
```

Definition:

```lean
def projector (b : Bits) : Matrix Bits Bits ℝ := vecMulVec (ket b) (ket b)
```

### `PhyslibQuantumMechanics.Network.Swap.projector_symm`

The Bell projectors are symmetric.

```lean
theorem PhyslibQuantumMechanics.Network.Swap.projector_symm (b : PhyslibQuantumMechanics.Network.Bits) :
  (PhyslibQuantumMechanics.Network.Swap.projector b).transpose =
    PhyslibQuantumMechanics.Network.Swap.projector b
```

### `PhyslibQuantumMechanics.Network.Swap.projector_mul`

Bell projectors are idempotent and pairwise orthogonal.

```lean
theorem PhyslibQuantumMechanics.Network.Swap.projector_mul (b b' : PhyslibQuantumMechanics.Network.Bits) :
  PhyslibQuantumMechanics.Network.Swap.projector b *
      PhyslibQuantumMechanics.Network.Swap.projector b' =
    if b = b' then PhyslibQuantumMechanics.Network.Swap.projector b else 0
```

### `PhyslibQuantumMechanics.Network.Swap.projector_complete`

No subspace of the two middle qubits is omitted.

```lean
theorem PhyslibQuantumMechanics.Network.Swap.projector_complete :
  ∑ b, PhyslibQuantumMechanics.Network.Swap.projector b = 1
```

### `PhyslibQuantumMechanics.Network.Swap.conditional`

Partial inner product of the input with a Bell ket on qubits 2,3.
The output is the unnormalised vector on qubits 1,4.

```lean
def PhyslibQuantumMechanics.Network.Swap.conditional (b ac : PhyslibQuantumMechanics.Network.Bits) : ℝ
```

Definition:

```lean
def conditional (b : Bits) (ac : Bits) : ℝ :=
  ∑ ij : Bits, ket b ij * incoming ((ac.1, ij.1), (ij.2, ac.2))
```

### `PhyslibQuantumMechanics.Network.Swap.post_measurement`

Applying the middle projector to the full input factors out its
Bell ket, with the conditional amplitude on the other two qubits.

```lean
theorem PhyslibQuantumMechanics.Network.Swap.post_measurement
  (b ac jk : PhyslibQuantumMechanics.Network.Bits) :
  (PhyslibQuantumMechanics.Network.Swap.projector b).mulVec
      (fun ij => PhyslibQuantumMechanics.Network.Swap.incoming ((ac.1, ij.1), ij.2, ac.2)) jk =
    PhyslibQuantumMechanics.Network.Swap.ket b jk *
      PhyslibQuantumMechanics.Network.Swap.conditional b ac
```

### `PhyslibQuantumMechanics.Network.Swap.swap`

**Entanglement swapping.** Each branch prepares the corresponding
Bell vector on the two previously independent outer systems.

```lean
theorem PhyslibQuantumMechanics.Network.Swap.swap (b ac : PhyslibQuantumMechanics.Network.Bits) :
  PhyslibQuantumMechanics.Network.Swap.conditional b ac =
    PhyslibQuantumMechanics.Network.Swap.ket b ac / 2
```

### `PhyslibQuantumMechanics.Network.Swap.branch_weight`

The squared norm of each unnormalised branch is one quarter.

```lean
theorem PhyslibQuantumMechanics.Network.Swap.branch_weight (b : PhyslibQuantumMechanics.Network.Bits) :
  PhyslibQuantumMechanics.Network.Swap.conditional b ⬝ᵥ
      PhyslibQuantumMechanics.Network.Swap.conditional b =
    1 / 4
```

### `PhyslibQuantumMechanics.Network.Swap.tilt`

Edge observable. The setting selects the sign of X in (Z ± X)/√2.

```lean
def PhyslibQuantumMechanics.Network.Swap.tilt (x : PhyslibQuantumMechanics.Network.Bit) :
  Matrix PhyslibQuantumMechanics.Network.Bit PhyslibQuantumMechanics.Network.Bit ℝ
```

Definition:

```lean
def tilt (x : Bit) : Matrix Bit Bit ℝ := !![s, sign x * s; sign x * s, -s]
```

### `PhyslibQuantumMechanics.Network.Swap.tilt_symm`

Both edge choices are symmetric.

```lean
theorem PhyslibQuantumMechanics.Network.Swap.tilt_symm (x : PhyslibQuantumMechanics.Network.Bit) :
  (PhyslibQuantumMechanics.Network.Swap.tilt x).transpose =
    PhyslibQuantumMechanics.Network.Swap.tilt x
```

### `PhyslibQuantumMechanics.Network.Swap.tilt_eq`

The two edge choices coincide with the optimal observables of `CHSH`.

```lean
theorem PhyslibQuantumMechanics.Network.Swap.tilt_eq (x : PhyslibQuantumMechanics.Network.Bit) :
  PhyslibQuantumMechanics.Network.Swap.tilt x =
    if x = 0 then PhyslibQuantumMechanics.CHSH.b₀ else PhyslibQuantumMechanics.CHSH.b₁
```

### `PhyslibQuantumMechanics.Network.Swap.tilt_sq`

The edge observables square to the identity.

```lean
theorem PhyslibQuantumMechanics.Network.Swap.tilt_sq (x : PhyslibQuantumMechanics.Network.Bit) :
  PhyslibQuantumMechanics.Network.Swap.tilt x * PhyslibQuantumMechanics.Network.Swap.tilt x = 1
```

### `PhyslibQuantumMechanics.Network.Swap.effect`

Project onto the eigenspace of the reported sign.

```lean
def PhyslibQuantumMechanics.Network.Swap.effect (x a : PhyslibQuantumMechanics.Network.Bit) :
  Matrix PhyslibQuantumMechanics.Network.Bit PhyslibQuantumMechanics.Network.Bit ℝ
```

Definition:

```lean
def effect (x a : Bit) : Matrix Bit Bit ℝ :=
  (1 / 2 : ℝ) • (1 + sign a • tilt x)
```

### `PhyslibQuantumMechanics.Network.Swap.effect_symm`

Edge projectors are symmetric.

```lean
theorem PhyslibQuantumMechanics.Network.Swap.effect_symm (x a : PhyslibQuantumMechanics.Network.Bit) :
  (PhyslibQuantumMechanics.Network.Swap.effect x a).transpose =
    PhyslibQuantumMechanics.Network.Swap.effect x a
```

### `PhyslibQuantumMechanics.Network.Swap.effect_sq`

Edge projectors are idempotent.

```lean
theorem PhyslibQuantumMechanics.Network.Swap.effect_sq (x a : PhyslibQuantumMechanics.Network.Bit) :
  PhyslibQuantumMechanics.Network.Swap.effect x a *
      PhyslibQuantumMechanics.Network.Swap.effect x a =
    PhyslibQuantumMechanics.Network.Swap.effect x a
```

### `PhyslibQuantumMechanics.Network.Swap.effect_complete`

Both outcomes together form a complete measurement.

```lean
theorem PhyslibQuantumMechanics.Network.Swap.effect_complete (x : PhyslibQuantumMechanics.Network.Bit) :
  ∑ a, PhyslibQuantumMechanics.Network.Swap.effect x a = 1
```

### `PhyslibQuantumMechanics.Network.Swap.joint`

Product projector on the outer systems.

```lean
def PhyslibQuantumMechanics.Network.Swap.joint (x z a c : PhyslibQuantumMechanics.Network.Bit) :
  Matrix PhyslibQuantumMechanics.Network.Bits PhyslibQuantumMechanics.Network.Bits ℝ
```

Definition:

```lean
def joint (x z a c : Bit) : Matrix Bits Bits ℝ := effect x a ⊗ₖ effect z c
```

### `PhyslibQuantumMechanics.Network.Swap.joint_symm`

The joint projector is symmetric.

```lean
theorem PhyslibQuantumMechanics.Network.Swap.joint_symm (x z a c : PhyslibQuantumMechanics.Network.Bit) :
  (PhyslibQuantumMechanics.Network.Swap.joint x z a c).transpose =
    PhyslibQuantumMechanics.Network.Swap.joint x z a c
```

### `PhyslibQuantumMechanics.Network.Swap.joint_sq`

The joint projector is idempotent.

```lean
theorem PhyslibQuantumMechanics.Network.Swap.joint_sq (x z a c : PhyslibQuantumMechanics.Network.Bit) :
  PhyslibQuantumMechanics.Network.Swap.joint x z a c *
      PhyslibQuantumMechanics.Network.Swap.joint x z a c =
    PhyslibQuantumMechanics.Network.Swap.joint x z a c
```

### `PhyslibQuantumMechanics.Network.Swap.born`

Born probability of the three registered outcomes `a,b,c`.
The conditional vector includes the probability weight of the middle result.

```lean
def PhyslibQuantumMechanics.Network.Swap.born : PhyslibQuantumMechanics.Network.Table
```

Definition:

```lean
def born : Table := fun x z a b c =>
  conditional b ⬝ᵥ (joint x z a c *ᵥ conditional b)
```

### `PhyslibQuantumMechanics.Network.Swap.born_norm`

The Born formula is exactly the squared norm after projection.

```lean
theorem PhyslibQuantumMechanics.Network.Swap.born_norm (x z a : PhyslibQuantumMechanics.Network.Bit)
  (b : PhyslibQuantumMechanics.Network.Bits) (c : PhyslibQuantumMechanics.Network.Bit) :
  PhyslibQuantumMechanics.Network.Swap.born x z a b c =
    ∑ ac,
      (PhyslibQuantumMechanics.Network.Swap.joint x z a c).mulVec
          (PhyslibQuantumMechanics.Network.Swap.conditional b) ac ^
        2
```

### `PhyslibQuantumMechanics.Network.Swap.born_eq`

The full observed distribution of the two independent pairs and the
central Bell measurement coincides with the unit-visibility table.

```lean
theorem PhyslibQuantumMechanics.Network.Swap.born_eq :
  PhyslibQuantumMechanics.Network.Swap.born = PhyslibQuantumMechanics.Network.family 1
```

### `PhyslibQuantumMechanics.Network.Swap.born_law`

The unconditioned experiment returns a valid probability law.

```lean
theorem PhyslibQuantumMechanics.Network.Swap.born_law :
  PhyslibQuantumMechanics.Network.IsLaw PhyslibQuantumMechanics.Network.Swap.born
```

### `PhyslibQuantumMechanics.Network.Swap.born_noSignalling`

The ideal experiment is no-signalling.

```lean
theorem PhyslibQuantumMechanics.Network.Swap.born_noSignalling :
  PhyslibQuantumMechanics.Network.NoSignalling PhyslibQuantumMechanics.Network.Swap.born
```

### `PhyslibQuantumMechanics.Network.Swap.witness_eq`

The nonlinear witness equals √2 in this experiment.

```lean
theorem PhyslibQuantumMechanics.Network.Swap.witness_eq :
  PhyslibQuantumMechanics.Network.witness PhyslibQuantumMechanics.Network.Swap.born = √2
```

### `PhyslibQuantumMechanics.Network.Swap.not_bilocal`

The complete quantum table cannot arise from finite independent local sources.

```lean
theorem PhyslibQuantumMechanics.Network.Swap.not_bilocal :
  ¬PhyslibQuantumMechanics.Network.IsBilocal PhyslibQuantumMechanics.Network.Swap.born
```
