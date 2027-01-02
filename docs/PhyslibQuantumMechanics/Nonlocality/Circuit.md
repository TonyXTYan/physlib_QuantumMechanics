# CHSH on a pair of circuit qubits

Module `PhyslibQuantumMechanics.Nonlocality.Circuit`, source [`PhyslibQuantumMechanics/Nonlocality/Circuit.lean`](../../../PhyslibQuantumMechanics/Nonlocality/Circuit.lean).

Apply Hadamard to the first qubit in |00⟩ and then controlled NOT.
Each wire receives Rz(−φ) followed by Ry(−θ). Record the computational
bit, assigning +1 to zero. The input setting order is Alice then Bob.

* `prepare` identifies the two-qubit vector with the equal Bell pair.
* `probability` gives the full bitstring law for arbitrary polar and
  azimuthal angles. For this Bell state the azimuths add.
* `ideal_eq` identifies every cell at the four CHSH settings with the
  optimal isotropic table. The uniform win rate is cos²(π/8).

A pair of wires on a common processor implements the statistics. Spatial
separation and causal independence require independent justification.

### `PhyslibQuantumMechanics.Circuit.Gate`

One qubit in the computational basis.

```lean
abbrev PhyslibQuantumMechanics.Circuit.Gate : Type
```

Definition:

```lean
abbrev Gate := Matrix (Fin 2) (Fin 2) ℂ
```

### `PhyslibQuantumMechanics.Circuit.zeroPair`

Initialise both qubits to zero.

```lean
def PhyslibQuantumMechanics.Circuit.zeroPair : PhyslibQuantumMechanics.Bell.PairState
```

Definition:

```lean
def zeroPair : Bell.PairState := fun ij => if ij = (0,0) then 1 else 0
```

### `PhyslibQuantumMechanics.Circuit.prepared`

Alice controls the second wire after creating an equal superposition.

```lean
def PhyslibQuantumMechanics.Circuit.prepared : PhyslibQuantumMechanics.Bell.PairState
```

Definition:

```lean
def prepared : Bell.PairState :=
  Qubit.CNOT.val *ᵥ ((Qubit.H.val ⊗ₖ (1 : Gate)) *ᵥ zeroPair)
```

### `PhyslibQuantumMechanics.Circuit.prepare`

The circuit gives the same amplitudes as the momentum pair at phase zero.

```lean
theorem PhyslibQuantumMechanics.Circuit.prepare :
  PhyslibQuantumMechanics.Circuit.prepared = PhyslibQuantumMechanics.Bell.momentumPair 0
```

### `PhyslibQuantumMechanics.Circuit.ry`

Rotation through angle θ about y, with the spinor half-angle.

```lean
def PhyslibQuantumMechanics.Circuit.ry (θ : ℝ) : ↥𝐔[Qubit]
```

Definition:

```lean
def ry (θ : ℝ) : 𝐔[Qubit] :=
  PhyslibAlpha.Qubit.ry (cos (θ / 2)) (sin (θ / 2)) (cos_sq_add_sin_sq _)
```

### `PhyslibQuantumMechanics.Circuit.rz`

Rotation through angle φ about z.

```lean
def PhyslibQuantumMechanics.Circuit.rz (φ : ℝ) : ↥𝐔[Qubit]
```

Definition:

```lean
def rz (φ : ℝ) : 𝐔[Qubit] :=
  ⟨!![ph (-(φ / 2)), 0; 0, ph (φ / 2)], by
    rw [mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, conj_ph, ph_mul_neg, ph_neg_mul]⟩
```

### `PhyslibQuantumMechanics.Circuit.analyser`

Analyser for the axis with polar angle θ and azimuth φ.

```lean
def PhyslibQuantumMechanics.Circuit.analyser (θ φ : ℝ) : PhyslibQuantumMechanics.Circuit.Gate
```

Definition:

```lean
def analyser (θ φ : ℝ) : Gate := ((ry (-θ)) * (rz (-φ))).val
```

### `PhyslibQuantumMechanics.Circuit.index`

Computational basis index of a recorded bit.

```lean
def PhyslibQuantumMechanics.Circuit.index (a : Bool) : Fin 2
```

Definition:

```lean
def index (a : Bool) : Fin 2 := if a then 1 else 0
```

### `PhyslibQuantumMechanics.Circuit.sign`

Recorded signs are +1 for zero and −1 for one.

```lean
def PhyslibQuantumMechanics.Circuit.sign (a : Bool) : ℝ
```

Definition:

```lean
def sign (a : Bool) : ℝ := if a then -1 else 1
```

### `PhyslibQuantumMechanics.Circuit.Effect`

Coefficients of a two-by-two effect. The complex entry represents
the product of the amplitude from zero and the conjugate from one.

```lean
structure PhyslibQuantumMechanics.Circuit.Effect : Type
```

Definition:

```lean
structure Effect where
  /-- Probability on input zero. -/
  d₀ : ℝ
  /-- Probability on input one. -/
  d₁ : ℝ
  /-- Interference coefficient. -/
  cross : ℂ
```

### `PhyslibQuantumMechanics.Circuit.row`

A single output row of a gate or Kraus branch.

```lean
def PhyslibQuantumMechanics.Circuit.row (U : PhyslibQuantumMechanics.Circuit.Gate) (a : Bool) :
  PhyslibQuantumMechanics.Circuit.Effect
```

Definition:

```lean
def row (U : Gate) (a : Bool) : Effect :=
  ⟨Complex.normSq (U (index a) 0), Complex.normSq (U (index a) 1),
    U (index a) 0 * conj (U (index a) 1)⟩
```

### `PhyslibQuantumMechanics.Circuit.pair`

Joint weight on the equal Bell pair.

```lean
def PhyslibQuantumMechanics.Circuit.pair (A B : PhyslibQuantumMechanics.Circuit.Effect) : ℝ
```

Definition:

```lean
def pair (A B : Effect) : ℝ :=
  (A.d₀ * B.d₀ + A.d₁ * B.d₁ + 2 * (A.cross * B.cross).re) / 2
```

### `PhyslibQuantumMechanics.Circuit.born`

Born weights after arbitrary local matrices, including single
branches of non-unitary operations.

```lean
theorem PhyslibQuantumMechanics.Circuit.born (U V : PhyslibQuantumMechanics.Circuit.Gate) (a b : Bool) :
  PhyslibQuantumMechanics.Bell.outProb U V PhyslibQuantumMechanics.Circuit.prepared
      (PhyslibQuantumMechanics.Circuit.index a) (PhyslibQuantumMechanics.Circuit.index b) =
    PhyslibQuantumMechanics.Circuit.pair (PhyslibQuantumMechanics.Circuit.row U a)
      (PhyslibQuantumMechanics.Circuit.row V b)
```

### `PhyslibQuantumMechanics.Circuit.row_analyser`

Coefficients of a basis measurement after both rotation gates.

```lean
theorem PhyslibQuantumMechanics.Circuit.row_analyser (θ φ : ℝ) (a : Bool) :
  PhyslibQuantumMechanics.Circuit.row (PhyslibQuantumMechanics.Circuit.analyser θ φ) a =
    { d₀ := (1 + PhyslibQuantumMechanics.Circuit.sign a * Real.cos θ) / 2,
      d₁ := (1 - PhyslibQuantumMechanics.Circuit.sign a * Real.cos θ) / 2,
      cross :=
        ↑(PhyslibQuantumMechanics.Circuit.sign a * Real.sin θ / 2) *
          PhyslibQuantumMechanics.Bragg.ph φ }
```

### `PhyslibQuantumMechanics.Circuit.probability`

Full bitstring law for arbitrary local axes.

```lean
theorem PhyslibQuantumMechanics.Circuit.probability (θ φ η ψ : ℝ) (a b : Bool) :
  PhyslibQuantumMechanics.Bell.outProb (PhyslibQuantumMechanics.Circuit.analyser θ φ)
      (PhyslibQuantumMechanics.Circuit.analyser η ψ) PhyslibQuantumMechanics.Circuit.prepared
      (PhyslibQuantumMechanics.Circuit.index a) (PhyslibQuantumMechanics.Circuit.index b) =
    (1 +
        PhyslibQuantumMechanics.Circuit.sign a * PhyslibQuantumMechanics.Circuit.sign b *
          (Real.cos θ * Real.cos η + Real.sin θ * Real.sin η * Real.cos (φ + ψ))) /
      4
```

### `PhyslibQuantumMechanics.Circuit.alice`

Alice measures Z then X in setting order.

```lean
def PhyslibQuantumMechanics.Circuit.alice (x : Bool) : ℝ
```

Definition:

```lean
def alice (x : Bool) : ℝ := if x then π / 2 else 0
```

### `PhyslibQuantumMechanics.Circuit.bob`

Bob measures (Z + X)/√2 then (Z − X)/√2.

```lean
def PhyslibQuantumMechanics.Circuit.bob (y : Bool) : ℝ
```

Definition:

```lean
def bob (y : Bool) : ℝ := if y then -(π / 4) else π / 4
```

### `PhyslibQuantumMechanics.Circuit.ideal`

All 16 conditional probabilities generated by the four circuits.

```lean
def PhyslibQuantumMechanics.Circuit.ideal : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def ideal : Fine.Table := fun x y a b =>
  Bell.outProb (analyser (alice x) 0) (analyser (bob y) 0) prepared (index a) (index b)
```

### `PhyslibQuantumMechanics.Circuit.ideal_eq`

The complete ideal output distribution matches the Bragg experiment.

```lean
theorem PhyslibQuantumMechanics.Circuit.ideal_eq :
  PhyslibQuantumMechanics.Circuit.ideal = PhyslibQuantumMechanics.Fine.isotropic (√2 / 2)
```

### `PhyslibQuantumMechanics.Circuit.valid`

The probabilities are nonnegative and each setting pair has total mass one.

```lean
theorem PhyslibQuantumMechanics.Circuit.valid :
  PhyslibQuantumMechanics.Fine.Valid PhyslibQuantumMechanics.Circuit.ideal
```

### `PhyslibQuantumMechanics.Circuit.ideal_score`

The ideal gates attain the positive signed Tsirelson value.

```lean
theorem PhyslibQuantumMechanics.Circuit.ideal_score :
  PhyslibQuantumMechanics.Fine.score PhyslibQuantumMechanics.Circuit.ideal false false = 2 * √2
```

### `PhyslibQuantumMechanics.Circuit.ideal_game`

Exact uniform success probability of the circuit in the CHSH game.

```lean
theorem PhyslibQuantumMechanics.Circuit.ideal_game :
  PhyslibQuantumMechanics.CHSH.Settings.uniform.game PhyslibQuantumMechanics.Circuit.ideal =
    Real.cos (Real.pi / 8) ^ 2
```
