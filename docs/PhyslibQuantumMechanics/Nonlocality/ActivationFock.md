# Two delocalised excitations in four modes

Module `PhyslibQuantumMechanics.Nonlocality.ActivationFock`, source [`PhyslibQuantumMechanics/Nonlocality/ActivationFock.lean`](../../../PhyslibQuantumMechanics/Nonlocality/ActivationFock.lean).

The mode order is A₀,A₁,B₀,B₁. Each pair Aᵢ,Bᵢ receives one excitation,
with the same splitting probability p and respective phases α and β.
These are four orthogonal modes of one species. Occupation numbers,
rather than particle identities, index the local measurements.

* `expansion` computes the amplitudes from two creation operators.
  Moving B₀ past A₁ changes the fermion sign.
* `test` implements a unitary on the local one-particle space and
  preserves every other local occupation. Its two effects commute
  with the number operator. In the boson case a double occupation of
  one mode is never reached and can also be left unchanged.
* `born` relates the effect trace to the probabilities of the recorded
  bits, including both extremal number sectors.

### `PhyslibQuantumMechanics.Activation.Statistics`

The same statistics apply to every occupied mode.

```lean
inductive PhyslibQuantumMechanics.Activation.Statistics : Type
```

Definition:

```lean
inductive Statistics
  | bose | fermi
```

### `PhyslibQuantumMechanics.Activation.Statistics.sign`

Exchange phase in the ordered Fock basis.

```lean
def PhyslibQuantumMechanics.Activation.Statistics.sign :
  PhyslibQuantumMechanics.Activation.Statistics → ℂ
```

Definition:

```lean
def Statistics.sign : Statistics → ℂ
  | .bose => 1
  | .fermi => -1
```

### `PhyslibQuantumMechanics.Activation.Space`

Fock space with just one family of modes used in each experiment.

```lean
abbrev PhyslibQuantumMechanics.Activation.Space : Type
```

Definition:

```lean
abbrev Space := Fock (Fin 4) (Fin 4)
```

### `PhyslibQuantumMechanics.Activation.create`

Add an excitation of the chosen species.

```lean
def PhyslibQuantumMechanics.Activation.create :
  PhyslibQuantumMechanics.Activation.Statistics →
    Fin 4 → Module.End ℂ PhyslibQuantumMechanics.Activation.Space
```

Definition:

```lean
def create : Statistics → Fin 4 → Module.End ℂ Space
  | .bose => Fock.raise
  | .fermi => Fock.fill
```

### `PhyslibQuantumMechanics.Activation.label`

Each listed mode is singly occupied.

```lean
def PhyslibQuantumMechanics.Activation.label (s : PhyslibQuantumMechanics.Activation.Statistics)
  (J : Finset (Fin 4)) : PhyslibQuantumMechanics.ManyParticles.Label (Fin 4) (Fin 4)
```

Definition:

```lean
def label (s : Statistics) (J : Finset (Fin 4)) : Label (Fin 4) (Fin 4) :=
  match s with
  | .bose => (∅, ∑ j ∈ J, Finsupp.single j 1)
  | .fermi => (J, 0)
```

### `PhyslibQuantumMechanics.Activation.vacuum`

Empty input at all four modes.

```lean
def PhyslibQuantumMechanics.Activation.vacuum : PhyslibQuantumMechanics.Activation.Space
```

Definition:

```lean
def vacuum : Space := Fock.ket (∅, 0)
```

### `PhyslibQuantumMechanics.Activation.Side`

In the one-particle block, Alice orders her modes A₀,A₁ and Bob
orders his B₁,B₀. The other cases denote the vacuum and a full pair.

```lean
abbrev PhyslibQuantumMechanics.Activation.Side : Type
```

Definition:

```lean
abbrev Side := Bool ⊕ Fin 2
```

### `PhyslibQuantumMechanics.Activation.count`

Local number in this basis.

```lean
def PhyslibQuantumMechanics.Activation.count : PhyslibQuantumMechanics.Activation.Side → ℕ
```

Definition:

```lean
def count : Side → ℕ
  | .inl b => if b then 2 else 0
  | .inr _ => 1
```

### `PhyslibQuantumMechanics.Activation.modes`

The set of filled modes in an occupation record.

```lean
def PhyslibQuantumMechanics.Activation.modes
  (u : PhyslibQuantumMechanics.Activation.Side × PhyslibQuantumMechanics.Activation.Side) :
  Finset (Fin 4)
```

Definition:

```lean
def modes (u : Side × Side) : Finset (Fin 4) :=
  occupied 0 1 u.1 ∪ occupied 3 2 u.2
```

### `PhyslibQuantumMechanics.Activation.orthonormal`

The local occupation records give orthonormal Fock kets.

```lean
theorem PhyslibQuantumMechanics.Activation.orthonormal (s : PhyslibQuantumMechanics.Activation.Statistics)
  (u v : PhyslibQuantumMechanics.Activation.Side × PhyslibQuantumMechanics.Activation.Side) :
  inner ℂ
      (PhyslibQuantumMechanics.ManyParticles.Fock.ket
        (PhyslibQuantumMechanics.Activation.label s (PhyslibQuantumMechanics.Activation.modes u)))
      (PhyslibQuantumMechanics.ManyParticles.Fock.ket
        (PhyslibQuantumMechanics.Activation.label s (PhyslibQuantumMechanics.Activation.modes v))) =
    if u = v then 1 else 0
```

### `PhyslibQuantumMechanics.Activation.split`

One delocalised creation operator on a pair of modes.

```lean
def PhyslibQuantumMechanics.Activation.split (s : PhyslibQuantumMechanics.Activation.Statistics)
  (p α : ℝ) (i j : Fin 4) : Module.End ℂ PhyslibQuantumMechanics.Activation.Space
```

Definition:

```lean
def split (s : Statistics) (p α : ℝ) (i j : Fin 4) : Module.End ℂ Space :=
  (√p : ℂ) • create s i + ((√(1-p) : ℂ) * ph α) • create s j
```

### `PhyslibQuantumMechanics.Activation.input`

Occupation amplitudes, before applying any local gates.

```lean
def PhyslibQuantumMechanics.Activation.input (s : PhyslibQuantumMechanics.Activation.Statistics)
  (p α β : ℝ) :
  PhyslibQuantumMechanics.Activation.Side × PhyslibQuantumMechanics.Activation.Side → ℂ
```

Definition:

```lean
def input (s : Statistics) (p α β : ℝ) : Side × Side → ℂ
  | (.inl true, .inl false) => (√p : ℂ) * (√p : ℂ)
  | (.inl false, .inl true) => ((√(1-p) : ℂ) * ph α) * ((√(1-p) : ℂ) * ph β)
  | (.inr i, .inr j) => if i = j then
      (if i = 0 then (√p : ℂ) * ((√(1-p) : ℂ) * ph β)
        else ((√(1-p) : ℂ) * ph α) * (√p : ℂ) * s.sign) else 0
  | _ => 0
```

### `PhyslibQuantumMechanics.Activation.expansion`

In both statistics the product of two split excitations has exactly
the four indicated occupation amplitudes, some possibly zero.

```lean
theorem PhyslibQuantumMechanics.Activation.expansion (s : PhyslibQuantumMechanics.Activation.Statistics)
  (p α β : ℝ) :
  (PhyslibQuantumMechanics.Activation.split s p α 0 2)
      ((PhyslibQuantumMechanics.Activation.split s p β 1 3)
        PhyslibQuantumMechanics.Activation.vacuum) =
    ∑ u,
      PhyslibQuantumMechanics.Activation.input s p α β u •
        PhyslibQuantumMechanics.ManyParticles.Fock.ket
          (PhyslibQuantumMechanics.Activation.label s (PhyslibQuantumMechanics.Activation.modes u))
```

### `PhyslibQuantumMechanics.Activation.Vector`

A state on the supported local occupation spaces.

```lean
abbrev PhyslibQuantumMechanics.Activation.Vector : Type
```

Definition:

```lean
abbrev Vector := Side × Side → ℂ
```

### `PhyslibQuantumMechanics.Activation.gate`

One-particle analyser and local phase compensation. Alice uses
`.bose` (the identity correction) and Bob uses the actual statistics.

```lean
def PhyslibQuantumMechanics.Activation.gate (s : PhyslibQuantumMechanics.Activation.Statistics)
  (θ φ : ℝ) :
  Matrix PhyslibQuantumMechanics.Activation.Side PhyslibQuantumMechanics.Activation.Side ℂ
```

Definition:

```lean
def gate (s : Statistics) (θ φ : ℝ) : Matrix Side Side ℂ :=
  fromBlocks 1 0 0 (Circuit.analyser θ φ * diagonal ![1, s.sign])
```

### `PhyslibQuantumMechanics.Activation.unitary`

```lean
theorem PhyslibQuantumMechanics.Activation.unitary (s : PhyslibQuantumMechanics.Activation.Statistics)
  (θ φ : ℝ) :
  (PhyslibQuantumMechanics.Activation.gate s θ φ).conjTranspose *
      PhyslibQuantumMechanics.Activation.gate s θ φ =
    1
```

### `PhyslibQuantumMechanics.Activation.preserves_number`

```lean
theorem PhyslibQuantumMechanics.Activation.preserves_number
  (s : PhyslibQuantumMechanics.Activation.Statistics) (θ φ : ℝ) :
  Commute (PhyslibQuantumMechanics.NumberSSR.number PhyslibQuantumMechanics.Activation.count)
    (PhyslibQuantumMechanics.Activation.gate s θ φ)
```

### `PhyslibQuantumMechanics.Activation.bit`

Local assignment of +1 to both the vacuum and the two-particle record.

```lean
def PhyslibQuantumMechanics.Activation.bit : PhyslibQuantumMechanics.Activation.Side → Bool
```

Definition:

```lean
def bit : Side → Bool
  | .inl _ => false
  | .inr i => decide (i = 1)
```

### `PhyslibQuantumMechanics.Activation.test`

The actual local effects, including the deterministic records.

```lean
def PhyslibQuantumMechanics.Activation.test (s : PhyslibQuantumMechanics.Activation.Statistics)
  (θ φ : Bool → ℝ) : PhyslibQuantumMechanics.NumberSSR.Test PhyslibQuantumMechanics.Activation.count
```

Definition:

```lean
def test (s : Statistics) (θ φ : Bool → ℝ) : NumberSSR.Test count where
  effect x a := (gate s (θ x) (φ x))ᴴ * diagonal (mask a) * gate s (θ x) (φ x)
  positive _ a := (PosSemidef.diagonal
    (show 0 ≤ mask a from fun i => by simp [mask]; split <;> simp)).conjTranspose_mul_mul_same _
  complete x := by
    have h : diagonal (mask true) + diagonal (mask false) = 1 := by
      rw [diagonal_add]
      ext i j
      cases e : bit i <;> simp [diagonal_apply, Matrix.one_apply, mask, e]
    rw [Fintype.sum_bool, ← add_mul, ← mul_add, h, Matrix.mul_one, unitary]
  conserves x a := by
    have h : Commute (NumberSSR.number count) (gate s (θ x) (φ x))ᴴ := by
      apply NumberSSR.commute_iff.mpr
      intro i j hij
      rw [conjTranspose_apply, NumberSSR.commute_iff.mp (preserves_number ..) j i hij.symm,
        star_zero]
    have hd : Commute (NumberSSR.number count) (diagonal (mask a)) :=
      NumberSSR.commute_iff.mpr fun i j hij => diagonal_apply_ne _ (ne_of_apply_ne _ hij)
    exact (h.mul_right hd).mul_right (preserves_number ..)
```

### `PhyslibQuantumMechanics.Activation.output`

Rotation of the full occupation vector before reading out local bits.

```lean
def PhyslibQuantumMechanics.Activation.output (s : PhyslibQuantumMechanics.Activation.Statistics)
  (p α β θ φ η ψ : ℝ) : PhyslibQuantumMechanics.Activation.Vector
```

Definition:

```lean
def output (s : Statistics) (p α β θ φ η ψ : ℝ) : Vector :=
  (gate .bose θ φ ⊗ₖ gate s η ψ) *ᵥ input s p α β
```

### `PhyslibQuantumMechanics.Activation.record`

Probability of a recorded bit pair, with every occupation included.

```lean
def PhyslibQuantumMechanics.Activation.record (v : PhyslibQuantumMechanics.Activation.Vector)
  (a b : Bool) : ℝ
```

Definition:

```lean
def record (v : Vector) (a b : Bool) : ℝ :=
  ∑ u, if bit u.1 = a ∧ bit u.2 = b then Complex.normSq (v u) else 0
```

### `PhyslibQuantumMechanics.Activation.born`

Summing the squared occupation amplitudes gives the Born trace of
the two local, number-conserving tests.

```lean
theorem PhyslibQuantumMechanics.Activation.born (s : PhyslibQuantumMechanics.Activation.Statistics)
  (p α β : ℝ) (θ φ η ψ : Bool → ℝ) (x y a b : Bool) :
  PhyslibQuantumMechanics.NumberSSR.table
      (Matrix.vecMulVec (PhyslibQuantumMechanics.Activation.input s p α β)
        (star (PhyslibQuantumMechanics.Activation.input s p α β)))
      (PhyslibQuantumMechanics.Activation.test PhyslibQuantumMechanics.Activation.Statistics.bose θ
        φ)
      (PhyslibQuantumMechanics.Activation.test s η ψ) x y a b =
    PhyslibQuantumMechanics.Activation.record
      (PhyslibQuantumMechanics.Activation.output s p α β (θ x) (φ x) (η y) (ψ y)) a b
```
