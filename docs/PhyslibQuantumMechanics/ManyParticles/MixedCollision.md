# Bose stimulation and Pauli blocking in a two-body matrix element

Module `PhyslibQuantumMechanics.ManyParticles.MixedCollision`, source [`PhyslibQuantumMechanics/ManyParticles/MixedCollision.lean`](../../../PhyslibQuantumMechanics/ManyParticles/MixedCollision.lean).

The operator `b†_q f†_l f_k b_p` moves a boson from `p` to `q` and a fermion from `k` to `l`.
For a change of mode in each species, the squared norm on an occupation state picks up
`n_p (1 + n_q) f_k (1 - f_l)`, where `f` is the indicator of the occupied fermion modes.
The incoming state may have any norm. Only the mixed mode rules and definite occupations enter.

On the orthonormal basis of `Fock`, the single outgoing ket and the fermionic sign are explicit.
`Fock.normSq_collision_matrix` gives the squared modulus of the matrix element for any complex
coupling. This is a kinematic factor. A transition probability also requires a dynamical model.

### `PhyslibQuantumMechanics.ManyParticles.MixedModes.collision`

The two-body operator taking the incoming modes `p, k` to the outgoing modes `q, l`.

```lean
def PhyslibQuantumMechanics.ManyParticles.MixedModes.collision.{u_1, u_2, u_3} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) (p q : B)
  (k l : F) : Module.End ℂ E
```

Definition:

```lean
def collision (M : MixedModes B F E) (p q : B) (k l : F) : Module.End ℂ E :=
  M.bose.cre q * M.fermi.cre l * M.fermi.ann k * M.bose.ann p
```

### `PhyslibQuantumMechanics.ManyParticles.MixedModes.collisionFactor`

The occupation factor for a change of mode in each species. The last two factors are the
occupation of the incoming fermion mode and the vacancy of the outgoing one.

```lean
def PhyslibQuantumMechanics.ManyParticles.MixedModes.collisionFactor.{u_1, u_2} {B : Type u_1}
  {F : Type u_2} [DecidableEq F] (n : B → ℕ) (s : Finset F) (p q : B) (k l : F) : ℝ
```

Definition:

```lean
def collisionFactor (n : B → ℕ) (s : Finset F) (p q : B) (k l : F) : ℝ :=
  (n p : ℝ) * (1 + n q) * (if k ∈ s then 1 else 0) * (1 - (if l ∈ s then 1 else 0))
```

### `PhyslibQuantumMechanics.ManyParticles.MixedModes.inner_collision`

The reverse collision is the adjoint on the common domain of the mode operators.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.MixedModes.inner_collision.{u_1, u_2, u_3} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) (p q : B)
  (k l : F) (x y : E) : inner ℂ ((M.collision p q k l) x) y = inner ℂ x ((M.collision q p l k) y)
```

### `PhyslibQuantumMechanics.ManyParticles.MixedModes.hasNumbers_collision`

The boson occupation loses one in `p` and gains one in `q`. A zero result also satisfies
the number equations.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.MixedModes.hasNumbers_collision.{u_1, u_2, u_3} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {x : E}
  {n : B → ℕ} (hb : M.bose.HasNumbers x n) (p q : B) (k l : F) :
  M.bose.HasNumbers ((M.collision p q k l) x) (n - Pi.single p 1 + Pi.single q 1)
```

Hypotheses:

- `hb : M.bose.HasNumbers x n`

### `PhyslibQuantumMechanics.ManyParticles.MixedModes.isFilled_collision`

A vacant fermion destination is filled after the incoming mode is emptied.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.MixedModes.isFilled_collision.{u_1, u_2, u_3} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {x : E}
  {s : Finset F} {l : F} (hf : M.fermi.IsFilled x s) (p q : B) (k : F) (hl : l ∉ s) :
  M.fermi.IsFilled ((M.collision p q k l) x) (insert l (s.erase k))
```

Hypotheses:

- `hf : M.fermi.IsFilled x s`
- `hl : l ∉ s`

### `PhyslibQuantumMechanics.ManyParticles.MixedModes.collision_eq_zero`

An empty incoming mode or an occupied, distinct fermion destination forbids the collision.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.MixedModes.collision_eq_zero.{u_1, u_2, u_3} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {x : E}
  {n : B → ℕ} {s : Finset F} {p : B} {k l : F} (hb : M.bose.HasNumbers x n)
  (hf : M.fermi.IsFilled x s) (q : B) (hkl : k ≠ l) (h : n p = 0 ∨ k ∉ s ∨ l ∈ s) :
  (M.collision p q k l) x = 0
```

Hypotheses:

- `hb : M.bose.HasNumbers x n`
- `hf : M.fermi.IsFilled x s`
- `hkl : k ≠ l`
- `h : n p = 0 ∨ k ∉ s ∨ l ∈ s`

### `PhyslibQuantumMechanics.ManyParticles.MixedModes.normSq_collision`

**Bose stimulation and Pauli blocking.** For distinct incoming and outgoing modes of each
species, the squared norm gains the factor `n_p (1 + n_q) f_k (1 - f_l)`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.MixedModes.normSq_collision.{u_1, u_2, u_3} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {x : E}
  {n : B → ℕ} {s : Finset F} {p q : B} {k l : F} (hb : M.bose.HasNumbers x n)
  (hf : M.fermi.IsFilled x s) (hpq : p ≠ q) (hkl : k ≠ l) :
  ‖(M.collision p q k l) x‖ ^ 2 =
    PhyslibQuantumMechanics.ManyParticles.MixedModes.collisionFactor n s p q k l * ‖x‖ ^ 2
```

Hypotheses:

- `hb : M.bose.HasNumbers x n`
- `hf : M.fermi.IsFilled x s`
- `hpq : p ≠ q`
- `hkl : k ≠ l`

### `PhyslibQuantumMechanics.ManyParticles.MixedModes.normSq_smul_collision`

A complex coupling multiplies the squared norm by its squared modulus.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.MixedModes.normSq_smul_collision.{u_1, u_2, u_3}
  {B : Type u_1} {F : Type u_2} {E : Type u_3} [DecidableEq B] [DecidableEq F]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {x : E} {n : B → ℕ} {s : Finset F}
  {p q : B} {k l : F} (hb : M.bose.HasNumbers x n) (hf : M.fermi.IsFilled x s) (hpq : p ≠ q)
  (hkl : k ≠ l) (g : ℂ) :
  ‖g • (M.collision p q k l) x‖ ^ 2 =
    ‖g‖ ^ 2 * PhyslibQuantumMechanics.ManyParticles.MixedModes.collisionFactor n s p q k l * ‖x‖ ^ 2
```

Hypotheses:

- `hb : M.bose.HasNumbers x n`
- `hf : M.fermi.IsFilled x s`
- `hpq : p ≠ q`
- `hkl : k ≠ l`

### `PhyslibQuantumMechanics.ManyParticles.MixedModes.collision_ne_zero_iff`

For a nonzero incoming occupation state and changes in both species, these are all the
selection rules for a nonzero outgoing state.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.MixedModes.collision_ne_zero_iff.{u_1, u_2, u_3}
  {B : Type u_1} {F : Type u_2} {E : Type u_3} [DecidableEq B] [DecidableEq F]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {x : E} {n : B → ℕ} {s : Finset F}
  {p q : B} {k l : F} (hb : M.bose.HasNumbers x n) (hf : M.fermi.IsFilled x s) (hx : x ≠ 0)
  (hpq : p ≠ q) (hkl : k ≠ l) : (M.collision p q k l) x ≠ 0 ↔ n p ≠ 0 ∧ k ∈ s ∧ l ∉ s
```

Hypotheses:

- `hb : M.bose.HasNumbers x n`
- `hf : M.fermi.IsFilled x s`
- `hx : x ≠ 0`
- `hpq : p ≠ q`
- `hkl : k ≠ l`

### `PhyslibQuantumMechanics.ManyParticles.MixedModes.inner_self_collision`

Changing the boson mode makes the outgoing state orthogonal to the incoming state.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.MixedModes.inner_self_collision.{u_1, u_2, u_3} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {x : E}
  {n : B → ℕ} {p q : B} (hb : M.bose.HasNumbers x n) (hpq : p ≠ q) (k l : F) :
  inner ℂ x ((M.collision p q k l) x) = 0
```

Hypotheses:

- `hb : M.bose.HasNumbers x n`
- `hpq : p ≠ q`

### `PhyslibQuantumMechanics.ManyParticles.MixedModes.inner_collision_collision_of_ne`

Two distinct outgoing mode pairs from fixed incoming modes give orthogonal states.
Both fermion destinations are assumed initially vacant.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.MixedModes.inner_collision_collision_of_ne.{u_1, u_2, u_3}
  {B : Type u_1} {F : Type u_2} {E : Type u_3} [DecidableEq B] [DecidableEq F]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {x : E} {n : B → ℕ} {s : Finset F}
  {q : B} {l : F} (hb : M.bose.HasNumbers x n) (hf : M.fermi.IsFilled x s) (p : B) (k : F) {q' : B}
  {l' : F} (hl : l ∉ s) (hl' : l' ∉ s) (hne : q ≠ q' ∨ l ≠ l') :
  inner ℂ ((M.collision p q k l) x) ((M.collision p q' k l') x) = 0
```

Hypotheses:

- `hb : M.bose.HasNumbers x n`
- `hf : M.fermi.IsFilled x s`
- `hl : l ∉ s`
- `hl' : l' ∉ s`
- `hne : q ≠ q' ∨ l ≠ l'`

### `PhyslibQuantumMechanics.ManyParticles.Fock.collisionLabel`

The outgoing occupation label for an allowed change of modes.

```lean
def PhyslibQuantumMechanics.ManyParticles.Fock.collisionLabel.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [LinearOrder F] (i : PhyslibQuantumMechanics.ManyParticles.Label B F) (p q : B) (k l : F) :
  PhyslibQuantumMechanics.ManyParticles.Label B F
```

Definition:

```lean
noncomputable def collisionLabel (i : Label B F) (p q : B) (k l : F) : Label B F :=
  (insert l (i.1.erase k), i.2 - Finsupp.single p 1 + Finsupp.single q 1)
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.collisionAmplitude`

The coefficient of the outgoing ket when both species change mode. The sign of the
fermion creation operator is evaluated after removing the incoming fermion.

```lean
def PhyslibQuantumMechanics.ManyParticles.Fock.collisionAmplitude.{u_1, u_2} {B : Type u_1}
  {F : Type u_2} [LinearOrder F] (i : PhyslibQuantumMechanics.ManyParticles.Label B F) (p q : B)
  (k l : F) : ℂ
```

Definition:

```lean
noncomputable def collisionAmplitude (i : Label B F) (p q : B) (k l : F) : ℂ :=
  if k ∈ i.1 ∧ l ∉ i.1 then
    ((√(i.2 p) : ℝ) : ℂ) * sgn k i.1 * sgn l (i.1.erase k) * ((√(i.2 q + 1) : ℝ) : ℂ)
  else 0
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.collision_ket`

The collision acts on a Fock ket as a single signed transition, including zero amplitude
for blocked modes.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.collision_ket.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [LinearOrder F] {p q : B} {k l : F}
  (i : PhyslibQuantumMechanics.ManyParticles.Label B F) (hpq : p ≠ q) (hkl : k ≠ l) :
  (PhyslibQuantumMechanics.ManyParticles.Fock.modes.collision p q k l)
      (PhyslibQuantumMechanics.ManyParticles.Fock.ket i) =
    PhyslibQuantumMechanics.ManyParticles.Fock.collisionAmplitude i p q k l •
      PhyslibQuantumMechanics.ManyParticles.Fock.ket
        (PhyslibQuantumMechanics.ManyParticles.Fock.collisionLabel i p q k l)
```

Hypotheses:

- `hpq : p ≠ q`
- `hkl : k ≠ l`

### `PhyslibQuantumMechanics.ManyParticles.Fock.normSq_collision_matrix`

For any coupling, the squared matrix element between the incoming and outgoing Fock
kets is `|g|² n_p (1 + n_q) f_k (1 - f_l)`. Both species must change mode.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.normSq_collision_matrix.{u_1, u_2} {B : Type u_1}
  {F : Type u_2} [DecidableEq B] [LinearOrder F] {p q : B} {k l : F}
  (i : PhyslibQuantumMechanics.ManyParticles.Label B F) (hpq : p ≠ q) (hkl : k ≠ l) (g : ℂ) :
  ‖inner ℂ
          (PhyslibQuantumMechanics.ManyParticles.Fock.ket
            (PhyslibQuantumMechanics.ManyParticles.Fock.collisionLabel i p q k l))
          (g •
            (PhyslibQuantumMechanics.ManyParticles.Fock.modes.collision p q k l)
              (PhyslibQuantumMechanics.ManyParticles.Fock.ket i))‖ ^
      2 =
    ‖g‖ ^ 2 * PhyslibQuantumMechanics.ManyParticles.MixedModes.collisionFactor (⇑i.2) i.1 p q k l
```

Hypotheses:

- `hpq : p ≠ q`
- `hkl : k ≠ l`
