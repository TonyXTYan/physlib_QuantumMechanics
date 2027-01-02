# Fields with infinitely many modes

Module `PhyslibQuantumMechanics.QuantumFields.SmearedFields`, source [`PhyslibQuantumMechanics/QuantumFields/SmearedFields.lean`](../../../PhyslibQuantumMechanics/QuantumFields/SmearedFields.lean).

## Overview

A particle in space has infinitely many modes. A field with a weight `f`, any vector of the space of
one-particle states, is then an infinite sum over them. This file shows that the sum converges and
that the fields follow the usual rules for every `f` and `g`, without a cut-off.

Fermion fields are bounded operators on the completed Fock space. Boson fields aren't, so their
domain has to be stated. It is the space `E` of the states that fill finitely many modes, such as
the finite combinations of number states. Removing a boson stays in `E`. Adding one leads into the
completion, and the rule is stated between any two states of `E`.

## Key results

* `ModeRules` : the rules for the modes, for bosons (`η = 1`) and fermions (`η = -1`) at once.
* `ModeRules.hasSum_create` : the sum that adds a particle in the state `f` converges.
* `ModeRules.inner_create` : adding and removing a particle are adjoint to each other.
* `ModeRules.inner_create_create` : `⟨a†(f)v | a†(g)w⟩ = ⟨f|g⟩⟨v|w⟩ + η ⟨a(g)v | a(f)w⟩`.
* `FermionField.anticommutator` : **`χ(f)χ†(g) + χ†(g)χ(f) = ⟨f|g⟩` on the whole space.**
* `bosonRules`, `fermionRules`, `finite_fock` : the modes of the Fock space satisfy the hypotheses.

## Hypotheses

The modes are a Hilbert basis of the space of one-particle states, for instance of the
square-integrable functions on space. Every state of `E` fills finitely many modes. The boson rule
is the commutator between states of `E`, not an equation between operators on a larger domain.

### `PhyslibQuantumMechanics.QuantumFields.ModeRules`

The rules for the operators of the modes, with `η = 1` for bosons and `η = -1` for fermions.
Every state fills finitely many modes, out of infinitely many.

```lean
structure PhyslibQuantumMechanics.QuantumFields.ModeRules.{u_1, u_2} {B : Type u_1} {E : Type u_2}
  [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E] (η : ℝ)
  (ann cre : B → Module.End ℂ E) : Prop
```

Definition:

```lean
structure ModeRules (η : ℝ) (ann cre : B → Module.End ℂ E) : Prop where
  /-- `cre n` is the adjoint of `ann n` -/
  inner_cre : ∀ n x y, ⟪cre n x, y⟫_ℂ = ⟪x, ann n y⟫_ℂ
  /-- `a_n a†_k = δ_nk + η a†_k a_n` -/
  ann_cre : ∀ n k x, ann n (cre k x) = (if n = k then x else 0) + (η : ℂ) • cre k (ann n x)
  /-- finitely many modes are filled -/
  finite : ∀ x, {n | ann n x ≠ 0}.Finite
```

### `PhyslibQuantumMechanics.QuantumFields.ModeRules.filled`

The modes that a state fills.

```lean
def PhyslibQuantumMechanics.QuantumFields.ModeRules.filled.{u_1, u_2} {B : Type u_1} {E : Type u_2}
  [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E] {η : ℝ}
  {ann cre : B → Module.End ℂ E} (R : PhyslibQuantumMechanics.QuantumFields.ModeRules η ann cre)
  (v : E) : Finset B
```

Definition:

```lean
def filled (v : E) : Finset B := (R.finite v).toFinset
```

### `PhyslibQuantumMechanics.QuantumFields.ModeRules.ann_eq_zero`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.ModeRules.ann_eq_zero.{u_1, u_2} {B : Type u_1} {E : Type u_2}
  [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E] {η : ℝ}
  {ann cre : B → Module.End ℂ E} (R : PhyslibQuantumMechanics.QuantumFields.ModeRules η ann cre)
  {v : E} {n : B} (h : n ∉ R.filled v) : (ann n) v = 0
```

Hypotheses:

- `R : PhyslibQuantumMechanics.QuantumFields.ModeRules η ann cre`
- `h : n ∉ R.filled v`

### `PhyslibQuantumMechanics.QuantumFields.ModeRules.annihilate`

The field operator that removes a particle in the state `f`.

```lean
def PhyslibQuantumMechanics.QuantumFields.ModeRules.annihilate.{u_1, u_2, u_3} {B : Type u_1}
  {E : Type u_2} {H : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {η : ℝ} {ann cre : B → Module.End ℂ E}
  (R : PhyslibQuantumMechanics.QuantumFields.ModeRules η ann cre) (b : HilbertBasis B ℂ H) (f : H)
  (v : E) : E
```

Definition:

```lean
def annihilate (f : H) (v : E) : E := ∑ n ∈ R.filled v, ⟪f, b n⟫_ℂ • ann n v
```

### `PhyslibQuantumMechanics.QuantumFields.ModeRules.create`

The field operator that adds a particle in the state `f`. It leads out of the space of finite
combinations, into its completion.

```lean
def PhyslibQuantumMechanics.QuantumFields.ModeRules.create.{u_1, u_2, u_3} {B : Type u_1} {E : Type u_2}
  {H : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {η : ℝ} {ann cre : B → Module.End ℂ E}
  (b : HilbertBasis B ℂ H) :
  PhyslibQuantumMechanics.QuantumFields.ModeRules η ann cre →
    (f : H) → (v : E) → UniformSpace.Completion E
```

Definition:

```lean
def create (_ : ModeRules η ann cre) (f : H) (v : E) : Completion E :=
  ∑' n, ⟪b n, f⟫_ℂ • (cre n v : Completion E)
```

### `PhyslibQuantumMechanics.QuantumFields.ModeRules.annihilate_eq`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.ModeRules.annihilate_eq.{u_1, u_2, u_3} {B : Type u_1}
  {E : Type u_2} {H : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {η : ℝ} {ann cre : B → Module.End ℂ E}
  (R : PhyslibQuantumMechanics.QuantumFields.ModeRules η ann cre) (b : HilbertBasis B ℂ H) (f : H)
  {v : E} {s : Finset B} (hs : R.filled v ⊆ s) :
  R.annihilate b f v = ∑ n ∈ s, inner ℂ f (b n) • (ann n) v
```

Hypotheses:

- `R : PhyslibQuantumMechanics.QuantumFields.ModeRules η ann cre`
- `hs : R.filled v ⊆ s`

### `PhyslibQuantumMechanics.QuantumFields.ModeRules.inner_cre_cre`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.ModeRules.inner_cre_cre.{u_1, u_2} {B : Type u_1}
  {E : Type u_2} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E] {η : ℝ}
  {ann cre : B → Module.End ℂ E} (R : PhyslibQuantumMechanics.QuantumFields.ModeRules η ann cre)
  (n k : B) (v w : E) :
  inner ℂ ((cre n) v) ((cre k) w) =
    (if n = k then inner ℂ v w else 0) + ↑η * inner ℂ ((ann k) v) ((ann n) w)
```

Hypotheses:

- `R : PhyslibQuantumMechanics.QuantumFields.ModeRules η ann cre`

### `PhyslibQuantumMechanics.QuantumFields.ModeRules.norm_sum_sq_le`

A bound for finite sums, the same for all of them.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.ModeRules.norm_sum_sq_le.{u_1, u_2} {B : Type u_1}
  {E : Type u_2} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E] {η : ℝ}
  {ann cre : B → Module.End ℂ E} (R : PhyslibQuantumMechanics.QuantumFields.ModeRules η ann cre)
  (hη : |η| ≤ 1) (c : B → ℂ) (v : E) (t : Finset B) :
  ‖∑ n ∈ t, c n • (cre n) v‖ ^ 2 ≤
    (∑ n ∈ t, ‖c n‖ ^ 2) * (‖v‖ ^ 2 + ∑ n ∈ R.filled v, ‖(ann n) v‖ ^ 2)
```

Hypotheses:

- `R : PhyslibQuantumMechanics.QuantumFields.ModeRules η ann cre`
- `hη : |η| ≤ 1`

### `PhyslibQuantumMechanics.QuantumFields.ModeRules.summable_sq`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.ModeRules.summable_sq.{u_1, u_3} {B : Type u_1} {H : Type u_3}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (b : HilbertBasis B ℂ H) (f : H) :
  Summable fun n => ‖inner ℂ (b n) f‖ ^ 2
```

### `PhyslibQuantumMechanics.QuantumFields.ModeRules.hasSum_create`

The sum over all modes converges.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.ModeRules.hasSum_create.{u_1, u_2, u_3} {B : Type u_1}
  {E : Type u_2} {H : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {η : ℝ} {ann cre : B → Module.End ℂ E}
  (R : PhyslibQuantumMechanics.QuantumFields.ModeRules η ann cre) (b : HilbertBasis B ℂ H)
  (hη : |η| ≤ 1) (f : H) (v : E) :
  HasSum (fun n => inner ℂ (b n) f • ↑((cre n) v))
    (PhyslibQuantumMechanics.QuantumFields.ModeRules.create b R f v)
```

Hypotheses:

- `R : PhyslibQuantumMechanics.QuantumFields.ModeRules η ann cre`
- `hη : |η| ≤ 1`

### `PhyslibQuantumMechanics.QuantumFields.ModeRules.inner_create`

**The two operators are adjoint.**

```lean
theorem PhyslibQuantumMechanics.QuantumFields.ModeRules.inner_create.{u_1, u_2, u_3} {B : Type u_1}
  {E : Type u_2} {H : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {η : ℝ} {ann cre : B → Module.End ℂ E}
  (R : PhyslibQuantumMechanics.QuantumFields.ModeRules η ann cre) (b : HilbertBasis B ℂ H)
  (hη : |η| ≤ 1) (f : H) (v w : E) :
  inner ℂ (PhyslibQuantumMechanics.QuantumFields.ModeRules.create b R f v) ↑w =
    inner ℂ v (R.annihilate b f w)
```

Hypotheses:

- `R : PhyslibQuantumMechanics.QuantumFields.ModeRules η ann cre`
- `hη : |η| ≤ 1`

### `PhyslibQuantumMechanics.QuantumFields.ModeRules.inner_create_create`

**The rule for two smeared fields**, between any two finite combinations of states.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.ModeRules.inner_create_create.{u_1, u_2, u_3} {B : Type u_1}
  {E : Type u_2} {H : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {η : ℝ} {ann cre : B → Module.End ℂ E}
  (R : PhyslibQuantumMechanics.QuantumFields.ModeRules η ann cre) (b : HilbertBasis B ℂ H)
  (hη : |η| ≤ 1) (f g : H) (v w : E) :
  inner ℂ (PhyslibQuantumMechanics.QuantumFields.ModeRules.create b R f v)
      (PhyslibQuantumMechanics.QuantumFields.ModeRules.create b R g w) =
    inner ℂ f g * inner ℂ v w + ↑η * inner ℂ (R.annihilate b g v) (R.annihilate b f w)
```

Hypotheses:

- `R : PhyslibQuantumMechanics.QuantumFields.ModeRules η ann cre`
- `hη : |η| ≤ 1`

### `PhyslibQuantumMechanics.QuantumFields.ModeRules.createMap`

`create f` is linear.

```lean
def PhyslibQuantumMechanics.QuantumFields.ModeRules.createMap.{u_1, u_2, u_3} {B : Type u_1}
  {E : Type u_2} {H : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {η : ℝ} {ann cre : B → Module.End ℂ E}
  (R : PhyslibQuantumMechanics.QuantumFields.ModeRules η ann cre) (b : HilbertBasis B ℂ H)
  (hη : |η| ≤ 1) (f : H) : E →ₗ[ℂ] UniformSpace.Completion E
```

Definition:

```lean
def createMap (hη : |η| ≤ 1) (f : H) : E →ₗ[ℂ] Completion E where
  toFun := R.create b f
  map_add' v w := by
    refine (R.hasSum_create b hη f (v + w)).unique ?_
    have := (R.hasSum_create b hη f v).add (R.hasSum_create b hη f w)
    simpa only [map_add, Completion.coe_add, smul_add] using this
  map_smul' c v := by
    rw [RingHom.id_apply]
    refine (R.hasSum_create b hη f (c • v)).unique ?_
    have := (R.hasSum_create b hη f v).const_smul c
    simpa only [map_smul, Completion.coe_smul, smul_comm c] using this
```

### Bosons

### `PhyslibQuantumMechanics.QuantumFields.bosonRules`

Boson modes give the rules with `η = 1`.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.bosonRules.{u_1, u_2} {B : Type u_1} {E : Type u_2}
  [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E)
  (h : ∀ (x : E), {n | (M.ann n) x ≠ 0}.Finite) :
  PhyslibQuantumMechanics.QuantumFields.ModeRules 1 M.ann M.cre
```

Hypotheses:

- `h : ∀ (x : E), {n | (M.ann n) x ≠ 0}.Finite`

### `PhyslibQuantumMechanics.QuantumFields.fermionRules`

Fermion modes give the rules with `η = -1`.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.fermionRules.{u_1, u_2} {B : Type u_1} {E : Type u_2}
  [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes B E)
  (h : ∀ (x : E), {n | (M.ann n) x ≠ 0}.Finite) :
  PhyslibQuantumMechanics.QuantumFields.ModeRules (-1) M.ann M.cre
```

Hypotheses:

- `h : ∀ (x : E), {n | (M.ann n) x ≠ 0}.Finite`

### `PhyslibQuantumMechanics.QuantumFields.finite_fock`

On the Fock space of finite combinations every state fills finitely many modes.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.finite_fock.{u_4, u_5} {B : Type u_4} {F : Type u_5}
  [DecidableEq B] [LinearOrder F] (x : PhyslibQuantumMechanics.ManyParticles.Fock B F) :
  {n | (PhyslibQuantumMechanics.ManyParticles.Fock.modes.bose.ann n) x ≠ 0}.Finite ∧
    {n | (PhyslibQuantumMechanics.ManyParticles.Fock.modes.fermi.ann n) x ≠ 0}.Finite
```

### Fermions: bounded operators on the completed space

### `PhyslibQuantumMechanics.QuantumFields.FermionField.norm_create_le`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.FermionField.norm_create_le.{u_1, u_2, u_3} {B : Type u_1}
  {E : Type u_2} {H : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes B E)
  (h : ∀ (x : E), {n | (M.ann n) x ≠ 0}.Finite) (b : HilbertBasis B ℂ H) (f : H) (v : E) :
  ‖PhyslibQuantumMechanics.QuantumFields.ModeRules.create b ⋯ f v‖ ≤ ‖f‖ * ‖v‖
```

Hypotheses:

- `h : ∀ (x : E), {n | (M.ann n) x ≠ 0}.Finite`

### `PhyslibQuantumMechanics.QuantumFields.FermionField.cre`

The operator `χ†(f)` on the completed Fock space.

```lean
def PhyslibQuantumMechanics.QuantumFields.FermionField.cre.{u_1, u_2, u_3} {B : Type u_1} {E : Type u_2}
  {H : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes B E)
  (h : ∀ (x : E), {n | (M.ann n) x ≠ 0}.Finite) (b : HilbertBasis B ℂ H) (f : H) :
  UniformSpace.Completion E →L[ℂ] UniformSpace.Completion E
```

Definition:

```lean
def cre (f : H) : Completion E →L[ℂ] Completion E :=
  (((fermionRules M h).createMap b (by norm_num) f).mkContinuous ‖f‖
    (norm_create_le M h b f)).extend
      (Completion.toComplₗᵢ (𝕜 := ℂ) (E := E)).toContinuousLinearMap
```

### `PhyslibQuantumMechanics.QuantumFields.FermionField.cre_coe`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.FermionField.cre_coe.{u_1, u_2, u_3} {B : Type u_1}
  {E : Type u_2} {H : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes B E)
  (h : ∀ (x : E), {n | (M.ann n) x ≠ 0}.Finite) (b : HilbertBasis B ℂ H) (f : H) (v : E) :
  (PhyslibQuantumMechanics.QuantumFields.FermionField.cre M h b f) ↑v =
    PhyslibQuantumMechanics.QuantumFields.ModeRules.create b ⋯ f v
```

Hypotheses:

- `h : ∀ (x : E), {n | (M.ann n) x ≠ 0}.Finite`

### `PhyslibQuantumMechanics.QuantumFields.FermionField.ann`

The operator `χ(f)`, its adjoint.

```lean
def PhyslibQuantumMechanics.QuantumFields.FermionField.ann.{u_1, u_2, u_3} {B : Type u_1} {E : Type u_2}
  {H : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes B E)
  (h : ∀ (x : E), {n | (M.ann n) x ≠ 0}.Finite) (b : HilbertBasis B ℂ H) (f : H) :
  UniformSpace.Completion E →L[ℂ] UniformSpace.Completion E
```

Definition:

```lean
def ann (f : H) : Completion E →L[ℂ] Completion E := ContinuousLinearMap.adjoint (cre M h b f)
```

### `PhyslibQuantumMechanics.QuantumFields.FermionField.ann_coe`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.FermionField.ann_coe.{u_1, u_2, u_3} {B : Type u_1}
  {E : Type u_2} {H : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes B E)
  (h : ∀ (x : E), {n | (M.ann n) x ≠ 0}.Finite) (b : HilbertBasis B ℂ H) (f : H) (v : E) :
  (PhyslibQuantumMechanics.QuantumFields.FermionField.ann M h b f) ↑v = ↑(⋯.annihilate b f v)
```

Hypotheses:

- `h : ∀ (x : E), {n | (M.ann n) x ≠ 0}.Finite`

### `PhyslibQuantumMechanics.QuantumFields.FermionField.anticommutator`

**`χ(f) χ†(g) + χ†(g) χ(f) = ⟨f|g⟩`** as bounded operators on the completed Fock space, for all
`f` and `g` in the one-particle space.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.FermionField.anticommutator.{u_1, u_2, u_3} {B : Type u_1}
  {E : Type u_2} {H : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes B E)
  (h : ∀ (x : E), {n | (M.ann n) x ≠ 0}.Finite) (b : HilbertBasis B ℂ H) (f g : H) :
  PhyslibQuantumMechanics.QuantumFields.FermionField.ann M h b f *
        PhyslibQuantumMechanics.QuantumFields.FermionField.cre M h b g +
      PhyslibQuantumMechanics.QuantumFields.FermionField.cre M h b g *
        PhyslibQuantumMechanics.QuantumFields.FermionField.ann M h b f =
    inner ℂ f g • 1
```

Hypotheses:

- `h : ∀ (x : E), {n | (M.ann n) x ≠ 0}.Finite`
