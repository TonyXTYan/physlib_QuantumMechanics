# One boson and one fermion in a field theory

Module `PhyslibQuantumMechanics.QuantumFields.TwoBodySector`, source [`PhyslibQuantumMechanics/QuantumFields/TwoBodySector.lean`](../../../PhyslibQuantumMechanics/QuantumFields/TwoBodySector.lean).

## Overview

A field theory of a boson species and a fermion species has the Hamiltonian

  `H = ∑ S_pq b†_p b_q + ∑ T_kl c†_k c_l + ∑ V_(p,k)(q,l) b†_p c†_k c_l b_q`,

with the two fields written in modes. It acts on states with any number of particles. Here it acts
on a state with one particle of each kind, `∑ φ(p,k) b†_p c†_k |0⟩`. The result is that the field
theory gives back ordinary two-body quantum mechanics, with nothing added and nothing left out.

## Key results

* `hamiltonian_pairState` : `H` on the state of `φ` is the state of `h φ`, where `h = S + T + V` is
  the two-body matrix `twoBody`.
* `inner_pairState` : the map from two-body wave functions to states keeps inner products, so
  probabilities are the same.
* `hamiltonian_vacuum` : the vacuum stays empty. No pair is ever created from it.
* `hasDerivAt_pairState` : a solution of the two-body Schrödinger equation gives a solution of the
  field equation.

## Hypotheses

There are finitely many modes. The matrices are inputs and may be dense and complex. The vacuum is
any state that every annihilation operator sends to zero; `isVacuum_ket` shows that the Fock space
has one. A non-relativistic Hamiltonian is assumed: every term has as many annihilation as creation
operators of each species.

### `PhyslibQuantumMechanics.QuantumFields.IsVacuum`

The vacuum: no annihilation operator finds a particle in it.

```lean
structure PhyslibQuantumMechanics.QuantumFields.IsVacuum.{u_1, u_2, u_3} {B : Type u_1} {F : Type u_2}
  {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) (Ω : E) : Prop
```

Definition:

```lean
structure IsVacuum (M : MixedModes B F E) (Ω : E) : Prop where
  /-- no boson in any mode -/
  bose : ∀ p, M.bose.ann p Ω = 0
  /-- no fermion in any mode -/
  fermi : ∀ k, M.fermi.ann k Ω = 0
  /-- it is normalised -/
  norm : ‖Ω‖ = 1
```

### `PhyslibQuantumMechanics.QuantumFields.bose_ann_fermi_cre`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.bose_ann_fermi_cre.{u_1, u_2, u_3} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) (p : B)
  (k : F) (x : E) : (M.bose.ann p) ((M.fermi.cre k) x) = (M.fermi.cre k) ((M.bose.ann p) x)
```

### `PhyslibQuantumMechanics.QuantumFields.bose_cre_fermi_ann`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.bose_cre_fermi_ann.{u_1, u_2, u_3} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) (p : B)
  (k : F) (x : E) : (M.bose.cre p) ((M.fermi.ann k) x) = (M.fermi.ann k) ((M.bose.cre p) x)
```

### `PhyslibQuantumMechanics.QuantumFields.pairState`

The state `∑ φ(p,k) b†_p c†_k |0⟩` with one boson and one fermion.

```lean
def PhyslibQuantumMechanics.QuantumFields.pairState.{u_1, u_2, u_3} {B : Type u_1} {F : Type u_2}
  {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) [Fintype B] [Fintype F] (Ω : E)
  (φ : B × F → ℂ) : E
```

Definition:

```lean
def pairState (Ω : E) (φ : B × F → ℂ) : E :=
  ∑ a : B × F, φ a • M.bose.cre a.1 (M.fermi.cre a.2 Ω)
```

### `PhyslibQuantumMechanics.QuantumFields.hamiltonian`

One-body motion of both species and the collision of a boson with a fermion.

```lean
def PhyslibQuantumMechanics.QuantumFields.hamiltonian.{u_1, u_2, u_3} {B : Type u_1} {F : Type u_2}
  {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) [Fintype B] [Fintype F]
  (S : Matrix B B ℂ) (T : Matrix F F ℂ) (V : Matrix (B × F) (B × F) ℂ) : Module.End ℂ E
```

Definition:

```lean
def hamiltonian (S : Matrix B B ℂ) (T : Matrix F F ℂ) (V : Matrix (B × F) (B × F) ℂ) :
    Module.End ℂ E :=
  (∑ p, ∑ q, S p q • (M.bose.cre p * M.bose.ann q)) +
  (∑ k, ∑ l, T k l • (M.fermi.cre k * M.fermi.ann l)) +
  ∑ a : B × F, ∑ b : B × F,
    V a b • (M.bose.cre a.1 * M.fermi.cre a.2 * M.fermi.ann b.2 * M.bose.ann b.1)
```

### `PhyslibQuantumMechanics.QuantumFields.twoBody`

The Hamiltonian of two distinguishable particles, `S ⊗ 1 + 1 ⊗ T + V`.

```lean
def PhyslibQuantumMechanics.QuantumFields.twoBody.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [DecidableEq F] (S : Matrix B B ℂ) (T : Matrix F F ℂ)
  (V : Matrix (B × F) (B × F) ℂ) : Matrix (B × F) (B × F) ℂ
```

Definition:

```lean
def twoBody (S : Matrix B B ℂ) (T : Matrix F F ℂ) (V : Matrix (B × F) (B × F) ℂ) :
    Matrix (B × F) (B × F) ℂ :=
  Matrix.of (fun a b => (if a.2 = b.2 then S a.1 b.1 else 0) +
    (if a.1 = b.1 then T a.2 b.2 else 0)) + V
```

### `PhyslibQuantumMechanics.QuantumFields.hamiltonian_vacuum`

**The vacuum is stable**: nothing is created out of it.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.hamiltonian_vacuum.{u_1, u_2, u_3} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E} {Ω : E}
  [Fintype B] [Fintype F] (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω)
  (S : Matrix B B ℂ) (T : Matrix F F ℂ) (V : Matrix (B × F) (B × F) ℂ) :
  (PhyslibQuantumMechanics.QuantumFields.hamiltonian M S T V) Ω = 0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`

### `PhyslibQuantumMechanics.QuantumFields.bose_ann_pair`

Taking the boson out of a state with one particle of each kind.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.bose_ann_pair.{u_1, u_2, u_3} {B : Type u_1} {F : Type u_2}
  {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E} {Ω : E}
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω) (q p : B) (k : F) :
  (M.bose.ann q) ((M.bose.cre p) ((M.fermi.cre k) Ω)) = if q = p then (M.fermi.cre k) Ω else 0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`

### `PhyslibQuantumMechanics.QuantumFields.fermi_ann_pair`

Taking the fermion out of a state with one particle of each kind.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.fermi_ann_pair.{u_1, u_2, u_3} {B : Type u_1} {F : Type u_2}
  {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E} {Ω : E}
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω) (l : F) (p : B) (k : F) :
  (M.fermi.ann l) ((M.bose.cre p) ((M.fermi.cre k) Ω)) = if l = k then (M.bose.cre p) Ω else 0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`

### `PhyslibQuantumMechanics.QuantumFields.ann_ann_pair`

Taking out both.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.ann_ann_pair.{u_1, u_2, u_3} {B : Type u_1} {F : Type u_2}
  {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E} {Ω : E}
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω) (b a : B × F) :
  (M.fermi.ann b.2) ((M.bose.ann b.1) ((M.bose.cre a.1) ((M.fermi.cre a.2) Ω))) =
    if b = a then Ω else 0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`

### `PhyslibQuantumMechanics.QuantumFields.hamiltonian_pairState`

**The field theory gives back two-body quantum mechanics.** On a state with one boson and one
fermion the Hamiltonian of the fields acts as the two-body Hamiltonian on the wave function.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.hamiltonian_pairState.{u_1, u_2, u_3} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E} {Ω : E}
  [Fintype B] [Fintype F] (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω)
  (S : Matrix B B ℂ) (T : Matrix F F ℂ) (V : Matrix (B × F) (B × F) ℂ) (φ : B × F → ℂ) :
  (PhyslibQuantumMechanics.QuantumFields.hamiltonian M S T V)
      (PhyslibQuantumMechanics.QuantumFields.pairState M Ω φ) =
    PhyslibQuantumMechanics.QuantumFields.pairState M Ω
      ((PhyslibQuantumMechanics.QuantumFields.twoBody S T V).mulVec φ)
```

Hypotheses:

- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`

### `PhyslibQuantumMechanics.QuantumFields.inner_pairState`

**The same probabilities**: inner products of states are those of the wave functions.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.inner_pairState.{u_1, u_2, u_3} {B : Type u_1} {F : Type u_2}
  {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E} {Ω : E} [Fintype B] [Fintype F]
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω) (φ χ : B × F → ℂ) :
  inner ℂ (PhyslibQuantumMechanics.QuantumFields.pairState M Ω φ)
      (PhyslibQuantumMechanics.QuantumFields.pairState M Ω χ) =
    ∑ a, (starRingEnd ℂ) (φ a) * χ a
```

Hypotheses:

- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`

### `PhyslibQuantumMechanics.QuantumFields.normSq_pairState`

The normalisation of the wave function is that of the state.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.normSq_pairState.{u_1, u_2, u_3} {B : Type u_1} {F : Type u_2}
  {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E} {Ω : E} [Fintype B] [Fintype F]
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω) (φ : B × F → ℂ) :
  ‖PhyslibQuantumMechanics.QuantumFields.pairState M Ω φ‖ ^ 2 = ∑ a, ‖φ a‖ ^ 2
```

Hypotheses:

- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`

### `PhyslibQuantumMechanics.QuantumFields.hasDerivAt_pairState`

**Time evolution.** If the two-body wave function solves `iħ φ' = h φ`, the state it stands for
solves `iħ Ψ' = H Ψ` in the field theory.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.hasDerivAt_pairState.{u_1, u_2, u_3} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E} {Ω : E}
  [Fintype B] [Fintype F] (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω)
  (S : Matrix B B ℂ) (T : Matrix F F ℂ) (V : Matrix (B × F) (B × F) ℂ) (ħ : ℝ) {φ : ℝ → B × F → ℂ}
  {t : ℝ}
  (hφ :
    ∀ (a : B × F),
      HasDerivAt (fun s => φ s a)
        (-(Complex.I / ↑ħ) * (PhyslibQuantumMechanics.QuantumFields.twoBody S T V).mulVec (φ t) a)
        t) :
  HasDerivAt (fun s => PhyslibQuantumMechanics.QuantumFields.pairState M Ω (φ s))
    (-(Complex.I / ↑ħ) •
      (PhyslibQuantumMechanics.QuantumFields.hamiltonian M S T V)
        (PhyslibQuantumMechanics.QuantumFields.pairState M Ω (φ t)))
    t
```

Hypotheses:

- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`
- `hφ : ∀ (a : B × F), HasDerivAt (fun s => φ s a) (-(Complex.I / ↑ħ) * (PhyslibQuantumMechanics.QuantumFields.twoBody S T V).mulVec (φ t) a) t`

### `PhyslibQuantumMechanics.QuantumFields.twoBody_isHermitian`

The two-body matrix is Hermitian when its three parts are.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.twoBody_isHermitian.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [DecidableEq F] {S : Matrix B B ℂ} {T : Matrix F F ℂ}
  {V : Matrix (B × F) (B × F) ℂ} (hS : S.IsHermitian) (hT : T.IsHermitian) (hV : V.IsHermitian) :
  (PhyslibQuantumMechanics.QuantumFields.twoBody S T V).IsHermitian
```

Hypotheses:

- `hS : S.IsHermitian`
- `hT : T.IsHermitian`
- `hV : V.IsHermitian`

### `PhyslibQuantumMechanics.QuantumFields.isVacuum_ket`

The Fock space has a vacuum, so the results above are not empty.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.isVacuum_ket.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [LinearOrder F] :
  PhyslibQuantumMechanics.QuantumFields.IsVacuum PhyslibQuantumMechanics.ManyParticles.Fock.modes
    (PhyslibQuantumMechanics.ManyParticles.Fock.ket (∅, 0))
```
