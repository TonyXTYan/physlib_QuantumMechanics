# One boson and one fermion, with infinitely many modes

Module `PhyslibQuantumMechanics.QuantumFields.PairSector`, source [`PhyslibQuantumMechanics/QuantumFields/PairSector.lean`](../../../PhyslibQuantumMechanics/QuantumFields/PairSector.lean).

## Overview

`TwoBodySector` shows for finitely many modes that the field theory of two kinds of atoms gives back
two-body quantum mechanics. This file removes the cut-off. A state of the field with one boson and
one fermion is a square-integrable function of their two positions. It moves and scatters exactly as
that wave function does in two-body quantum mechanics.

The Hamiltonian is unbounded, so it needs a domain: the states that fill finitely many modes. Its
Schrödinger equation is tested against those states.

## Key results

* `positionPairs` : the wave functions of a pair are the functions of two positions.
* `pairMap` : the state with the wave function `φ`. It keeps all inner products, and `range_pairMap`
  says that it reaches every state of one boson and one fermion.
* `create_bose`, `create_fermi` : adding a boson in `f` and a fermion in `g` gives `f(x) g(y)`.
* `hasSum_createPair` : adding a pair to any state of the domain converges.
* `fieldHamiltonian_pairKet`, `inner_fieldHamiltonian_pairMap` : the field Hamiltonian acts on a
  pair as the two-particle Hamiltonian acts on its wave function.
* `schrodinger_iff` : **the field moves as the wave function does.**
* `tendsto_pairMap_iff`, `asymptotic_iff`, `amplitude_eq` : **so the scattering is the same**, with
  the same states long before and after, and the same amplitudes.
* `exists_model` : the hypotheses can be met for two particles in ordinary space.

## Hypotheses

The modes are Hilbert bases of the wave functions of each particle, and every state of `E` fills
finitely many of them. The one-particle Hamiltonians are given by what they make of each mode, so
the modes have to lie in their domains. The force between the particles has to turn each pair of
modes into a square-integrable function. That covers bounded potentials, and not a contact
interaction, which needs a cut-off: see `ContactCoupling`. That a solution of the two-body equation
exists, or that the particles move freely long before and after, isn't proved here. What is proved
is that each holds for the field exactly if it holds for the wave function. `FieldScattering` proves
both for weak forces.

### `PhyslibQuantumMechanics.QuantumFields.PairSpace`

The wave functions `K` of a pair, made of those of the boson and of the fermion.

```lean
structure PhyslibQuantumMechanics.QuantumFields.PairSpace.{u_1, u_2, u_4, u_5, u_7} {B : Type u_1}
  {F : Type u_2} {H₁ : Type u_4} {H₂ : Type u_5} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (u : HilbertBasis B ℂ H₁)
  (v : HilbertBasis F ℂ H₂) (K : Type u_7) [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
  Type (max (max (max (max u_1 u_2) u_4) u_5) u_7)
```

Definition:

```lean
structure PairSpace (u : HilbertBasis B ℂ H₁) (v : HilbertBasis F ℂ H₂) (K : Type*)
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  /-- the wave function `f(x) g(y)` -/
  tensor : H₁ → H₂ → K
  /-- a basis labelled by a mode of each -/
  basis : HilbertBasis (B × F) ℂ K
  /-- the coefficients of a product -/
  inner_tensor : ∀ a f g, ⟪basis a, tensor f g⟫_ℂ = ⟪u a.1, f⟫_ℂ * ⟪v a.2, g⟫_ℂ
```

### `PhyslibQuantumMechanics.QuantumFields.positionPairs`

**The square-integrable functions of two positions** are the wave functions of a pair.

```lean
def PhyslibQuantumMechanics.QuantumFields.positionPairs.{u_1, u_2, u_7, u_8} {B : Type u_1}
  {F : Type u_2} {X : Type u_7} {Y : Type u_8} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : MeasureTheory.Measure X} {ν : MeasureTheory.Measure Y} [MeasureTheory.SFinite μ]
  [MeasureTheory.SFinite ν] [Countable F] (u : HilbertBasis B ℂ ↥(MeasureTheory.Lp ℂ 2 μ))
  (v : HilbertBasis F ℂ ↥(MeasureTheory.Lp ℂ 2 ν)) :
  PhyslibQuantumMechanics.QuantumFields.PairSpace u v ↥(MeasureTheory.Lp ℂ 2 (μ.prod ν))
```

Definition:

```lean
def positionPairs {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : MeasureTheory.Measure X} {ν : MeasureTheory.Measure Y} [MeasureTheory.SFinite μ]
    [MeasureTheory.SFinite ν] [Countable F] (u : HilbertBasis B ℂ (MeasureTheory.Lp ℂ 2 μ))
    (v : HilbertBasis F ℂ (MeasureTheory.Lp ℂ 2 ν)) :
    PairSpace u v (MeasureTheory.Lp ℂ 2 (μ.prod ν)) where
  tensor := product
  basis := productBasis u v
  inner_tensor a f g := by rw [productBasis_apply, inner_product]
```

### `PhyslibQuantumMechanics.QuantumFields.exists_model`

**All of this exists for two particles in ordinary space**, or wherever the square-integrable
functions are separable: bases of wave functions, the wave functions of the pair, and field modes
with a vacuum where every state fills finitely many modes.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.exists_model.{u_7, u_8} {X : Type u_7} {Y : Type u_8}
  [MeasurableSpace X] [MeasurableSpace Y] (μ : MeasureTheory.Measure X)
  (ν : MeasureTheory.Measure Y) [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν]
  [TopologicalSpace.SeparableSpace ↥(MeasureTheory.Lp ℂ 2 ν)] :
  ∃ B F x x_1 u v M Ω,
    Nonempty
        (PhyslibQuantumMechanics.QuantumFields.PairSpace u v ↥(MeasureTheory.Lp ℂ 2 (μ.prod ν))) ∧
      PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω ∧
        (∀ (x_2 : PhyslibQuantumMechanics.ManyParticles.Fock ↑B ↑F),
            {n | (M.bose.ann n) x_2 ≠ 0}.Finite) ∧
          ∀ (x_2 : PhyslibQuantumMechanics.ManyParticles.Fock ↑B ↑F),
            {n | (M.fermi.ann n) x_2 ≠ 0}.Finite
```

Hypotheses:

- `[MeasureTheory.SFinite μ]`
- `[MeasureTheory.SFinite ν]`
- `[TopologicalSpace.SeparableSpace ↥(MeasureTheory.Lp ℂ 2 ν)]`

### `PhyslibQuantumMechanics.QuantumFields.pairKet`

The state with a boson in the mode `a.1` and a fermion in the mode `a.2`.

```lean
def PhyslibQuantumMechanics.QuantumFields.pairKet.{u_1, u_2, u_3} {B : Type u_1} {F : Type u_2}
  {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) (Ω : E) (a : B × F) : E
```

Definition:

```lean
def pairKet (Ω : E) (a : B × F) : E := M.bose.cre a.1 (M.fermi.cre a.2 Ω)
```

### `PhyslibQuantumMechanics.QuantumFields.inner_pairKet`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.inner_pairKet.{u_1, u_2, u_3} {B : Type u_1} {F : Type u_2}
  {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {Ω : E}
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω) (a b : B × F) :
  inner ℂ (PhyslibQuantumMechanics.QuantumFields.pairKet M Ω a)
      (PhyslibQuantumMechanics.QuantumFields.pairKet M Ω b) =
    if a = b then 1 else 0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`

### `PhyslibQuantumMechanics.QuantumFields.orthonormal_pairKet`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.orthonormal_pairKet.{u_1, u_2, u_3} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {Ω : E}
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω) :
  Orthonormal ℂ fun a => ↑(PhyslibQuantumMechanics.QuantumFields.pairKet M Ω a)
```

Hypotheses:

- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`

### `PhyslibQuantumMechanics.QuantumFields.pairMap`

**The state of the field with the pair wave function `φ`**, `∑ φ(p,k) b†_p c†_k |0⟩`. It keeps
all inner products.

```lean
def PhyslibQuantumMechanics.QuantumFields.pairMap.{u_1, u_2, u_3, u_4, u_5, u_6} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} {H₁ : Type u_4} {H₂ : Type u_5} {K : Type u_6} [DecidableEq B]
  [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup H₁]
  [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {Ω : E}
  {u : HilbertBasis B ℂ H₁} {v : HilbertBasis F ℂ H₂}
  (P : PhyslibQuantumMechanics.QuantumFields.PairSpace u v K)
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω) : K →ₗᵢ[ℂ] UniformSpace.Completion E
```

Definition:

```lean
def pairMap (h : IsVacuum M Ω) : K →ₗᵢ[ℂ] Completion E :=
  (orthonormal_pairKet M h).orthogonalFamily.linearIsometry.comp P.basis.repr.toLinearIsometry
```

### `PhyslibQuantumMechanics.QuantumFields.hasSum_pairMap`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.hasSum_pairMap.{u_1, u_2, u_3, u_4, u_5, u_6} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} {H₁ : Type u_4} {H₂ : Type u_5} {K : Type u_6} [DecidableEq B]
  [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup H₁]
  [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {Ω : E}
  {u : HilbertBasis B ℂ H₁} {v : HilbertBasis F ℂ H₂}
  (P : PhyslibQuantumMechanics.QuantumFields.PairSpace u v K)
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω) (φ : K) :
  HasSum (fun a => inner ℂ (P.basis a) φ • ↑(PhyslibQuantumMechanics.QuantumFields.pairKet M Ω a))
    ((PhyslibQuantumMechanics.QuantumFields.pairMap M P h) φ)
```

Hypotheses:

- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`

### `PhyslibQuantumMechanics.QuantumFields.pairMap_basis`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.pairMap_basis.{u_1, u_2, u_3, u_4, u_5, u_6} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} {H₁ : Type u_4} {H₂ : Type u_5} {K : Type u_6} [DecidableEq B]
  [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup H₁]
  [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {Ω : E}
  {u : HilbertBasis B ℂ H₁} {v : HilbertBasis F ℂ H₂}
  (P : PhyslibQuantumMechanics.QuantumFields.PairSpace u v K)
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω) (a : B × F) :
  (PhyslibQuantumMechanics.QuantumFields.pairMap M P h) (P.basis a) =
    ↑(PhyslibQuantumMechanics.QuantumFields.pairKet M Ω a)
```

Hypotheses:

- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`

### `PhyslibQuantumMechanics.QuantumFields.range_pairMap`

**Every state with one boson and one fermion has a wave function**: the states that `pairMap`
reaches are the closed span of the pairs.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.range_pairMap.{u_1, u_2, u_3, u_4, u_5, u_6} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} {H₁ : Type u_4} {H₂ : Type u_5} {K : Type u_6} [DecidableEq B]
  [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup H₁]
  [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {Ω : E}
  {u : HilbertBasis B ℂ H₁} {v : HilbertBasis F ℂ H₂}
  (P : PhyslibQuantumMechanics.QuantumFields.PairSpace u v K)
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω) [CompleteSpace K] :
  (PhyslibQuantumMechanics.QuantumFields.pairMap M P h).range =
    (Submodule.span ℂ
        (Set.range fun a =>
          ↑(PhyslibQuantumMechanics.QuantumFields.pairKet M Ω a))).topologicalClosure
```

Hypotheses:

- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`
- `[CompleteSpace K]`

### The fields and the wave function

### `PhyslibQuantumMechanics.QuantumFields.create_bose`

Adding a boson in the state `f` to a fermion in the mode `k`.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.create_bose.{u_1, u_2, u_3, u_4, u_5, u_6} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} {H₁ : Type u_4} {H₂ : Type u_5} {K : Type u_6} [DecidableEq B]
  [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup H₁]
  [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {Ω : E}
  {u : HilbertBasis B ℂ H₁} {v : HilbertBasis F ℂ H₂}
  (P : PhyslibQuantumMechanics.QuantumFields.PairSpace u v K)
  (hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite)
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω) (f : H₁) (k : F) :
  PhyslibQuantumMechanics.QuantumFields.ModeRules.create u ⋯ f ((M.fermi.cre k) Ω) =
    (PhyslibQuantumMechanics.QuantumFields.pairMap M P h) (P.tensor f (v k))
```

Hypotheses:

- `hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite`
- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`

### `PhyslibQuantumMechanics.QuantumFields.create_fermi`

Adding a fermion in the state `g` to a boson in the mode `p`.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.create_fermi.{u_1, u_2, u_3, u_4, u_5, u_6} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} {H₁ : Type u_4} {H₂ : Type u_5} {K : Type u_6} [DecidableEq B]
  [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup H₁]
  [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {Ω : E}
  {u : HilbertBasis B ℂ H₁} {v : HilbertBasis F ℂ H₂}
  (P : PhyslibQuantumMechanics.QuantumFields.PairSpace u v K)
  (hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite)
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω) (g : H₂) (p : B) :
  PhyslibQuantumMechanics.QuantumFields.ModeRules.create v ⋯ g ((M.bose.cre p) Ω) =
    (PhyslibQuantumMechanics.QuantumFields.pairMap M P h) (P.tensor (u p) g)
```

Hypotheses:

- `hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite`
- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`

### Adding a pair

### `PhyslibQuantumMechanics.QuantumFields.fermiSize`

The size of `w` and of what is left of it when a fermion is taken out.

```lean
def PhyslibQuantumMechanics.QuantumFields.fermiSize.{u_1, u_2, u_3} {B : Type u_1} {F : Type u_2}
  {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E)
  (hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite) (w : E) : ℝ
```

Definition:

```lean
def fermiSize (w : E) : ℝ :=
  ‖w‖ ^ 2 + ∑ n ∈ (fermionRules M.fermi hF).filled w, ‖M.fermi.ann n w‖ ^ 2
```

### `PhyslibQuantumMechanics.QuantumFields.pairSize`

A bound for adding pairs to the state `w`.

```lean
def PhyslibQuantumMechanics.QuantumFields.pairSize.{u_1, u_2, u_3} {B : Type u_1} {F : Type u_2}
  {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E)
  (hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite)
  (hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite) (w : E) : ℝ
```

Definition:

```lean
def pairSize (w : E) : ℝ :=
  fermiSize M hF w + ∑ p ∈ (bosonRules M.bose hB).filled w, fermiSize M hF (M.bose.ann p w)
```

### `PhyslibQuantumMechanics.QuantumFields.fermiSize_nonneg`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.fermiSize_nonneg.{u_1, u_2, u_3} {B : Type u_1} {F : Type u_2}
  {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E)
  (hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite) (w : E) :
  0 ≤ PhyslibQuantumMechanics.QuantumFields.fermiSize M hF w
```

Hypotheses:

- `hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite`

### `PhyslibQuantumMechanics.QuantumFields.pairSize_nonneg`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.pairSize_nonneg.{u_1, u_2, u_3} {B : Type u_1} {F : Type u_2}
  {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E)
  (hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite)
  (hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite) (w : E) :
  0 ≤ PhyslibQuantumMechanics.QuantumFields.pairSize M hB hF w
```

Hypotheses:

- `hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite`
- `hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite`

### `PhyslibQuantumMechanics.QuantumFields.norm_sum_cre_sq_le`

Adding bosons to states that differ from mode to mode.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.norm_sum_cre_sq_le.{u_1, u_2, u_3} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E)
  (hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite) (s : Finset B) (x : B → E) :
  ‖∑ p ∈ s, (M.bose.cre p) (x p)‖ ^ 2 ≤
    ∑ p ∈ s, ‖x p‖ ^ 2 + ∑ p ∈ s, ∑ q ∈ s, ‖(M.bose.ann q) (x p)‖ * ‖(M.bose.ann p) (x q)‖
```

Hypotheses:

- `hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite`

### `PhyslibQuantumMechanics.QuantumFields.norm_pairs_sq_le`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.norm_pairs_sq_le.{u_1, u_2, u_3} {B : Type u_1} {F : Type u_2}
  {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E)
  (hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite)
  (hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite) (w : E) (χ : B × F → ℂ)
  (t : Finset (B × F)) :
  ‖∑ a ∈ t, χ a • PhyslibQuantumMechanics.QuantumFields.pairKet M w a‖ ^ 2 ≤
    (∑ a ∈ t, ‖χ a‖ ^ 2) * PhyslibQuantumMechanics.QuantumFields.pairSize M hB hF w
```

Hypotheses:

- `hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite`
- `hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite`

### `PhyslibQuantumMechanics.QuantumFields.createPair`

Adding a pair with the wave function `χ` to the state `w`.

```lean
def PhyslibQuantumMechanics.QuantumFields.createPair.{u_1, u_2, u_3, u_4, u_5, u_6} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} {H₁ : Type u_4} {H₂ : Type u_5} {K : Type u_6} [DecidableEq B]
  [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup H₁]
  [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E)
  {u : HilbertBasis B ℂ H₁} {v : HilbertBasis F ℂ H₂}
  (P : PhyslibQuantumMechanics.QuantumFields.PairSpace u v K) (χ : K) (w : E) :
  UniformSpace.Completion E
```

Definition:

```lean
def createPair (χ : K) (w : E) : Completion E :=
  ∑' a, ⟪P.basis a, χ⟫_ℂ • ((pairKet M w a : E) : Completion E)
```

### `PhyslibQuantumMechanics.QuantumFields.hasSum_createPair`

The sum over the modes of both particles converges.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.hasSum_createPair.{u_1, u_2, u_3, u_4, u_5, u_6}
  {B : Type u_1} {F : Type u_2} {E : Type u_3} {H₁ : Type u_4} {H₂ : Type u_5} {K : Type u_6}
  [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {u : HilbertBasis B ℂ H₁}
  {v : HilbertBasis F ℂ H₂} (P : PhyslibQuantumMechanics.QuantumFields.PairSpace u v K)
  (hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite)
  (hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite) (χ : K) (w : E) :
  HasSum (fun a => inner ℂ (P.basis a) χ • ↑(PhyslibQuantumMechanics.QuantumFields.pairKet M w a))
    (PhyslibQuantumMechanics.QuantumFields.createPair M P χ w)
```

Hypotheses:

- `hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite`
- `hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite`

### The Hamiltonian

### `PhyslibQuantumMechanics.QuantumFields.fieldHamiltonian`

**The Hamiltonian of the field**, on states that fill finitely many modes. `S p` and `T k` are
what the one-particle Hamiltonians make of the modes, and `V (p, k)` is what the force between the
two particles makes of a pair. Each term takes out the particles it acts on and puts back the
result.

```lean
def PhyslibQuantumMechanics.QuantumFields.fieldHamiltonian.{u_1, u_2, u_3, u_4, u_5, u_6} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} {H₁ : Type u_4} {H₂ : Type u_5} {K : Type u_6} [DecidableEq B]
  [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup H₁]
  [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E)
  {u : HilbertBasis B ℂ H₁} {v : HilbertBasis F ℂ H₂}
  (P : PhyslibQuantumMechanics.QuantumFields.PairSpace u v K)
  (hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite)
  (hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite) (S : B → H₁) (T : F → H₂) (V : B × F → K)
  (w : E) : UniformSpace.Completion E
```

Definition:

```lean
def fieldHamiltonian (S : B → H₁) (T : F → H₂) (V : B × F → K) (w : E) : Completion E :=
  ∑ q ∈ (bosonRules M.bose hB).filled w, (bosonRules M.bose hB).create u (S q) (M.bose.ann q w) +
  ∑ l ∈ (fermionRules M.fermi hF).filled w,
    (fermionRules M.fermi hF).create v (T l) (M.fermi.ann l w) +
  ∑ a ∈ (bosonRules M.bose hB).filled w ×ˢ (fermionRules M.fermi hF).filled w,
    createPair M P (V a) (M.fermi.ann a.2 (M.bose.ann a.1 w))
```

### `PhyslibQuantumMechanics.QuantumFields.twoParticle`

What the Hamiltonian of two particles makes of a pair of modes.

```lean
def PhyslibQuantumMechanics.QuantumFields.twoParticle.{u_1, u_2, u_4, u_5, u_6} {B : Type u_1}
  {F : Type u_2} {H₁ : Type u_4} {H₂ : Type u_5} {K : Type u_6} [NormedAddCommGroup H₁]
  [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] {u : HilbertBasis B ℂ H₁} {v : HilbertBasis F ℂ H₂}
  (P : PhyslibQuantumMechanics.QuantumFields.PairSpace u v K) (S : B → H₁) (T : F → H₂)
  (V : B × F → K) (a : B × F) : K
```

Definition:

```lean
def twoParticle (S : B → H₁) (T : F → H₂) (V : B × F → K) (a : B × F) : K :=
  P.tensor (S a.1) (v a.2) + P.tensor (u a.1) (T a.2) + V a
```

### `PhyslibQuantumMechanics.QuantumFields.pairKet_eq`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.pairKet_eq.{u_1, u_2, u_3} {B : Type u_1} {F : Type u_2}
  {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) (a : B × F) (w : E) :
  PhyslibQuantumMechanics.QuantumFields.pairKet M w a = (M.fermi.cre a.2) ((M.bose.cre a.1) w)
```

### `PhyslibQuantumMechanics.QuantumFields.inner_pairKet_right`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.inner_pairKet_right.{u_1, u_2, u_3} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) (w z : E)
  (a : B × F) :
  inner ℂ w (PhyslibQuantumMechanics.QuantumFields.pairKet M z a) =
    inner ℂ ((M.fermi.ann a.2) ((M.bose.ann a.1) w)) z
```

### `PhyslibQuantumMechanics.QuantumFields.inner_pairKet_eq_zero`

A state has no overlap with a pair of modes that it doesn't fill.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.inner_pairKet_eq_zero.{u_1, u_2, u_3} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E)
  (hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite)
  (hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite) {w z : E} {a : B × F}
  (ha : a ∉ ⋯.filled w ×ˢ ⋯.filled w) :
  inner ℂ w (PhyslibQuantumMechanics.QuantumFields.pairKet M z a) = 0
```

Hypotheses:

- `hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite`
- `hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite`
- `ha : a ∉ ⋯.filled w ×ˢ ⋯.filled w`

### `PhyslibQuantumMechanics.QuantumFields.create_zero`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.create_zero.{u_1, u_3, u_4} {B : Type u_1} {E : Type u_3}
  {H₁ : Type u_4} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] {u : HilbertBasis B ℂ H₁} {η : ℝ}
  {ann cre : B → Module.End ℂ E} (R : PhyslibQuantumMechanics.QuantumFields.ModeRules η ann cre)
  (f : H₁) : PhyslibQuantumMechanics.QuantumFields.ModeRules.create u R f 0 = 0
```

Hypotheses:

- `R : PhyslibQuantumMechanics.QuantumFields.ModeRules η ann cre`

### `PhyslibQuantumMechanics.QuantumFields.ann_filled_bose`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.ann_filled_bose.{u_1, u_2, u_3, u_4} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} {H₁ : Type u_4} [DecidableEq B] [DecidableEq F]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {Ω : E} {u : HilbertBasis B ℂ H₁}
  (hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite)
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω) (f : H₁) (b : B × F) :
  ⋯.annihilate u f (PhyslibQuantumMechanics.QuantumFields.pairKet M Ω b) =
    inner ℂ f (u b.1) • (M.fermi.cre b.2) Ω
```

Hypotheses:

- `hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite`
- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`

### `PhyslibQuantumMechanics.QuantumFields.ann_filled_fermi`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.ann_filled_fermi.{u_1, u_2, u_3, u_5} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} {H₂ : Type u_5} [DecidableEq B] [DecidableEq F]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {Ω : E} {v : HilbertBasis F ℂ H₂}
  (hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite)
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω) (g : H₂) (b : B × F) :
  ⋯.annihilate v g (PhyslibQuantumMechanics.QuantumFields.pairKet M Ω b) =
    inner ℂ g (v b.2) • (M.bose.cre b.1) Ω
```

Hypotheses:

- `hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite`
- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`

### `PhyslibQuantumMechanics.QuantumFields.inner_createPair`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.inner_createPair.{u_1, u_2, u_3, u_4, u_5, u_6} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} {H₁ : Type u_4} {H₂ : Type u_5} {K : Type u_6} [DecidableEq B]
  [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup H₁]
  [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {Ω : E}
  {u : HilbertBasis B ℂ H₁} {v : HilbertBasis F ℂ H₂}
  (P : PhyslibQuantumMechanics.QuantumFields.PairSpace u v K)
  (hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite)
  (hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite)
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω) (χ : K) (z : E) (b : B × F) :
  inner ℂ (PhyslibQuantumMechanics.QuantumFields.createPair M P χ z)
      ↑(PhyslibQuantumMechanics.QuantumFields.pairKet M Ω b) =
    inner ℂ z Ω * inner ℂ χ (P.basis b)
```

Hypotheses:

- `hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite`
- `hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite`
- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`

### `PhyslibQuantumMechanics.QuantumFields.inner_tensor_basis`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.inner_tensor_basis.{u_1, u_2, u_4, u_5, u_6} {B : Type u_1}
  {F : Type u_2} {H₁ : Type u_4} {H₂ : Type u_5} {K : Type u_6} [NormedAddCommGroup H₁]
  [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] {u : HilbertBasis B ℂ H₁} {v : HilbertBasis F ℂ H₂}
  (P : PhyslibQuantumMechanics.QuantumFields.PairSpace u v K) (f : H₁) (g : H₂) (b : B × F) :
  inner ℂ (P.tensor f g) (P.basis b) = inner ℂ f (u b.1) * inner ℂ g (v b.2)
```

### `PhyslibQuantumMechanics.QuantumFields.inner_fieldHamiltonian_pairKet`

The Hamiltonian between any state in its domain and a pair of modes.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.inner_fieldHamiltonian_pairKet.{u_1, u_2, u_3, u_4, u_5, u_6}
  {B : Type u_1} {F : Type u_2} {E : Type u_3} {H₁ : Type u_4} {H₂ : Type u_5} {K : Type u_6}
  [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {Ω : E} {u : HilbertBasis B ℂ H₁}
  {v : HilbertBasis F ℂ H₂} (P : PhyslibQuantumMechanics.QuantumFields.PairSpace u v K)
  (hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite)
  (hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite)
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω) (S : B → H₁) (T : F → H₂) (V : B × F → K)
  (w : E) (b : B × F) :
  inner ℂ (PhyslibQuantumMechanics.QuantumFields.fieldHamiltonian M P hB hF S T V w)
      ↑(PhyslibQuantumMechanics.QuantumFields.pairKet M Ω b) =
    ∑ a ∈ ⋯.filled w ×ˢ ⋯.filled w,
      inner ℂ w (PhyslibQuantumMechanics.QuantumFields.pairKet M Ω a) *
        inner ℂ (PhyslibQuantumMechanics.QuantumFields.twoParticle P S T V a) (P.basis b)
```

Hypotheses:

- `hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite`
- `hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite`
- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`

### `PhyslibQuantumMechanics.QuantumFields.inner_fieldHamiltonian_pairMap`

**The field Hamiltonian acts on a pair as the two-particle Hamiltonian acts on its wave
function**, between any state in its domain and any pair state.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.inner_fieldHamiltonian_pairMap.{u_1, u_2, u_3, u_4, u_5, u_6}
  {B : Type u_1} {F : Type u_2} {E : Type u_3} {H₁ : Type u_4} {H₂ : Type u_5} {K : Type u_6}
  [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {Ω : E} {u : HilbertBasis B ℂ H₁}
  {v : HilbertBasis F ℂ H₂} (P : PhyslibQuantumMechanics.QuantumFields.PairSpace u v K)
  (hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite)
  (hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite)
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω) (S : B → H₁) (T : F → H₂) (V : B × F → K)
  (w : E) (φ : K) :
  inner ℂ (PhyslibQuantumMechanics.QuantumFields.fieldHamiltonian M P hB hF S T V w)
      ((PhyslibQuantumMechanics.QuantumFields.pairMap M P h) φ) =
    ∑ a ∈ ⋯.filled w ×ˢ ⋯.filled w,
      inner ℂ w (PhyslibQuantumMechanics.QuantumFields.pairKet M Ω a) *
        inner ℂ (PhyslibQuantumMechanics.QuantumFields.twoParticle P S T V a) φ
```

Hypotheses:

- `hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite`
- `hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite`
- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`

### `PhyslibQuantumMechanics.QuantumFields.inner_coe_pairMap`

The overlap of any state with a pair state.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.inner_coe_pairMap.{u_1, u_2, u_3, u_4, u_5, u_6}
  {B : Type u_1} {F : Type u_2} {E : Type u_3} {H₁ : Type u_4} {H₂ : Type u_5} {K : Type u_6}
  [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {Ω : E} {u : HilbertBasis B ℂ H₁}
  {v : HilbertBasis F ℂ H₂} (P : PhyslibQuantumMechanics.QuantumFields.PairSpace u v K)
  (hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite)
  (hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite)
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω) (w : E) (φ : K) :
  inner ℂ (↑w) ((PhyslibQuantumMechanics.QuantumFields.pairMap M P h) φ) =
    ∑ a ∈ ⋯.filled w ×ˢ ⋯.filled w,
      inner ℂ w (PhyslibQuantumMechanics.QuantumFields.pairKet M Ω a) * inner ℂ (P.basis a) φ
```

Hypotheses:

- `hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite`
- `hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite`
- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`

### `PhyslibQuantumMechanics.QuantumFields.fieldHamiltonian_pairKet`

**On a pair of modes** the field Hamiltonian gives the state whose wave function is the one that
the two-particle Hamiltonian gives.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.fieldHamiltonian_pairKet.{u_1, u_2, u_3, u_4, u_5, u_6}
  {B : Type u_1} {F : Type u_2} {E : Type u_3} {H₁ : Type u_4} {H₂ : Type u_5} {K : Type u_6}
  [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {Ω : E} {u : HilbertBasis B ℂ H₁}
  {v : HilbertBasis F ℂ H₂} (P : PhyslibQuantumMechanics.QuantumFields.PairSpace u v K)
  (hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite)
  (hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite)
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω) (S : B → H₁) (T : F → H₂) (V : B × F → K)
  (b : B × F) :
  PhyslibQuantumMechanics.QuantumFields.fieldHamiltonian M P hB hF S T V
      (PhyslibQuantumMechanics.QuantumFields.pairKet M Ω b) =
    (PhyslibQuantumMechanics.QuantumFields.pairMap M P h)
      (PhyslibQuantumMechanics.QuantumFields.twoParticle P S T V b)
```

Hypotheses:

- `hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite`
- `hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite`
- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`

### Motion and scattering

### `PhyslibQuantumMechanics.QuantumFields.schrodinger_iff`

**The pair moves as in two-body quantum mechanics.** The state of the field solves the
Schrödinger equation of the field exactly if the wave function solves that of two particles. Both
equations are tested against the states in the domain of the Hamiltonian.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.schrodinger_iff.{u_1, u_2, u_3, u_4, u_5, u_6} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} {H₁ : Type u_4} {H₂ : Type u_5} {K : Type u_6} [DecidableEq B]
  [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup H₁]
  [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {Ω : E}
  {u : HilbertBasis B ℂ H₁} {v : HilbertBasis F ℂ H₂}
  (P : PhyslibQuantumMechanics.QuantumFields.PairSpace u v K)
  (hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite)
  (hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite)
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω) (S : B → H₁) (T : F → H₂) (V : B × F → K)
  (ħ : ℝ) (φ : ℝ → K) (t : ℝ) :
  (∀ (w : E),
      HasDerivAt
        (fun s => inner ℂ (↑w) ((PhyslibQuantumMechanics.QuantumFields.pairMap M P h) (φ s)))
        (-(Complex.I / ↑ħ) *
          inner ℂ (PhyslibQuantumMechanics.QuantumFields.fieldHamiltonian M P hB hF S T V w)
            ((PhyslibQuantumMechanics.QuantumFields.pairMap M P h) (φ t)))
        t) ↔
    ∀ (a : B × F),
      HasDerivAt (fun s => inner ℂ (P.basis a) (φ s))
        (-(Complex.I / ↑ħ) *
          inner ℂ (PhyslibQuantumMechanics.QuantumFields.twoParticle P S T V a) (φ t))
        t
```

Hypotheses:

- `hB : ∀ (x : E), {n | (M.bose.ann n) x ≠ 0}.Finite`
- `hF : ∀ (x : E), {n | (M.fermi.ann n) x ≠ 0}.Finite`
- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`

### `PhyslibQuantumMechanics.QuantumFields.tendsto_pairMap_iff`

**The same scattering.** The state of the field approaches that of a pair `χ`, along any limit
such as late times, exactly if the wave function does.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.tendsto_pairMap_iff.{u_1, u_2, u_3, u_4, u_5, u_6, u_7}
  {B : Type u_1} {F : Type u_2} {E : Type u_3} {H₁ : Type u_4} {H₂ : Type u_5} {K : Type u_6}
  [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {Ω : E} {u : HilbertBasis B ℂ H₁}
  {v : HilbertBasis F ℂ H₂} (P : PhyslibQuantumMechanics.QuantumFields.PairSpace u v K)
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω) {ι : Type u_7} {l : Filter ι} {φ : ι → K}
  {χ : K} :
  Filter.Tendsto (fun t => (PhyslibQuantumMechanics.QuantumFields.pairMap M P h) (φ t)) l
      (nhds ((PhyslibQuantumMechanics.QuantumFields.pairMap M P h) χ)) ↔
    Filter.Tendsto φ l (nhds χ)
```

Hypotheses:

- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`

### `PhyslibQuantumMechanics.QuantumFields.asymptotic_iff`

The state of the field comes ever closer to one that moves without a force exactly if the wave
function does.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.asymptotic_iff.{u_1, u_2, u_3, u_4, u_5, u_6} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} {H₁ : Type u_4} {H₂ : Type u_5} {K : Type u_6} [DecidableEq B]
  [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup H₁]
  [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {Ω : E}
  {u : HilbertBasis B ℂ H₁} {v : HilbertBasis F ℂ H₂}
  (P : PhyslibQuantumMechanics.QuantumFields.PairSpace u v K)
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω) {l : Filter ℝ} {φ φ₀ : ℝ → K} :
  Filter.Tendsto
      (fun t =>
        ‖(PhyslibQuantumMechanics.QuantumFields.pairMap M P h) (φ t) -
            (PhyslibQuantumMechanics.QuantumFields.pairMap M P h) (φ₀ t)‖)
      l (nhds 0) ↔
    Filter.Tendsto (fun t => ‖φ t - φ₀ t‖) l (nhds 0)
```

Hypotheses:

- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`

### `PhyslibQuantumMechanics.QuantumFields.amplitude_eq`

**The same amplitudes.** An element of the scattering matrix is the overlap of the states that
two pairs come from or go to, and the field gives the same number.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.amplitude_eq.{u_1, u_2, u_3, u_4, u_5, u_6} {B : Type u_1}
  {F : Type u_2} {E : Type u_3} {H₁ : Type u_4} {H₂ : Type u_5} {K : Type u_6} [DecidableEq B]
  [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup H₁]
  [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] (M : PhyslibQuantumMechanics.ManyParticles.MixedModes B F E) {Ω : E}
  {u : HilbertBasis B ℂ H₁} {v : HilbertBasis F ℂ H₂}
  (P : PhyslibQuantumMechanics.QuantumFields.PairSpace u v K)
  (h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω) (φ χ : K) :
  inner ℂ ((PhyslibQuantumMechanics.QuantumFields.pairMap M P h) φ)
      ((PhyslibQuantumMechanics.QuantumFields.pairMap M P h) χ) =
    inner ℂ φ χ
```

Hypotheses:

- `h : PhyslibQuantumMechanics.QuantumFields.IsVacuum M Ω`
