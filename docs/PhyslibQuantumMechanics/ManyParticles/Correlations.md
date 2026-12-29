# Correlation functions of thermal and paired states

Module `PhyslibQuantumMechanics.ManyParticles.Correlations`, source [`PhyslibQuantumMechanics/ManyParticles/Correlations.lean`](../../../PhyslibQuantumMechanics/ManyParticles/Correlations.lean).

## Overview

A field `ψ(r) = ∑ u_p(r) a_p` takes a particle out at `r`, where `r` may be a position, a momentum or
any other label and the `u_p` are the wave functions of the modes. The first-order correlation
function `G₁(r, r') = ⟨ψ†(r) ψ(r')⟩` holds the density `ρ(r) = G₁(r, r)` and the coherence between two
points, and

  `g₁(r, r') = G₁(r, r')/√(ρ(r) ρ(r'))`,  `g₂(r, r') = ⟨ψ†(r) ψ†(r') ψ(r') ψ(r)⟩/(ρ(r) ρ(r'))`.

`g₂` is the chance to find particles at `r` and `r'` together, compared with independent particles.
Wick's theorem gives it from the pair means, for bosons (`ε = 1`) and fermions (`ε = -1`).

## Key results

* `IsWickState.g2_eq` : `g₂(r, r') = 1 + ε|g₁(r, r')|² + |⟨ψ(r')ψ(r)⟩|²/(ρ(r)ρ(r'))` in every thermal
  or paired state.
* `IsThermal.g2` : **in a thermal state `g₂ = 1 ± |g₁|²`** (Hanbury Brown and Twiss): bosons bunch and
  fermions keep apart over the distance on which `g₁` falls off. `norm_g1_le_one` : `|g₁| ≤ 1`;
  `g1_self` : `g₁(r, r) = 1`, so at one point `g₂` is `2` or `0`.
* `IsThermal.correlation_boson`, `correlation_fermion` : correlations of order `m` are the
  permanent or the determinant of `G₁(rᵢ, rⱼ)`; `correlation_boson_same` : `m!` at one point for thermal bosons.
* `Fock.g2_bose`, `Fock.g2_fermi` : the same for the thermal state on the Fock space, and
  `Fock.tendsto_g2_bose`, `Fock.tendsto_g2_fermi` for a field with infinitely many modes, as the
  limit of fields with finitely many.
* `IsPaired.g2_cross` : **between the two sides of a pair source**
  `g₂ = 1 + |M(r, r')|²/(ρ_A(r) ρ_B(r'))`, `M = ∑ m_k f_k(r) h_k(r')`, `|m_k|² = n_k(1 + εn_k)`;
  `IsPaired.g2_sameA` : on one side `g₂ = 1 ± |g₁|²`, as if the source were thermal.
* `IsPaired.g2_whole` : both peaks in one field, for atoms that can't be told apart.
* `IsPaired.tendsto_g2_cross`, `tendsto_g2_sameA` : the same with infinitely many pairs of modes.
* `cauchySchwarz_violated_iff` : for bosons with same-side pair densities `2ρ²` the classical
  bound `G_AB² ≤ G_AA G_BB` is broken exactly when `|M|² > ρ_A ρ_B`.
  `cauchySchwarz_one_pair` proves this for one pair of boson modes with positive densities.
  `IsPaired.dens_mul_dens_lt_partner` : for bosons at a point of positive density, when the waves
  are conjugate and the nonzero pair amplitudes have a common phase and modulus below one.

## Hypotheses

The densities at the points considered are not zero. The states are those of `IsThermal` and
`IsPaired`: free particles, with no interaction left when they are counted.

## A. Fields and correlation functions

### `PhyslibQuantumMechanics.ManyParticles.corr1`

`G₁(r, r') = ⟨ψ†(r) ψ(r')⟩`.

```lean
def PhyslibQuantumMechanics.ManyParticles.corr1.{u_1, u_2} {A : Type u_1} [Ring A] [Algebra ℂ A]
  {X : Type u_2} (ω : A →ₗ[ℂ] ℂ) (ψd ψ : X → A) (r r' : X) : ℂ
```

Definition:

```lean
def corr1 (ω : A →ₗ[ℂ] ℂ) (ψd ψ : X → A) (r r' : X) : ℂ := ω (ψd r * ψ r')
```

### `PhyslibQuantumMechanics.ManyParticles.dens`

The density `ρ(r) = ⟨ψ†(r) ψ(r)⟩`.

```lean
def PhyslibQuantumMechanics.ManyParticles.dens.{u_1, u_2} {A : Type u_1} [Ring A] [Algebra ℂ A]
  {X : Type u_2} (ω : A →ₗ[ℂ] ℂ) (ψd ψ : X → A) (r : X) : ℝ
```

Definition:

```lean
def dens (ω : A →ₗ[ℂ] ℂ) (ψd ψ : X → A) (r : X) : ℝ := (corr1 ω ψd ψ r r).re
```

### `PhyslibQuantumMechanics.ManyParticles.g1`

`g₁(r, r') = G₁(r, r')/√(ρ(r) ρ(r'))`.

```lean
def PhyslibQuantumMechanics.ManyParticles.g1.{u_1, u_2} {A : Type u_1} [Ring A] [Algebra ℂ A]
  {X : Type u_2} (ω : A →ₗ[ℂ] ℂ) (ψd ψ : X → A) (r r' : X) : ℂ
```

Definition:

```lean
noncomputable def g1 (ω : A →ₗ[ℂ] ℂ) (ψd ψ : X → A) (r r' : X) : ℂ :=
  corr1 ω ψd ψ r r' / (√(dens ω ψd ψ r * dens ω ψd ψ r') : ℝ)
```

### `PhyslibQuantumMechanics.ManyParticles.g2`

`g₂(r, r') = ⟨ψ†(r) φ†(r') φ(r') ψ(r)⟩/(ρ_ψ(r) ρ_φ(r'))`, for two fields or, with `φ = ψ`, for
one.

```lean
def PhyslibQuantumMechanics.ManyParticles.g2.{u_1, u_2} {A : Type u_1} [Ring A] [Algebra ℂ A]
  {X : Type u_2} (ω : A →ₗ[ℂ] ℂ) (ψd ψ φd φ : X → A) (r r' : X) : ℂ
```

Definition:

```lean
noncomputable def g2 (ω : A →ₗ[ℂ] ℂ) (ψd ψ φd φ : X → A) (r r' : X) : ℂ :=
  ω (ψd r * φd r' * φ r' * ψ r) / ((dens ω ψd ψ r * dens ω φd φ r' : ℝ) : ℂ)
```

### `PhyslibQuantumMechanics.ManyParticles.IsWickState.pair_density`

**The pair density from Wick's theorem**, for two fields `ψ`, `φ`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsWickState.pair_density.{u_1, u_2} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {X : Type u_2} {ε : ℂ} {G : Set A} {ω : A →ₗ[ℂ] ℂ} {ψd ψ φd φ : X → A}
  (h : PhyslibQuantumMechanics.ManyParticles.IsWickState ε G ω)
  (h1 : ∀ (r : X), ψd r ∈ Submodule.span ℂ G) (h2 : ∀ (r : X), ψ r ∈ Submodule.span ℂ G)
  (h3 : ∀ (r : X), φd r ∈ Submodule.span ℂ G) (h4 : ∀ (r : X), φ r ∈ Submodule.span ℂ G)
  (r r' : X) :
  ω (ψd r * φd r' * φ r' * ψ r) =
    ω (ψd r * ψ r) * ω (φd r' * φ r') + ε * ω (ψd r * φ r') * ω (φd r' * ψ r) +
      ω (ψd r * φd r') * ω (φ r' * ψ r)
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsWickState ε G ω`
- `h1 : ∀ (r : X), ψd r ∈ Submodule.span ℂ G`
- `h2 : ∀ (r : X), ψ r ∈ Submodule.span ℂ G`
- `h3 : ∀ (r : X), φd r ∈ Submodule.span ℂ G`
- `h4 : ∀ (r : X), φ r ∈ Submodule.span ℂ G`

### `PhyslibQuantumMechanics.ManyParticles.IsWickState.g2_eq`

**`g₂` in a thermal or paired state**: `1 + ε|g₁|² + |⟨ψψ⟩|²/ρρ'`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsWickState.g2_eq.{u_1, u_2} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {X : Type u_2} {ε : ℂ} {G : Set A} {ω : A →ₗ[ℂ] ℂ} {ψd ψ : X → A}
  (h : PhyslibQuantumMechanics.ManyParticles.IsWickState ε G ω)
  (h1 : ∀ (r : X), ψd r ∈ Submodule.span ℂ G) (h2 : ∀ (r : X), ψ r ∈ Submodule.span ℂ G)
  (hc : ∀ (r r' : X), ω (ψd r * ψ r') = (starRingEnd ℂ) (ω (ψd r' * ψ r)))
  (ha : ∀ (r r' : X), ω (ψd r * ψd r') = (starRingEnd ℂ) (ω (ψ r' * ψ r))) {r r' : X}
  (hr : 0 < PhyslibQuantumMechanics.ManyParticles.dens ω ψd ψ r)
  (hr' : 0 < PhyslibQuantumMechanics.ManyParticles.dens ω ψd ψ r') :
  PhyslibQuantumMechanics.ManyParticles.g2 ω ψd ψ ψd ψ r r' =
    1 + ε * ↑(‖PhyslibQuantumMechanics.ManyParticles.g1 ω ψd ψ r r'‖ ^ 2) +
      ↑(‖ω (ψ r' * ψ r)‖ ^ 2 /
          (PhyslibQuantumMechanics.ManyParticles.dens ω ψd ψ r *
            PhyslibQuantumMechanics.ManyParticles.dens ω ψd ψ r'))
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsWickState ε G ω`
- `h1 : ∀ (r : X), ψd r ∈ Submodule.span ℂ G`
- `h2 : ∀ (r : X), ψ r ∈ Submodule.span ℂ G`
- `hc : ∀ (r r' : X), ω (ψd r * ψ r') = (starRingEnd ℂ) (ω (ψd r' * ψ r))`
- `ha : ∀ (r r' : X), ω (ψd r * ψd r') = (starRingEnd ℂ) (ω (ψ r' * ψ r))`
- `hr : 0 < PhyslibQuantumMechanics.ManyParticles.dens ω ψd ψ r`
- `hr' : 0 < PhyslibQuantumMechanics.ManyParticles.dens ω ψd ψ r'`

## B. Fields made of modes

### `PhyslibQuantumMechanics.ManyParticles.field`

The field `ψ(r) = ∑_{p ∈ S} u_p(r) a_p` of the modes in `S`.

```lean
def PhyslibQuantumMechanics.ManyParticles.field.{u_1, u_2, u_3} {A : Type u_1} [Ring A] [Algebra ℂ A]
  {X : Type u_2} {B : Type u_3} (S : Finset B) (u : B → X → ℂ) (a : B → A) (r : X) : A
```

Definition:

```lean
def field (S : Finset B) (u : B → X → ℂ) (a : B → A) (r : X) : A := ∑ p ∈ S, u p r • a p
```

### `PhyslibQuantumMechanics.ManyParticles.fieldDag`

The adjoint field `ψ†(r) = ∑_{p ∈ S} ū_p(r) a_p†`.

```lean
def PhyslibQuantumMechanics.ManyParticles.fieldDag.{u_1, u_2, u_3} {A : Type u_1} [Ring A] [Algebra ℂ A]
  {X : Type u_2} {B : Type u_3} (S : Finset B) (u : B → X → ℂ) (ad : B → A) (r : X) : A
```

Definition:

```lean
def fieldDag (S : Finset B) (u : B → X → ℂ) (ad : B → A) (r : X) : A := ∑ p ∈ S, conj (u p r) • ad p
```

### `PhyslibQuantumMechanics.ManyParticles.field_mem`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.field_mem.{u_1, u_2, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {X : Type u_2} {B : Type u_3} {S : Finset B} {u : B → X → ℂ} {a : B → A}
  {V : Submodule ℂ A} (h : ∀ (p : B), a p ∈ V) (r : X) :
  PhyslibQuantumMechanics.ManyParticles.field S u a r ∈ V
```

Hypotheses:

- `h : ∀ (p : B), a p ∈ V`

### `PhyslibQuantumMechanics.ManyParticles.fieldDag_mem`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.fieldDag_mem.{u_1, u_2, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {X : Type u_2} {B : Type u_3} {S : Finset B} {u : B → X → ℂ} {ad : B → A}
  {V : Submodule ℂ A} (h : ∀ (p : B), ad p ∈ V) (r : X) :
  PhyslibQuantumMechanics.ManyParticles.fieldDag S u ad r ∈ V
```

Hypotheses:

- `h : ∀ (p : B), ad p ∈ V`

### `PhyslibQuantumMechanics.ManyParticles.map_sum_mul_sum`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.map_sum_mul_sum.{u_1, u_3, u_4} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {B : Type u_3} {C : Type u_4} (ω : A →ₗ[ℂ] ℂ) (S : Finset B) (T : Finset C)
  (c : B → ℂ) (d : C → ℂ) (x : B → A) (y : C → A) :
  ω ((∑ p ∈ S, c p • x p) * ∑ q ∈ T, d q • y q) = ∑ p ∈ S, ∑ q ∈ T, c p * d q * ω (x p * y q)
```

### `PhyslibQuantumMechanics.ManyParticles.modeCorr`

`G₁` of modes with occupations `n_p`: `∑ n_p ū_p(r) u_p(r')`.

```lean
def PhyslibQuantumMechanics.ManyParticles.modeCorr.{u_2, u_3} {X : Type u_2} {B : Type u_3}
  (S : Finset B) (n : B → ℝ) (u : B → X → ℂ) (r r' : X) : ℂ
```

Definition:

```lean
def modeCorr (S : Finset B) (n : B → ℝ) (u : B → X → ℂ) (r r' : X) : ℂ :=
  ∑ p ∈ S, ((n p : ℝ) : ℂ) * (conj (u p r) * u p r')
```

### `PhyslibQuantumMechanics.ManyParticles.modeDens`

The density of modes with occupations `n_p`: `∑ n_p |u_p(r)|²`.

```lean
def PhyslibQuantumMechanics.ManyParticles.modeDens.{u_2, u_3} {X : Type u_2} {B : Type u_3}
  (S : Finset B) (n : B → ℝ) (u : B → X → ℂ) (r : X) : ℝ
```

Definition:

```lean
noncomputable def modeDens (S : Finset B) (n : B → ℝ) (u : B → X → ℂ) (r : X) : ℝ := ∑ p ∈ S, n p * ‖u p r‖ ^ 2
```

### `PhyslibQuantumMechanics.ManyParticles.modeCorr_self`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.modeCorr_self.{u_2, u_3} {X : Type u_2} {B : Type u_3}
  (S : Finset B) (n : B → ℝ) (u : B → X → ℂ) (r : X) :
  PhyslibQuantumMechanics.ManyParticles.modeCorr S n u r r =
    ↑(PhyslibQuantumMechanics.ManyParticles.modeDens S n u r)
```

### `PhyslibQuantumMechanics.ManyParticles.modeCorr_conj`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.modeCorr_conj.{u_2, u_3} {X : Type u_2} {B : Type u_3}
  (S : Finset B) (n : B → ℝ) (u : B → X → ℂ) (r r' : X) :
  PhyslibQuantumMechanics.ManyParticles.modeCorr S n u r r' =
    (starRingEnd ℂ) (PhyslibQuantumMechanics.ManyParticles.modeCorr S n u r' r)
```

### `PhyslibQuantumMechanics.ManyParticles.normSq_modeCorr_le`

`|G₁(r, r')|² ≤ ρ(r) ρ(r')`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.normSq_modeCorr_le.{u_2, u_3} {X : Type u_2} {B : Type u_3}
  (S : Finset B) {n : B → ℝ} (hn : ∀ (p : B), 0 ≤ n p) (u : B → X → ℂ) (r r' : X) :
  ‖PhyslibQuantumMechanics.ManyParticles.modeCorr S n u r r'‖ ^ 2 ≤
    PhyslibQuantumMechanics.ManyParticles.modeDens S n u r *
      PhyslibQuantumMechanics.ManyParticles.modeDens S n u r'
```

Hypotheses:

- `hn : ∀ (p : B), 0 ≤ n p`

### `PhyslibQuantumMechanics.ManyParticles.modeG1`

`g₁` of modes with occupations `n_p`.

```lean
def PhyslibQuantumMechanics.ManyParticles.modeG1.{u_2, u_3} {X : Type u_2} {B : Type u_3} (S : Finset B)
  (n : B → ℝ) (u : B → X → ℂ) (r r' : X) : ℂ
```

Definition:

```lean
noncomputable def modeG1 (S : Finset B) (n : B → ℝ) (u : B → X → ℂ) (r r' : X) : ℂ :=
  modeCorr S n u r r' / (√(modeDens S n u r * modeDens S n u r') : ℝ)
```

### `PhyslibQuantumMechanics.ManyParticles.norm_modeG1_le_one`

**`|g₁| ≤ 1`.**

```lean
theorem PhyslibQuantumMechanics.ManyParticles.norm_modeG1_le_one.{u_2, u_3} {X : Type u_2} {B : Type u_3}
  (S : Finset B) {n : B → ℝ} (hn : ∀ (p : B), 0 ≤ n p) (u : B → X → ℂ) (r r' : X) :
  ‖PhyslibQuantumMechanics.ManyParticles.modeG1 S n u r r'‖ ≤ 1
```

Hypotheses:

- `hn : ∀ (p : B), 0 ≤ n p`

### `PhyslibQuantumMechanics.ManyParticles.modeG1_self`

`g₁(r, r) = 1`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.modeG1_self.{u_2, u_3} {X : Type u_2} {B : Type u_3}
  {S : Finset B} {n : B → ℝ} {u : B → X → ℂ} {r : X}
  (hr : 0 < PhyslibQuantumMechanics.ManyParticles.modeDens S n u r) :
  PhyslibQuantumMechanics.ManyParticles.modeG1 S n u r r = 1
```

Hypotheses:

- `hr : 0 < PhyslibQuantumMechanics.ManyParticles.modeDens S n u r`

## C. The thermal state

### `PhyslibQuantumMechanics.ManyParticles.IsThermal.occ`

The occupation `n_p = x_p/(1 - ε x_p)`.

```lean
def PhyslibQuantumMechanics.ManyParticles.IsThermal.occ.{u_3} {B : Type u_3} (ε : ℝ) (x : B → ℝ)
  (p : B) : ℝ
```

Definition:

```lean
noncomputable def occ (ε : ℝ) (x : B → ℝ) (p : B) : ℝ := x p / (1 - ε * x p)
```

### `PhyslibQuantumMechanics.ManyParticles.IsThermal.corr1_field`

**`G₁` of a thermal state** is `∑ n_p ū_p(r) u_p(r')`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsThermal.corr1_field.{u_1, u_2, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {X : Type u_2} {B : Type u_3} [DecidableEq B] {ε : ℝ} {a ad : B → A} {x : B → ℝ}
  {ω : A →ₗ[ℂ] ℂ} {S : Finset B} {u : B → X → ℂ}
  (h : PhyslibQuantumMechanics.ManyParticles.IsThermal (↑ε) a ad (fun p => ↑(x p)) ω) (r r' : X) :
  PhyslibQuantumMechanics.ManyParticles.corr1 ω
      (PhyslibQuantumMechanics.ManyParticles.fieldDag S u ad)
      (PhyslibQuantumMechanics.ManyParticles.field S u a) r r' =
    PhyslibQuantumMechanics.ManyParticles.modeCorr S
      (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ ε x) u r r'
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsThermal (↑ε) a ad (fun p => ↑(x p)) ω`

### `PhyslibQuantumMechanics.ManyParticles.IsThermal.dens_field`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsThermal.dens_field.{u_1, u_2, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {X : Type u_2} {B : Type u_3} [DecidableEq B] {ε : ℝ} {a ad : B → A} {x : B → ℝ}
  {ω : A →ₗ[ℂ] ℂ} {S : Finset B} {u : B → X → ℂ}
  (h : PhyslibQuantumMechanics.ManyParticles.IsThermal (↑ε) a ad (fun p => ↑(x p)) ω) (r : X) :
  PhyslibQuantumMechanics.ManyParticles.dens ω
      (PhyslibQuantumMechanics.ManyParticles.fieldDag S u ad)
      (PhyslibQuantumMechanics.ManyParticles.field S u a) r =
    PhyslibQuantumMechanics.ManyParticles.modeDens S
      (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ ε x) u r
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsThermal (↑ε) a ad (fun p => ↑(x p)) ω`

### `PhyslibQuantumMechanics.ManyParticles.IsThermal.g1_field`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsThermal.g1_field.{u_1, u_2, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {X : Type u_2} {B : Type u_3} [DecidableEq B] {ε : ℝ} {a ad : B → A} {x : B → ℝ}
  {ω : A →ₗ[ℂ] ℂ} {S : Finset B} {u : B → X → ℂ}
  (h : PhyslibQuantumMechanics.ManyParticles.IsThermal (↑ε) a ad (fun p => ↑(x p)) ω) (r r' : X) :
  PhyslibQuantumMechanics.ManyParticles.g1 ω (PhyslibQuantumMechanics.ManyParticles.fieldDag S u ad)
      (PhyslibQuantumMechanics.ManyParticles.field S u a) r r' =
    PhyslibQuantumMechanics.ManyParticles.modeG1 S
      (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ ε x) u r r'
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsThermal (↑ε) a ad (fun p => ↑(x p)) ω`

### `PhyslibQuantumMechanics.ManyParticles.IsThermal.ann_ann_field`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsThermal.ann_ann_field.{u_1, u_2, u_3} {A : Type u_1}
  [Ring A] [Algebra ℂ A] {X : Type u_2} {B : Type u_3} [DecidableEq B] {ε : ℝ} {a ad : B → A}
  {x : B → ℝ} {ω : A →ₗ[ℂ] ℂ} {S : Finset B} {u : B → X → ℂ}
  (h : PhyslibQuantumMechanics.ManyParticles.IsThermal (↑ε) a ad (fun p => ↑(x p)) ω) (r r' : X) :
  ω
      (PhyslibQuantumMechanics.ManyParticles.field S u a r *
        PhyslibQuantumMechanics.ManyParticles.field S u a r') =
    0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsThermal (↑ε) a ad (fun p => ↑(x p)) ω`

### `PhyslibQuantumMechanics.ManyParticles.IsThermal.cre_cre_field`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsThermal.cre_cre_field.{u_1, u_2, u_3} {A : Type u_1}
  [Ring A] [Algebra ℂ A] {X : Type u_2} {B : Type u_3} [DecidableEq B] {ε : ℝ} {a ad : B → A}
  {x : B → ℝ} {ω : A →ₗ[ℂ] ℂ} {S : Finset B} {u : B → X → ℂ}
  (h : PhyslibQuantumMechanics.ManyParticles.IsThermal (↑ε) a ad (fun p => ↑(x p)) ω) (r r' : X) :
  ω
      (PhyslibQuantumMechanics.ManyParticles.fieldDag S u ad r *
        PhyslibQuantumMechanics.ManyParticles.fieldDag S u ad r') =
    0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsThermal (↑ε) a ad (fun p => ↑(x p)) ω`

### `PhyslibQuantumMechanics.ManyParticles.IsThermal.field_mem_span`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsThermal.field_mem_span.{u_1, u_2, u_3} {A : Type u_1}
  [Ring A] [Algebra ℂ A] {X : Type u_2} {B : Type u_3} {a ad : B → A} {S : Finset B} {u : B → X → ℂ}
  (r : X) :
  PhyslibQuantumMechanics.ManyParticles.field S u a r ∈
    Submodule.span ℂ (Set.range a ∪ Set.range ad)
```

### `PhyslibQuantumMechanics.ManyParticles.IsThermal.fieldDag_mem_span`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsThermal.fieldDag_mem_span.{u_1, u_2, u_3} {A : Type u_1}
  [Ring A] [Algebra ℂ A] {X : Type u_2} {B : Type u_3} {a ad : B → A} {S : Finset B} {u : B → X → ℂ}
  (r : X) :
  PhyslibQuantumMechanics.ManyParticles.fieldDag S u ad r ∈
    Submodule.span ℂ (Set.range a ∪ Set.range ad)
```

### `PhyslibQuantumMechanics.ManyParticles.IsThermal.g2`

**Hanbury Brown and Twiss**: in a thermal state `g₂(r, r') = 1 + ε|g₁(r, r')|²`, that is `1 + |g₁|²`
for bosons and `1 - |g₁|²` for fermions.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsThermal.g2.{u_1, u_2, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {X : Type u_2} {B : Type u_3} [DecidableEq B] {ε : ℝ} {a ad : B → A} {x : B → ℝ}
  {ω : A →ₗ[ℂ] ℂ} {S : Finset B} {u : B → X → ℂ}
  (h : PhyslibQuantumMechanics.ManyParticles.IsThermal (↑ε) a ad (fun p => ↑(x p)) ω) {r r' : X}
  (hr :
    0 <
      PhyslibQuantumMechanics.ManyParticles.modeDens S
        (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ ε x) u r)
  (hr' :
    0 <
      PhyslibQuantumMechanics.ManyParticles.modeDens S
        (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ ε x) u r') :
  PhyslibQuantumMechanics.ManyParticles.g2 ω (PhyslibQuantumMechanics.ManyParticles.fieldDag S u ad)
      (PhyslibQuantumMechanics.ManyParticles.field S u a)
      (PhyslibQuantumMechanics.ManyParticles.fieldDag S u ad)
      (PhyslibQuantumMechanics.ManyParticles.field S u a) r r' =
    ↑(1 +
        ε *
          ‖PhyslibQuantumMechanics.ManyParticles.modeG1 S
                (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ ε x) u r r'‖ ^
            2)
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsThermal (↑ε) a ad (fun p => ↑(x p)) ω`
- `hr : 0 < PhyslibQuantumMechanics.ManyParticles.modeDens S (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ ε x) u r`
- `hr' : 0 < PhyslibQuantumMechanics.ManyParticles.modeDens S (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ ε x) u r'`

### `PhyslibQuantumMechanics.ManyParticles.IsThermal.correlation_boson`

**Correlations of order `m`, bosons**: `⟨ψ†(r₁)⋯ψ†(r_m) ψ(r_m)⋯ψ(r₁)⟩` is the permanent of
`G₁(rᵢ, rⱼ)`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsThermal.correlation_boson.{u_1, u_2, u_3} {A : Type u_1}
  [Ring A] [Algebra ℂ A] {X : Type u_2} {B : Type u_3} [DecidableEq B] {a ad : B → A} {x : B → ℝ}
  {ω : A →ₗ[ℂ] ℂ} {S : Finset B} {u : B → X → ℂ}
  (h : PhyslibQuantumMechanics.ManyParticles.IsThermal 1 a ad (fun p => ↑(x p)) ω) {m : ℕ}
  (r : Fin m → X) :
  ω
      ((List.ofFn fun i => PhyslibQuantumMechanics.ManyParticles.fieldDag S u ad (r i)).prod *
        (List.ofFn fun i => PhyslibQuantumMechanics.ManyParticles.field S u a (r i)).reverse.prod) =
    (Matrix.of fun i j =>
        PhyslibQuantumMechanics.ManyParticles.modeCorr S
          (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ 1 x) u (r i) (r j)).permanent
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsThermal 1 a ad (fun p => ↑(x p)) ω`

### `PhyslibQuantumMechanics.ManyParticles.IsThermal.correlation_fermion`

**Correlations of order `m`, fermions**: the determinant of `G₁(rᵢ, rⱼ)`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsThermal.correlation_fermion.{u_1, u_2, u_3} {A : Type u_1}
  [Ring A] [Algebra ℂ A] {X : Type u_2} {B : Type u_3} [DecidableEq B] {a ad : B → A} {x : B → ℝ}
  {ω : A →ₗ[ℂ] ℂ} {S : Finset B} {u : B → X → ℂ}
  (h : PhyslibQuantumMechanics.ManyParticles.IsThermal (-1) a ad (fun p => ↑(x p)) ω) {m : ℕ}
  (r : Fin m → X) :
  ω
      ((List.ofFn fun i => PhyslibQuantumMechanics.ManyParticles.fieldDag S u ad (r i)).prod *
        (List.ofFn fun i => PhyslibQuantumMechanics.ManyParticles.field S u a (r i)).reverse.prod) =
    (Matrix.of fun i j =>
        PhyslibQuantumMechanics.ManyParticles.modeCorr S
          (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ (-1) x) u (r i) (r j)).det
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsThermal (-1) a ad (fun p => ↑(x p)) ω`

### `PhyslibQuantumMechanics.ManyParticles.IsThermal.correlation_boson_same`

**`m` thermal bosons at one point** are found `m!` times more often than independent ones.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsThermal.correlation_boson_same.{u_1, u_2, u_3}
  {A : Type u_1} [Ring A] [Algebra ℂ A] {X : Type u_2} {B : Type u_3} [DecidableEq B] {a ad : B → A}
  {x : B → ℝ} {ω : A →ₗ[ℂ] ℂ} {S : Finset B} {u : B → X → ℂ}
  (h : PhyslibQuantumMechanics.ManyParticles.IsThermal 1 a ad (fun p => ↑(x p)) ω) (m : ℕ) (r : X) :
  ω
      (PhyslibQuantumMechanics.ManyParticles.fieldDag S u ad r ^ m *
        PhyslibQuantumMechanics.ManyParticles.field S u a r ^ m) =
    ↑(↑m.factorial *
        PhyslibQuantumMechanics.ManyParticles.modeDens S
            (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ 1 x) u r ^
          m)
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsThermal 1 a ad (fun p => ↑(x p)) ω`

## D. Many modes

### `PhyslibQuantumMechanics.ManyParticles.modeCorrInf`

`G₁` of infinitely many modes.

```lean
def PhyslibQuantumMechanics.ManyParticles.modeCorrInf.{u_2, u_3} {X : Type u_2} {B : Type u_3}
  (n : B → ℝ) (u : B → X → ℂ) (r r' : X) : ℂ
```

Definition:

```lean
noncomputable def modeCorrInf (n : B → ℝ) (u : B → X → ℂ) (r r' : X) : ℂ :=
  ∑' p, ((n p : ℝ) : ℂ) * (conj (u p r) * u p r')
```

### `PhyslibQuantumMechanics.ManyParticles.modeDensInf`

The density of infinitely many modes.

```lean
def PhyslibQuantumMechanics.ManyParticles.modeDensInf.{u_2, u_3} {X : Type u_2} {B : Type u_3}
  (n : B → ℝ) (u : B → X → ℂ) (r : X) : ℝ
```

Definition:

```lean
noncomputable def modeDensInf (n : B → ℝ) (u : B → X → ℂ) (r : X) : ℝ := ∑' p, n p * ‖u p r‖ ^ 2
```

### `PhyslibQuantumMechanics.ManyParticles.modeG1Inf`

`g₁` of infinitely many modes.

```lean
def PhyslibQuantumMechanics.ManyParticles.modeG1Inf.{u_2, u_3} {X : Type u_2} {B : Type u_3} (n : B → ℝ)
  (u : B → X → ℂ) (r r' : X) : ℂ
```

Definition:

```lean
noncomputable def modeG1Inf (n : B → ℝ) (u : B → X → ℂ) (r r' : X) : ℂ :=
  modeCorrInf n u r r' / (√(modeDensInf n u r * modeDensInf n u r') : ℝ)
```

### `PhyslibQuantumMechanics.ManyParticles.summable_modeCorr`

A finite density at two points makes the sum for `G₁` converge.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.summable_modeCorr.{u_2, u_3} {X : Type u_2} {B : Type u_3}
  {n : B → ℝ} {u : B → X → ℂ} (hn : ∀ (p : B), 0 ≤ n p) {r r' : X}
  (h : Summable fun p => n p * ‖u p r‖ ^ 2) (h' : Summable fun p => n p * ‖u p r'‖ ^ 2) :
  Summable fun p => ↑(n p) * ((starRingEnd ℂ) (u p r) * u p r')
```

Hypotheses:

- `hn : ∀ (p : B), 0 ≤ n p`
- `h : Summable fun p => n p * ‖u p r‖ ^ 2`
- `h' : Summable fun p => n p * ‖u p r'‖ ^ 2`

### `PhyslibQuantumMechanics.ManyParticles.tendsto_modeG1`

`g₁` of the first modes tends to `g₁` of all of them.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.tendsto_modeG1.{u_2, u_3} {X : Type u_2} {B : Type u_3}
  {n : B → ℝ} {u : B → X → ℂ} (hn : ∀ (p : B), 0 ≤ n p) {r r' : X}
  (h : Summable fun p => n p * ‖u p r‖ ^ 2) (h' : Summable fun p => n p * ‖u p r'‖ ^ 2)
  (hr : 0 < PhyslibQuantumMechanics.ManyParticles.modeDensInf n u r)
  (hr' : 0 < PhyslibQuantumMechanics.ManyParticles.modeDensInf n u r') :
  Filter.Tendsto (fun S => PhyslibQuantumMechanics.ManyParticles.modeG1 S n u r r') Filter.atTop
    (nhds (PhyslibQuantumMechanics.ManyParticles.modeG1Inf n u r r'))
```

Hypotheses:

- `hn : ∀ (p : B), 0 ≤ n p`
- `h : Summable fun p => n p * ‖u p r‖ ^ 2`
- `h' : Summable fun p => n p * ‖u p r'‖ ^ 2`
- `hr : 0 < PhyslibQuantumMechanics.ManyParticles.modeDensInf n u r`
- `hr' : 0 < PhyslibQuantumMechanics.ManyParticles.modeDensInf n u r'`

### `PhyslibQuantumMechanics.ManyParticles.eventually_modeDens_pos`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.eventually_modeDens_pos.{u_2, u_3} {X : Type u_2}
  {B : Type u_3} {n : B → ℝ} {u : B → X → ℂ} {r : X} (h : Summable fun p => n p * ‖u p r‖ ^ 2)
  (hr : 0 < PhyslibQuantumMechanics.ManyParticles.modeDensInf n u r) :
  ∀ᶠ (S : Finset B) in Filter.atTop, 0 < PhyslibQuantumMechanics.ManyParticles.modeDens S n u r
```

Hypotheses:

- `h : Summable fun p => n p * ‖u p r‖ ^ 2`
- `hr : 0 < PhyslibQuantumMechanics.ManyParticles.modeDensInf n u r`

### `PhyslibQuantumMechanics.ManyParticles.norm_modeG1Inf_le_one`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.norm_modeG1Inf_le_one.{u_2, u_3} {X : Type u_2} {B : Type u_3}
  {n : B → ℝ} {u : B → X → ℂ} (hn : ∀ (p : B), 0 ≤ n p) {r r' : X}
  (h : Summable fun p => n p * ‖u p r‖ ^ 2) (h' : Summable fun p => n p * ‖u p r'‖ ^ 2)
  (hr : 0 < PhyslibQuantumMechanics.ManyParticles.modeDensInf n u r)
  (hr' : 0 < PhyslibQuantumMechanics.ManyParticles.modeDensInf n u r') :
  ‖PhyslibQuantumMechanics.ManyParticles.modeG1Inf n u r r'‖ ≤ 1
```

Hypotheses:

- `hn : ∀ (p : B), 0 ≤ n p`
- `h : Summable fun p => n p * ‖u p r‖ ^ 2`
- `h' : Summable fun p => n p * ‖u p r'‖ ^ 2`
- `hr : 0 < PhyslibQuantumMechanics.ManyParticles.modeDensInf n u r`
- `hr' : 0 < PhyslibQuantumMechanics.ManyParticles.modeDensInf n u r'`

### `PhyslibQuantumMechanics.ManyParticles.modeCorrInf_self`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.modeCorrInf_self.{u_2, u_3} {X : Type u_2} {B : Type u_3}
  (n : B → ℝ) (u : B → X → ℂ) (r : X) :
  PhyslibQuantumMechanics.ManyParticles.modeCorrInf n u r r =
    ↑(PhyslibQuantumMechanics.ManyParticles.modeDensInf n u r)
```

### `PhyslibQuantumMechanics.ManyParticles.modeG1Inf_self`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.modeG1Inf_self.{u_2, u_3} {X : Type u_2} {B : Type u_3}
  {n : B → ℝ} {u : B → X → ℂ} {r : X}
  (hr : 0 < PhyslibQuantumMechanics.ManyParticles.modeDensInf n u r) :
  PhyslibQuantumMechanics.ManyParticles.modeG1Inf n u r r = 1
```

Hypotheses:

- `hr : 0 < PhyslibQuantumMechanics.ManyParticles.modeDensInf n u r`

### `PhyslibQuantumMechanics.ManyParticles.Fock.thermalG2`

`g₂` of a field of finitely many modes in the thermal state on the Fock space.

```lean
def PhyslibQuantumMechanics.ManyParticles.Fock.thermalG2.{u_2, u_3, u_4} {X : Type u_2} {B : Type u_3}
  {F : Type u_4} (x : B → ℝ) (y : F → ℝ)
  (ψd ψ : X → Module.End ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F)) (r r' : X) : ℂ
```

Definition:

```lean
noncomputable def thermalG2 (x : B → ℝ) (y : F → ℝ) (ψd ψ : X → Module.End ℂ (Fock B F))
    (r r' : X) : ℂ := thermalMean x y (ψd r * ψd r' * ψ r' * ψ r) /
      (thermalMean x y (ψd r * ψ r) * thermalMean x y (ψd r' * ψ r'))
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.g2_bose`

**Bosons bunch**: `g₂(r, r') = 1 + |g₁(r, r')|²` for a field `∑ u_p(r) a_p` in the thermal state on
the Fock space, with the Bose-Einstein occupations `n_p = x_p/(1 - x_p)` in `g₁`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.g2_bose.{u_2, u_3, u_4} {X : Type u_2} {B : Type u_3}
  {F : Type u_4} [DecidableEq B] [LinearOrder F] {x : B → ℝ} {y : F → ℝ}
  (h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y) (S : Finset B) (u : B → X → ℂ)
  {r r' : X}
  (hr :
    0 <
      PhyslibQuantumMechanics.ManyParticles.modeDens S
        (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ 1 x) u r)
  (hr' :
    0 <
      PhyslibQuantumMechanics.ManyParticles.modeDens S
        (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ 1 x) u r') :
  PhyslibQuantumMechanics.ManyParticles.Fock.thermalG2 x y
      (PhyslibQuantumMechanics.ManyParticles.fieldDag S u
        PhyslibQuantumMechanics.ManyParticles.Fock.raise)
      (PhyslibQuantumMechanics.ManyParticles.field S u
        PhyslibQuantumMechanics.ManyParticles.Fock.lower)
      r r' =
    ↑(1 +
        ‖PhyslibQuantumMechanics.ManyParticles.modeG1 S
              (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ 1 x) u r r'‖ ^
          2)
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y`
- `hr : 0 < PhyslibQuantumMechanics.ManyParticles.modeDens S (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ 1 x) u r`
- `hr' : 0 < PhyslibQuantumMechanics.ManyParticles.modeDens S (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ 1 x) u r'`

### `PhyslibQuantumMechanics.ManyParticles.Fock.g2_fermi`

**Fermions keep apart**: `g₂(r, r') = 1 - |g₁(r, r')|²`, with the Fermi-Dirac occupations
`n_k = y_k/(1 + y_k)`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.g2_fermi.{u_2, u_3, u_4} {X : Type u_2} {B : Type u_3}
  {F : Type u_4} [DecidableEq B] [LinearOrder F] {x : B → ℝ} {y : F → ℝ}
  (h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y) (S : Finset F) (u : F → X → ℂ)
  {r r' : X}
  (hr :
    0 <
      PhyslibQuantumMechanics.ManyParticles.modeDens S
        (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ (-1) y) u r)
  (hr' :
    0 <
      PhyslibQuantumMechanics.ManyParticles.modeDens S
        (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ (-1) y) u r') :
  PhyslibQuantumMechanics.ManyParticles.Fock.thermalG2 x y
      (PhyslibQuantumMechanics.ManyParticles.fieldDag S u
        PhyslibQuantumMechanics.ManyParticles.Fock.fill)
      (PhyslibQuantumMechanics.ManyParticles.field S u
        PhyslibQuantumMechanics.ManyParticles.Fock.empty)
      r r' =
    ↑(1 -
        ‖PhyslibQuantumMechanics.ManyParticles.modeG1 S
              (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ (-1) y) u r r'‖ ^
          2)
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y`
- `hr : 0 < PhyslibQuantumMechanics.ManyParticles.modeDens S (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ (-1) y) u r`
- `hr' : 0 < PhyslibQuantumMechanics.ManyParticles.modeDens S (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ (-1) y) u r'`

### `PhyslibQuantumMechanics.ManyParticles.Fock.occ_bose_nonneg`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.occ_bose_nonneg.{u_3, u_4} {B : Type u_3} {F : Type u_4}
  {x : B → ℝ} {y : F → ℝ} (h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y) (p : B) :
  0 ≤ PhyslibQuantumMechanics.ManyParticles.IsThermal.occ 1 x p
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y`

### `PhyslibQuantumMechanics.ManyParticles.Fock.occ_fermi_nonneg`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.occ_fermi_nonneg.{u_3, u_4} {B : Type u_3} {F : Type u_4}
  {x : B → ℝ} {y : F → ℝ} (h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y) (k : F) :
  0 ≤ PhyslibQuantumMechanics.ManyParticles.IsThermal.occ (-1) y k
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y`

### `PhyslibQuantumMechanics.ManyParticles.Fock.tendsto_g2_bose`

**Bunching with infinitely many modes**, as in a trap: as more and more modes are kept in the
field, `g₂(r, r')` tends to `1 + |g₁(r, r')|²` with `g₁` of all modes.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.tendsto_g2_bose.{u_2, u_3, u_4} {X : Type u_2}
  {B : Type u_3} {F : Type u_4} [DecidableEq B] [LinearOrder F] {x : B → ℝ} {y : F → ℝ}
  (h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y) (u : B → X → ℂ) {r r' : X}
  (h1 : Summable fun p => PhyslibQuantumMechanics.ManyParticles.IsThermal.occ 1 x p * ‖u p r‖ ^ 2)
  (h2 : Summable fun p => PhyslibQuantumMechanics.ManyParticles.IsThermal.occ 1 x p * ‖u p r'‖ ^ 2)
  (hr :
    0 <
      PhyslibQuantumMechanics.ManyParticles.modeDensInf
        (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ 1 x) u r)
  (hr' :
    0 <
      PhyslibQuantumMechanics.ManyParticles.modeDensInf
        (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ 1 x) u r') :
  Filter.Tendsto
    (fun S =>
      PhyslibQuantumMechanics.ManyParticles.Fock.thermalG2 x y
        (PhyslibQuantumMechanics.ManyParticles.fieldDag S u
          PhyslibQuantumMechanics.ManyParticles.Fock.raise)
        (PhyslibQuantumMechanics.ManyParticles.field S u
          PhyslibQuantumMechanics.ManyParticles.Fock.lower)
        r r')
    Filter.atTop
    (nhds
      ↑(1 +
          ‖PhyslibQuantumMechanics.ManyParticles.modeG1Inf
                (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ 1 x) u r r'‖ ^
            2))
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y`
- `h1 : Summable fun p => PhyslibQuantumMechanics.ManyParticles.IsThermal.occ 1 x p * ‖u p r‖ ^ 2`
- `h2 : Summable fun p => PhyslibQuantumMechanics.ManyParticles.IsThermal.occ 1 x p * ‖u p r'‖ ^ 2`
- `hr : 0 < PhyslibQuantumMechanics.ManyParticles.modeDensInf (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ 1 x) u r`
- `hr' : 0 < PhyslibQuantumMechanics.ManyParticles.modeDensInf (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ 1 x) u r'`

### `PhyslibQuantumMechanics.ManyParticles.Fock.tendsto_g2_fermi`

**The fermion dip with infinitely many modes**: `g₂(r, r') → 1 - |g₁(r, r')|²`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.tendsto_g2_fermi.{u_2, u_3, u_4} {X : Type u_2}
  {B : Type u_3} {F : Type u_4} [DecidableEq B] [LinearOrder F] {x : B → ℝ} {y : F → ℝ}
  (h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y) (u : F → X → ℂ) {r r' : X}
  (h1 :
    Summable fun p => PhyslibQuantumMechanics.ManyParticles.IsThermal.occ (-1) y p * ‖u p r‖ ^ 2)
  (h2 :
    Summable fun p => PhyslibQuantumMechanics.ManyParticles.IsThermal.occ (-1) y p * ‖u p r'‖ ^ 2)
  (hr :
    0 <
      PhyslibQuantumMechanics.ManyParticles.modeDensInf
        (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ (-1) y) u r)
  (hr' :
    0 <
      PhyslibQuantumMechanics.ManyParticles.modeDensInf
        (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ (-1) y) u r') :
  Filter.Tendsto
    (fun S =>
      PhyslibQuantumMechanics.ManyParticles.Fock.thermalG2 x y
        (PhyslibQuantumMechanics.ManyParticles.fieldDag S u
          PhyslibQuantumMechanics.ManyParticles.Fock.fill)
        (PhyslibQuantumMechanics.ManyParticles.field S u
          PhyslibQuantumMechanics.ManyParticles.Fock.empty)
        r r')
    Filter.atTop
    (nhds
      ↑(1 -
          ‖PhyslibQuantumMechanics.ManyParticles.modeG1Inf
                (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ (-1) y) u r r'‖ ^
            2))
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y`
- `h1 : Summable fun p => PhyslibQuantumMechanics.ManyParticles.IsThermal.occ (-1) y p * ‖u p r‖ ^ 2`
- `h2 : Summable fun p => PhyslibQuantumMechanics.ManyParticles.IsThermal.occ (-1) y p * ‖u p r'‖ ^ 2`
- `hr : 0 < PhyslibQuantumMechanics.ManyParticles.modeDensInf (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ (-1) y) u r`
- `hr' : 0 < PhyslibQuantumMechanics.ManyParticles.modeDensInf (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ (-1) y) u r'`

## E. The paired state

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc`

The number of particles `n_k = |t_k|²/(1 - ε|t_k|²)` in each mode of the pair `k`.

```lean
def PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc.{u_3} {K : Type u_3} (ε : ℝ) (t : K → ℂ)
  (k : K) : ℝ
```

Definition:

```lean
noncomputable def pairOcc (ε : ℝ) (t : K → ℂ) (k : K) : ℝ := ‖t k‖ ^ 2 / (1 - ε * ‖t k‖ ^ 2)
```

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.pairMean`

The amplitude `m_k = t_k/(1 - ε|t_k|²)` of the pair `k`, `|m_k|² = n_k(1 + εn_k)`.

```lean
def PhyslibQuantumMechanics.ManyParticles.IsPaired.pairMean.{u_3} {K : Type u_3} (ε : ℝ) (t : K → ℂ)
  (k : K) : ℂ
```

Definition:

```lean
noncomputable def pairMean (ε : ℝ) (t : K → ℂ) (k : K) : ℂ := t k / ((1 - ε * ‖t k‖ ^ 2 : ℝ) : ℂ)
```

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.pairAmp`

The pair amplitude `M(r, r') = ∑ m_k f_k(r) h_k(r')`.

```lean
def PhyslibQuantumMechanics.ManyParticles.IsPaired.pairAmp.{u_2, u_3} {X : Type u_2} {K : Type u_3}
  (S : Finset K) (m : K → ℂ) (f h : K → X → ℂ) (r r' : X) : ℂ
```

Definition:

```lean
noncomputable def pairAmp (S : Finset K) (m : K → ℂ) (f h : K → X → ℂ) (r r' : X) : ℂ :=
  ∑ k ∈ S, m k * (f k r * h k r')
```

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.normSq_pairMean`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.normSq_pairMean.{u_1, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {K : Type u_3} [DecidableEq K] {ε : ℝ} {a ad b bd : K → A} {t : K → ℂ}
  {ω : A →ₗ[ℂ] ℂ} (hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω) (k : K) :
  ‖PhyslibQuantumMechanics.ManyParticles.IsPaired.pairMean ε t k‖ ^ 2 =
    PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t k *
      (1 + ε * PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t k)
```

Hypotheses:

- `hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.corr1_A`

`G₁` of one side: as in a thermal state with the occupations `n_k`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.corr1_A.{u_1, u_2, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {X : Type u_2} {K : Type u_3} [DecidableEq K] {ε : ℝ} {a ad b bd : K → A}
  {t : K → ℂ} {ω : A →ₗ[ℂ] ℂ} {S : Finset K} {f : K → X → ℂ}
  (hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω) (r r' : X) :
  PhyslibQuantumMechanics.ManyParticles.corr1 ω
      (PhyslibQuantumMechanics.ManyParticles.fieldDag S f ad)
      (PhyslibQuantumMechanics.ManyParticles.field S f a) r r' =
    PhyslibQuantumMechanics.ManyParticles.modeCorr S
      (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) f r r'
```

Hypotheses:

- `hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.corr1_B`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.corr1_B.{u_1, u_2, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {X : Type u_2} {K : Type u_3} [DecidableEq K] {ε : ℝ} {a ad b bd : K → A}
  {t : K → ℂ} {ω : A →ₗ[ℂ] ℂ} {S : Finset K} {h : K → X → ℂ}
  (hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω) (r r' : X) :
  PhyslibQuantumMechanics.ManyParticles.corr1 ω
      (PhyslibQuantumMechanics.ManyParticles.fieldDag S h bd)
      (PhyslibQuantumMechanics.ManyParticles.field S h b) r r' =
    PhyslibQuantumMechanics.ManyParticles.modeCorr S
      (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) h r r'
```

Hypotheses:

- `hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.dens_A`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.dens_A.{u_1, u_2, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {X : Type u_2} {K : Type u_3} [DecidableEq K] {ε : ℝ} {a ad b bd : K → A}
  {t : K → ℂ} {ω : A →ₗ[ℂ] ℂ} {S : Finset K} {f : K → X → ℂ}
  (hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω) (r : X) :
  PhyslibQuantumMechanics.ManyParticles.dens ω
      (PhyslibQuantumMechanics.ManyParticles.fieldDag S f ad)
      (PhyslibQuantumMechanics.ManyParticles.field S f a) r =
    PhyslibQuantumMechanics.ManyParticles.modeDens S
      (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) f r
```

Hypotheses:

- `hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.dens_B`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.dens_B.{u_1, u_2, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {X : Type u_2} {K : Type u_3} [DecidableEq K] {ε : ℝ} {a ad b bd : K → A}
  {t : K → ℂ} {ω : A →ₗ[ℂ] ℂ} {S : Finset K} {h : K → X → ℂ}
  (hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω) (r : X) :
  PhyslibQuantumMechanics.ManyParticles.dens ω
      (PhyslibQuantumMechanics.ManyParticles.fieldDag S h bd)
      (PhyslibQuantumMechanics.ManyParticles.field S h b) r =
    PhyslibQuantumMechanics.ManyParticles.modeDens S
      (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) h r
```

Hypotheses:

- `hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.mean_BA`

`⟨ψ_B(r') ψ_A(r)⟩ = M(r, r')`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.mean_BA.{u_1, u_2, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {X : Type u_2} {K : Type u_3} [DecidableEq K] {ε : ℝ} {a ad b bd : K → A}
  {t : K → ℂ} {ω : A →ₗ[ℂ] ℂ} {S : Finset K} {f h : K → X → ℂ}
  (hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω) (r r' : X) :
  ω
      (PhyslibQuantumMechanics.ManyParticles.field S h b r' *
        PhyslibQuantumMechanics.ManyParticles.field S f a r) =
    PhyslibQuantumMechanics.ManyParticles.IsPaired.pairAmp S
      (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairMean ε t) f h r r'
```

Hypotheses:

- `hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.mean_AdBd`

`⟨ψ_A†(r) ψ_B†(r')⟩ = conj M(r, r')`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.mean_AdBd.{u_1, u_2, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {X : Type u_2} {K : Type u_3} [DecidableEq K] {ε : ℝ} {a ad b bd : K → A}
  {t : K → ℂ} {ω : A →ₗ[ℂ] ℂ} {S : Finset K} {f h : K → X → ℂ}
  (hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω) (r r' : X) :
  ω
      (PhyslibQuantumMechanics.ManyParticles.fieldDag S f ad r *
        PhyslibQuantumMechanics.ManyParticles.fieldDag S h bd r') =
    (starRingEnd ℂ)
      (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairAmp S
        (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairMean ε t) f h r r')
```

Hypotheses:

- `hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.pair_density_cross`

**The pair density between the two sides**: `ρ_A(r) ρ_B(r') + |M(r, r')|²`. The first term is the
chance of two unrelated particles, the second that of a true pair.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.pair_density_cross.{u_1, u_2, u_3} {A : Type u_1}
  [Ring A] [Algebra ℂ A] {X : Type u_2} {K : Type u_3} [DecidableEq K] {ε : ℝ} {a ad b bd : K → A}
  {t : K → ℂ} {ω : A →ₗ[ℂ] ℂ} {S : Finset K} {f h : K → X → ℂ}
  (hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω) (r r' : X) :
  ω
      (PhyslibQuantumMechanics.ManyParticles.fieldDag S f ad r *
            PhyslibQuantumMechanics.ManyParticles.fieldDag S h bd r' *
          PhyslibQuantumMechanics.ManyParticles.field S h b r' *
        PhyslibQuantumMechanics.ManyParticles.field S f a r) =
    ↑(PhyslibQuantumMechanics.ManyParticles.modeDens S
            (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) f r *
          PhyslibQuantumMechanics.ManyParticles.modeDens S
            (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) h r' +
        ‖PhyslibQuantumMechanics.ManyParticles.IsPaired.pairAmp S
              (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairMean ε t) f h r r'‖ ^
          2)
```

Hypotheses:

- `hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.g2_cross`

**The peak between the two sides of a pair source**: `g₂ = 1 + |M(r, r')|²/(ρ_A(r) ρ_B(r'))`, for
bosons and for fermions.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.g2_cross.{u_1, u_2, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {X : Type u_2} {K : Type u_3} [DecidableEq K] {ε : ℝ} {a ad b bd : K → A}
  {t : K → ℂ} {ω : A →ₗ[ℂ] ℂ} {S : Finset K} {f h : K → X → ℂ}
  (hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω) {r r' : X}
  (hr :
    0 <
      PhyslibQuantumMechanics.ManyParticles.modeDens S
        (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) f r)
  (hr' :
    0 <
      PhyslibQuantumMechanics.ManyParticles.modeDens S
        (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) h r') :
  PhyslibQuantumMechanics.ManyParticles.g2 ω (PhyslibQuantumMechanics.ManyParticles.fieldDag S f ad)
      (PhyslibQuantumMechanics.ManyParticles.field S f a)
      (PhyslibQuantumMechanics.ManyParticles.fieldDag S h bd)
      (PhyslibQuantumMechanics.ManyParticles.field S h b) r r' =
    ↑(1 +
        ‖PhyslibQuantumMechanics.ManyParticles.IsPaired.pairAmp S
                (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairMean ε t) f h r r'‖ ^
            2 /
          (PhyslibQuantumMechanics.ManyParticles.modeDens S
              (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) f r *
            PhyslibQuantumMechanics.ManyParticles.modeDens S
              (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) h r'))
```

Hypotheses:

- `hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω`
- `hr : 0 < PhyslibQuantumMechanics.ManyParticles.modeDens S (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) f r`
- `hr' : 0 < PhyslibQuantumMechanics.ManyParticles.modeDens S (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) h r'`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.g2_sameA`

**On one side the source looks thermal**: `g₂ = 1 + ε|g₁|²`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.g2_sameA.{u_1, u_2, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {X : Type u_2} {K : Type u_3} [DecidableEq K] {ε : ℝ} {a ad b bd : K → A}
  {t : K → ℂ} {ω : A →ₗ[ℂ] ℂ} {S : Finset K} {f : K → X → ℂ}
  (hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω) {r r' : X}
  (hr :
    0 <
      PhyslibQuantumMechanics.ManyParticles.modeDens S
        (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) f r)
  (hr' :
    0 <
      PhyslibQuantumMechanics.ManyParticles.modeDens S
        (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) f r') :
  PhyslibQuantumMechanics.ManyParticles.g2 ω (PhyslibQuantumMechanics.ManyParticles.fieldDag S f ad)
      (PhyslibQuantumMechanics.ManyParticles.field S f a)
      (PhyslibQuantumMechanics.ManyParticles.fieldDag S f ad)
      (PhyslibQuantumMechanics.ManyParticles.field S f a) r r' =
    ↑(1 +
        ε *
          ‖PhyslibQuantumMechanics.ManyParticles.modeG1 S
                (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) f r r'‖ ^
            2)
```

Hypotheses:

- `hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω`
- `hr : 0 < PhyslibQuantumMechanics.ManyParticles.modeDens S (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) f r`
- `hr' : 0 < PhyslibQuantumMechanics.ManyParticles.modeDens S (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) f r'`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.whole`

The field of both sides together, for atoms that can't be told apart.

```lean
def PhyslibQuantumMechanics.ManyParticles.IsPaired.whole.{u_1, u_2, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {X : Type u_2} {K : Type u_3} (S : Finset K) (f h : K → X → ℂ) (a b : K → A)
  (r : X) : A
```

Definition:

```lean
def whole (S : Finset K) (f h : K → X → ℂ) (a b : K → A) (r : X) : A := field S f a r + field S h b r
```

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.wholeDag`

The adjoint of the field of both sides.

```lean
def PhyslibQuantumMechanics.ManyParticles.IsPaired.wholeDag.{u_1, u_2, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {X : Type u_2} {K : Type u_3} (S : Finset K) (f h : K → X → ℂ) (ad bd : K → A)
  (r : X) : A
```

Definition:

```lean
def wholeDag (S : Finset K) (f h : K → X → ℂ) (ad bd : K → A) (r : X) : A :=
  fieldDag S f ad r + fieldDag S h bd r
```

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.corr1_whole`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.corr1_whole.{u_1, u_2, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {X : Type u_2} {K : Type u_3} [DecidableEq K] {ε : ℝ} {a ad b bd : K → A}
  {t : K → ℂ} {ω : A →ₗ[ℂ] ℂ} {S : Finset K} {f h : K → X → ℂ}
  (hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω) (r r' : X) :
  PhyslibQuantumMechanics.ManyParticles.corr1 ω
      (PhyslibQuantumMechanics.ManyParticles.IsPaired.wholeDag S f h ad bd)
      (PhyslibQuantumMechanics.ManyParticles.IsPaired.whole S f h a b) r r' =
    PhyslibQuantumMechanics.ManyParticles.modeCorr S
        (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) f r r' +
      PhyslibQuantumMechanics.ManyParticles.modeCorr S
        (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) h r r'
```

Hypotheses:

- `hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.mean_AB`

`⟨ψ_A(r) ψ_B(r')⟩ = ε M(r, r')`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.mean_AB.{u_1, u_2, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {X : Type u_2} {K : Type u_3} [DecidableEq K] {ε : ℝ} {a ad b bd : K → A}
  {t : K → ℂ} {ω : A →ₗ[ℂ] ℂ} {S : Finset K} {f h : K → X → ℂ}
  (hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω) (r r' : X) :
  ω
      (PhyslibQuantumMechanics.ManyParticles.field S f a r *
        PhyslibQuantumMechanics.ManyParticles.field S h b r') =
    ↑ε *
      PhyslibQuantumMechanics.ManyParticles.IsPaired.pairAmp S
        (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairMean ε t) f h r r'
```

Hypotheses:

- `hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.mean_whole`

`⟨ψ(r') ψ(r)⟩` for the field of both sides.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.mean_whole.{u_1, u_2, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {X : Type u_2} {K : Type u_3} [DecidableEq K] {ε : ℝ} {a ad b bd : K → A}
  {t : K → ℂ} {ω : A →ₗ[ℂ] ℂ} {S : Finset K} {f h : K → X → ℂ}
  (hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω) (r r' : X) :
  ω
      (PhyslibQuantumMechanics.ManyParticles.IsPaired.whole S f h a b r' *
        PhyslibQuantumMechanics.ManyParticles.IsPaired.whole S f h a b r) =
    PhyslibQuantumMechanics.ManyParticles.IsPaired.pairAmp S
        (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairMean ε t) f h r r' +
      ↑ε *
        PhyslibQuantumMechanics.ManyParticles.IsPaired.pairAmp S
          (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairMean ε t) f h r' r
```

Hypotheses:

- `hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.g2_whole`

**Both peaks at once**, for atoms that can't be told apart: with one field for both sides,
`g₂(r, r') = 1 + ε|g₁(r, r')|² + |⟨ψ(r')ψ(r)⟩|²/(ρ(r)ρ(r'))`. The second term is the peak between
neighbours, the third the peak between partners.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.g2_whole.{u_1, u_2, u_3} {A : Type u_1} [Ring A]
  [Algebra ℂ A] {X : Type u_2} {K : Type u_3} [DecidableEq K] {ε : ℝ} {a ad b bd : K → A}
  {t : K → ℂ} {ω : A →ₗ[ℂ] ℂ} {S : Finset K} {f h : K → X → ℂ}
  (hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω) {r r' : X}
  (hr :
    0 <
      PhyslibQuantumMechanics.ManyParticles.modeDens S
          (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) f r +
        PhyslibQuantumMechanics.ManyParticles.modeDens S
          (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) h r)
  (hr' :
    0 <
      PhyslibQuantumMechanics.ManyParticles.modeDens S
          (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) f r' +
        PhyslibQuantumMechanics.ManyParticles.modeDens S
          (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) h r') :
  PhyslibQuantumMechanics.ManyParticles.g2 ω
      (PhyslibQuantumMechanics.ManyParticles.IsPaired.wholeDag S f h ad bd)
      (PhyslibQuantumMechanics.ManyParticles.IsPaired.whole S f h a b)
      (PhyslibQuantumMechanics.ManyParticles.IsPaired.wholeDag S f h ad bd)
      (PhyslibQuantumMechanics.ManyParticles.IsPaired.whole S f h a b) r r' =
    ↑(1 +
          ε *
            (‖PhyslibQuantumMechanics.ManyParticles.modeCorr S
                      (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) f r r' +
                    PhyslibQuantumMechanics.ManyParticles.modeCorr S
                      (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) h r r'‖ ^
                2 /
              ((PhyslibQuantumMechanics.ManyParticles.modeDens S
                    (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) f r +
                  PhyslibQuantumMechanics.ManyParticles.modeDens S
                    (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) h r) *
                (PhyslibQuantumMechanics.ManyParticles.modeDens S
                    (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) f r' +
                  PhyslibQuantumMechanics.ManyParticles.modeDens S
                    (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) h r'))) +
        ‖PhyslibQuantumMechanics.ManyParticles.IsPaired.pairAmp S
                  (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairMean ε t) f h r r' +
                ↑ε *
                  PhyslibQuantumMechanics.ManyParticles.IsPaired.pairAmp S
                    (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairMean ε t) f h r' r‖ ^
            2 /
          ((PhyslibQuantumMechanics.ManyParticles.modeDens S
                (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) f r +
              PhyslibQuantumMechanics.ManyParticles.modeDens S
                (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) h r) *
            (PhyslibQuantumMechanics.ManyParticles.modeDens S
                (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) f r' +
              PhyslibQuantumMechanics.ManyParticles.modeDens S
                (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) h r')))
```

Hypotheses:

- `hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω`
- `hr : 0 < PhyslibQuantumMechanics.ManyParticles.modeDens S (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) f r + PhyslibQuantumMechanics.ManyParticles.modeDens S (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) h r`
- `hr' : 0 < PhyslibQuantumMechanics.ManyParticles.modeDens S (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) f r' + PhyslibQuantumMechanics.ManyParticles.modeDens S (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) h r'`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.pair_density_A`

The pair density on side `A` at one point: `(1 + ε) ρ²`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.pair_density_A.{u_1, u_2, u_3} {A : Type u_1}
  [Ring A] [Algebra ℂ A] {X : Type u_2} {K : Type u_3} [DecidableEq K] {ε : ℝ} {a ad b bd : K → A}
  {t : K → ℂ} {ω : A →ₗ[ℂ] ℂ} {S : Finset K} {f : K → X → ℂ}
  (hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω) (r : X) :
  ω
      (PhyslibQuantumMechanics.ManyParticles.fieldDag S f ad r *
            PhyslibQuantumMechanics.ManyParticles.fieldDag S f ad r *
          PhyslibQuantumMechanics.ManyParticles.field S f a r *
        PhyslibQuantumMechanics.ManyParticles.field S f a r) =
    ↑((1 + ε) *
        PhyslibQuantumMechanics.ManyParticles.modeDens S
            (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) f r ^
          2)
```

Hypotheses:

- `hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.pair_density_B`

The pair density on side `B` at one point: `(1 + ε) ρ²`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.pair_density_B.{u_1, u_2, u_3} {A : Type u_1}
  [Ring A] [Algebra ℂ A] {X : Type u_2} {K : Type u_3} [DecidableEq K] {ε : ℝ} {a ad b bd : K → A}
  {t : K → ℂ} {ω : A →ₗ[ℂ] ℂ} {S : Finset K} {h : K → X → ℂ}
  (hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω) (r : X) :
  ω
      (PhyslibQuantumMechanics.ManyParticles.fieldDag S h bd r *
            PhyslibQuantumMechanics.ManyParticles.fieldDag S h bd r *
          PhyslibQuantumMechanics.ManyParticles.field S h b r *
        PhyslibQuantumMechanics.ManyParticles.field S h b r) =
    ↑((1 + ε) *
        PhyslibQuantumMechanics.ManyParticles.modeDens S
            (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) h r ^
          2)
```

Hypotheses:

- `hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω`

### Many pairs

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.tendsto_g2_cross`

**The peak between the sides with infinitely many pairs of modes**: as more and more pairs are kept
in the fields, `g₂(r, r')` tends to `1 + |M(r, r')|²/(ρ_A(r) ρ_B(r'))` with the sums over all pairs.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.tendsto_g2_cross.{u_1, u_2, u_3} {A : Type u_1}
  [Ring A] [Algebra ℂ A] {X : Type u_2} {K : Type u_3} [DecidableEq K] {ε : ℝ} {a ad b bd : K → A}
  {t : K → ℂ} {ω : A →ₗ[ℂ] ℂ} {f h : K → X → ℂ}
  (hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω) {r r' : X}
  (h1 :
    Summable fun k => PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t k * ‖f k r‖ ^ 2)
  (h2 :
    Summable fun k => PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t k * ‖h k r'‖ ^ 2)
  (h3 :
    Summable fun k =>
      PhyslibQuantumMechanics.ManyParticles.IsPaired.pairMean ε t k * (f k r * h k r'))
  (hr :
    0 <
      PhyslibQuantumMechanics.ManyParticles.modeDensInf
        (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) f r)
  (hr' :
    0 <
      PhyslibQuantumMechanics.ManyParticles.modeDensInf
        (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) h r') :
  Filter.Tendsto
    (fun S =>
      PhyslibQuantumMechanics.ManyParticles.g2 ω
        (PhyslibQuantumMechanics.ManyParticles.fieldDag S f ad)
        (PhyslibQuantumMechanics.ManyParticles.field S f a)
        (PhyslibQuantumMechanics.ManyParticles.fieldDag S h bd)
        (PhyslibQuantumMechanics.ManyParticles.field S h b) r r')
    Filter.atTop
    (nhds
      ↑(1 +
          ‖∑' (k : K),
                  PhyslibQuantumMechanics.ManyParticles.IsPaired.pairMean ε t k *
                    (f k r * h k r')‖ ^
              2 /
            (PhyslibQuantumMechanics.ManyParticles.modeDensInf
                (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) f r *
              PhyslibQuantumMechanics.ManyParticles.modeDensInf
                (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) h r')))
```

Hypotheses:

- `hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω`
- `h1 : Summable fun k => PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t k * ‖f k r‖ ^ 2`
- `h2 : Summable fun k => PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t k * ‖h k r'‖ ^ 2`
- `h3 : Summable fun k => PhyslibQuantumMechanics.ManyParticles.IsPaired.pairMean ε t k * (f k r * h k r')`
- `hr : 0 < PhyslibQuantumMechanics.ManyParticles.modeDensInf (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) f r`
- `hr' : 0 < PhyslibQuantumMechanics.ManyParticles.modeDensInf (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) h r'`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.tendsto_g2_sameA`

**Neighbours with infinitely many pairs of modes**: on one side `g₂ → 1 + ε|g₁|²`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.tendsto_g2_sameA.{u_1, u_2, u_3} {A : Type u_1}
  [Ring A] [Algebra ℂ A] {X : Type u_2} {K : Type u_3} [DecidableEq K] {ε : ℝ} {a ad b bd : K → A}
  {t : K → ℂ} {ω : A →ₗ[ℂ] ℂ} {f : K → X → ℂ}
  (hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω)
  (hn : ∀ (k : K), 0 ≤ PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t k) {r r' : X}
  (h1 :
    Summable fun k => PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t k * ‖f k r‖ ^ 2)
  (h2 :
    Summable fun k => PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t k * ‖f k r'‖ ^ 2)
  (hr :
    0 <
      PhyslibQuantumMechanics.ManyParticles.modeDensInf
        (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) f r)
  (hr' :
    0 <
      PhyslibQuantumMechanics.ManyParticles.modeDensInf
        (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) f r') :
  Filter.Tendsto
    (fun S =>
      PhyslibQuantumMechanics.ManyParticles.g2 ω
        (PhyslibQuantumMechanics.ManyParticles.fieldDag S f ad)
        (PhyslibQuantumMechanics.ManyParticles.field S f a)
        (PhyslibQuantumMechanics.ManyParticles.fieldDag S f ad)
        (PhyslibQuantumMechanics.ManyParticles.field S f a) r r')
    Filter.atTop
    (nhds
      ↑(1 +
          ε *
            ‖PhyslibQuantumMechanics.ManyParticles.modeG1Inf
                  (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) f r r'‖ ^
              2))
```

Hypotheses:

- `hp : PhyslibQuantumMechanics.ManyParticles.IsPaired (↑ε) a ad b bd t ω`
- `hn : ∀ (k : K), 0 ≤ PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t k`
- `h1 : Summable fun k => PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t k * ‖f k r‖ ^ 2`
- `h2 : Summable fun k => PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t k * ‖f k r'‖ ^ 2`
- `hr : 0 < PhyslibQuantumMechanics.ManyParticles.modeDensInf (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) f r`
- `hr' : 0 < PhyslibQuantumMechanics.ManyParticles.modeDensInf (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc ε t) f r'`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc_lt_norm_pairMean`

`|m_k| > n_k` for bosons: a pair of modes is correlated more strongly than its numbers.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc_lt_norm_pairMean.{u_3} {K : Type u_3}
  {t : K → ℂ} {k : K} (h0 : t k ≠ 0) (h1 : ‖t k‖ < 1) :
  PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc 1 t k <
    ‖PhyslibQuantumMechanics.ManyParticles.IsPaired.pairMean 1 t k‖
```

Hypotheses:

- `h0 : t k ≠ 0`
- `h1 : ‖t k‖ < 1`

### `PhyslibQuantumMechanics.ManyParticles.IsPaired.dens_mul_dens_lt_partner`

**Violation of the classical intensity bound at the partner's place.** For bosons at positive
density, assume matched waves `h_k(r') = conj f_k(r)` and a common phase `c` for all pairs with
`0 < |t_k| < 1` on the selected modes. Then `|M(r, r')|² > ρ_A(r) ρ_B(r')`, the criterion of
`cauchySchwarz_violated_iff`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsPaired.dens_mul_dens_lt_partner.{u_2, u_3} {X : Type u_2}
  {K : Type u_3} {t : K → ℂ} {S : Finset K} {f h : K → X → ℂ} {c : ℂ} (hc : ‖c‖ = 1)
  (h0 : ∀ k ∈ S, t k ≠ 0) (h1 : ∀ k ∈ S, ‖t k‖ < 1) (hph : ∀ k ∈ S, t k = c * ↑‖t k‖) {r r' : X}
  (hm : ∀ k ∈ S, h k r' = (starRingEnd ℂ) (f k r))
  (hr :
    0 <
      PhyslibQuantumMechanics.ManyParticles.modeDens S
        (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc 1 t) f r) :
  PhyslibQuantumMechanics.ManyParticles.modeDens S
        (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc 1 t) f r *
      PhyslibQuantumMechanics.ManyParticles.modeDens S
        (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc 1 t) h r' <
    ‖PhyslibQuantumMechanics.ManyParticles.IsPaired.pairAmp S
          (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairMean 1 t) f h r r'‖ ^
      2
```

Hypotheses:

- `hc : ‖c‖ = 1`
- `h0 : ∀ k ∈ S, t k ≠ 0`
- `h1 : ∀ k ∈ S, ‖t k‖ < 1`
- `hph : ∀ k ∈ S, t k = c * ↑‖t k‖`
- `hm : ∀ k ∈ S, h k r' = (starRingEnd ℂ) (f k r)`
- `hr : 0 < PhyslibQuantumMechanics.ManyParticles.modeDens S (PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc 1 t) f r`

## F. The Cauchy-Schwarz inequality for intensities

### `PhyslibQuantumMechanics.ManyParticles.cauchySchwarz_violated_iff`

**When a pair source breaks the classical bound** `⟨I_A I_B⟩² ≤ ⟨I_A²⟩⟨I_B²⟩`: with `ρ_A`, `ρ_B` the densities and `M` the pair
amplitude, the pair densities `ρ_Aρ_B + |M|²` between the sides and `2ρ²` on each side violate
`G_AB² ≤ G_AA G_BB` exactly when `|M|² > ρ_A ρ_B`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.cauchySchwarz_violated_iff {ρA ρB s : ℝ} (hA : 0 ≤ ρA)
  (hB : 0 ≤ ρB) (hs : 0 ≤ s) : 2 * ρA ^ 2 * (2 * ρB ^ 2) < (ρA * ρB + s) ^ 2 ↔ ρA * ρB < s
```

Hypotheses:

- `hA : 0 ≤ ρA`
- `hB : 0 ≤ ρB`
- `hs : 0 ≤ s`

### `PhyslibQuantumMechanics.ManyParticles.cauchySchwarz_one_pair`

**One pair of boson modes always breaks the bound**: `|M|² = n(1 + n)|f|²|h|²` against
`n²|f|²|h|²`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.cauchySchwarz_one_pair {n c d : ℝ} (hn : 0 < n) (hc : 0 < c)
  (hd : 0 < d) : 2 * (n * c) ^ 2 * (2 * (n * d) ^ 2) < (n * c * (n * d) + n * (1 + n) * (c * d)) ^ 2
```

Hypotheses:

- `hn : 0 < n`
- `hc : 0 < c`
- `hd : 0 < d`
