# Boson bunching and fermion antibunching to every order

Module `PhyslibQuantumMechanics.ManyParticles.Bunching`, source [`PhyslibQuantumMechanics/ManyParticles/Bunching.lean`](../../../PhyslibQuantumMechanics/ManyParticles/Bunching.lean).

## Overview

A detector looks at one mode `A = ∑ᵢ uᵢ aᵢ`, a superposition of the modes `i ∈ s`: an output port of
an interferometer, or a point in the far field of several sources. How often are `m` particles found
there together? The answer is the `m`-th order correlation `⟨(A†)ᵐ Aᵐ⟩ = ‖Aᵐ v‖²`.

## Key results

* `normSq_superpose_pow` : for any number state, `‖Aᵐ v‖²` is the sum over all ways
  `k₁ + k₂ + ⋯ = m` to take the particles from the modes, each with weight
  `(m!/∏ kᵢ!)² ∏ |uᵢ|^{2kᵢ} nᵢ(nᵢ-1)⋯(nᵢ-kᵢ+1)`.
* `normSq_superpose_pow_single` : with one particle in every mode,
  `‖Aᵐ v‖² = (m!)² ∑_T ∏_{i ∈ T} |uᵢ|²` over the sets `T` of `m` modes. Distinguishable particles
  give `m! ∑_T ∏_{i ∈ T} |uᵢ|²`, so bosons are found together `m!` times as often.
* `correlation_single` : with `N` equal weights, `g⁽ᵐ⁾ = m! ∏_{j<m} (1 - j/N)`, for example
  `g⁽²⁾ = 2(1 - 1/N)`; `tendsto_correlation` : it tends to `m!`, the value of thermal light, for
  many sources.
* `normSq_superpose_pow_card` : all `N` bosons in one mode, `‖Aᴺ v‖² / N! = N! ∏ |uᵢ|²`. For `N = 2`
  and a 50:50 splitter this is `1/2` in each port, the Hong-Ou-Mandel effect.
* `FermionModes.superpose_sq` : for fermions `A² = 0`, so two are never found in one mode, whatever
  the state.

## Hypotheses

Every mode starts with a definite number of bosons, with no phase relation between the modes. The
detector resolves the single mode `A`.

### `PhyslibQuantumMechanics.ManyParticles.normSq_sum_of_orthogonal`

Pythagoras for a finite family of pairwise orthogonal vectors.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.normSq_sum_of_orthogonal.{u_3, u_4} {E : Type u_3}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type u_4} (s : Finset ι) (x : ι → E)
  (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℂ (x i) (x j) = 0) : ‖∑ i ∈ s, x i‖ ^ 2 = ∑ i ∈ s, ‖x i‖ ^ 2
```

Hypotheses:

- `h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℂ (x i) (x j) = 0`

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.superpose`

The annihilation operator `A = ∑_{i ∈ s} uᵢ aᵢ` of a superposition of modes.

```lean
def PhyslibQuantumMechanics.ManyParticles.BosonModes.superpose.{u_1, u_3} {B : Type u_1} {E : Type u_3}
  [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (s : Finset B) (u : B → ℂ) :
  Module.End ℂ E
```

Definition:

```lean
def superpose (s : Finset B) (u : B → ℂ) : Module.End ℂ E := ∑ i ∈ s, u i • M.ann i
```

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.superposeCre`

Its adjoint `A† = ∑_{i ∈ s} uᵢ* aᵢ†`.

```lean
def PhyslibQuantumMechanics.ManyParticles.BosonModes.superposeCre.{u_1, u_3} {B : Type u_1}
  {E : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (s : Finset B) (u : B → ℂ) :
  Module.End ℂ E
```

Definition:

```lean
def superposeCre (s : Finset B) (u : B → ℂ) : Module.End ℂ E :=
  ∑ i ∈ s, (starRingEnd ℂ) (u i) • M.cre i
```

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.inner_superposeCre`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.inner_superposeCre.{u_1, u_3} {B : Type u_1}
  {E : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (s : Finset B) (u : B → ℂ) (x y : E) :
  inner ℂ ((M.superposeCre s u) x) y = inner ℂ x ((M.superpose s u) y)
```

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.superpose_mul_superposeCre`

`[A, A†] = ∑ |uᵢ|²`: with normalised coefficients the superposition is again a boson mode.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.superpose_mul_superposeCre.{u_1, u_3}
  {B : Type u_1} {E : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (s : Finset B) (u : B → ℂ) :
  M.superpose s u * M.superposeCre s u =
    M.superposeCre s u * M.superpose s u + ↑(∑ i ∈ s, ‖u i‖ ^ 2) • 1
```

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.commute_ann`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.commute_ann.{u_1, u_3} {B : Type u_1}
  {E : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (p q : B) : Commute (M.ann p) (M.ann q)
```

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.takeOut`

Take `k i` particles out of every mode `i ∈ s`.

```lean
def PhyslibQuantumMechanics.ManyParticles.BosonModes.takeOut.{u_1, u_3} {B : Type u_1} {E : Type u_3}
  [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (s : Finset B) (k : B → ℕ) :
  Module.End ℂ E
```

Definition:

```lean
noncomputable def takeOut (s : Finset B) (k : B → ℕ) : Module.End ℂ E :=
  s.noncommProd (fun i => M.ann i ^ k i) fun i _ j _ _ => (M.commute_ann i j).pow_pow _ _
```

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.takeOut_empty`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.takeOut_empty.{u_1, u_3} {B : Type u_1}
  {E : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (k : B → ℕ) : M.takeOut ∅ k = 1
```

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.takeOut_insert`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.takeOut_insert.{u_1, u_3} {B : Type u_1}
  {E : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) {s : Finset B} {i : B} (hi : i ∉ s)
  (k : B → ℕ) : M.takeOut (insert i s) k = M.ann i ^ k i * M.takeOut s k
```

Hypotheses:

- `hi : i ∉ s`

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.superpose_pow`

The power of a superposition, by the multinomial theorem.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.superpose_pow.{u_1, u_3} {B : Type u_1}
  {E : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (s : Finset B) (u : B → ℂ) (m : ℕ) :
  M.superpose s u ^ m =
    ∑ k ∈ s.piAntidiag m, (↑(Nat.multinomial s k) * ∏ i ∈ s, u i ^ k i) • M.takeOut s k
```

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.takeOut`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.takeOut.{u_1, u_3} {B : Type u_1}
  {E : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E} {v : E} {n : B → ℕ}
  (h : M.HasNumbers v n) (s : Finset B) (k : B → ℕ) :
  (M.HasNumbers ((M.takeOut s k) v) fun i => if i ∈ s then n i - k i else n i) ∧
    ‖(M.takeOut s k) v‖ ^ 2 = (∏ i ∈ s, ↑((n i).descFactorial (k i))) * ‖v‖ ^ 2
```

Hypotheses:

- `h : M.HasNumbers v n`

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.normSq_superpose_pow`

**Correlations of every order in a superposed mode**, for any number state.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.normSq_superpose_pow.{u_1, u_3}
  {B : Type u_1} {E : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E} {v : E} {n : B → ℕ}
  (h : M.HasNumbers v n) (s : Finset B) (u : B → ℂ) (m : ℕ) :
  ‖(M.superpose s u ^ m) v‖ ^ 2 =
    (∑ k ∈ s.piAntidiag m,
        ↑(Nat.multinomial s k) ^ 2 * ∏ i ∈ s, (‖u i‖ ^ 2) ^ k i * ↑((n i).descFactorial (k i))) *
      ‖v‖ ^ 2
```

Hypotheses:

- `h : M.HasNumbers v n`

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.normSq_superpose_pow_single`

**Bunching of `m` bosons from separate modes**: with one particle in every mode of `s`,
`‖Aᵐ v‖² = (m!)² ∑_T ∏_{i ∈ T} |uᵢ|²` over the sets `T ⊆ s` of `m` modes.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.normSq_superpose_pow_single.{u_1, u_3}
  {B : Type u_1} {E : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E} {v : E} {n : B → ℕ}
  (h : M.HasNumbers v n) {s : Finset B} (h1 : ∀ i ∈ s, n i = 1) (u : B → ℂ) (m : ℕ) :
  ‖(M.superpose s u ^ m) v‖ ^ 2 =
    (↑m.factorial ^ 2 * ∑ T ∈ Finset.powersetCard m s, ∏ i ∈ T, ‖u i‖ ^ 2) * ‖v‖ ^ 2
```

Hypotheses:

- `h : M.HasNumbers v n`
- `h1 : ∀ i ∈ s, n i = 1`

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.normSq_superpose_pow_uniform`

With `N` modes of equal weight `|uᵢ|² = w`, `‖Aᵐ v‖² = (m!)² (N choose m) wᵐ`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.normSq_superpose_pow_uniform.{u_1, u_3}
  {B : Type u_1} {E : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E} {v : E} {n : B → ℕ}
  (h : M.HasNumbers v n) {s : Finset B} (h1 : ∀ i ∈ s, n i = 1) {u : B → ℂ} {w : ℝ}
  (hu : ∀ i ∈ s, ‖u i‖ ^ 2 = w) (m : ℕ) :
  ‖(M.superpose s u ^ m) v‖ ^ 2 = ↑m.factorial ^ 2 * (↑(s.card.choose m) * w ^ m) * ‖v‖ ^ 2
```

Hypotheses:

- `h : M.HasNumbers v n`
- `h1 : ∀ i ∈ s, n i = 1`
- `hu : ∀ i ∈ s, ‖u i‖ ^ 2 = w`

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.normSq_superpose_pow_card`

**All bosons in one mode**: with one particle in each of the `N` modes,
`‖Aᴺ v‖² = (N!)² ∏ |uᵢ|²`. For a normalised state and mode, the chance to find all of them in
`A` is this over `N!`, which is `N!` times the value `∏ |uᵢ|²` for distinguishable particles.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.normSq_superpose_pow_card.{u_1, u_3}
  {B : Type u_1} {E : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E} {v : E} {n : B → ℕ}
  (h : M.HasNumbers v n) {s : Finset B} (h1 : ∀ i ∈ s, n i = 1) (u : B → ℂ) :
  ‖(M.superpose s u ^ s.card) v‖ ^ 2 = (↑s.card.factorial ^ 2 * ∏ i ∈ s, ‖u i‖ ^ 2) * ‖v‖ ^ 2
```

Hypotheses:

- `h : M.HasNumbers v n`
- `h1 : ∀ i ∈ s, n i = 1`

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.correlation_single`

**`g⁽ᵐ⁾ = m! ∏_{j<m} (1 - j/N)`** in a mode fed equally by `N` modes with one boson each. For
`m = 2` this is `2(1 - 1/N)`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.HasNumbers.correlation_single.{u_1, u_3}
  {B : Type u_1} {E : Type u_3} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E} {v : E} {n : B → ℕ}
  (h : M.HasNumbers v n) (hv : ‖v‖ = 1) {s : Finset B} (h1 : ∀ i ∈ s, n i = 1) {u : B → ℂ} {w : ℝ}
  (hw : w ≠ 0) (hu : ∀ i ∈ s, ‖u i‖ ^ 2 = w) (hs : s.Nonempty) (m : ℕ) :
  ‖(M.superpose s u ^ m) v‖ ^ 2 / (‖(M.superpose s u) v‖ ^ 2) ^ m =
    ↑m.factorial * ∏ j ∈ Finset.range m, (1 - ↑j / ↑s.card)
```

Hypotheses:

- `h : M.HasNumbers v n`
- `hv : ‖v‖ = 1`
- `h1 : ∀ i ∈ s, n i = 1`
- `hw : w ≠ 0`
- `hu : ∀ i ∈ s, ‖u i‖ ^ 2 = w`
- `hs : s.Nonempty`

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.tendsto_correlation`

**Many weak sources look thermal**: `m! ∏_{j<m} (1 - j/N) → m!` for `N → ∞`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.tendsto_correlation (m : ℕ) :
  Filter.Tendsto (fun N => ↑m.factorial * ∏ j ∈ Finset.range m, (1 - ↑j / ↑N)) Filter.atTop
    (nhds ↑m.factorial)
```

### `PhyslibQuantumMechanics.ManyParticles.FermionModes.superpose_sq`

**Fermions never bunch**: a superposition `A = ∑ uₖ cₖ` of fermion modes has `A² = 0`, so two
fermions are never found in one mode, for any state.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.FermionModes.superpose_sq.{u_2, u_3} {F : Type u_2}
  {E : Type u_3} [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E) (s : Finset F) (u : F → ℂ) :
  (∑ k ∈ s, u k • M.ann k) ^ 2 = 0
```
