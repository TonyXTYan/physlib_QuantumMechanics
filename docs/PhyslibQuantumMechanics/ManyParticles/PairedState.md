# Paired states of bosons and fermions

Module `PhyslibQuantumMechanics.ManyParticles.PairedState`, source [`PhyslibQuantumMechanics/ManyParticles/PairedState.lean`](../../../PhyslibQuantumMechanics/ManyParticles/PairedState.lean).

## Overview

A collision, a down-converting crystal or a pairing interaction fills the modes `a_k` and `b_k` in
pairs. The state is killed by `a_k - t_k b_k†` and `b_k - ε t_k a_k†`. This file shows that Wick's
theorem holds in every such state and builds the states.

For bosons the state is an infinite combination of number states, so the Fock space of finite
combinations in `FockSpace` does not hold it. `SmoothFock` does: its states are the amplitudes `c(n)`
for which `∑ |c(n)|² (N + 1)^k` is finite for every power `k` of the particle number `N`. Every
product of ladder operators is defined on them.

## Key results

* `SmoothFock.modes` : the boson rules hold on `SmoothFock`.
* `isPaired_bose`, `isPaired_fermi` : a normalised vector with `a_k Ω = t_k b_k† Ω` and
  `b_k Ω = ε t_k a_k† Ω` gives a state that satisfies `IsPaired`, hence Wick's theorem.
* `SmoothFock.exists_paired` : **such a boson state exists** for any number of pairs of modes, also
  infinitely many, when `|t_k| < 1` and `∑ |t_k|²` is finite: `Ω ∝ ∑ ∏ t_k^{n_k} |n, n⟩`.
* `exists_paired_fermi` : **such a fermion state exists** for finitely many pairs of modes and any
  `t_k`: `Ω ∝ ∏ (1 + t_k a_k† b_k†)|0⟩`.

## Scope

Each `a_k` is paired with one `b_k`. A general pair state takes this form in its Schmidt modes.

## A. The mean in a pure state

### `PhyslibQuantumMechanics.ManyParticles.vectorMean`

The mean `⟨Ω|X|Ω⟩` as a linear functional of the operator `X`.

```lean
def PhyslibQuantumMechanics.ManyParticles.vectorMean.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (Ω : E) : Module.End ℂ E →ₗ[ℂ] ℂ
```

Definition:

```lean
noncomputable def vectorMean (Ω : E) : Module.End ℂ E →ₗ[ℂ] ℂ where
  toFun X := ⟪Ω, X Ω⟫_ℂ
  map_add' X Y := by rw [LinearMap.add_apply, inner_add_right]
  map_smul' c X := by rw [LinearMap.smul_apply, inner_smul_right]; rfl
```

### `PhyslibQuantumMechanics.ManyParticles.vectorMean_apply`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.vectorMean_apply.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (Ω : E) (X : Module.End ℂ E) :
  (PhyslibQuantumMechanics.ManyParticles.vectorMean Ω) X = inner ℂ Ω (X Ω)
```

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.isLadder`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.isLadder.{u_1, u_3} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {B : Type u_3} [DecidableEq B]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) :
  PhyslibQuantumMechanics.ManyParticles.IsLadder 1 M.ann M.cre
```

### `PhyslibQuantumMechanics.ManyParticles.FermionModes.isLadder`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.FermionModes.isLadder.{u_1, u_3} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {F : Type u_3} [DecidableEq F]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes F E) :
  PhyslibQuantumMechanics.ManyParticles.IsLadder (-1) M.ann M.cre
```

### `PhyslibQuantumMechanics.ManyParticles.isPaired_bose`

**A pure state of bosons filled in pairs** satisfies the rules of `IsPaired`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.isPaired_bose.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {K : Type u_2} [DecidableEq K]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes (K ⊕ K) E) {t : K → ℂ} {Ω : E}
  (hΩ : ‖Ω‖ = 1) (ha : ∀ (k : K), (M.ann (Sum.inl k)) Ω = t k • (M.cre (Sum.inr k)) Ω)
  (hb : ∀ (k : K), (M.ann (Sum.inr k)) Ω = t k • (M.cre (Sum.inl k)) Ω)
  (ht : ∀ (k : K), ‖t k‖ < 1) :
  PhyslibQuantumMechanics.ManyParticles.IsPaired 1 (fun k => M.ann (Sum.inl k))
    (fun k => M.cre (Sum.inl k)) (fun k => M.ann (Sum.inr k)) (fun k => M.cre (Sum.inr k)) t
    (PhyslibQuantumMechanics.ManyParticles.vectorMean Ω)
```

Hypotheses:

- `hΩ : ‖Ω‖ = 1`
- `ha : ∀ (k : K), (M.ann (Sum.inl k)) Ω = t k • (M.cre (Sum.inr k)) Ω`
- `hb : ∀ (k : K), (M.ann (Sum.inr k)) Ω = t k • (M.cre (Sum.inl k)) Ω`
- `ht : ∀ (k : K), ‖t k‖ < 1`

### `PhyslibQuantumMechanics.ManyParticles.isPaired_fermi`

**A pure state of fermions filled in pairs** satisfies the rules of `IsPaired`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.isPaired_fermi.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Type u_2} [DecidableEq K]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes (K ⊕ K) E) {t : K → ℂ} {Ω : E}
  (hΩ : ‖Ω‖ = 1) (ha : ∀ (k : K), (M.ann (Sum.inl k)) Ω = t k • (M.cre (Sum.inr k)) Ω)
  (hb : ∀ (k : K), (M.ann (Sum.inr k)) Ω = -(t k • (M.cre (Sum.inl k)) Ω)) :
  PhyslibQuantumMechanics.ManyParticles.IsPaired (-1) (fun k => M.ann (Sum.inl k))
    (fun k => M.cre (Sum.inl k)) (fun k => M.ann (Sum.inr k)) (fun k => M.cre (Sum.inr k)) t
    (PhyslibQuantumMechanics.ManyParticles.vectorMean Ω)
```

Hypotheses:

- `hΩ : ‖Ω‖ = 1`
- `ha : ∀ (k : K), (M.ann (Sum.inl k)) Ω = t k • (M.cre (Sum.inr k)) Ω`
- `hb : ∀ (k : K), (M.ann (Sum.inr k)) Ω = -(t k • (M.cre (Sum.inl k)) Ω)`

## B. The paired state of fermions

### `PhyslibQuantumMechanics.ManyParticles.pairUp`

`∏ (1 + t_k a_k† b_k†)` over the pairs in a list, applied to `v`.

```lean
def PhyslibQuantumMechanics.ManyParticles.pairUp.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {K : Type u_2} [DecidableEq K]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes (K ⊕ K) E) (t : K → ℂ) (v : E) :
  List K → E
```

Definition:

```lean
noncomputable def pairUp (M : FermionModes (K ⊕ K) E) (t : K → ℂ) (v : E) : List K → E
  | [] => v
  | k :: l => pairUp M t v l +
      t k • M.cre (Sum.inl k) (M.cre (Sum.inr k) (pairUp M t v l))
```

### `PhyslibQuantumMechanics.ManyParticles.FermionModes.ann_pair`

Two sign changes cancel: an operator of another mode passes a pair.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.FermionModes.ann_pair.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Type u_2} [DecidableEq K]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes (K ⊕ K) E) {i j k : K ⊕ K} (h1 : i ≠ j)
  (h2 : i ≠ k) (u : E) : (M.ann i) ((M.cre j) ((M.cre k) u)) = (M.cre j) ((M.cre k) ((M.ann i) u))
```

Hypotheses:

- `h1 : i ≠ j`
- `h2 : i ≠ k`

### `PhyslibQuantumMechanics.ManyParticles.FermionModes.cre_pair`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.FermionModes.cre_pair.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Type u_2} [DecidableEq K]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes (K ⊕ K) E) (i j k : K ⊕ K) (u : E) :
  (M.cre i) ((M.cre j) ((M.cre k) u)) = (M.cre j) ((M.cre k) ((M.cre i) u))
```

### `PhyslibQuantumMechanics.ManyParticles.pairUp_of_notMem`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.pairUp_of_notMem.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Type u_2} [DecidableEq K]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes (K ⊕ K) E) (t : K → ℂ) {v : E}
  (hv : ∀ (i : K ⊕ K), (M.ann i) v = 0) (l : List K) (j : K ⊕ K) :
  (∀ k ∈ l, j ≠ Sum.inl k ∧ j ≠ Sum.inr k) →
    (M.ann j) (PhyslibQuantumMechanics.ManyParticles.pairUp M t v l) = 0
```

Hypotheses:

- `hv : ∀ (i : K ⊕ K), (M.ann i) v = 0`
- `∀ k ∈ l, j ≠ Sum.inl k ∧ j ≠ Sum.inr k`

### `PhyslibQuantumMechanics.ManyParticles.pairUp_ann`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.pairUp_ann.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {K : Type u_2} [DecidableEq K]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes (K ⊕ K) E) (t : K → ℂ) {v : E}
  (hv : ∀ (i : K ⊕ K), (M.ann i) v = 0) (l : List K) :
  l.Nodup →
    ∀ j ∈ l,
      (M.ann (Sum.inl j)) (PhyslibQuantumMechanics.ManyParticles.pairUp M t v l) =
          t j • (M.cre (Sum.inr j)) (PhyslibQuantumMechanics.ManyParticles.pairUp M t v l) ∧
        (M.ann (Sum.inr j)) (PhyslibQuantumMechanics.ManyParticles.pairUp M t v l) =
          -(t j • (M.cre (Sum.inl j)) (PhyslibQuantumMechanics.ManyParticles.pairUp M t v l))
```

Hypotheses:

- `hv : ∀ (i : K ⊕ K), (M.ann i) v = 0`
- `l.Nodup`
- `j ∈ l`

### `PhyslibQuantumMechanics.ManyParticles.norm_le_pairUp`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.norm_le_pairUp.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Type u_2} [DecidableEq K]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes (K ⊕ K) E) (t : K → ℂ) {v : E}
  (hv : ∀ (i : K ⊕ K), (M.ann i) v = 0) (l : List K) :
  l.Nodup → ‖v‖ ≤ ‖PhyslibQuantumMechanics.ManyParticles.pairUp M t v l‖
```

Hypotheses:

- `hv : ∀ (i : K ⊕ K), (M.ann i) v = 0`
- `l.Nodup`

### `PhyslibQuantumMechanics.ManyParticles.exists_paired_fermi`

**The paired state of fermions exists**, for finitely many pairs of modes and any pair
amplitudes, on every space that has a vacuum.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.exists_paired_fermi.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Type u_2} [DecidableEq K]
  (M : PhyslibQuantumMechanics.ManyParticles.FermionModes (K ⊕ K) E) (t : K → ℂ) {v : E} [Fintype K]
  (hv : ∀ (i : K ⊕ K), (M.ann i) v = 0) (hv0 : v ≠ 0) :
  ∃ Ω,
    ‖Ω‖ = 1 ∧
      (∀ (k : K), (M.ann (Sum.inl k)) Ω = t k • (M.cre (Sum.inr k)) Ω) ∧
        ∀ (k : K), (M.ann (Sum.inr k)) Ω = -(t k • (M.cre (Sum.inl k)) Ω)
```

Hypotheses:

- `hv : ∀ (i : K ⊕ K), (M.ann i) v = 0`
- `hv0 : v ≠ 0`

## C. A Fock space on which every product of ladder operators is defined

### `PhyslibQuantumMechanics.ManyParticles.size`

The number of particles.

```lean
def PhyslibQuantumMechanics.ManyParticles.size.{u_1} {B : Type u_1} (n : B →₀ ℕ) : ℕ
```

Definition:

```lean
def size (n : B →₀ ℕ) : ℕ := n.sum fun _ k => k
```

### `PhyslibQuantumMechanics.ManyParticles.le_size`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.le_size.{u_1} {B : Type u_1} (n : B →₀ ℕ) (p : B) :
  n p ≤ PhyslibQuantumMechanics.ManyParticles.size n
```

### `PhyslibQuantumMechanics.ManyParticles.size_add_single`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.size_add_single.{u_1} {B : Type u_1} (n : B →₀ ℕ) (p : B) :
  PhyslibQuantumMechanics.ManyParticles.size (n + Finsupp.single p 1) =
    PhyslibQuantumMechanics.ManyParticles.size n + 1
```

### `PhyslibQuantumMechanics.ManyParticles.IsSmooth`

The amplitudes for which every power of the particle number has a finite mean.

```lean
def PhyslibQuantumMechanics.ManyParticles.IsSmooth.{u_1} {B : Type u_1} (c : (B →₀ ℕ) → ℂ) : Prop
```

Definition:

```lean
def IsSmooth (c : (B →₀ ℕ) → ℂ) : Prop :=
  ∀ k : ℕ, Summable fun n => ‖c n‖ ^ 2 * ((size n : ℝ) + 1) ^ k
```

### `PhyslibQuantumMechanics.ManyParticles.IsSmooth.memℓp`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsSmooth.memℓp.{u_1} {B : Type u_1} {c : (B →₀ ℕ) → ℂ}
  (h : PhyslibQuantumMechanics.ManyParticles.IsSmooth c) : Memℓp c 2
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.IsSmooth c`

### `PhyslibQuantumMechanics.ManyParticles.IsSmooth.add`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsSmooth.add.{u_1} {B : Type u_1} {c d : (B →₀ ℕ) → ℂ}
  (hc : PhyslibQuantumMechanics.ManyParticles.IsSmooth c)
  (hd : PhyslibQuantumMechanics.ManyParticles.IsSmooth d) :
  PhyslibQuantumMechanics.ManyParticles.IsSmooth (c + d)
```

Hypotheses:

- `hc : PhyslibQuantumMechanics.ManyParticles.IsSmooth c`
- `hd : PhyslibQuantumMechanics.ManyParticles.IsSmooth d`

### `PhyslibQuantumMechanics.ManyParticles.IsSmooth.smul`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.IsSmooth.smul.{u_1} {B : Type u_1} {c : (B →₀ ℕ) → ℂ}
  (hc : PhyslibQuantumMechanics.ManyParticles.IsSmooth c) (r : ℂ) :
  PhyslibQuantumMechanics.ManyParticles.IsSmooth (r • c)
```

Hypotheses:

- `hc : PhyslibQuantumMechanics.ManyParticles.IsSmooth c`

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock`

**The smooth Fock space**: square-summable amplitudes of the number states with finite means of
all powers of the particle number.

```lean
def PhyslibQuantumMechanics.ManyParticles.SmoothFock.{u_2} (B : Type u_2) :
  Submodule ℂ ↥(lp (fun x => ℂ) 2)
```

Definition:

```lean
def SmoothFock (B : Type*) : Submodule ℂ (lp (fun _ : B →₀ ℕ => ℂ) 2) where
  carrier := {c | IsSmooth (c : (B →₀ ℕ) → ℂ)}
  add_mem' hc hd := by
    simp only [Set.mem_ofPred_eq, lp.coeFn_add] at *
    exact hc.add hd
  zero_mem' := fun k => by simp
  smul_mem' r c hc := by
    simp only [Set.mem_ofPred_eq, lp.coeFn_smul] at *
    exact hc.smul r
```

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp`

The amplitude of the number state `n`.

```lean
def PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp.{u_1} {B : Type u_1}
  (c : ↥(PhyslibQuantumMechanics.ManyParticles.SmoothFock B)) (n : B →₀ ℕ) : ℂ
```

Definition:

```lean
def amp (c : SmoothFock B) (n : B →₀ ℕ) : ℂ := (c : lp (fun _ : B →₀ ℕ => ℂ) 2) n
```

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp_smooth`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp_smooth.{u_1} {B : Type u_1}
  (c : ↥(PhyslibQuantumMechanics.ManyParticles.SmoothFock B)) :
  PhyslibQuantumMechanics.ManyParticles.IsSmooth
    (PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp c)
```

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.mk`

The state with given smooth amplitudes.

```lean
def PhyslibQuantumMechanics.ManyParticles.SmoothFock.mk.{u_1} {B : Type u_1} (f : (B →₀ ℕ) → ℂ)
  (hf : PhyslibQuantumMechanics.ManyParticles.IsSmooth f) :
  ↥(PhyslibQuantumMechanics.ManyParticles.SmoothFock B)
```

Definition:

```lean
def mk (f : (B →₀ ℕ) → ℂ) (hf : IsSmooth f) : SmoothFock B := ⟨⟨f, hf.memℓp⟩, hf⟩
```

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp_mk`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp_mk.{u_1} {B : Type u_1} (f : (B →₀ ℕ) → ℂ)
  (hf : PhyslibQuantumMechanics.ManyParticles.IsSmooth f) :
  PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp
      (PhyslibQuantumMechanics.ManyParticles.SmoothFock.mk f hf) =
    f
```

Hypotheses:

- `hf : PhyslibQuantumMechanics.ManyParticles.IsSmooth f`

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.ext_amp`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.SmoothFock.ext_amp.{u_1} {B : Type u_1}
  {c d : ↥(PhyslibQuantumMechanics.ManyParticles.SmoothFock B)}
  (h :
    ∀ (n : B →₀ ℕ),
      PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp c n =
        PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp d n) :
  c = d
```

Hypotheses:

- `h : ∀ (n : B →₀ ℕ), PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp c n = PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp d n`

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp_add`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp_add.{u_1} {B : Type u_1}
  (c d : ↥(PhyslibQuantumMechanics.ManyParticles.SmoothFock B)) (n : B →₀ ℕ) :
  PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp (c + d) n =
    PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp c n +
      PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp d n
```

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp_smul`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp_smul.{u_1} {B : Type u_1} (r : ℂ)
  (c : ↥(PhyslibQuantumMechanics.ManyParticles.SmoothFock B)) (n : B →₀ ℕ) :
  PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp (r • c) n =
    r * PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp c n
```

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp_zero`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp_zero.{u_1} {B : Type u_1} (n : B →₀ ℕ) :
  PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp 0 n = 0
```

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.inner_eq`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.SmoothFock.inner_eq.{u_1} {B : Type u_1}
  (c d : ↥(PhyslibQuantumMechanics.ManyParticles.SmoothFock B)) :
  inner ℂ c d =
    ∑' (n : B →₀ ℕ),
      PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp d n *
        (starRingEnd ℂ) (PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp c n)
```

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.add_single_injective`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.SmoothFock.add_single_injective.{u_1} {B : Type u_1} (p : B) :
  Function.Injective fun n => n + Finsupp.single p 1
```

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.mem_range_add_single`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.SmoothFock.mem_range_add_single.{u_1} {B : Type u_1} {p : B}
  {n : B →₀ ℕ} (h : n p ≠ 0) : n - Finsupp.single p 1 + Finsupp.single p 1 = n
```

Hypotheses:

- `h : n p ≠ 0`

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.smooth_lower`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.SmoothFock.smooth_lower.{u_1} {B : Type u_1}
  {c : (B →₀ ℕ) → ℂ} (hc : PhyslibQuantumMechanics.ManyParticles.IsSmooth c) (p : B) :
  PhyslibQuantumMechanics.ManyParticles.IsSmooth fun n =>
    ↑√(↑(n p) + 1) * c (n + Finsupp.single p 1)
```

Hypotheses:

- `hc : PhyslibQuantumMechanics.ManyParticles.IsSmooth c`

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.smooth_raise`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.SmoothFock.smooth_raise.{u_1} {B : Type u_1}
  {c : (B →₀ ℕ) → ℂ} (hc : PhyslibQuantumMechanics.ManyParticles.IsSmooth c) (p : B) :
  PhyslibQuantumMechanics.ManyParticles.IsSmooth fun n => ↑√↑(n p) * c (n - Finsupp.single p 1)
```

Hypotheses:

- `hc : PhyslibQuantumMechanics.ManyParticles.IsSmooth c`

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.lower`

`a_p`: `(a_p c)(n) = √(n_p + 1) c(n + 1_p)`.

```lean
def PhyslibQuantumMechanics.ManyParticles.SmoothFock.lower.{u_1} {B : Type u_1} (p : B) :
  Module.End ℂ ↥(PhyslibQuantumMechanics.ManyParticles.SmoothFock B)
```

Definition:

```lean
noncomputable def lower (p : B) : Module.End ℂ (SmoothFock B) where
  toFun c := mk _ (smooth_lower (amp_smooth c) p)
  map_add' c d := ext_amp fun n => by simp only [amp_mk, amp_add]; ring
  map_smul' r c := ext_amp fun n => by simp only [amp_mk, amp_smul, RingHom.id_apply]; ring
```

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.raise`

`a_p†`: `(a_p† c)(n) = √n_p c(n - 1_p)`.

```lean
def PhyslibQuantumMechanics.ManyParticles.SmoothFock.raise.{u_1} {B : Type u_1} (p : B) :
  Module.End ℂ ↥(PhyslibQuantumMechanics.ManyParticles.SmoothFock B)
```

Definition:

```lean
noncomputable def raise (p : B) : Module.End ℂ (SmoothFock B) where
  toFun c := mk _ (smooth_raise (amp_smooth c) p)
  map_add' c d := ext_amp fun n => by simp only [amp_mk, amp_add]; ring
  map_smul' r c := ext_amp fun n => by simp only [amp_mk, amp_smul, RingHom.id_apply]; ring
```

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp_lower`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp_lower.{u_1} {B : Type u_1} (p : B)
  (c : ↥(PhyslibQuantumMechanics.ManyParticles.SmoothFock B)) (n : B →₀ ℕ) :
  PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp
      ((PhyslibQuantumMechanics.ManyParticles.SmoothFock.lower p) c) n =
    ↑√(↑(n p) + 1) * PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp c (n + Finsupp.single p 1)
```

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp_raise`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp_raise.{u_1} {B : Type u_1} (p : B)
  (c : ↥(PhyslibQuantumMechanics.ManyParticles.SmoothFock B)) (n : B →₀ ℕ) :
  PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp
      ((PhyslibQuantumMechanics.ManyParticles.SmoothFock.raise p) c) n =
    ↑√↑(n p) * PhyslibQuantumMechanics.ManyParticles.SmoothFock.amp c (n - Finsupp.single p 1)
```

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.inner_raise`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.SmoothFock.inner_raise.{u_1} {B : Type u_1} (p : B)
  (c d : ↥(PhyslibQuantumMechanics.ManyParticles.SmoothFock B)) :
  inner ℂ ((PhyslibQuantumMechanics.ManyParticles.SmoothFock.raise p) c) d =
    inner ℂ c ((PhyslibQuantumMechanics.ManyParticles.SmoothFock.lower p) d)
```

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.modes`

**The boson rules hold on the smooth Fock space.**

```lean
def PhyslibQuantumMechanics.ManyParticles.SmoothFock.modes.{u_1} {B : Type u_1} [DecidableEq B] :
  PhyslibQuantumMechanics.ManyParticles.BosonModes B
    ↥(PhyslibQuantumMechanics.ManyParticles.SmoothFock B)
```

Definition:

```lean
noncomputable def modes : BosonModes B (SmoothFock B) where
  ann := lower
  cre := raise
  inner_cre := inner_raise
  ann_cre p q := by
    refine LinearMap.ext fun c => ext_amp fun n => ?_
    rw [LinearMap.add_apply, amp_add, mul_apply_eq_comp, mul_apply_eq_comp, amp_lower,
      amp_raise, amp_raise, amp_lower]
    by_cases h : p = q
    · subst h
      have e1 : n + Finsupp.single p 1 - Finsupp.single p 1 = n := by ext q; simp
      have e2 : (((n + Finsupp.single p 1 : B →₀ ℕ) p : ℕ) : ℝ) = n p + 1 := by simp
      rw [ite_eq_left rfl, one_apply_eq_self, e1, e2, ← mul_assoc, ← mul_assoc,
        ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      by_cases h0 : n p = 0
      · simp [h0]
      · have e3 : (((n - Finsupp.single p 1 : B →₀ ℕ) p : ℕ) : ℝ) + 1 = n p := by
          have : (n - Finsupp.single p 1 : B →₀ ℕ) p = n p - 1 := by simp
          rw [this, Nat.cast_sub (by omega)]; simp
        rw [e3, mem_range_add_single h0, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
        push_cast; ring
    · rw [ite_eq_right h, LinearMap.zero_apply, amp_zero, add_zero]
      have e1 : (n + Finsupp.single p 1 : B →₀ ℕ) q = n q := by simp [h]
      have e2 : (n - Finsupp.single q 1 : B →₀ ℕ) p = n p := by simp [Ne.symm h]
      rw [e1, e2]
      by_cases h0 : n q = 0
      · simp [h0]
      · have e3 : n + Finsupp.single p 1 - Finsupp.single q 1 =
            n - Finsupp.single q 1 + Finsupp.single p 1 := by
          ext r
          by_cases hr : q = r
          · subst hr; simp [h]
          · simp [hr]
        rw [e3]; ring
  ann_ann p q := by
    refine LinearMap.ext fun c => ext_amp fun n => ?_
    simp only [mul_apply_eq_comp, amp_lower]
    by_cases h : p = q
    · rw [h]
    · have e1 : (n + Finsupp.single p 1 : B →₀ ℕ) q = n q := by simp [h]
      have e2 : (n + Finsupp.single q 1 : B →₀ ℕ) p = n p := by simp [Ne.symm h]
      rw [e1, e2, add_right_comm]; ring
```

## D. The paired state of bosons

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.both`

The occupations `n_k` of the pairs, put into both modes of each pair.

```lean
def PhyslibQuantumMechanics.ManyParticles.SmoothFock.both.{u_2} {K : Type u_2} (m : K →₀ ℕ) : K ⊕ K →₀ ℕ
```

Definition:

```lean
noncomputable def both (m : K →₀ ℕ) : K ⊕ K →₀ ℕ := Finsupp.sumElim m m
```

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.both_inl`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.SmoothFock.both_inl.{u_2} {K : Type u_2} (m : K →₀ ℕ)
  (k : K) : (PhyslibQuantumMechanics.ManyParticles.SmoothFock.both m) (Sum.inl k) = m k
```

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.both_inr`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.SmoothFock.both_inr.{u_2} {K : Type u_2} (m : K →₀ ℕ)
  (k : K) : (PhyslibQuantumMechanics.ManyParticles.SmoothFock.both m) (Sum.inr k) = m k
```

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.both_injective`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.SmoothFock.both_injective.{u_2} {K : Type u_2} :
  Function.Injective PhyslibQuantumMechanics.ManyParticles.SmoothFock.both
```

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.size_both`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.SmoothFock.size_both.{u_2} {K : Type u_2} (m : K →₀ ℕ) :
  PhyslibQuantumMechanics.ManyParticles.size
      (PhyslibQuantumMechanics.ManyParticles.SmoothFock.both m) =
    2 * PhyslibQuantumMechanics.ManyParticles.size m
```

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.pairAmpl`

The amplitudes `∏ t_k^{n_k}` of the states with equal numbers in both modes of every pair.

```lean
def PhyslibQuantumMechanics.ManyParticles.SmoothFock.pairAmpl.{u_2} {K : Type u_2} (t : K → ℂ)
  (n : K ⊕ K →₀ ℕ) : ℂ
```

Definition:

```lean
noncomputable def pairAmpl (t : K → ℂ) (n : K ⊕ K →₀ ℕ) : ℂ :=
  if h : ∃ m, both m = n then h.choose.prod fun k j => t k ^ j else 0
```

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.pairAmpl_both`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.SmoothFock.pairAmpl_both.{u_2} {K : Type u_2} (t : K → ℂ)
  (m : K →₀ ℕ) :
  PhyslibQuantumMechanics.ManyParticles.SmoothFock.pairAmpl t
      (PhyslibQuantumMechanics.ManyParticles.SmoothFock.both m) =
    m.prod fun k j => t k ^ j
```

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.pairAmpl_of_notMem`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.SmoothFock.pairAmpl_of_notMem.{u_2} {K : Type u_2} (t : K → ℂ)
  {n : K ⊕ K →₀ ℕ} (h : ¬∃ m, PhyslibQuantumMechanics.ManyParticles.SmoothFock.both m = n) :
  PhyslibQuantumMechanics.ManyParticles.SmoothFock.pairAmpl t n = 0
```

Hypotheses:

- `h : ¬∃ m, PhyslibQuantumMechanics.ManyParticles.SmoothFock.both m = n`

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.smooth_pairAmpl`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.SmoothFock.smooth_pairAmpl.{u_2} {K : Type u_2} {t : K → ℂ}
  (h1 : ∀ (k : K), ‖t k‖ < 1) (h2 : Summable fun k => ‖t k‖ ^ 2) :
  PhyslibQuantumMechanics.ManyParticles.IsSmooth
    (PhyslibQuantumMechanics.ManyParticles.SmoothFock.pairAmpl t)
```

Hypotheses:

- `h1 : ∀ (k : K), ‖t k‖ < 1`
- `h2 : Summable fun k => ‖t k‖ ^ 2`

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.prod_add_single`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.SmoothFock.prod_add_single.{u_2} {K : Type u_2} (t : K → ℂ)
  (m : K →₀ ℕ) (k : K) :
  ((m + Finsupp.single k 1).prod fun k j => t k ^ j) = t k * m.prod fun k j => t k ^ j
```

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.pairAmpl_ladder`

Taking a particle out of one mode of a pair is the same as putting one into the other.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.SmoothFock.pairAmpl_ladder.{u_2} {K : Type u_2}
  [DecidableEq K] (t : K → ℂ) (k : K) (n : K ⊕ K →₀ ℕ) :
  ↑√(↑(n (Sum.inl k)) + 1) *
        PhyslibQuantumMechanics.ManyParticles.SmoothFock.pairAmpl t
          (n + Finsupp.single (Sum.inl k) 1) =
      t k *
        (↑√↑(n (Sum.inr k)) *
          PhyslibQuantumMechanics.ManyParticles.SmoothFock.pairAmpl t
            (n - Finsupp.single (Sum.inr k) 1)) ∧
    ↑√(↑(n (Sum.inr k)) + 1) *
        PhyslibQuantumMechanics.ManyParticles.SmoothFock.pairAmpl t
          (n + Finsupp.single (Sum.inr k) 1) =
      t k *
        (↑√↑(n (Sum.inl k)) *
          PhyslibQuantumMechanics.ManyParticles.SmoothFock.pairAmpl t
            (n - Finsupp.single (Sum.inl k) 1))
```

### `PhyslibQuantumMechanics.ManyParticles.SmoothFock.exists_paired`

**The paired state of bosons exists**: for `|t_k| < 1` and `∑ |t_k|²` finite, also with infinitely
many pairs of modes.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.SmoothFock.exists_paired.{u_2} {K : Type u_2} [DecidableEq K]
  {t : K → ℂ} (h1 : ∀ (k : K), ‖t k‖ < 1) (h2 : Summable fun k => ‖t k‖ ^ 2) :
  ∃ Ω,
    ‖Ω‖ = 1 ∧
      (∀ (k : K),
          (PhyslibQuantumMechanics.ManyParticles.SmoothFock.modes.ann (Sum.inl k)) Ω =
            t k • (PhyslibQuantumMechanics.ManyParticles.SmoothFock.modes.cre (Sum.inr k)) Ω) ∧
        ∀ (k : K),
          (PhyslibQuantumMechanics.ManyParticles.SmoothFock.modes.ann (Sum.inr k)) Ω =
            t k • (PhyslibQuantumMechanics.ManyParticles.SmoothFock.modes.cre (Sum.inl k)) Ω
```

Hypotheses:

- `h1 : ∀ (k : K), ‖t k‖ < 1`
- `h2 : Summable fun k => ‖t k‖ ^ 2`
