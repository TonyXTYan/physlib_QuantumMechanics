# The thermal state of free bosons and fermions

Module `PhyslibQuantumMechanics.ManyParticles.ThermalState`, source [`PhyslibQuantumMechanics/ManyParticles/ThermalState.lean`](../../../PhyslibQuantumMechanics/ManyParticles/ThermalState.lean).

## Overview

Free particles in thermal equilibrium: every basis state `|s, n⟩` of the Fock space, with the fermion
modes in `s` filled and `n_p` bosons in mode `p`, has the Boltzmann weight

  `w(s, n) = ∏_{k ∈ s} y_k ∏_p x_p^{n_p}`, `x_p = e^{-β(E_p - μ)}`, `y_k = e^{-β(E_k - μ')}`,

and the mean of an operator is `⟨X⟩ = (1/Z) ∑ w(s, n) ⟨s, n|X|s, n⟩`. The number of modes may be
infinite, as in a trap; the sum over states is finite when `x_p < 1` and the sums of the `x_p` and of
the `y_k` are finite.

## Key results

* `summable_weight` : the partition sum is finite.
* `summable_mean` : so is the sum for the mean of any product of ladder operators.
* `isThermal_bose`, `isThermal_fermi` : this mean satisfies the rules of `IsThermal`, so **Wick's
  theorem holds in the thermal state**, `thermalMean_wick_bose` and `thermalMean_wick_fermi`.
* `thermalMean_number_bose`, `thermalMean_number_fermi` : the occupations are `x/(1 - x)` and
  `y/(1 + y)`.

## Scope

No interactions, and fixed temperature and chemical potential (the grand canonical ensemble). A
condensed mode would need `x_p → 1` and is not covered.

## A. The sum over states

### `PhyslibQuantumMechanics.ManyParticles.summable_prod_pow`

A sum over all ways to put bosons into modes is a product of geometric sums, one for each mode;
it is finite when the Boltzmann factors are below one and have a finite sum.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.summable_prod_pow.{u_1} {B : Type u_1} {x : B → ℝ}
  (h0 : ∀ (p : B), 0 ≤ x p) (h1 : ∀ (p : B), x p < 1) (hx : Summable x) :
  Summable fun n => n.prod fun p k => x p ^ k
```

Hypotheses:

- `h0 : ∀ (p : B), 0 ≤ x p`
- `h1 : ∀ (p : B), x p < 1`
- `hx : Summable x`

### `PhyslibQuantumMechanics.ManyParticles.summable_prod_filled`

A sum over all sets of filled fermion modes is finite when the Boltzmann factors have a finite
sum.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.summable_prod_filled.{u_2} {F : Type u_2} {y : F → ℝ}
  (h0 : ∀ (k : F), 0 ≤ y k) (hy : Summable y) : Summable fun s => ∏ k ∈ s, y k
```

Hypotheses:

- `h0 : ∀ (k : F), 0 ≤ y k`
- `hy : Summable y`

### `PhyslibQuantumMechanics.ManyParticles.exists_factor`

There is room for a factor `r > 1` for each particle.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.exists_factor.{u_1} {B : Type u_1} {x : B → ℝ}
  (h1 : ∀ (p : B), x p < 1) (hx : Summable x) : ∃ r, 1 < r ∧ ∀ (p : B), r * x p < 1
```

Hypotheses:

- `h1 : ∀ (p : B), x p < 1`
- `hx : Summable x`

### `PhyslibQuantumMechanics.ManyParticles.exists_pow_le`

A power of the particle number is beaten by any `r > 1` per particle.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.exists_pow_le {r : ℝ} (hr : 1 < r) (k : ℕ) :
  ∃ C, 0 ≤ C ∧ ∀ (m : ℕ), (↑m + ↑k) ^ k ≤ C * r ^ m
```

Hypotheses:

- `hr : 1 < r`

### `PhyslibQuantumMechanics.ManyParticles.Fock.bosons`

The number of bosons in a basis state.

```lean
def PhyslibQuantumMechanics.ManyParticles.Fock.bosons.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  (i : PhyslibQuantumMechanics.ManyParticles.Label B F) : ℕ
```

Definition:

```lean
def bosons (i : Label B F) : ℕ := i.2.sum fun _ k => k
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.le_bosons`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.le_bosons.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  (i : PhyslibQuantumMechanics.ManyParticles.Label B F) (q : B) :
  i.2 q ≤ PhyslibQuantumMechanics.ManyParticles.Fock.bosons i
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.bosons_add`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.bosons_add.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  (i : PhyslibQuantumMechanics.ManyParticles.Label B F) (s : Finset F) (q : B) :
  PhyslibQuantumMechanics.ManyParticles.Fock.bosons (s, i.2 + Finsupp.single q 1) =
    PhyslibQuantumMechanics.ManyParticles.Fock.bosons i + 1
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.bosons_sub_le`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.bosons_sub_le.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  (i : PhyslibQuantumMechanics.ManyParticles.Label B F) (s : Finset F) (q : B) :
  PhyslibQuantumMechanics.ManyParticles.Fock.bosons (s, i.2 - Finsupp.single q 1) ≤
    PhyslibQuantumMechanics.ManyParticles.Fock.bosons i
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.weight`

Boltzmann weight of a basis state, not normalised.

```lean
def PhyslibQuantumMechanics.ManyParticles.Fock.weight.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  (x : B → ℝ) (y : F → ℝ) (i : PhyslibQuantumMechanics.ManyParticles.Label B F) : ℝ
```

Definition:

```lean
noncomputable def weight (x : B → ℝ) (y : F → ℝ) (i : Label B F) : ℝ :=
  (∏ k ∈ i.1, y k) * i.2.prod fun p n => x p ^ n
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann`

The Boltzmann factors of a thermal state: not negative, below one for bosons, with finite
sums.

```lean
structure PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  (x : B → ℝ) (y : F → ℝ) : Prop
```

Definition:

```lean
structure IsBoltzmann (x : B → ℝ) (y : F → ℝ) : Prop where
  bose_nonneg : ∀ p, 0 ≤ x p
  bose_lt_one : ∀ p, x p < 1
  bose_summable : Summable x
  fermi_nonneg : ∀ k, 0 ≤ y k
  fermi_summable : Summable y
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.weight_nonneg`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.weight_nonneg.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  {x : B → ℝ} {y : F → ℝ} (h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y)
  (i : PhyslibQuantumMechanics.ManyParticles.Label B F) :
  0 ≤ PhyslibQuantumMechanics.ManyParticles.Fock.weight x y i
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y`

### `PhyslibQuantumMechanics.ManyParticles.Fock.summable_weight_mul_pow`

**The sum over states is finite**, even with a factor `r` for each boson as long as
`r x_p < 1`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.summable_weight_mul_pow.{u_1, u_2} {B : Type u_1}
  {F : Type u_2} {x : B → ℝ} {y : F → ℝ}
  (h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y) {r : ℝ} (hr : 0 ≤ r)
  (hr1 : ∀ (p : B), r * x p < 1) :
  Summable fun i =>
    PhyslibQuantumMechanics.ManyParticles.Fock.weight x y i *
      r ^ PhyslibQuantumMechanics.ManyParticles.Fock.bosons i
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y`
- `hr : 0 ≤ r`
- `hr1 : ∀ (p : B), r * x p < 1`

### `PhyslibQuantumMechanics.ManyParticles.Fock.summable_weight`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.summable_weight.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  {x : B → ℝ} {y : F → ℝ} (h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y) :
  Summable (PhyslibQuantumMechanics.ManyParticles.Fock.weight x y)
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y`

### `PhyslibQuantumMechanics.ManyParticles.Fock.partitionSum`

The partition sum.

```lean
def PhyslibQuantumMechanics.ManyParticles.Fock.partitionSum.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  (x : B → ℝ) (y : F → ℝ) : ℝ
```

Definition:

```lean
noncomputable def partitionSum (x : B → ℝ) (y : F → ℝ) : ℝ := ∑' i : Label B F, weight x y i
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.partitionSum_pos`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.partitionSum_pos.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  {x : B → ℝ} {y : F → ℝ} (h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y) :
  0 < PhyslibQuantumMechanics.ManyParticles.Fock.partitionSum x y
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y`

### `PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean`

**The thermal mean** `⟨X⟩ = (1/Z) ∑ᵢ wᵢ ⟨i|X|i⟩` over the basis states `i` of the Fock space.

```lean
def PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  (x : B → ℝ) (y : F → ℝ) (X : Module.End ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F)) : ℂ
```

Definition:

```lean
noncomputable def thermalMean (x : B → ℝ) (y : F → ℝ) (X : Module.End ℂ (Fock B F)) : ℂ :=
  ((partitionSum x y : ℝ) : ℂ)⁻¹ * ∑' i, ((weight x y i : ℝ) : ℂ) * ⟪ket i, X (ket i)⟫_ℂ
```

## B. Products of ladder operators

### `PhyslibQuantumMechanics.ManyParticles.Fock.ladders`

All the ladder operators.

```lean
def PhyslibQuantumMechanics.ManyParticles.Fock.ladders.{u_3, u_4} (B : Type u_3) (F : Type u_4)
  [DecidableEq B] [LinearOrder F] :
  Set (Module.End ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F))
```

Definition:

```lean
noncomputable def ladders (B F : Type*) [DecidableEq B] [LinearOrder F] : Set (Module.End ℂ (Fock B F)) :=
  (Set.range lower ∪ Set.range raise) ∪ (Set.range empty ∪ Set.range fill)
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.ladder_ket`

A ladder operator takes a basis state to a multiple of another, at most one boson away.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.ladder_ket.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [LinearOrder F]
  {T : Module.End ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F)}
  (hT : T ∈ PhyslibQuantumMechanics.ManyParticles.Fock.ladders B F)
  (i : PhyslibQuantumMechanics.ManyParticles.Label B F) :
  ∃ c j,
    T (PhyslibQuantumMechanics.ManyParticles.Fock.ket i) =
        c • PhyslibQuantumMechanics.ManyParticles.Fock.ket j ∧
      ‖c‖ ≤ ↑(PhyslibQuantumMechanics.ManyParticles.Fock.bosons i) + 1 ∧
        PhyslibQuantumMechanics.ManyParticles.Fock.bosons j ≤
          PhyslibQuantumMechanics.ManyParticles.Fock.bosons i + 1
```

Hypotheses:

- `hT : T ∈ PhyslibQuantumMechanics.ManyParticles.Fock.ladders B F`

### `PhyslibQuantumMechanics.ManyParticles.Fock.prod_ket`

A product of `m` ladder operators takes a basis state to a multiple of another, with a factor
that grows at most like the `m`-th power of the number of bosons.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.prod_ket.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [LinearOrder F]
  (l : List (Module.End ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F))) :
  (∀ T ∈ l, T ∈ PhyslibQuantumMechanics.ManyParticles.Fock.ladders B F) →
    ∀ (i : PhyslibQuantumMechanics.ManyParticles.Label B F),
      ∃ c j,
        l.prod (PhyslibQuantumMechanics.ManyParticles.Fock.ket i) =
            c • PhyslibQuantumMechanics.ManyParticles.Fock.ket j ∧
          ‖c‖ ≤ (↑(PhyslibQuantumMechanics.ManyParticles.Fock.bosons i) + ↑l.length) ^ l.length ∧
            PhyslibQuantumMechanics.ManyParticles.Fock.bosons j ≤
              PhyslibQuantumMechanics.ManyParticles.Fock.bosons i + l.length
```

Hypotheses:

- `∀ T ∈ l, T ∈ PhyslibQuantumMechanics.ManyParticles.Fock.ladders B F`

### `PhyslibQuantumMechanics.ManyParticles.Fock.ladderAlgebra`

The operators with a finite mean: all combinations of products of ladder operators.

```lean
def PhyslibQuantumMechanics.ManyParticles.Fock.ladderAlgebra.{u_3, u_4} (B : Type u_3) (F : Type u_4)
  [DecidableEq B] [LinearOrder F] :
  Subalgebra ℂ (Module.End ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F))
```

Definition:

```lean
noncomputable def ladderAlgebra (B F : Type*) [DecidableEq B] [LinearOrder F] :
    Subalgebra ℂ (Module.End ℂ (Fock B F)) := Algebra.adjoin ℂ (ladders B F)
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.summable_mean`

**The sum for the mean converges** for every product of ladder operators.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.summable_mean.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  {x : B → ℝ} {y : F → ℝ} [DecidableEq B] [LinearOrder F]
  (h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y)
  {X : Module.End ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F)}
  (hX : X ∈ PhyslibQuantumMechanics.ManyParticles.Fock.ladderAlgebra B F) :
  Summable fun i =>
    ↑(PhyslibQuantumMechanics.ManyParticles.Fock.weight x y i) *
      inner ℂ (PhyslibQuantumMechanics.ManyParticles.Fock.ket i)
        (X (PhyslibQuantumMechanics.ManyParticles.Fock.ket i))
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y`
- `hX : X ∈ PhyslibQuantumMechanics.ManyParticles.Fock.ladderAlgebra B F`

### `PhyslibQuantumMechanics.ManyParticles.Fock.thermal`

The thermal mean as a linear functional on the combinations of products of ladder operators.

```lean
def PhyslibQuantumMechanics.ManyParticles.Fock.thermal.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  {x : B → ℝ} {y : F → ℝ} [DecidableEq B] [LinearOrder F]
  (h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y) :
  ↥(PhyslibQuantumMechanics.ManyParticles.Fock.ladderAlgebra B F) →ₗ[ℂ] ℂ
```

Definition:

```lean
noncomputable def thermal (h : IsBoltzmann x y) : ladderAlgebra B F →ₗ[ℂ] ℂ where
  toFun X := thermalMean x y X
  map_add' X Y := by
    rw [thermalMean, thermalMean, thermalMean, ← mul_add,
      ← (summable_mean h X.2).tsum_add (summable_mean h Y.2)]
    congr 1
    refine tsum_congr fun i => ?_
    rw [Subalgebra.coe_add, LinearMap.add_apply, inner_add_right]; ring
  map_smul' c X := by
    have h1 : ∀ i : Label B F, ((weight x y i : ℝ) : ℂ) *
        ⟪ket i, ((c • X : ladderAlgebra B F) : Module.End ℂ (Fock B F)) (ket i)⟫_ℂ =
          c * (((weight x y i : ℝ) : ℂ) * ⟪ket i, (X : Module.End ℂ (Fock B F)) (ket i)⟫_ℂ) :=
      fun i => by rw [Subalgebra.coe_smul, LinearMap.smul_apply, inner_smul_right]; ring
    rw [thermalMean, thermalMean, RingHom.id_apply, smul_eq_mul, mul_left_comm, tsum_congr h1,
      tsum_mul_left]
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.thermal_apply`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.thermal_apply.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  {x : B → ℝ} {y : F → ℝ} [DecidableEq B] [LinearOrder F]
  (h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y)
  (X : ↥(PhyslibQuantumMechanics.ManyParticles.Fock.ladderAlgebra B F)) :
  (PhyslibQuantumMechanics.ManyParticles.Fock.thermal h) X =
    PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean x y ↑X
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y`

### `PhyslibQuantumMechanics.ManyParticles.Fock.lowerA`

`a_p` as an element of the algebra.

```lean
def PhyslibQuantumMechanics.ManyParticles.Fock.lowerA.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [LinearOrder F] (p : B) :
  ↥(PhyslibQuantumMechanics.ManyParticles.Fock.ladderAlgebra B F)
```

Definition:

```lean
noncomputable def lowerA (p : B) : ladderAlgebra B F :=
  ⟨lower p, Algebra.subset_adjoin (Or.inl (Or.inl ⟨p, rfl⟩))⟩
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.raiseA`

`a_p†` as an element of the algebra.

```lean
def PhyslibQuantumMechanics.ManyParticles.Fock.raiseA.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [LinearOrder F] (p : B) :
  ↥(PhyslibQuantumMechanics.ManyParticles.Fock.ladderAlgebra B F)
```

Definition:

```lean
noncomputable def raiseA (p : B) : ladderAlgebra B F :=
  ⟨raise p, Algebra.subset_adjoin (Or.inl (Or.inr ⟨p, rfl⟩))⟩
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.emptyA`

`c_k` as an element of the algebra.

```lean
def PhyslibQuantumMechanics.ManyParticles.Fock.emptyA.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [LinearOrder F] (k : F) :
  ↥(PhyslibQuantumMechanics.ManyParticles.Fock.ladderAlgebra B F)
```

Definition:

```lean
noncomputable def emptyA (k : F) : ladderAlgebra B F :=
  ⟨empty k, Algebra.subset_adjoin (Or.inr (Or.inl ⟨k, rfl⟩))⟩
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.fillA`

`c_k†` as an element of the algebra.

```lean
def PhyslibQuantumMechanics.ManyParticles.Fock.fillA.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [LinearOrder F] (k : F) :
  ↥(PhyslibQuantumMechanics.ManyParticles.Fock.ladderAlgebra B F)
```

Definition:

```lean
noncomputable def fillA (k : F) : ladderAlgebra B F :=
  ⟨fill k, Algebra.subset_adjoin (Or.inr (Or.inr ⟨k, rfl⟩))⟩
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.isLadder_bose`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.isLadder_bose.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [LinearOrder F] :
  PhyslibQuantumMechanics.ManyParticles.IsLadder 1 PhyslibQuantumMechanics.ManyParticles.Fock.lowerA
    PhyslibQuantumMechanics.ManyParticles.Fock.raiseA
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.isLadder_fermi`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.isLadder_fermi.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [LinearOrder F] :
  PhyslibQuantumMechanics.ManyParticles.IsLadder (-1)
    PhyslibQuantumMechanics.ManyParticles.Fock.emptyA
    PhyslibQuantumMechanics.ManyParticles.Fock.fillA
```

## C. Carrying an operator round the mean

### `PhyslibQuantumMechanics.ManyParticles.Fock.weight_add`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.weight_add.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  {x : B → ℝ} {y : F → ℝ} (i : PhyslibQuantumMechanics.ManyParticles.Label B F) (p : B) :
  PhyslibQuantumMechanics.ManyParticles.Fock.weight x y (i.1, i.2 + Finsupp.single p 1) =
    x p * PhyslibQuantumMechanics.ManyParticles.Fock.weight x y i
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.tsum_shift`

Sums over the states with at least one boson in mode `p`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.tsum_shift.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] (p : B) {f : PhyslibQuantumMechanics.ManyParticles.Label B F → ℂ}
  (hf : ∀ (i : PhyslibQuantumMechanics.ManyParticles.Label B F), i.2 p = 0 → f i = 0) :
  ∑' (i : PhyslibQuantumMechanics.ManyParticles.Label B F), f i =
    ∑' (i : PhyslibQuantumMechanics.ManyParticles.Label B F), f (i.1, i.2 + Finsupp.single p 1)
```

Hypotheses:

- `hf : ∀ (i : PhyslibQuantumMechanics.ManyParticles.Label B F), i.2 p = 0 → f i = 0`

### `PhyslibQuantumMechanics.ManyParticles.Fock.raise_ket`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.raise_ket.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  (p : B) (i : PhyslibQuantumMechanics.ManyParticles.Label B F) :
  (PhyslibQuantumMechanics.ManyParticles.Fock.raise p)
      (PhyslibQuantumMechanics.ManyParticles.Fock.ket i) =
    ↑√(↑(i.2 p) + 1) •
      PhyslibQuantumMechanics.ManyParticles.Fock.ket (i.1, i.2 + Finsupp.single p 1)
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.lower_ket`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.lower_ket.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  (p : B) (i : PhyslibQuantumMechanics.ManyParticles.Label B F) :
  (PhyslibQuantumMechanics.ManyParticles.Fock.lower p)
      (PhyslibQuantumMechanics.ManyParticles.Fock.ket i) =
    ↑√↑(i.2 p) • PhyslibQuantumMechanics.ManyParticles.Fock.ket (i.1, i.2 - Finsupp.single p 1)
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.lower_ket_add`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.lower_ket_add.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  (p : B) (i : PhyslibQuantumMechanics.ManyParticles.Label B F) :
  (PhyslibQuantumMechanics.ManyParticles.Fock.lower p)
      (PhyslibQuantumMechanics.ManyParticles.Fock.ket (i.1, i.2 + Finsupp.single p 1)) =
    ↑√(↑(i.2 p) + 1) • PhyslibQuantumMechanics.ManyParticles.Fock.ket i
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.inner_lower`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.inner_lower.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [LinearOrder F] (p : B) (u v : PhyslibQuantumMechanics.ManyParticles.Fock B F) :
  inner ℂ ((PhyslibQuantumMechanics.ManyParticles.Fock.lower p) u) v =
    inner ℂ u ((PhyslibQuantumMechanics.ManyParticles.Fock.raise p) v)
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean_raise_mul`

`⟨a_p† X⟩ = x_p ⟨X a_p†⟩`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean_raise_mul.{u_1, u_2} {B : Type u_1}
  {F : Type u_2} {x : B → ℝ} {y : F → ℝ} [DecidableEq B] [LinearOrder F] (p : B)
  (X : Module.End ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F)) :
  PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean x y
      (PhyslibQuantumMechanics.ManyParticles.Fock.raise p * X) =
    ↑(x p) *
      PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean x y
        (X * PhyslibQuantumMechanics.ManyParticles.Fock.raise p)
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean_lower_mul`

`x_p ⟨a_p X⟩ = ⟨X a_p⟩`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean_lower_mul.{u_1, u_2} {B : Type u_1}
  {F : Type u_2} {x : B → ℝ} {y : F → ℝ} [DecidableEq B] [LinearOrder F] (p : B)
  (X : Module.End ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F)) :
  ↑(x p) *
      PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean x y
        (PhyslibQuantumMechanics.ManyParticles.Fock.lower p * X) =
    PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean x y
      (X * PhyslibQuantumMechanics.ManyParticles.Fock.lower p)
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.toggle`

Fills the fermion mode `k` if it is empty and empties it if it is filled.

```lean
def PhyslibQuantumMechanics.ManyParticles.Fock.toggle.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [LinearOrder F] (k : F) :
  PhyslibQuantumMechanics.ManyParticles.Label B F ≃ PhyslibQuantumMechanics.ManyParticles.Label B F
```

Definition:

```lean
def toggle (k : F) : Label B F ≃ Label B F where
  toFun i := (if k ∈ i.1 then i.1.erase k else insert k i.1, i.2)
  invFun i := (if k ∈ i.1 then i.1.erase k else insert k i.1, i.2)
  left_inv i := by
    refine Prod.ext ?_ rfl
    by_cases hk : k ∈ i.1 <;> simp [hk]
  right_inv i := by
    refine Prod.ext ?_ rfl
    by_cases hk : k ∈ i.1 <;> simp [hk]
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.toggle_of_mem`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.toggle_of_mem.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [LinearOrder F] {k : F} {i : PhyslibQuantumMechanics.ManyParticles.Label B F} (hk : k ∈ i.1) :
  (PhyslibQuantumMechanics.ManyParticles.Fock.toggle k) i = (i.1.erase k, i.2)
```

Hypotheses:

- `hk : k ∈ i.1`

### `PhyslibQuantumMechanics.ManyParticles.Fock.toggle_of_notMem`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.toggle_of_notMem.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [LinearOrder F] {k : F} {i : PhyslibQuantumMechanics.ManyParticles.Label B F} (hk : k ∉ i.1) :
  (PhyslibQuantumMechanics.ManyParticles.Fock.toggle k) i = (insert k i.1, i.2)
```

Hypotheses:

- `hk : k ∉ i.1`

### `PhyslibQuantumMechanics.ManyParticles.Fock.inner_empty`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.inner_empty.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [LinearOrder F] (k : F) (u v : PhyslibQuantumMechanics.ManyParticles.Fock B F) :
  inner ℂ ((PhyslibQuantumMechanics.ManyParticles.Fock.empty k) u) v =
    inner ℂ u ((PhyslibQuantumMechanics.ManyParticles.Fock.fill k) v)
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.empty_ket`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.empty_ket.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [LinearOrder F] (k : F) (i : PhyslibQuantumMechanics.ManyParticles.Label B F) :
  (PhyslibQuantumMechanics.ManyParticles.Fock.empty k)
      (PhyslibQuantumMechanics.ManyParticles.Fock.ket i) =
    if k ∈ i.1 then
      PhyslibQuantumMechanics.ManyParticles.Fock.sgn k i.1 •
        PhyslibQuantumMechanics.ManyParticles.Fock.ket (i.1.erase k, i.2)
    else 0
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.fill_ket`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.fill_ket.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [LinearOrder F] (k : F) (i : PhyslibQuantumMechanics.ManyParticles.Label B F) :
  (PhyslibQuantumMechanics.ManyParticles.Fock.fill k)
      (PhyslibQuantumMechanics.ManyParticles.Fock.ket i) =
    if k ∈ i.1 then 0
    else
      PhyslibQuantumMechanics.ManyParticles.Fock.sgn k i.1 •
        PhyslibQuantumMechanics.ManyParticles.Fock.ket (insert k i.1, i.2)
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.empty_ket_insert`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.empty_ket_insert.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [LinearOrder F] {k : F} {i : PhyslibQuantumMechanics.ManyParticles.Label B F} (hk : k ∉ i.1) :
  (PhyslibQuantumMechanics.ManyParticles.Fock.empty k)
      (PhyslibQuantumMechanics.ManyParticles.Fock.ket (insert k i.1, i.2)) =
    PhyslibQuantumMechanics.ManyParticles.Fock.sgn k i.1 •
      PhyslibQuantumMechanics.ManyParticles.Fock.ket i
```

Hypotheses:

- `hk : k ∉ i.1`

### `PhyslibQuantumMechanics.ManyParticles.Fock.weight_insert`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.weight_insert.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  {x : B → ℝ} {y : F → ℝ} [LinearOrder F] {k : F}
  {i : PhyslibQuantumMechanics.ManyParticles.Label B F} (hk : k ∉ i.1) :
  PhyslibQuantumMechanics.ManyParticles.Fock.weight x y (insert k i.1, i.2) =
    y k * PhyslibQuantumMechanics.ManyParticles.Fock.weight x y i
```

Hypotheses:

- `hk : k ∉ i.1`

### `PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean_fill_mul`

`⟨c_k† X⟩ = y_k ⟨X c_k†⟩`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean_fill_mul.{u_1, u_2} {B : Type u_1}
  {F : Type u_2} {x : B → ℝ} {y : F → ℝ} [DecidableEq B] [LinearOrder F] (k : F)
  (X : Module.End ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F)) :
  PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean x y
      (PhyslibQuantumMechanics.ManyParticles.Fock.fill k * X) =
    ↑(y k) *
      PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean x y
        (X * PhyslibQuantumMechanics.ManyParticles.Fock.fill k)
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean_empty_mul`

`y_k ⟨c_k X⟩ = ⟨X c_k⟩`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean_empty_mul.{u_1, u_2} {B : Type u_1}
  {F : Type u_2} {x : B → ℝ} {y : F → ℝ} [DecidableEq B] [LinearOrder F] (k : F)
  (X : Module.End ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F)) :
  ↑(y k) *
      PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean x y
        (PhyslibQuantumMechanics.ManyParticles.Fock.empty k * X) =
    PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean x y
      (X * PhyslibQuantumMechanics.ManyParticles.Fock.empty k)
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.thermal_one`

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.thermal_one.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  {x : B → ℝ} {y : F → ℝ} [DecidableEq B] [LinearOrder F]
  (h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y) :
  (PhyslibQuantumMechanics.ManyParticles.Fock.thermal h) 1 = 1
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y`

### `PhyslibQuantumMechanics.ManyParticles.Fock.isThermal_bose`

**The bosons of the thermal state** satisfy the rules of `IsThermal`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.isThermal_bose.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  {x : B → ℝ} {y : F → ℝ} [DecidableEq B] [LinearOrder F]
  (h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y) :
  PhyslibQuantumMechanics.ManyParticles.IsThermal 1
    PhyslibQuantumMechanics.ManyParticles.Fock.lowerA
    PhyslibQuantumMechanics.ManyParticles.Fock.raiseA (fun p => ↑(x p))
    (PhyslibQuantumMechanics.ManyParticles.Fock.thermal h)
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y`

### `PhyslibQuantumMechanics.ManyParticles.Fock.parity_ket`

A product of `m` fermion operators changes the number of fermions by an amount with the parity
of `m`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.parity_ket.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [LinearOrder F] (l : List (Module.End ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F))) :
  (∀ T ∈ l,
      T ∈
        Set.range PhyslibQuantumMechanics.ManyParticles.Fock.empty ∪
          Set.range PhyslibQuantumMechanics.ManyParticles.Fock.fill) →
    ∀ (i : PhyslibQuantumMechanics.ManyParticles.Label B F),
      ∃ c j,
        l.prod (PhyslibQuantumMechanics.ManyParticles.Fock.ket i) =
            c • PhyslibQuantumMechanics.ManyParticles.Fock.ket j ∧
          (c = 0 ∨ Even (j.1.card + i.1.card + l.length))
```

Hypotheses:

- `∀ T ∈ l, T ∈ Set.range PhyslibQuantumMechanics.ManyParticles.Fock.empty ∪ Set.range PhyslibQuantumMechanics.ManyParticles.Fock.fill`

### `PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean_fermi_odd`

An odd number of fermion operators has mean zero.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean_fermi_odd.{u_1, u_2} {B : Type u_1}
  {F : Type u_2} {x : B → ℝ} {y : F → ℝ} [LinearOrder F]
  {l : List (Module.End ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F))}
  (hl :
    ∀ T ∈ l,
      T ∈
        Set.range PhyslibQuantumMechanics.ManyParticles.Fock.empty ∪
          Set.range PhyslibQuantumMechanics.ManyParticles.Fock.fill)
  (ho : Odd l.length) : PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean x y l.prod = 0
```

Hypotheses:

- `hl : ∀ T ∈ l, T ∈ Set.range PhyslibQuantumMechanics.ManyParticles.Fock.empty ∪ Set.range PhyslibQuantumMechanics.ManyParticles.Fock.fill`
- `ho : Odd l.length`

### `PhyslibQuantumMechanics.ManyParticles.Fock.isThermal_fermi`

**The fermions of the thermal state** satisfy the rules of `IsThermal`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.isThermal_fermi.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  {x : B → ℝ} {y : F → ℝ} [DecidableEq B] [LinearOrder F]
  (h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y) :
  PhyslibQuantumMechanics.ManyParticles.IsThermal (-1)
    PhyslibQuantumMechanics.ManyParticles.Fock.emptyA
    PhyslibQuantumMechanics.ManyParticles.Fock.fillA (fun k => ↑(y k))
    (PhyslibQuantumMechanics.ManyParticles.Fock.thermal h)
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y`

## D. Wick's theorem in the thermal state

### `PhyslibQuantumMechanics.ManyParticles.Fock.exists_lift`

A list of fields is a list of elements of the algebra.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.exists_lift.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  {S : Subalgebra ℂ (Module.End ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F))} {G : Set ↥S}
  (l : List (Module.End ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F))) :
  (∀ T ∈ l, T ∈ Submodule.span ℂ (⇑S.val '' G)) →
    ∃ l', List.map (⇑S.val) l' = l ∧ ∀ T ∈ l', T ∈ Submodule.span ℂ G
```

Hypotheses:

- `∀ T ∈ l, T ∈ Submodule.span ℂ (⇑S.val '' G)`

### `PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean_wick_bose`

**Wick's theorem for bosons in thermal equilibrium**, for products of any fields
`∑ u_p a_p + v_p a_p†`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean_wick_bose.{u_1, u_2} {B : Type u_1}
  {F : Type u_2} {x : B → ℝ} {y : F → ℝ} [DecidableEq B] [LinearOrder F]
  (h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y)
  {l : List (Module.End ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F))}
  (hl :
    ∀ T ∈ l,
      T ∈
        Submodule.span ℂ
          (Set.range PhyslibQuantumMechanics.ManyParticles.Fock.lower ∪
            Set.range PhyslibQuantumMechanics.ManyParticles.Fock.raise)) :
  PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean x y l.prod =
    PhyslibQuantumMechanics.ManyParticles.pairSum 1
      (fun S T => PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean x y (S * T)) l
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y`
- `hl : ∀ T ∈ l, T ∈ Submodule.span ℂ (Set.range PhyslibQuantumMechanics.ManyParticles.Fock.lower ∪ Set.range PhyslibQuantumMechanics.ManyParticles.Fock.raise)`

### `PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean_wick_fermi`

**Wick's theorem for fermions in thermal equilibrium**.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean_wick_fermi.{u_1, u_2} {B : Type u_1}
  {F : Type u_2} {x : B → ℝ} {y : F → ℝ} [DecidableEq B] [LinearOrder F]
  (h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y)
  {l : List (Module.End ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F))}
  (hl :
    ∀ T ∈ l,
      T ∈
        Submodule.span ℂ
          (Set.range PhyslibQuantumMechanics.ManyParticles.Fock.empty ∪
            Set.range PhyslibQuantumMechanics.ManyParticles.Fock.fill)) :
  PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean x y l.prod =
    PhyslibQuantumMechanics.ManyParticles.pairSum (-1)
      (fun S T => PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean x y (S * T)) l
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y`
- `hl : ∀ T ∈ l, T ∈ Submodule.span ℂ (Set.range PhyslibQuantumMechanics.ManyParticles.Fock.empty ∪ Set.range PhyslibQuantumMechanics.ManyParticles.Fock.fill)`

### `PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean_number_bose`

**Bose-Einstein occupations**: `⟨a_p† a_q⟩ = δ_pq x_p/(1 - x_p)`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean_number_bose.{u_1, u_2} {B : Type u_1}
  {F : Type u_2} {x : B → ℝ} {y : F → ℝ} [DecidableEq B] [LinearOrder F]
  (h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y) (p q : B) :
  PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean x y
      (PhyslibQuantumMechanics.ManyParticles.Fock.raise p *
        PhyslibQuantumMechanics.ManyParticles.Fock.lower q) =
    if p = q then ↑(x p / (1 - x p)) else 0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y`

### `PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean_number_fermi`

**Fermi-Dirac occupations**: `⟨c_k† c_l⟩ = δ_kl y_k/(1 + y_k)`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean_number_fermi.{u_1, u_2} {B : Type u_1}
  {F : Type u_2} {x : B → ℝ} {y : F → ℝ} [DecidableEq B] [LinearOrder F]
  (h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y) (k l : F) :
  PhyslibQuantumMechanics.ManyParticles.Fock.thermalMean x y
      (PhyslibQuantumMechanics.ManyParticles.Fock.fill k *
        PhyslibQuantumMechanics.ManyParticles.Fock.empty l) =
    if k = l then ↑(y k / (1 + y k)) else 0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ManyParticles.Fock.IsBoltzmann x y`
