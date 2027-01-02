# A bound for each place of the other particles is a bound for the whole

Module `PhyslibQuantumMechanics.Dynamics.FibreBound`, source [`PhyslibQuantumMechanics/Dynamics/FibreBound.lean`](../../../PhyslibQuantumMechanics/Dynamics/FibreBound.lean).

## Overview

One particle moves while the others stand still, and it meets forces that depend on where the others
are. For each fixed place `y` of the others this is a problem for one particle. This file shows that
a bound which holds for every `y` holds for the whole state. The places `y` are first rounded to
finitely many ones. Then the state splits into blocks that don't mix, and the limit gives the rest.

## Key results

* `tendsto_mult` : multiplying by `hₙ` tends to multiplying by `h` if `hₙ` tends to `h` everywhere.
* `first_mult_snd` : a map in the first position commutes with a function of the second one.
* `norm_sq_blocks` : the size of a state from its blocks.
* `fibre_bound` : **a bound for each place of the others is one for the whole.**

## Hypotheses

The functions are bounded by `1`, measurable, and continuous in the place of the others, which are
in a separable metric space.

### `PhyslibQuantumMechanics.Dynamics.PairMotion.norm_sq_eq_integral`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.norm_sq_eq_integral.{u_1} {X : Type u_1}
  [MeasurableSpace X] {μ : MeasureTheory.Measure X} (f : ↥(MeasureTheory.Lp ℂ 2 μ)) :
  ‖f‖ ^ 2 = ∫ (x : X), ‖↑↑f x‖ ^ 2 ∂μ
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.tendsto_mult`

**Multiplying by `hₙ` tends to multiplying by `h`**, if the functions have a common bound.

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.tendsto_mult.{u_1} {X : Type u_1} [MeasurableSpace X]
  {μ : MeasureTheory.Measure X} {h : ℕ → X → ℂ} {h₀ : X → ℂ}
  (mh : ∀ (n : ℕ), MeasureTheory.AEStronglyMeasurable (h n) μ)
  (mh₀ : MeasureTheory.AEStronglyMeasurable h₀ μ) (hh : ∀ (n : ℕ) (x : X), ‖h n x‖ ≤ 1)
  (hh₀ : ∀ (x : X), ‖h₀ x‖ ≤ 1)
  (hl : ∀ (x : X), Filter.Tendsto (fun n => h n x) Filter.atTop (nhds (h₀ x)))
  (f : ↥(MeasureTheory.Lp ℂ 2 μ)) :
  Filter.Tendsto (fun n => (PhyslibQuantumMechanics.Dynamics.PairMotion.mult (h n) 1 ⋯ ⋯) f)
    Filter.atTop (nhds ((PhyslibQuantumMechanics.Dynamics.PairMotion.mult h₀ 1 mh₀ hh₀) f))
```

Hypotheses:

- `mh : ∀ (n : ℕ), MeasureTheory.AEStronglyMeasurable (h n) μ`
- `mh₀ : MeasureTheory.AEStronglyMeasurable h₀ μ`
- `hh : ∀ (n : ℕ) (x : X), ‖h n x‖ ≤ 1`
- `hh₀ : ∀ (x : X), ‖h₀ x‖ ≤ 1`
- `hl : ∀ (x : X), Filter.Tendsto (fun n => h n x) Filter.atTop (nhds (h₀ x))`

### Functions of one of the two positions

### `PhyslibQuantumMechanics.Dynamics.PairMotion.first_mult_snd`

**A map in the first position commutes with a function of the second one.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.first_mult_snd.{u_1, u_2, u_3, u_4} {X : Type u_1}
  {Y : Type u_2} [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν] {B : Type u_3}
  {F : Type u_4} [Countable F] (u : HilbertBasis B ℂ ↥(MeasureTheory.Lp ℂ 2 μ))
  (v : HilbertBasis F ℂ ↥(MeasureTheory.Lp ℂ 2 ν))
  (A : ↥(MeasureTheory.Lp ℂ 2 μ) →L[ℂ] ↥(MeasureTheory.Lp ℂ 2 μ)) {g : Y → ℂ} {M : ℝ}
  (mg : Measurable g) (hg : ∀ (y : Y), ‖g y‖ ≤ M) (x : ↥(MeasureTheory.Lp ℂ 2 (μ.prod ν))) :
  ((PhyslibQuantumMechanics.Dynamics.PairMotion.first u v).lift A)
      ((PhyslibQuantumMechanics.Dynamics.PairMotion.mult (fun q => g q.2) M ⋯ ⋯) x) =
    (PhyslibQuantumMechanics.Dynamics.PairMotion.mult (fun q => g q.2) M ⋯ ⋯)
      (((PhyslibQuantumMechanics.Dynamics.PairMotion.first u v).lift A) x)
```

Hypotheses:

- `[MeasureTheory.SFinite μ]`
- `[MeasureTheory.SFinite ν]`
- `[Countable F]`
- `mg : Measurable g`
- `hg : ∀ (y : Y), ‖g y‖ ≤ M`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.first_mult`

Multiplying by a function of the first position, as a map on the first factor.

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.first_mult.{u_1, u_2, u_3, u_4} {X : Type u_1}
  {Y : Type u_2} [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν] {B : Type u_3}
  {F : Type u_4} [Countable F] (u : HilbertBasis B ℂ ↥(MeasureTheory.Lp ℂ 2 μ))
  (v : HilbertBasis F ℂ ↥(MeasureTheory.Lp ℂ 2 ν)) {g : X → ℂ} {M : ℝ} (mg : Measurable g)
  (hg : ∀ (y : X), ‖g y‖ ≤ M) :
  (PhyslibQuantumMechanics.Dynamics.PairMotion.first u v).lift
      (PhyslibQuantumMechanics.Dynamics.PairMotion.mult g M ⋯ hg) =
    PhyslibQuantumMechanics.Dynamics.PairMotion.mult (fun q => g q.1) M ⋯ ⋯
```

Hypotheses:

- `[MeasureTheory.SFinite μ]`
- `[MeasureTheory.SFinite ν]`
- `[Countable F]`
- `mg : Measurable g`
- `hg : ∀ (y : X), ‖g y‖ ≤ M`

### Blocks

### `PhyslibQuantumMechanics.Dynamics.PairMotion.block`

`1` where the rounded place of the others is `c`, and `0` elsewhere.

```lean
def PhyslibQuantumMechanics.Dynamics.PairMotion.block.{u_2} {Y : Type u_2} [MeasurableSpace Y]
  (p : MeasureTheory.SimpleFunc Y Y) (c y : Y) : ℂ
```

Definition:

```lean
def block (p : SimpleFunc Y Y) (c y : Y) : ℂ := if p y = c then 1 else 0
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.measurable_block`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.measurable_block.{u_2} {Y : Type u_2}
  [MeasurableSpace Y] (p : MeasureTheory.SimpleFunc Y Y) (c : Y) :
  Measurable (PhyslibQuantumMechanics.Dynamics.PairMotion.block p c)
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.norm_block_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.norm_block_le.{u_2} {Y : Type u_2} [MeasurableSpace Y]
  (p : MeasureTheory.SimpleFunc Y Y) (c y : Y) :
  ‖PhyslibQuantumMechanics.Dynamics.PairMotion.block p c y‖ ≤ 1
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.part`

The part of a state where the rounded place of the others is `c`.

```lean
def PhyslibQuantumMechanics.Dynamics.PairMotion.part.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} (p : MeasureTheory.SimpleFunc Y Y) (c : Y) :
  ↥(MeasureTheory.Lp ℂ 2 (μ.prod ν)) →L[ℂ] ↥(MeasureTheory.Lp ℂ 2 (μ.prod ν))
```

Definition:

```lean
def part (p : SimpleFunc Y Y) (c : Y) : Lp ℂ 2 (μ.prod ν) →L[ℂ] Lp ℂ 2 (μ.prod ν) :=
  mult (fun q : X × Y => block p c q.2) 1
    ((measurable_block p c).comp measurable_snd).aestronglyMeasurable fun _ => norm_block_le _ _ _
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.part_ae`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.part_ae.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} (p : MeasureTheory.SimpleFunc Y Y) (c : Y)
  (x : ↥(MeasureTheory.Lp ℂ 2 (μ.prod ν))) :
  ↑↑((PhyslibQuantumMechanics.Dynamics.PairMotion.part p c) x) =ᵐ[μ.prod ν] fun q =>
    PhyslibQuantumMechanics.Dynamics.PairMotion.block p c q.2 * ↑↑x q
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.norm_sq_blocks`

**The size of a state from its blocks.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.norm_sq_blocks.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} (p : MeasureTheory.SimpleFunc Y Y)
  (x : ↥(MeasureTheory.Lp ℂ 2 (μ.prod ν))) :
  ‖x‖ ^ 2 = ∑ c ∈ p.range, ‖(PhyslibQuantumMechanics.Dynamics.PairMotion.part p c) x‖ ^ 2
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.norm_le_of_blocks`

A map that doesn't mix the blocks is bounded by what it does in each.

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.norm_le_of_blocks.{u_1, u_2} {X : Type u_1}
  {Y : Type u_2} [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} (p : MeasureTheory.SimpleFunc Y Y) {C : ℝ} (hC : 0 ≤ C)
  {x y : ↥(MeasureTheory.Lp ℂ 2 (μ.prod ν))}
  (h :
    ∀ (c : Y),
      ‖(PhyslibQuantumMechanics.Dynamics.PairMotion.part p c) y‖ ≤
        C * ‖(PhyslibQuantumMechanics.Dynamics.PairMotion.part p c) x‖) :
  ‖y‖ ≤ C * ‖x‖
```

Hypotheses:

- `hC : 0 ≤ C`
- `h : ∀ (c : Y), ‖(PhyslibQuantumMechanics.Dynamics.PairMotion.part p c) y‖ ≤ C * ‖(PhyslibQuantumMechanics.Dynamics.PairMotion.part p c) x‖`

### The bound

### `PhyslibQuantumMechanics.Dynamics.PairMotion.part_first`

A map in the first position doesn't mix the blocks.

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.part_first.{u_1, u_2, u_3, u_4} {X : Type u_1}
  {Y : Type u_2} [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν] {B : Type u_3}
  {F : Type u_4} [Countable F] (u : HilbertBasis B ℂ ↥(MeasureTheory.Lp ℂ 2 μ))
  (v : HilbertBasis F ℂ ↥(MeasureTheory.Lp ℂ 2 ν))
  (A : ↥(MeasureTheory.Lp ℂ 2 μ) →L[ℂ] ↥(MeasureTheory.Lp ℂ 2 μ)) (p : MeasureTheory.SimpleFunc Y Y)
  (c : Y) (z : ↥(MeasureTheory.Lp ℂ 2 (μ.prod ν))) :
  (PhyslibQuantumMechanics.Dynamics.PairMotion.part p c)
      (((PhyslibQuantumMechanics.Dynamics.PairMotion.first u v).lift A) z) =
    ((PhyslibQuantumMechanics.Dynamics.PairMotion.first u v).lift A)
      ((PhyslibQuantumMechanics.Dynamics.PairMotion.part p c) z)
```

Hypotheses:

- `[MeasureTheory.SFinite μ]`
- `[MeasureTheory.SFinite ν]`
- `[Countable F]`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.part_rounded`

In the block `c` a function of both positions is one of the first position.

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.part_rounded.{u_1, u_2, u_3, u_4} {X : Type u_1}
  {Y : Type u_2} [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν] {B : Type u_3}
  {F : Type u_4} [Countable F] (u : HilbertBasis B ℂ ↥(MeasureTheory.Lp ℂ 2 μ))
  (v : HilbertBasis F ℂ ↥(MeasureTheory.Lp ℂ 2 ν)) {G : X × Y → ℂ} (mG : Measurable G)
  (hG : ∀ (q : X × Y), ‖G q‖ ≤ 1) (p : MeasureTheory.SimpleFunc Y Y) (c : Y)
  (z : ↥(MeasureTheory.Lp ℂ 2 (μ.prod ν))) :
  (PhyslibQuantumMechanics.Dynamics.PairMotion.part p c)
      ((PhyslibQuantumMechanics.Dynamics.PairMotion.mult (fun q => G (q.1, p q.2)) 1 ⋯ ⋯) z) =
    ((PhyslibQuantumMechanics.Dynamics.PairMotion.first u v).lift
        (PhyslibQuantumMechanics.Dynamics.PairMotion.mult (fun x => G (x, c)) 1 ⋯ ⋯))
      ((PhyslibQuantumMechanics.Dynamics.PairMotion.part p c) z)
```

Hypotheses:

- `[MeasureTheory.SFinite μ]`
- `[MeasureTheory.SFinite ν]`
- `[Countable F]`
- `mG : Measurable G`
- `hG : ∀ (q : X × Y), ‖G q‖ ≤ 1`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.fibre_bound_simple`

The bound when the others can only be at finitely many places.

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.fibre_bound_simple.{u_1, u_2, u_3, u_4} {X : Type u_1}
  {Y : Type u_2} [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν] {B : Type u_3}
  {F : Type u_4} [Countable F] (u : HilbertBasis B ℂ ↥(MeasureTheory.Lp ℂ 2 μ))
  (v : HilbertBasis F ℂ ↥(MeasureTheory.Lp ℂ 2 ν)) {W W' : X × Y → ℂ} (mW : Measurable W)
  (mW' : Measurable W') (hW : ∀ (q : X × Y), ‖W q‖ ≤ 1) (hW' : ∀ (q : X × Y), ‖W' q‖ ≤ 1)
  (A : ↥(MeasureTheory.Lp ℂ 2 μ) →L[ℂ] ↥(MeasureTheory.Lp ℂ 2 μ)) {C : ℝ} (hC : 0 ≤ C)
  (h :
    ∀ (y : Y) (f : ↥(MeasureTheory.Lp ℂ 2 μ)),
      ‖(PhyslibQuantumMechanics.Dynamics.PairMotion.mult (fun x => W (x, y)) 1 ⋯ ⋯)
            (A ((PhyslibQuantumMechanics.Dynamics.PairMotion.mult (fun x => W' (x, y)) 1 ⋯ ⋯) f))‖ ≤
        C * ‖f‖)
  (p : MeasureTheory.SimpleFunc Y Y) (x : ↥(MeasureTheory.Lp ℂ 2 (μ.prod ν))) :
  ‖(PhyslibQuantumMechanics.Dynamics.PairMotion.mult (fun q => W (q.1, p q.2)) 1 ⋯ ⋯)
        (((PhyslibQuantumMechanics.Dynamics.PairMotion.first u v).lift A)
          ((PhyslibQuantumMechanics.Dynamics.PairMotion.mult (fun q => W' (q.1, p q.2)) 1 ⋯ ⋯)
            x))‖ ≤
    C * ‖x‖
```

Hypotheses:

- `[MeasureTheory.SFinite μ]`
- `[MeasureTheory.SFinite ν]`
- `[Countable F]`
- `mW : Measurable W`
- `mW' : Measurable W'`
- `hW : ∀ (q : X × Y), ‖W q‖ ≤ 1`
- `hW' : ∀ (q : X × Y), ‖W' q‖ ≤ 1`
- `hC : 0 ≤ C`
- `h : ∀ (y : Y) (f : ↥(MeasureTheory.Lp ℂ 2 μ)), ‖(PhyslibQuantumMechanics.Dynamics.PairMotion.mult (fun x => W (x, y)) 1 ⋯ ⋯) (A ((PhyslibQuantumMechanics.Dynamics.PairMotion.mult (fun x => W' (x, y)) 1 ⋯ ⋯) f))‖ ≤ C * ‖f‖`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.fibre_bound`

**A bound for each place of the others is one for the whole.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.fibre_bound.{u_1, u_2, u_3, u_4} {X : Type u_1}
  {Y : Type u_2} [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν] {B : Type u_3}
  {F : Type u_4} [Countable F] (u : HilbertBasis B ℂ ↥(MeasureTheory.Lp ℂ 2 μ))
  (v : HilbertBasis F ℂ ↥(MeasureTheory.Lp ℂ 2 ν)) [PseudoMetricSpace Y] [OpensMeasurableSpace Y]
  [TopologicalSpace.SeparableSpace Y] {W W' : X × Y → ℂ} (mW : Measurable W) (mW' : Measurable W')
  (hW : ∀ (q : X × Y), ‖W q‖ ≤ 1) (hW' : ∀ (q : X × Y), ‖W' q‖ ≤ 1)
  (A : ↥(MeasureTheory.Lp ℂ 2 μ) →L[ℂ] ↥(MeasureTheory.Lp ℂ 2 μ)) {C : ℝ} (hC : 0 ≤ C)
  (cW : ∀ (x : X), Continuous fun y => W (x, y)) (cW' : ∀ (x : X), Continuous fun y => W' (x, y))
  (h :
    ∀ (y : Y) (f : ↥(MeasureTheory.Lp ℂ 2 μ)),
      ‖(PhyslibQuantumMechanics.Dynamics.PairMotion.mult (fun x => W (x, y)) 1 ⋯ ⋯)
            (A ((PhyslibQuantumMechanics.Dynamics.PairMotion.mult (fun x => W' (x, y)) 1 ⋯ ⋯) f))‖ ≤
        C * ‖f‖)
  (x : ↥(MeasureTheory.Lp ℂ 2 (μ.prod ν))) :
  ‖(PhyslibQuantumMechanics.Dynamics.PairMotion.mult W 1 ⋯ hW)
        (((PhyslibQuantumMechanics.Dynamics.PairMotion.first u v).lift A)
          ((PhyslibQuantumMechanics.Dynamics.PairMotion.mult W' 1 ⋯ hW') x))‖ ≤
    C * ‖x‖
```

Hypotheses:

- `[MeasureTheory.SFinite μ]`
- `[MeasureTheory.SFinite ν]`
- `[Countable F]`
- `[OpensMeasurableSpace Y]`
- `[TopologicalSpace.SeparableSpace Y]`
- `mW : Measurable W`
- `mW' : Measurable W'`
- `hW : ∀ (q : X × Y), ‖W q‖ ≤ 1`
- `hW' : ∀ (q : X × Y), ‖W' q‖ ≤ 1`
- `hC : 0 ≤ C`
- `cW : ∀ (x : X), Continuous fun y => W (x, y)`
- `cW' : ∀ (x : X), Continuous fun y => W' (x, y)`
- `h : ∀ (y : Y) (f : ↥(MeasureTheory.Lp ℂ 2 μ)), ‖(PhyslibQuantumMechanics.Dynamics.PairMotion.mult (fun x => W (x, y)) 1 ⋯ ⋯) (A ((PhyslibQuantumMechanics.Dynamics.PairMotion.mult (fun x => W' (x, y)) 1 ⋯ ⋯) f))‖ ≤ C * ‖f‖`
