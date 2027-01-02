# A basis for functions of two positions

Module `PhyslibQuantumMechanics.QuantumFields.ProductBasis`, source [`PhyslibQuantumMechanics/QuantumFields/ProductBasis.lean`](../../../PhyslibQuantumMechanics/QuantumFields/ProductBasis.lean).

## Overview

If the functions `u_p` are a basis for the wave functions of one particle and `v_k` for those of
another, the products `u_p(x) v_k(y)` are a basis for the wave functions of both. This is standard,
and it wasn't found in Mathlib at the version used here.

## Key results

* `product` : the function `f(x) g(y)`.
* `inner_product` : `⟨f ⊗ g | f' ⊗ g'⟩ = ⟨f|f'⟩ ⟨g|g'⟩`.
* `countable_basis` : a basis of a separable space is countable.
* `productBasis` : **the products of the basis functions are a Hilbert basis.**

## Hypotheses

Both spaces carry s-finite measures, and the functions are square-integrable. The second basis is
countable, as for every basis of the square-integrable functions on ordinary space.

### `PhyslibQuantumMechanics.QuantumFields.memLp_product`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.memLp_product.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} (f : ↥(MeasureTheory.Lp ℂ 2 μ)) (g : ↥(MeasureTheory.Lp ℂ 2 ν)) :
  MeasureTheory.MemLp (fun q => ↑↑f q.1 * ↑↑g q.2) 2 (μ.prod ν)
```

### `PhyslibQuantumMechanics.QuantumFields.product`

The function `f(x) g(y)` of two positions.

```lean
def PhyslibQuantumMechanics.QuantumFields.product.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} (f : ↥(MeasureTheory.Lp ℂ 2 μ)) (g : ↥(MeasureTheory.Lp ℂ 2 ν)) :
  ↥(MeasureTheory.Lp ℂ 2 (μ.prod ν))
```

Definition:

```lean
def product (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) : Lp ℂ 2 (μ.prod ν) := (memLp_product f g).toLp
```

### `PhyslibQuantumMechanics.QuantumFields.inner_product_left`

The overlap of `f(x) g(y)` with any function of two positions.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.inner_product_left.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν]
  (f : ↥(MeasureTheory.Lp ℂ 2 μ)) (g : ↥(MeasureTheory.Lp ℂ 2 ν))
  (φ : ↥(MeasureTheory.Lp ℂ 2 (μ.prod ν))) :
  inner ℂ (PhyslibQuantumMechanics.QuantumFields.product f g) φ =
    ∫ (x : X), (starRingEnd ℂ) (↑↑f x) * ∫ (y : Y), (starRingEnd ℂ) (↑↑g y) * ↑↑φ (x, y) ∂ν ∂μ
```

Hypotheses:

- `[MeasureTheory.SFinite μ]`
- `[MeasureTheory.SFinite ν]`

### `PhyslibQuantumMechanics.QuantumFields.inner_product`

Inner products of products.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.inner_product.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν]
  (f f' : ↥(MeasureTheory.Lp ℂ 2 μ)) (g g' : ↥(MeasureTheory.Lp ℂ 2 ν)) :
  inner ℂ (PhyslibQuantumMechanics.QuantumFields.product f g)
      (PhyslibQuantumMechanics.QuantumFields.product f' g') =
    inner ℂ f f' * inner ℂ g g'
```

Hypotheses:

- `[MeasureTheory.SFinite μ]`
- `[MeasureTheory.SFinite ν]`

### `PhyslibQuantumMechanics.QuantumFields.eq_zero_of_basis`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.eq_zero_of_basis.{u_3, u_4} {ι : Type u_3} {H : Type u_4}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) {x : H}
  (h : ∀ (i : ι), inner ℂ (b i) x = 0) : x = 0
```

Hypotheses:

- `h : ∀ (i : ι), inner ℂ (b i) x = 0`

### `PhyslibQuantumMechanics.QuantumFields.countable_basis`

A basis of a separable space is countable.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.countable_basis.{u_3, u_4} {ι : Type u_3} {H : Type u_4}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [TopologicalSpace.SeparableSpace H]
  (b : HilbertBasis ι ℂ H) : Countable ι
```

Hypotheses:

- `[TopologicalSpace.SeparableSpace H]`

### `PhyslibQuantumMechanics.QuantumFields.orthonormal_product`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.orthonormal_product.{u_1, u_2, u_3, u_4} {X : Type u_1}
  {Y : Type u_2} [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν] {B : Type u_3}
  {F : Type u_4} (u : HilbertBasis B ℂ ↥(MeasureTheory.Lp ℂ 2 μ))
  (v : HilbertBasis F ℂ ↥(MeasureTheory.Lp ℂ 2 ν)) :
  Orthonormal ℂ fun a => PhyslibQuantumMechanics.QuantumFields.product (u a.1) (v a.2)
```

Hypotheses:

- `[MeasureTheory.SFinite μ]`
- `[MeasureTheory.SFinite ν]`

### `PhyslibQuantumMechanics.QuantumFields.eq_zero_of_product`

A function of two positions with no overlap with any product of basis functions vanishes.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.eq_zero_of_product.{u_1, u_2, u_3, u_4} {X : Type u_1}
  {Y : Type u_2} [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν] {B : Type u_3}
  {F : Type u_4} (u : HilbertBasis B ℂ ↥(MeasureTheory.Lp ℂ 2 μ))
  (v : HilbertBasis F ℂ ↥(MeasureTheory.Lp ℂ 2 ν)) [Countable F]
  {φ : ↥(MeasureTheory.Lp ℂ 2 (μ.prod ν))}
  (h :
    ∀ (p : B) (k : F), inner ℂ (PhyslibQuantumMechanics.QuantumFields.product (u p) (v k)) φ = 0) :
  φ = 0
```

Hypotheses:

- `[MeasureTheory.SFinite μ]`
- `[MeasureTheory.SFinite ν]`
- `[Countable F]`
- `h : ∀ (p : B) (k : F), inner ℂ (PhyslibQuantumMechanics.QuantumFields.product (u p) (v k)) φ = 0`

### `PhyslibQuantumMechanics.QuantumFields.productBasis`

**Products of basis functions are a basis for the functions of two positions.**

```lean
def PhyslibQuantumMechanics.QuantumFields.productBasis.{u_1, u_2, u_3, u_4} {X : Type u_1}
  {Y : Type u_2} [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν] {B : Type u_3}
  {F : Type u_4} (u : HilbertBasis B ℂ ↥(MeasureTheory.Lp ℂ 2 μ))
  (v : HilbertBasis F ℂ ↥(MeasureTheory.Lp ℂ 2 ν)) [Countable F] :
  HilbertBasis (B × F) ℂ ↥(MeasureTheory.Lp ℂ 2 (μ.prod ν))
```

Definition:

```lean
def productBasis [Countable F] : HilbertBasis (B × F) ℂ (Lp ℂ 2 (μ.prod ν)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_product u v) (by
    rw [Submodule.eq_bot_iff]
    intro φ hφ
    refine eq_zero_of_product u v fun p k => ?_
    exact hφ _ (Submodule.subset_span ⟨(p, k), rfl⟩))
```

### `PhyslibQuantumMechanics.QuantumFields.productBasis_apply`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.productBasis_apply.{u_1, u_2, u_3, u_4} {X : Type u_1}
  {Y : Type u_2} [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν] {B : Type u_3}
  {F : Type u_4} (u : HilbertBasis B ℂ ↥(MeasureTheory.Lp ℂ 2 μ))
  (v : HilbertBasis F ℂ ↥(MeasureTheory.Lp ℂ 2 ν)) [Countable F] (a : B × F) :
  (PhyslibQuantumMechanics.QuantumFields.productBasis u v) a =
    PhyslibQuantumMechanics.QuantumFields.product (u a.1) (v a.2)
```

Hypotheses:

- `[MeasureTheory.SFinite μ]`
- `[MeasureTheory.SFinite ν]`
- `[Countable F]`
