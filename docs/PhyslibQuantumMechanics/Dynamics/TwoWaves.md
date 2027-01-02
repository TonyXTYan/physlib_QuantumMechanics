# Functions of two positions, and maps on one of the two

Module `PhyslibQuantumMechanics.Dynamics.TwoWaves`, source [`PhyslibQuantumMechanics/Dynamics/TwoWaves.lean`](../../../PhyslibQuantumMechanics/Dynamics/TwoWaves.lean).

## Overview

A function of two positions is made of copies of the functions of the first one, and just as well of
copies of the functions of the second one. Maps on the first and maps on the second don't disturb
each other. The file also collects what is needed of maps that multiply by a function, and it shows
that a state with a finite energy solves Schrödinger's equation if its parts only turn their phases.

## Key results

* `first`, `second` : the two ways to see functions of two positions as copies.
* `first_second` : maps on the two positions don't disturb each other.
* `mult` : multiplying by a bounded function.
* `hasDerivAt_turn` : **Schrödinger's equation for a state with a finite energy.**

## Hypotheses

The two measures are sums of countably many finite ones, and the energy is a measurable function.

### Products of two waves

### `PhyslibQuantumMechanics.Dynamics.PairMotion.product_ae`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.product_ae.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} (f : ↥(MeasureTheory.Lp ℂ 2 μ)) (g : ↥(MeasureTheory.Lp ℂ 2 ν)) :
  ↑↑(PhyslibQuantumMechanics.QuantumFields.product f g) =ᵐ[μ.prod ν] fun q => ↑↑f q.1 * ↑↑g q.2
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.norm_product`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.norm_product.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν]
  (f : ↥(MeasureTheory.Lp ℂ 2 μ)) (g : ↥(MeasureTheory.Lp ℂ 2 ν)) :
  ‖PhyslibQuantumMechanics.QuantumFields.product f g‖ = ‖f‖ * ‖g‖
```

Hypotheses:

- `[MeasureTheory.SFinite μ]`
- `[MeasureTheory.SFinite ν]`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.product_add_left`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.product_add_left.{u_1, u_2} {X : Type u_1}
  {Y : Type u_2} [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} (f f' : ↥(MeasureTheory.Lp ℂ 2 μ)) (g : ↥(MeasureTheory.Lp ℂ 2 ν)) :
  PhyslibQuantumMechanics.QuantumFields.product (f + f') g =
    PhyslibQuantumMechanics.QuantumFields.product f g +
      PhyslibQuantumMechanics.QuantumFields.product f' g
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.product_smul_left`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.product_smul_left.{u_1, u_2} {X : Type u_1}
  {Y : Type u_2} [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} (c : ℂ) (f : ↥(MeasureTheory.Lp ℂ 2 μ))
  (g : ↥(MeasureTheory.Lp ℂ 2 ν)) :
  PhyslibQuantumMechanics.QuantumFields.product (c • f) g =
    c • PhyslibQuantumMechanics.QuantumFields.product f g
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.product_add_right`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.product_add_right.{u_1, u_2} {X : Type u_1}
  {Y : Type u_2} [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} (f : ↥(MeasureTheory.Lp ℂ 2 μ)) (g g' : ↥(MeasureTheory.Lp ℂ 2 ν)) :
  PhyslibQuantumMechanics.QuantumFields.product f (g + g') =
    PhyslibQuantumMechanics.QuantumFields.product f g +
      PhyslibQuantumMechanics.QuantumFields.product f g'
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.product_smul_right`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.product_smul_right.{u_1, u_2} {X : Type u_1}
  {Y : Type u_2} [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} (c : ℂ) (f : ↥(MeasureTheory.Lp ℂ 2 μ))
  (g : ↥(MeasureTheory.Lp ℂ 2 ν)) :
  PhyslibQuantumMechanics.QuantumFields.product f (c • g) =
    c • PhyslibQuantumMechanics.QuantumFields.product f g
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.withRight`

The product with a fixed second wave.

```lean
def PhyslibQuantumMechanics.Dynamics.PairMotion.withRight.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν]
  (g : ↥(MeasureTheory.Lp ℂ 2 ν)) :
  ↥(MeasureTheory.Lp ℂ 2 μ) →L[ℂ] ↥(MeasureTheory.Lp ℂ 2 (μ.prod ν))
```

Definition:

```lean
def withRight (g : Lp ℂ 2 ν) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (μ.prod ν) :=
  LinearMap.mkContinuous
    { toFun := fun f => product f g
      map_add' := fun f f' => product_add_left f f' g
      map_smul' := fun c f => product_smul_left c f g } ‖g‖ fun f => by
    change ‖product f g‖ ≤ _
    rw [norm_product, mul_comm]
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.withLeft`

The product with a fixed first wave.

```lean
def PhyslibQuantumMechanics.Dynamics.PairMotion.withLeft.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν]
  (f : ↥(MeasureTheory.Lp ℂ 2 μ)) :
  ↥(MeasureTheory.Lp ℂ 2 ν) →L[ℂ] ↥(MeasureTheory.Lp ℂ 2 (μ.prod ν))
```

Definition:

```lean
def withLeft (f : Lp ℂ 2 μ) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 (μ.prod ν) :=
  LinearMap.mkContinuous
    { toFun := fun g => product f g
      map_add' := fun g g' => product_add_right f g g'
      map_smul' := fun c g => product_smul_right c f g } ‖f‖ fun g => by
    change ‖product f g‖ ≤ _
    rw [norm_product]
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.ext_product`

Two maps on functions of two positions are the same if they agree on products.

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.ext_product.{u_1, u_2, u_3, u_4, u_5} {X : Type u_1}
  {Y : Type u_2} [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν] {B : Type u_3}
  {F : Type u_4} [Countable F] (u : HilbertBasis B ℂ ↥(MeasureTheory.Lp ℂ 2 μ))
  (v : HilbertBasis F ℂ ↥(MeasureTheory.Lp ℂ 2 ν)) {G : Type u_5} [NormedAddCommGroup G]
  [NormedSpace ℂ G] {A A' : ↥(MeasureTheory.Lp ℂ 2 (μ.prod ν)) →L[ℂ] G}
  (h :
    ∀ (f : ↥(MeasureTheory.Lp ℂ 2 μ)) (g : ↥(MeasureTheory.Lp ℂ 2 ν)),
      A (PhyslibQuantumMechanics.QuantumFields.product f g) =
        A' (PhyslibQuantumMechanics.QuantumFields.product f g)) :
  A = A'
```

Hypotheses:

- `[MeasureTheory.SFinite μ]`
- `[MeasureTheory.SFinite ν]`
- `[Countable F]`
- `h : ∀ (f : ↥(MeasureTheory.Lp ℂ 2 μ)) (g : ↥(MeasureTheory.Lp ℂ 2 ν)), A (PhyslibQuantumMechanics.QuantumFields.product f g) = A' (PhyslibQuantumMechanics.QuantumFields.product f g)`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.first`

Functions of two positions as copies of the functions of the first one.

```lean
def PhyslibQuantumMechanics.Dynamics.PairMotion.first.{u_1, u_2, u_3, u_4} {X : Type u_1} {Y : Type u_2}
  [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν] {B : Type u_3}
  {F : Type u_4} [Countable F] (u : HilbertBasis B ℂ ↥(MeasureTheory.Lp ℂ 2 μ))
  (v : HilbertBasis F ℂ ↥(MeasureTheory.Lp ℂ 2 ν)) :
  PhyslibQuantumMechanics.Dynamics.Copies F ↥(MeasureTheory.Lp ℂ 2 μ)
    ↥(MeasureTheory.Lp ℂ 2 (μ.prod ν))
```

Definition:

```lean
def first : Copies F (Lp ℂ 2 μ) (Lp ℂ 2 (μ.prod ν)) where
  J k :=
    { toLinearMap := (withRight (v k)).toLinearMap
      norm_map' := fun f => by
        change ‖product f (v k)‖ = _
        rw [norm_product, v.orthonormal.1 k, mul_one] }
  orthogonal k l h f g := by
    change ⟪product f (v k), product g (v l)⟫_ℂ = 0
    rw [inner_product, v.orthonormal.2 h, mul_zero]
  total := by
    rw [← (productBasis u v).dense_span]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨a, rfl⟩
    rw [productBasis_apply]
    exact Submodule.mem_iSup_of_mem a.2 ⟨u a.1, rfl⟩
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.second`

Functions of two positions as copies of the functions of the second one.

```lean
def PhyslibQuantumMechanics.Dynamics.PairMotion.second.{u_1, u_2, u_3, u_4} {X : Type u_1}
  {Y : Type u_2} [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν] {B : Type u_3}
  {F : Type u_4} [Countable F] (u : HilbertBasis B ℂ ↥(MeasureTheory.Lp ℂ 2 μ))
  (v : HilbertBasis F ℂ ↥(MeasureTheory.Lp ℂ 2 ν)) :
  PhyslibQuantumMechanics.Dynamics.Copies B ↥(MeasureTheory.Lp ℂ 2 ν)
    ↥(MeasureTheory.Lp ℂ 2 (μ.prod ν))
```

Definition:

```lean
def second : Copies B (Lp ℂ 2 ν) (Lp ℂ 2 (μ.prod ν)) where
  J k :=
    { toLinearMap := (withLeft (u k)).toLinearMap
      norm_map' := fun f => by
        change ‖product (u k) f‖ = _
        rw [norm_product, u.orthonormal.1 k, one_mul] }
  orthogonal k l h f g := by
    change ⟪product (u k) f, product (u l) g⟫_ℂ = 0
    rw [inner_product, u.orthonormal.2 h, zero_mul]
  total := by
    rw [← (productBasis u v).dense_span]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨a, rfl⟩
    rw [productBasis_apply]
    exact Submodule.mem_iSup_of_mem a.1 ⟨v a.2, rfl⟩
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.dense_span_basis`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.dense_span_basis.{u_5, u_6} {ι : Type u_5}
  {H : Type u_6} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) :
  Dense ↑(Submodule.span ℂ (Set.range ⇑b))
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.first_lift`

A map in the first position acts on the first factor.

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.first_lift.{u_1, u_2, u_3, u_4} {X : Type u_1}
  {Y : Type u_2} [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν] {B : Type u_3}
  {F : Type u_4} [Countable F] (u : HilbertBasis B ℂ ↥(MeasureTheory.Lp ℂ 2 μ))
  (v : HilbertBasis F ℂ ↥(MeasureTheory.Lp ℂ 2 ν))
  (A : ↥(MeasureTheory.Lp ℂ 2 μ) →L[ℂ] ↥(MeasureTheory.Lp ℂ 2 μ)) (f : ↥(MeasureTheory.Lp ℂ 2 μ))
  (g : ↥(MeasureTheory.Lp ℂ 2 ν)) :
  ((PhyslibQuantumMechanics.Dynamics.PairMotion.first u v).lift A)
      (PhyslibQuantumMechanics.QuantumFields.product f g) =
    PhyslibQuantumMechanics.QuantumFields.product (A f) g
```

Hypotheses:

- `[MeasureTheory.SFinite μ]`
- `[MeasureTheory.SFinite ν]`
- `[Countable F]`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.second_lift`

A map in the second position acts on the second factor.

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.second_lift.{u_1, u_2, u_3, u_4} {X : Type u_1}
  {Y : Type u_2} [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν] {B : Type u_3}
  {F : Type u_4} [Countable F] (u : HilbertBasis B ℂ ↥(MeasureTheory.Lp ℂ 2 μ))
  (v : HilbertBasis F ℂ ↥(MeasureTheory.Lp ℂ 2 ν))
  (A : ↥(MeasureTheory.Lp ℂ 2 ν) →L[ℂ] ↥(MeasureTheory.Lp ℂ 2 ν)) (f : ↥(MeasureTheory.Lp ℂ 2 μ))
  (g : ↥(MeasureTheory.Lp ℂ 2 ν)) :
  ((PhyslibQuantumMechanics.Dynamics.PairMotion.second u v).lift A)
      (PhyslibQuantumMechanics.QuantumFields.product f g) =
    PhyslibQuantumMechanics.QuantumFields.product f (A g)
```

Hypotheses:

- `[MeasureTheory.SFinite μ]`
- `[MeasureTheory.SFinite ν]`
- `[Countable F]`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.first_second`

Maps in different positions commute.

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.first_second.{u_1, u_2, u_3, u_4} {X : Type u_1}
  {Y : Type u_2} [MeasurableSpace X] [MeasurableSpace Y] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure Y} [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν] {B : Type u_3}
  {F : Type u_4} [Countable F] (u : HilbertBasis B ℂ ↥(MeasureTheory.Lp ℂ 2 μ))
  (v : HilbertBasis F ℂ ↥(MeasureTheory.Lp ℂ 2 ν))
  (A : ↥(MeasureTheory.Lp ℂ 2 μ) →L[ℂ] ↥(MeasureTheory.Lp ℂ 2 μ))
  (A' : ↥(MeasureTheory.Lp ℂ 2 ν) →L[ℂ] ↥(MeasureTheory.Lp ℂ 2 ν))
  (x : ↥(MeasureTheory.Lp ℂ 2 (μ.prod ν))) :
  ((PhyslibQuantumMechanics.Dynamics.PairMotion.first u v).lift A)
      (((PhyslibQuantumMechanics.Dynamics.PairMotion.second u v).lift A') x) =
    ((PhyslibQuantumMechanics.Dynamics.PairMotion.second u v).lift A')
      (((PhyslibQuantumMechanics.Dynamics.PairMotion.first u v).lift A) x)
```

Hypotheses:

- `[MeasureTheory.SFinite μ]`
- `[MeasureTheory.SFinite ν]`
- `[Countable F]`

### Multiplying by a bounded function

### `PhyslibQuantumMechanics.Dynamics.PairMotion.memLp_mult`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.memLp_mult.{u_1} {X : Type u_1} [MeasurableSpace X]
  {μ : MeasureTheory.Measure X} {h : X → ℂ} {M : ℝ} (mh : MeasureTheory.AEStronglyMeasurable h μ)
  (hh : ∀ (x : X), ‖h x‖ ≤ M) (ψ : ↥(MeasureTheory.Lp ℂ 2 μ)) :
  MeasureTheory.MemLp (fun x => h x * ↑↑ψ x) 2 μ
```

Hypotheses:

- `mh : MeasureTheory.AEStronglyMeasurable h μ`
- `hh : ∀ (x : X), ‖h x‖ ≤ M`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.mult`

A wave times the bounded function `h`, on any space.

```lean
def PhyslibQuantumMechanics.Dynamics.PairMotion.mult.{u_1} {X : Type u_1} [MeasurableSpace X]
  {μ : MeasureTheory.Measure X} (h : X → ℂ) (M : ℝ) (mh : MeasureTheory.AEStronglyMeasurable h μ)
  (hh : ∀ (x : X), ‖h x‖ ≤ M) : ↥(MeasureTheory.Lp ℂ 2 μ) →L[ℂ] ↥(MeasureTheory.Lp ℂ 2 μ)
```

Definition:

```lean
def mult (h : X → ℂ) (M : ℝ) (mh : AEStronglyMeasurable h μ) (hh : ∀ x, ‖h x‖ ≤ M) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun ψ => (memLp_mult mh hh ψ).toLp
      map_add' := fun ψ φ => by
        refine Lp.ext ?_
        filter_upwards [(memLp_mult mh hh (ψ + φ)).coeFn_toLp, (memLp_mult mh hh ψ).coeFn_toLp,
          (memLp_mult mh hh φ).coeFn_toLp, Lp.coeFn_add ψ φ,
          Lp.coeFn_add (memLp_mult mh hh ψ).toLp (memLp_mult mh hh φ).toLp] with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
      map_smul' := fun c ψ => by
        refine Lp.ext ?_
        filter_upwards [(memLp_mult mh hh (c • ψ)).coeFn_toLp, (memLp_mult mh hh ψ).coeFn_toLp,
          Lp.coeFn_smul c ψ, Lp.coeFn_smul c (memLp_mult mh hh ψ).toLp] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        ring }
    M fun ψ => by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(memLp_mult mh hh ψ).coeFn_toLp] with x h1
      change ‖((memLp_mult mh hh ψ).toLp : Lp ℂ 2 μ) x‖ ≤ _
      rw [h1, norm_mul]
      gcongr
      exact hh x
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.mult_ae`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.mult_ae.{u_1} {X : Type u_1} [MeasurableSpace X]
  {μ : MeasureTheory.Measure X} {h : X → ℂ} {M : ℝ} (mh : MeasureTheory.AEStronglyMeasurable h μ)
  (hh : ∀ (x : X), ‖h x‖ ≤ M) (ψ : ↥(MeasureTheory.Lp ℂ 2 μ)) :
  ↑↑((PhyslibQuantumMechanics.Dynamics.PairMotion.mult h M mh hh) ψ) =ᵐ[μ] fun x => h x * ↑↑ψ x
```

Hypotheses:

- `mh : MeasureTheory.AEStronglyMeasurable h μ`
- `hh : ∀ (x : X), ‖h x‖ ≤ M`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.norm_mult_apply_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.norm_mult_apply_le.{u_1} {X : Type u_1}
  [MeasurableSpace X] {μ : MeasureTheory.Measure X} {h : X → ℂ} {M : ℝ}
  (mh : MeasureTheory.AEStronglyMeasurable h μ) (hh : ∀ (x : X), ‖h x‖ ≤ M)
  (ψ : ↥(MeasureTheory.Lp ℂ 2 μ)) :
  ‖(PhyslibQuantumMechanics.Dynamics.PairMotion.mult h M mh hh) ψ‖ ≤ M * ‖ψ‖
```

Hypotheses:

- `mh : MeasureTheory.AEStronglyMeasurable h μ`
- `hh : ∀ (x : X), ‖h x‖ ≤ M`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.inner_mult`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.inner_mult.{u_1} {X : Type u_1} [MeasurableSpace X]
  {μ : MeasureTheory.Measure X} {h : X → ℂ} {M : ℝ} (mh : MeasureTheory.AEStronglyMeasurable h μ)
  (hh : ∀ (x : X), ‖h x‖ ≤ M) (hr : ∀ (x : X), (starRingEnd ℂ) (h x) = h x)
  (ψ φ : ↥(MeasureTheory.Lp ℂ 2 μ)) :
  inner ℂ ((PhyslibQuantumMechanics.Dynamics.PairMotion.mult h M mh hh) ψ) φ =
    inner ℂ ψ ((PhyslibQuantumMechanics.Dynamics.PairMotion.mult h M mh hh) φ)
```

Hypotheses:

- `mh : MeasureTheory.AEStronglyMeasurable h μ`
- `hh : ∀ (x : X), ‖h x‖ ≤ M`
- `hr : ∀ (x : X), (starRingEnd ℂ) (h x) = h x`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.density`

Where a particle is likely to be found, as a measure.

```lean
def PhyslibQuantumMechanics.Dynamics.PairMotion.density.{u_1} {X : Type u_1} [MeasurableSpace X]
  {μ : MeasureTheory.Measure X} (ψ : ↥(MeasureTheory.Lp ℂ 2 μ)) : MeasureTheory.Measure X
```

Definition:

```lean
def density (ψ : Lp ℂ 2 μ) : Measure X := μ.withDensity fun x => ENNReal.ofReal (‖ψ x‖ ^ 2)
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.measurable_density`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.measurable_density.{u_1} {X : Type u_1}
  [MeasurableSpace X] {μ : MeasureTheory.Measure X} (ψ : ↥(MeasureTheory.Lp ℂ 2 μ)) :
  Measurable fun x => ENNReal.ofReal (‖↑↑ψ x‖ ^ 2)
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.instIsFiniteMeasureDensity`

```lean
instance PhyslibQuantumMechanics.Dynamics.PairMotion.instIsFiniteMeasureDensity.{u_1} {X : Type u_1}
  [MeasurableSpace X] {μ : MeasureTheory.Measure X} (ψ : ↥(MeasureTheory.Lp ℂ 2 μ)) :
  MeasureTheory.IsFiniteMeasure (PhyslibQuantumMechanics.Dynamics.PairMotion.density ψ)
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.inner_mult_self`

The mean of `h` in the state `ψ`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.inner_mult_self.{u_1} {X : Type u_1} [MeasurableSpace X]
  {μ : MeasureTheory.Measure X} {h : X → ℂ} {M : ℝ} (mh : MeasureTheory.AEStronglyMeasurable h μ)
  (hh : ∀ (x : X), ‖h x‖ ≤ M) (ψ : ↥(MeasureTheory.Lp ℂ 2 μ)) :
  inner ℂ ψ ((PhyslibQuantumMechanics.Dynamics.PairMotion.mult h M mh hh) ψ) =
    ∫ (x : X), h x ∂PhyslibQuantumMechanics.Dynamics.PairMotion.density ψ
```

Hypotheses:

- `mh : MeasureTheory.AEStronglyMeasurable h μ`
- `hh : ∀ (x : X), ‖h x‖ ≤ M`

### Motion that only turns phases

### `PhyslibQuantumMechanics.Dynamics.PairMotion.turnBy`

The factor that a state of the energy `e`, over `ħ`, has after the time `θ`.

```lean
def PhyslibQuantumMechanics.Dynamics.PairMotion.turnBy (e θ : ℝ) : ℂ
```

Definition:

```lean
def turnBy (e θ : ℝ) : ℂ := cexp ((-(θ * e) : ℝ) * I)
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.norm_turnBy`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.norm_turnBy (e θ : ℝ) :
  ‖PhyslibQuantumMechanics.Dynamics.PairMotion.turnBy e θ‖ = 1
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.turnBy_add`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.turnBy_add (e θ η : ℝ) :
  PhyslibQuantumMechanics.Dynamics.PairMotion.turnBy e (θ + η) =
    PhyslibQuantumMechanics.Dynamics.PairMotion.turnBy e θ *
      PhyslibQuantumMechanics.Dynamics.PairMotion.turnBy e η
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.turnBy_zero`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.turnBy_zero (e : ℝ) :
  PhyslibQuantumMechanics.Dynamics.PairMotion.turnBy e 0 = 1
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.norm_turnBy_quotient_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.norm_turnBy_quotient_le (e η : ℝ) :
  ‖(↑η)⁻¹ * (PhyslibQuantumMechanics.Dynamics.PairMotion.turnBy e η - 1) + Complex.I * ↑e‖ ≤ 2 * |e|
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.tendsto_turnBy_quotient`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.tendsto_turnBy_quotient (e : ℝ) :
  Filter.Tendsto
    (fun η =>
      (↑η)⁻¹ * (PhyslibQuantumMechanics.Dynamics.PairMotion.turnBy e η - 1) + Complex.I * ↑e)
    (nhdsWithin 0 {0}ᶜ) (nhds 0)
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.turn`

The motion in which the part of a state at `x` has the energy `e x`, over `ħ`.

```lean
def PhyslibQuantumMechanics.Dynamics.PairMotion.turn.{u_1} {X : Type u_1} [MeasurableSpace X]
  {μ : MeasureTheory.Measure X} {e : X → ℝ} (me : Measurable e) (θ : ℝ) :
  ↥(MeasureTheory.Lp ℂ 2 μ) →L[ℂ] ↥(MeasureTheory.Lp ℂ 2 μ)
```

Definition:

```lean
def turn (θ : ℝ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  mult (fun x => turnBy (e x) θ) 1 (by unfold turnBy; fun_prop) fun _ => (norm_turnBy _ _).le
```

### `PhyslibQuantumMechanics.Dynamics.PairMotion.turn_ae`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.turn_ae.{u_1} {X : Type u_1} [MeasurableSpace X]
  {μ : MeasureTheory.Measure X} {e : X → ℝ} (me : Measurable e) (θ : ℝ)
  (f : ↥(MeasureTheory.Lp ℂ 2 μ)) :
  ↑↑((PhyslibQuantumMechanics.Dynamics.PairMotion.turn me θ) f) =ᵐ[μ] fun x =>
    PhyslibQuantumMechanics.Dynamics.PairMotion.turnBy (e x) θ * ↑↑f x
```

Hypotheses:

- `me : Measurable e`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.turn_add`

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.turn_add.{u_1} {X : Type u_1} [MeasurableSpace X]
  {μ : MeasureTheory.Measure X} {e : X → ℝ} (me : Measurable e) (θ η : ℝ)
  (f : ↥(MeasureTheory.Lp ℂ 2 μ)) :
  (PhyslibQuantumMechanics.Dynamics.PairMotion.turn me (θ + η)) f =
    (PhyslibQuantumMechanics.Dynamics.PairMotion.turn me θ)
      ((PhyslibQuantumMechanics.Dynamics.PairMotion.turn me η) f)
```

Hypotheses:

- `me : Measurable e`

### `PhyslibQuantumMechanics.Dynamics.PairMotion.hasDerivAt_turn`

**Schrödinger's equation for a state with a finite energy.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.PairMotion.hasDerivAt_turn.{u_1} {X : Type u_1} [MeasurableSpace X]
  {μ : MeasureTheory.Measure X} {e : X → ℝ} (me : Measurable e) {f g : ↥(MeasureTheory.Lp ℂ 2 μ)}
  (h : ↑↑g =ᵐ[μ] fun x => ↑(e x) * ↑↑f x) (θ : ℝ) :
  HasDerivAt (fun θ => (PhyslibQuantumMechanics.Dynamics.PairMotion.turn me θ) f)
    (-Complex.I • (PhyslibQuantumMechanics.Dynamics.PairMotion.turn me θ) g) θ
```

Hypotheses:

- `me : Measurable e`
- `h : ↑↑g =ᵐ[μ] fun x => ↑(e x) * ↑↑f x`
