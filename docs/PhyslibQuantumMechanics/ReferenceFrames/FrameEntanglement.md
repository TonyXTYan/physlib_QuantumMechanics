# Entanglement depends on the quantum reference frame

Module `PhyslibQuantumMechanics.ReferenceFrames.FrameEntanglement`, source [`PhyslibQuantumMechanics/ReferenceFrames/FrameEntanglement.lean`](../../../PhyslibQuantumMechanics/ReferenceFrames/FrameEntanglement.lean).

## Overview

Whether two bodies are entangled depends on the body that looks at them. The laboratory sees the
particles A and B. From A, the two bodies are B and the laboratory. The examples here are Gaussian
states on the line. They are square-integrable, unlike the sharp positions in figure 3 of
Giacomini, Castro-Ruiz and Brukner, arXiv:1712.07207, which shows the same effect.

## Key results

* `isProduct_frameChange_iff` : A sees a product state exactly when the laboratory sees
  `φ(a) χ(b - a)`, where B is placed relative to A.
* `packet_isProduct`, `packet_entangled` : **two independent Gaussian packets are a product for the
  laboratory and entangled for A**, for all widths.
* `linked_entangled`, `linked_isProduct` : **two packets that are tied together are entangled for the
  laboratory and a product for A.**
* `purity_packet`, `purity_frameChange_packet` : for the first state the purity of one body is 1 for
  the laboratory and **`√(α / (α + β))` for A**. The packets are `exp(-α a²)` and `exp(-β b²)`. So the
  purity goes to 0 when A is spread out far more than B, and to 1 when A is far sharper than B.

## Hypotheses

`α` and `β` are positive. The states are not normalised, and the purity is divided by the fourth
power of the norm. A product state equals `φ(a) χ(b)` for almost every pair of positions. Nothing is
asked of `φ` and `χ`, which makes "not a product" the stronger statement.

## A. Product states

### `PhyslibQuantumMechanics.ReferenceFrames.IsProduct`

The wave function is a product `φ(a) χ(b)` for almost every pair of positions.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.IsProduct.{u_1} {G : Type u_1} [MeasurableSpace G]
  (μ : MeasureTheory.Measure G) (f : G × G → ℂ) : Prop
```

Definition:

```lean
def IsProduct (μ : Measure G) (f : G × G → ℂ) : Prop :=
  ∃ φ χ : G → ℂ, f =ᵐ[μ.prod μ] fun p => φ p.1 * χ p.2
```

### `PhyslibQuantumMechanics.ReferenceFrames.IsProduct.congr`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.IsProduct.congr.{u_1} {G : Type u_1} [MeasurableSpace G]
  {μ : MeasureTheory.Measure G} {f g : G × G → ℂ}
  (h : PhyslibQuantumMechanics.ReferenceFrames.IsProduct μ f) (e : g =ᵐ[μ.prod μ] f) :
  PhyslibQuantumMechanics.ReferenceFrames.IsProduct μ g
```

Hypotheses:

- `h : PhyslibQuantumMechanics.ReferenceFrames.IsProduct μ f`
- `e : g =ᵐ[μ.prod μ] f`

### `PhyslibQuantumMechanics.ReferenceFrames.isProduct_frameChange_iff`

**When A sees a product**: exactly when the laboratory sees a state in which B is placed
relative to A.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.isProduct_frameChange_iff.{u_1} {G : Type u_1}
  [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
  (μ : MeasureTheory.Measure G) [MeasureTheory.SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  (ψ : ↥(MeasureTheory.Lp ℂ 2 (μ.prod μ))) :
  PhyslibQuantumMechanics.ReferenceFrames.IsProduct μ
      ↑↑((PhyslibQuantumMechanics.ReferenceFrames.frameChange μ) ψ) ↔
    ∃ φ χ, ↑↑ψ =ᵐ[μ.prod μ] fun p => φ p.1 * χ (p.2 - p.1)
```

Hypotheses:

- `[MeasurableAdd₂ G]`
- `[MeasurableNeg G]`
- `[MeasureTheory.SFinite μ]`
- `[μ.IsAddLeftInvariant]`
- `[μ.IsNegInvariant]`

### `PhyslibQuantumMechanics.ReferenceFrames.IsProduct.minor`

**A test for product states.** If a product state is continuous, then
`f(a, b) f(a', b') = f(a, b') f(a', b)` for all positions.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.IsProduct.minor.{u_1} {G : Type u_1} [MeasurableSpace G]
  [TopologicalSpace G] {μ : MeasureTheory.Measure G} [MeasureTheory.SFinite μ] [μ.IsOpenPosMeasure]
  {f : G × G → ℂ} (h : PhyslibQuantumMechanics.ReferenceFrames.IsProduct μ f) (hf : Continuous f)
  (a a' b b' : G) : f (a, b) * f (a', b') = f (a, b') * f (a', b)
```

Hypotheses:

- `[MeasureTheory.SFinite μ]`
- `[μ.IsOpenPosMeasure]`
- `h : PhyslibQuantumMechanics.ReferenceFrames.IsProduct μ f`
- `hf : Continuous f`

## B. Gaussian states

### `PhyslibQuantumMechanics.ReferenceFrames.packetFun`

The wave function `exp(-(α a² + β b²))`: A and B in two independent packets.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.packetFun (α β : ℝ) (p : ℝ × ℝ) : ℂ
```

Definition:

```lean
noncomputable def packetFun (α β : ℝ) (p : ℝ × ℝ) : ℂ := (Real.exp (-(α * p.1 ^ 2 + β * p.2 ^ 2)) : ℝ)
```

### `PhyslibQuantumMechanics.ReferenceFrames.memLp_packetFun`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.memLp_packetFun {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
  MeasureTheory.MemLp (PhyslibQuantumMechanics.ReferenceFrames.packetFun α β) 2
    (MeasureTheory.volume.prod MeasureTheory.volume)
```

Hypotheses:

- `hα : 0 < α`
- `hβ : 0 < β`

### `PhyslibQuantumMechanics.ReferenceFrames.packet`

**Two independent packets** as a state of the laboratory.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.packet {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
  ↥(MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.prod MeasureTheory.volume))
```

Definition:

```lean
noncomputable def packet {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) := (memLp_packetFun hα hβ).toLp _
```

### `PhyslibQuantumMechanics.ReferenceFrames.linked`

**Two packets that are tied together**: `exp(-(α (b - a)² + β a²))`, with A in a packet about the
origin and B in a packet about A.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.linked {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
  ↥(MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.prod MeasureTheory.volume))
```

Definition:

```lean
noncomputable def linked {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) := (frameChange (volume : Measure ℝ)).symm (packet hα hβ)
```

### `PhyslibQuantumMechanics.ReferenceFrames.packet_ae`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.packet_ae {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
  ↑↑(PhyslibQuantumMechanics.ReferenceFrames.packet hα
          hβ) =ᵐ[MeasureTheory.volume.prod MeasureTheory.volume]
    PhyslibQuantumMechanics.ReferenceFrames.packetFun α β
```

Hypotheses:

- `hα : 0 < α`
- `hβ : 0 < β`

### `PhyslibQuantumMechanics.ReferenceFrames.frameChange_packet_ae`

What A sees of two independent packets.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.frameChange_packet_ae {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
  ↑↑((PhyslibQuantumMechanics.ReferenceFrames.frameChange MeasureTheory.volume)
          (PhyslibQuantumMechanics.ReferenceFrames.packet hα
            hβ)) =ᵐ[MeasureTheory.volume.prod MeasureTheory.volume]
    fun q => ↑(Real.exp (-(α * q.2 ^ 2 + β * (q.1 - q.2) ^ 2)))
```

Hypotheses:

- `hα : 0 < α`
- `hβ : 0 < β`

### `PhyslibQuantumMechanics.ReferenceFrames.linked_ae`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.linked_ae {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
  ↑↑(PhyslibQuantumMechanics.ReferenceFrames.linked hα
          hβ) =ᵐ[MeasureTheory.volume.prod MeasureTheory.volume]
    fun p => ↑(Real.exp (-(α * (p.2 - p.1) ^ 2 + β * p.1 ^ 2)))
```

Hypotheses:

- `hα : 0 < α`
- `hβ : 0 < β`

### `PhyslibQuantumMechanics.ReferenceFrames.packet_isProduct`

The laboratory sees a product.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.packet_isProduct {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
  PhyslibQuantumMechanics.ReferenceFrames.IsProduct MeasureTheory.volume
    ↑↑(PhyslibQuantumMechanics.ReferenceFrames.packet hα hβ)
```

Hypotheses:

- `hα : 0 < α`
- `hβ : 0 < β`

### `PhyslibQuantumMechanics.ReferenceFrames.packet_entangled`

**A sees entanglement** in the same state, whatever the widths.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.packet_entangled {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
  ¬PhyslibQuantumMechanics.ReferenceFrames.IsProduct MeasureTheory.volume
      ↑↑((PhyslibQuantumMechanics.ReferenceFrames.frameChange MeasureTheory.volume)
            (PhyslibQuantumMechanics.ReferenceFrames.packet hα hβ))
```

Hypotheses:

- `hα : 0 < α`
- `hβ : 0 < β`

### `PhyslibQuantumMechanics.ReferenceFrames.linked_entangled`

**The laboratory sees entanglement** when the two packets are tied together.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.linked_entangled {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
  ¬PhyslibQuantumMechanics.ReferenceFrames.IsProduct MeasureTheory.volume
      ↑↑(PhyslibQuantumMechanics.ReferenceFrames.linked hα hβ)
```

Hypotheses:

- `hα : 0 < α`
- `hβ : 0 < β`

### `PhyslibQuantumMechanics.ReferenceFrames.linked_isProduct`

A sees a product in that state.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.linked_isProduct {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
  PhyslibQuantumMechanics.ReferenceFrames.IsProduct MeasureTheory.volume
    ↑↑((PhyslibQuantumMechanics.ReferenceFrames.frameChange MeasureTheory.volume)
          (PhyslibQuantumMechanics.ReferenceFrames.linked hα hβ))
```

Hypotheses:

- `hα : 0 < α`
- `hβ : 0 < β`

## C. How much entanglement

### `PhyslibQuantumMechanics.ReferenceFrames.densityKernel`

The density matrix of the first body, `ρ(a, a') = ∫ f(a, b) f(a', b)* db`.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.densityKernel (f : ℝ × ℝ → ℂ) (a a' : ℝ) : ℂ
```

Definition:

```lean
noncomputable def densityKernel (f : ℝ × ℝ → ℂ) (a a' : ℝ) : ℂ := ∫ b, f (a, b) * conj (f (a', b))
```

### `PhyslibQuantumMechanics.ReferenceFrames.purity`

**The purity `tr ρ² / (tr ρ)²` of the first body.**

```lean
def PhyslibQuantumMechanics.ReferenceFrames.purity (f : ℝ × ℝ → ℂ) : ℝ
```

Definition:

```lean
noncomputable def purity (f : ℝ × ℝ → ℂ) : ℝ :=
  (∫ a, ∫ a', ‖densityKernel f a a'‖ ^ 2) / (∫ a, ∫ b, ‖f (a, b)‖ ^ 2) ^ 2
```

### `PhyslibQuantumMechanics.ReferenceFrames.purity_congr_ae`

The purity depends only on the state.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.purity_congr_ae {f g : ℝ × ℝ → ℂ}
  (h : f =ᵐ[MeasureTheory.volume.prod MeasureTheory.volume] g) :
  PhyslibQuantumMechanics.ReferenceFrames.purity f =
    PhyslibQuantumMechanics.ReferenceFrames.purity g
```

Hypotheses:

- `h : f =ᵐ[MeasureTheory.volume.prod MeasureTheory.volume] g`

### `PhyslibQuantumMechanics.ReferenceFrames.integral_exp_quadratic`

The Gaussian integral with a linear term.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.integral_exp_quadratic {p : ℝ} (hp : 0 < p) (q r : ℝ) :
  ∫ (x : ℝ), Real.exp (-(p * x ^ 2 + 2 * q * x + r)) = √(Real.pi / p) * Real.exp (q ^ 2 / p - r)
```

Hypotheses:

- `hp : 0 < p`

### `PhyslibQuantumMechanics.ReferenceFrames.purity_gaussian`

**The purity of a Gaussian state** `exp(-(A a² + B b² + 2 C a b))` is `√(1 - C²/(A B))`.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.purity_gaussian {A B C : ℝ} (hA : 0 < A) (hB : 0 < B)
  (hC : C ^ 2 < A * B) :
  (PhyslibQuantumMechanics.ReferenceFrames.purity fun p =>
      ↑(Real.exp (-(A * p.1 ^ 2 + B * p.2 ^ 2 + 2 * C * p.1 * p.2)))) =
    √(1 - C ^ 2 / (A * B))
```

Hypotheses:

- `hA : 0 < A`
- `hB : 0 < B`
- `hC : C ^ 2 < A * B`

### `PhyslibQuantumMechanics.ReferenceFrames.purity_packet`

For the laboratory the two independent packets are pure.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.purity_packet {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
  PhyslibQuantumMechanics.ReferenceFrames.purity
      ↑↑(PhyslibQuantumMechanics.ReferenceFrames.packet hα hβ) =
    1
```

Hypotheses:

- `hα : 0 < α`
- `hβ : 0 < β`

### `PhyslibQuantumMechanics.ReferenceFrames.purity_frameChange_packet`

**For A the purity is `√(α / (α + β))`**, always below 1.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.purity_frameChange_packet {α β : ℝ} (hα : 0 < α)
  (hβ : 0 < β) :
  PhyslibQuantumMechanics.ReferenceFrames.purity
      ↑↑((PhyslibQuantumMechanics.ReferenceFrames.frameChange MeasureTheory.volume)
            (PhyslibQuantumMechanics.ReferenceFrames.packet hα hβ)) =
    √(α / (α + β))
```

Hypotheses:

- `hα : 0 < α`
- `hβ : 0 < β`
