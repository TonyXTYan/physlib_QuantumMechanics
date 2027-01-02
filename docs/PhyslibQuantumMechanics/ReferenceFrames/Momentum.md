# Positions and momenta in the frame of a quantum particle

Module `PhyslibQuantumMechanics.ReferenceFrames.Momentum`, source [`PhyslibQuantumMechanics/ReferenceFrames/Momentum.lean`](../../../PhyslibQuantumMechanics/ReferenceFrames/Momentum.lean).

## Overview

`frameChange` acts on all square-integrable states. Positions and momenta are defined on fewer of
them. This file takes smooth states that decay rapidly (Schwartz functions of two positions), which
both operators keep and which are dense in the square-integrable states. The positions lie in any
real normed space `E`: the line, the plane or space.

## Key results

* `change`, `change_toLp` : the change of frame on Schwartz functions, and its **agreement with the
  unitary** on `L²`.
* `momentumB_change`, `momentumC_change` : B keeps its momentum, `π_B S = S p_B`, and the laboratory
  recoils, `π_C S = -S (p_A + p_B)`.
* `change_momentumA` : **`S p_A = -(π_B + π_C) S`**, equation 1d of Giacomini, Castro-Ruiz and Brukner,
  arXiv:1712.07207.
* `change_positionA`, `change_positionB` : `S x_A = -q_C S` and `S x_B = (q_B - q_C) S`, equations 1a
  and 1b.
* `position_momentum` : the canonical commutator `x p - p x = iħ`, so these are the usual operators.

## Hypotheses

The states are Schwartz functions. Self-adjointness on the full domains is not treated here.
Agreement with `L²` needs a finite-dimensional `E`.

### `PhyslibQuantumMechanics.ReferenceFrames.placeL`

`place` as a continuous linear equivalence.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.placeL.{u_3} (E : Type u_3) [NormedAddCommGroup E]
  [NormedSpace ℝ E] : (E × E) ≃L[ℝ] E × E
```

Definition:

```lean
def placeL (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : (E × E) ≃L[ℝ] E × E where
  toFun := place
  invFun := place.symm
  map_add' p q := by ext <;> simp <;> abel
  map_smul' r p := by ext <;> simp [smul_sub]
  left_inv := place.left_inv
  right_inv := place.right_inv
  continuous_toFun := by change Continuous fun p : E × E => (p.2 - p.1, -p.1); fun_prop
  continuous_invFun := by change Continuous fun q : E × E => (-q.2, q.1 - q.2); fun_prop
```

### `PhyslibQuantumMechanics.ReferenceFrames.placeL_apply`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.placeL_apply.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] (p : E × E) :
  (PhyslibQuantumMechanics.ReferenceFrames.placeL E) p = (p.2 - p.1, -p.1)
```

### `PhyslibQuantumMechanics.ReferenceFrames.placeL_symm_apply`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.placeL_symm_apply.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (q : E × E) :
  (PhyslibQuantumMechanics.ReferenceFrames.placeL E).symm q = (-q.2, q.1 - q.2)
```

## A. The change of frame on Schwartz functions

### `PhyslibQuantumMechanics.ReferenceFrames.change`

The change of frame on Schwartz functions: `(S ψ)(b, c) = ψ(-c, b - c)`.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.change.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F] :
  SchwartzMap (E × E) F ≃L[ℂ] SchwartzMap (E × E) F
```

Definition:

```lean
noncomputable def change : 𝓢(E × E, F) ≃L[ℂ] 𝓢(E × E, F) :=
  ContinuousLinearEquiv.equivOfInverse (compCLMOfContinuousLinearEquiv ℂ (placeL E).symm)
    (compCLMOfContinuousLinearEquiv ℂ (placeL E))
    (fun ψ => by ext p; simp) (fun ψ => by ext q; simp)
```

### `PhyslibQuantumMechanics.ReferenceFrames.change_apply`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.change_apply.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F]
  (ψ : SchwartzMap (E × E) F) (q : E × E) :
  (PhyslibQuantumMechanics.ReferenceFrames.change ψ) q = ψ (-q.2, q.1 - q.2)
```

### `PhyslibQuantumMechanics.ReferenceFrames.change_three`

Round the three frames.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.change_three.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F]
  (ψ : SchwartzMap (E × E) F) :
  PhyslibQuantumMechanics.ReferenceFrames.change
      (PhyslibQuantumMechanics.ReferenceFrames.change
        (PhyslibQuantumMechanics.ReferenceFrames.change ψ)) =
    ψ
```

### `PhyslibQuantumMechanics.ReferenceFrames.change_toLp`

**Agreement with the unitary.** On Schwartz functions `frameChange` is `change`. These functions
are dense in `L²` (`SchwartzMap.denseRange_toLpCLM`), so this determines the unitary.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.change_toLp.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure]
  (ψ : SchwartzMap (E × E) F) :
  (PhyslibQuantumMechanics.ReferenceFrames.change ψ).toLp 2 (μ.prod μ) =
    (PhyslibQuantumMechanics.ReferenceFrames.frameChange μ) (ψ.toLp 2 (μ.prod μ))
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`

## B. Momenta

### `PhyslibQuantumMechanics.ReferenceFrames.momentum`

The momentum `-iħ ∂` along a direction `m` in the space of both positions.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.momentum.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F] (ħ : ℝ) (m : E × E) :
  SchwartzMap (E × E) F →L[ℂ] SchwartzMap (E × E) F
```

Definition:

```lean
noncomputable def momentum (ħ : ℝ) (m : E × E) : 𝓢(E × E, F) →L[ℂ] 𝓢(E × E, F) :=
  (-(I * ħ)) • lineDerivOpCLM ℂ 𝓢(E × E, F) m
```

### `PhyslibQuantumMechanics.ReferenceFrames.momentum_apply`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.momentum_apply.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F]
  (ħ : ℝ) (m : E × E) (ψ : SchwartzMap (E × E) F) :
  (PhyslibQuantumMechanics.ReferenceFrames.momentum ħ m) ψ =
    -(Complex.I * ↑ħ) • LineDeriv.lineDerivOp m ψ
```

### `PhyslibQuantumMechanics.ReferenceFrames.momentum₁`

The momentum of the body in the first place along `v`: A for the laboratory, B for A.

```lean
abbrev PhyslibQuantumMechanics.ReferenceFrames.momentum₁.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F] (ħ : ℝ) (v : E) :
  SchwartzMap (E × E) F →L[ℂ] SchwartzMap (E × E) F
```

Definition:

```lean
noncomputable abbrev momentum₁ (ħ : ℝ) (v : E) : 𝓢(E × E, F) →L[ℂ] 𝓢(E × E, F) := momentum ħ (v, 0)
```

### `PhyslibQuantumMechanics.ReferenceFrames.momentum₂`

The momentum of the body in the second place along `v`: B for the laboratory, the laboratory
for A.

```lean
abbrev PhyslibQuantumMechanics.ReferenceFrames.momentum₂.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F] (ħ : ℝ) (v : E) :
  SchwartzMap (E × E) F →L[ℂ] SchwartzMap (E × E) F
```

Definition:

```lean
noncomputable abbrev momentum₂ (ħ : ℝ) (v : E) : 𝓢(E × E, F) →L[ℂ] 𝓢(E × E, F) := momentum ħ (0, v)
```

### `PhyslibQuantumMechanics.ReferenceFrames.momentum_add`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.momentum_add.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F]
  (ħ : ℝ) (m n : E × E) (ψ : SchwartzMap (E × E) F) :
  (PhyslibQuantumMechanics.ReferenceFrames.momentum ħ (m + n)) ψ =
    (PhyslibQuantumMechanics.ReferenceFrames.momentum ħ m) ψ +
      (PhyslibQuantumMechanics.ReferenceFrames.momentum ħ n) ψ
```

### `PhyslibQuantumMechanics.ReferenceFrames.momentum_neg`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.momentum_neg.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F]
  (ħ : ℝ) (m : E × E) (ψ : SchwartzMap (E × E) F) :
  (PhyslibQuantumMechanics.ReferenceFrames.momentum ħ (-m)) ψ =
    -(PhyslibQuantumMechanics.ReferenceFrames.momentum ħ m) ψ
```

### `PhyslibQuantumMechanics.ReferenceFrames.momentum_change`

The chain rule for the change of frame.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.momentum_change.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F]
  (ħ : ℝ) (m : E × E) (ψ : SchwartzMap (E × E) F) :
  (PhyslibQuantumMechanics.ReferenceFrames.momentum ħ m)
      (PhyslibQuantumMechanics.ReferenceFrames.change ψ) =
    PhyslibQuantumMechanics.ReferenceFrames.change
      ((PhyslibQuantumMechanics.ReferenceFrames.momentum ħ
          ((PhyslibQuantumMechanics.ReferenceFrames.placeL E).symm m))
        ψ)
```

### `PhyslibQuantumMechanics.ReferenceFrames.momentumB_change`

**B keeps its momentum**: `π_B S = S p_B`.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.momentumB_change.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F]
  (ħ : ℝ) (v : E) (ψ : SchwartzMap (E × E) F) :
  (PhyslibQuantumMechanics.ReferenceFrames.momentum₁ ħ v)
      (PhyslibQuantumMechanics.ReferenceFrames.change ψ) =
    PhyslibQuantumMechanics.ReferenceFrames.change
      ((PhyslibQuantumMechanics.ReferenceFrames.momentum₂ ħ v) ψ)
```

### `PhyslibQuantumMechanics.ReferenceFrames.momentumC_change`

**The laboratory recoils**: seen from A its momentum is minus the total momentum of A and B,
`π_C S = -S (p_A + p_B)`.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.momentumC_change.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F]
  (ħ : ℝ) (v : E) (ψ : SchwartzMap (E × E) F) :
  (PhyslibQuantumMechanics.ReferenceFrames.momentum₂ ħ v)
      (PhyslibQuantumMechanics.ReferenceFrames.change ψ) =
    -PhyslibQuantumMechanics.ReferenceFrames.change
        ((PhyslibQuantumMechanics.ReferenceFrames.momentum₁ ħ v) ψ +
          (PhyslibQuantumMechanics.ReferenceFrames.momentum₂ ħ v) ψ)
```

### `PhyslibQuantumMechanics.ReferenceFrames.change_momentumA`

**The momentum of A**: `S p_A = -(π_B + π_C) S`.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.change_momentumA.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F]
  (ħ : ℝ) (v : E) (ψ : SchwartzMap (E × E) F) :
  PhyslibQuantumMechanics.ReferenceFrames.change
      ((PhyslibQuantumMechanics.ReferenceFrames.momentum₁ ħ v) ψ) =
    -((PhyslibQuantumMechanics.ReferenceFrames.momentum₁ ħ v)
          (PhyslibQuantumMechanics.ReferenceFrames.change ψ) +
        (PhyslibQuantumMechanics.ReferenceFrames.momentum₂ ħ v)
          (PhyslibQuantumMechanics.ReferenceFrames.change ψ))
```

## C. Positions

### `PhyslibQuantumMechanics.ReferenceFrames.position₁`

The position operator of the first body, for the coordinate `ℓ`.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.position₁.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F] (ℓ : E →L[ℝ] ℝ) :
  SchwartzMap (E × E) F →L[ℂ] SchwartzMap (E × E) F
```

Definition:

```lean
noncomputable def position₁ (ℓ : E →L[ℝ] ℝ) : 𝓢(E × E, F) →L[ℂ] 𝓢(E × E, F) :=
  smulLeftCLM F fun p : E × E => ((ℓ p.1 : ℝ) : ℂ)
```

### `PhyslibQuantumMechanics.ReferenceFrames.position₂`

The position operator of the second body, for the coordinate `ℓ`.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.position₂.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F] (ℓ : E →L[ℝ] ℝ) :
  SchwartzMap (E × E) F →L[ℂ] SchwartzMap (E × E) F
```

Definition:

```lean
noncomputable def position₂ (ℓ : E →L[ℝ] ℝ) : 𝓢(E × E, F) →L[ℂ] 𝓢(E × E, F) :=
  smulLeftCLM F fun p : E × E => ((ℓ p.2 : ℝ) : ℂ)
```

### `PhyslibQuantumMechanics.ReferenceFrames.position₁_apply`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.position₁_apply.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F]
  (ℓ : E →L[ℝ] ℝ) (ψ : SchwartzMap (E × E) F) (p : E × E) :
  ((PhyslibQuantumMechanics.ReferenceFrames.position₁ ℓ) ψ) p = ↑(ℓ p.1) • ψ p
```

### `PhyslibQuantumMechanics.ReferenceFrames.position₂_apply`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.position₂_apply.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F]
  (ℓ : E →L[ℝ] ℝ) (ψ : SchwartzMap (E × E) F) (p : E × E) :
  ((PhyslibQuantumMechanics.ReferenceFrames.position₂ ℓ) ψ) p = ↑(ℓ p.2) • ψ p
```

### `PhyslibQuantumMechanics.ReferenceFrames.change_positionA`

**The position of A**: `S x_A = -q_C S`.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.change_positionA.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F]
  (ℓ : E →L[ℝ] ℝ) (ψ : SchwartzMap (E × E) F) :
  PhyslibQuantumMechanics.ReferenceFrames.change
      ((PhyslibQuantumMechanics.ReferenceFrames.position₁ ℓ) ψ) =
    -(PhyslibQuantumMechanics.ReferenceFrames.position₂ ℓ)
        (PhyslibQuantumMechanics.ReferenceFrames.change ψ)
```

### `PhyslibQuantumMechanics.ReferenceFrames.change_positionB`

**The position of B**: `S x_B = (q_B - q_C) S`.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.change_positionB.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F]
  (ℓ : E →L[ℝ] ℝ) (ψ : SchwartzMap (E × E) F) :
  PhyslibQuantumMechanics.ReferenceFrames.change
      ((PhyslibQuantumMechanics.ReferenceFrames.position₂ ℓ) ψ) =
    (PhyslibQuantumMechanics.ReferenceFrames.position₁ ℓ)
        (PhyslibQuantumMechanics.ReferenceFrames.change ψ) -
      (PhyslibQuantumMechanics.ReferenceFrames.position₂ ℓ)
        (PhyslibQuantumMechanics.ReferenceFrames.change ψ)
```

### `PhyslibQuantumMechanics.ReferenceFrames.position_momentum`

**The canonical commutator** `x p - p x = iħ`, for the first body: along `v` with the
coordinate `ℓ` it is `iħ ℓ(v)`.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.position_momentum.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F]
  (ħ : ℝ) (ℓ : E →L[ℝ] ℝ) (v : E) (ψ : SchwartzMap (E × E) F) :
  (PhyslibQuantumMechanics.ReferenceFrames.position₁ ℓ)
        ((PhyslibQuantumMechanics.ReferenceFrames.momentum₁ ħ v) ψ) -
      (PhyslibQuantumMechanics.ReferenceFrames.momentum₁ ħ v)
        ((PhyslibQuantumMechanics.ReferenceFrames.position₁ ℓ) ψ) =
    (Complex.I * ↑ħ * ↑(ℓ v)) • ψ
```
