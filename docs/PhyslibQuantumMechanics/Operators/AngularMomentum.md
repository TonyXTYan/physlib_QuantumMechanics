# Angular momentum from its commutators

Module `PhyslibQuantumMechanics.Operators.AngularMomentum`, source [`PhyslibQuantumMechanics/Operators/AngularMomentum.lean`](../../../PhyslibQuantumMechanics/Operators/AngularMomentum.lean).

## Overview

`IsAngularMomentum ħ Jx Jy Jz` says that three operators on a complex vector space obey
`[Jx, Jy] = iħ Jz` and its cyclic versions. On an inner product space the operators are also taken to
be symmetric (`⟪J v, w⟫ = ⟪v, J w⟫`); the space can be any common domain of the operators, of any
dimension.

## Key results

* `sharp_two_components` : a state sharp in two components has all three equal to zero.
* `turn_commutator` : `U_x U_y - U_y U_x = -(ε²/ħ²)[J_x, J_y]` for the small turns `1 - iεJ/ħ`.
* `cross_turns` : for arrows, `x × (y × v) - y × (x × v) = (x × y) × v`.
* `sq_eigenvalue_le` : `m² ≤ λ`.
* `spin_spectrum` : if a nonzero state is sharp in `J² = ħ²λ` and `J_z = ħm`, then `λ = l(l+1)` with
  `2l` a whole number, `m` is one of `-l, -l+1, …, l`, and each of these `2l + 1` values occurs.
* `dirac_identity`, `selection_rule_l`, `selection_rule_m` : for a vector operator with
  `J · V = 0`, a nonzero matrix element between `l` and `l'` needs `l' = l ± 1` (or
  `l = l' = 0`), and one of its `z` component needs `m' = m`.

### `PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum`

`[Jx, Jy] = iħ Jz` and its cyclic versions.

```lean
structure PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum.{u_1} {V : Type u_1} [AddCommGroup V]
  [Module ℂ V] (ħ : ℝ) (Jx Jy Jz : Module.End ℂ V) : Prop
```

Definition:

```lean
structure IsAngularMomentum (ħ : ℝ) (Jx Jy Jz : Module.End ℂ V) : Prop where
  xy : Jx * Jy - Jy * Jx = (I * ħ) • Jz
  yz : Jy * Jz - Jz * Jy = (I * ħ) • Jx
  zx : Jz * Jx - Jx * Jz = (I * ħ) • Jy
```

### `PhyslibQuantumMechanics.AngularMomentum.sharp_two_components`

**Two sharp components.** If `ψ` is an eigenstate of `Jx` and `Jy`, then all three components
send it to zero; for `ψ ≠ 0` both eigenvalues are zero.

```lean
theorem PhyslibQuantumMechanics.AngularMomentum.sharp_two_components.{u_1} {V : Type u_1} [AddCommGroup V]
  [Module ℂ V] {ħ : ℝ} {Jx Jy Jz : Module.End ℂ V}
  (h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz) (hħ : ħ ≠ 0) {ψ : V}
  {a b : ℂ} (hx : Jx ψ = a • ψ) (hy : Jy ψ = b • ψ) : Jx ψ = 0 ∧ Jy ψ = 0 ∧ Jz ψ = 0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz`
- `hħ : ħ ≠ 0`
- `hx : Jx ψ = a • ψ`
- `hy : Jy ψ = b • ψ`

### `PhyslibQuantumMechanics.AngularMomentum.turn_commutator`

**Order of two small turns.** With `U_x = 1 - iεJ_x/ħ` and `U_y = 1 - iεJ_y/ħ`,
`U_x U_y - U_y U_x = -(ε²/ħ²) [J_x, J_y]`, with no further terms.

```lean
theorem PhyslibQuantumMechanics.AngularMomentum.turn_commutator.{u_1} {V : Type u_1} [AddCommGroup V]
  [Module ℂ V] (ε ħ : ℝ) (A B : Module.End ℂ V) :
  (1 - (Complex.I * ↑ε / ↑ħ) • A) * (1 - (Complex.I * ↑ε / ↑ħ) • B) -
      (1 - (Complex.I * ↑ε / ↑ħ) • B) * (1 - (Complex.I * ↑ε / ↑ħ) • A) =
    -(↑ε ^ 2 / ↑ħ ^ 2) • (A * B - B * A)
```

### `PhyslibQuantumMechanics.AngularMomentum.cross_turns`

**Small turns of an arrow.** The difference of two small turns in either order is a small turn
about the third axis: `x × (y × v) - y × (x × v) = (x × y) × v`.

```lean
theorem PhyslibQuantumMechanics.AngularMomentum.cross_turns (x y v : Fin 3 → ℝ) :
  (crossProduct x) ((crossProduct y) v) - (crossProduct y) ((crossProduct x) v) =
    (crossProduct ((crossProduct x) y)) v
```

### `PhyslibQuantumMechanics.AngularMomentum.sq`

`J² = Jx² + Jy² + Jz²`.

```lean
def PhyslibQuantumMechanics.AngularMomentum.sq.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (Jx Jy Jz : E →ₗ[ℂ] E) (v : E) : E
```

Definition:

```lean
def sq (Jx Jy Jz : E →ₗ[ℂ] E) (v : E) : E := Jx (Jx v) + Jy (Jy v) + Jz (Jz v)
```

### `PhyslibQuantumMechanics.AngularMomentum.up`

The raising operator `Jx + iJy`.

```lean
def PhyslibQuantumMechanics.AngularMomentum.up.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (Jx Jy : E →ₗ[ℂ] E) : E →ₗ[ℂ] E
```

Definition:

```lean
def up (Jx Jy : E →ₗ[ℂ] E) : E →ₗ[ℂ] E := Jx + I • Jy
```

### `PhyslibQuantumMechanics.AngularMomentum.down`

The lowering operator `Jx - iJy`.

```lean
def PhyslibQuantumMechanics.AngularMomentum.down.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (Jx Jy : E →ₗ[ℂ] E) : E →ₗ[ℂ] E
```

Definition:

```lean
def down (Jx Jy : E →ₗ[ℂ] E) : E →ₗ[ℂ] E := Jx - I • Jy
```

### `PhyslibQuantumMechanics.AngularMomentum.comm_xy`

```lean
theorem PhyslibQuantumMechanics.AngularMomentum.comm_xy.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {Jx Jy Jz : E →ₗ[ℂ] E}
  (h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz) (v : E) :
  Jx (Jy v) = Jy (Jx v) + (Complex.I * ↑ħ) • Jz v
```

Hypotheses:

- `h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz`

### `PhyslibQuantumMechanics.AngularMomentum.comm_yz`

```lean
theorem PhyslibQuantumMechanics.AngularMomentum.comm_yz.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {Jx Jy Jz : E →ₗ[ℂ] E}
  (h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz) (v : E) :
  Jy (Jz v) = Jz (Jy v) + (Complex.I * ↑ħ) • Jx v
```

Hypotheses:

- `h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz`

### `PhyslibQuantumMechanics.AngularMomentum.comm_zx`

```lean
theorem PhyslibQuantumMechanics.AngularMomentum.comm_zx.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {Jx Jy Jz : E →ₗ[ℂ] E}
  (h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz) (v : E) :
  Jz (Jx v) = Jx (Jz v) + (Complex.I * ↑ħ) • Jy v
```

Hypotheses:

- `h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz`

### `PhyslibQuantumMechanics.AngularMomentum.jz_up`

`Jz (J₊ v) = J₊ (Jz v) + ħ J₊ v`.

```lean
theorem PhyslibQuantumMechanics.AngularMomentum.jz_up.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {Jx Jy Jz : E →ₗ[ℂ] E}
  (h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz) (v : E) :
  Jz ((PhyslibQuantumMechanics.AngularMomentum.up Jx Jy) v) =
    (PhyslibQuantumMechanics.AngularMomentum.up Jx Jy) (Jz v) +
      ↑ħ • (PhyslibQuantumMechanics.AngularMomentum.up Jx Jy) v
```

Hypotheses:

- `h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz`

### `PhyslibQuantumMechanics.AngularMomentum.jz_down`

`Jz (J₋ v) = J₋ (Jz v) - ħ J₋ v`.

```lean
theorem PhyslibQuantumMechanics.AngularMomentum.jz_down.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {Jx Jy Jz : E →ₗ[ℂ] E}
  (h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz) (v : E) :
  Jz ((PhyslibQuantumMechanics.AngularMomentum.down Jx Jy) v) =
    (PhyslibQuantumMechanics.AngularMomentum.down Jx Jy) (Jz v) -
      ↑ħ • (PhyslibQuantumMechanics.AngularMomentum.down Jx Jy) v
```

Hypotheses:

- `h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz`

### `PhyslibQuantumMechanics.AngularMomentum.down_up`

`J₋ J₊ = J² - Jz² - ħ Jz`.

```lean
theorem PhyslibQuantumMechanics.AngularMomentum.down_up.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {Jx Jy Jz : E →ₗ[ℂ] E}
  (h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz) (v : E) :
  (PhyslibQuantumMechanics.AngularMomentum.down Jx Jy)
      ((PhyslibQuantumMechanics.AngularMomentum.up Jx Jy) v) =
    PhyslibQuantumMechanics.AngularMomentum.sq Jx Jy Jz v - Jz (Jz v) - ↑ħ • Jz v
```

Hypotheses:

- `h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz`

### `PhyslibQuantumMechanics.AngularMomentum.up_down`

`J₊ J₋ = J² - Jz² + ħ Jz`.

```lean
theorem PhyslibQuantumMechanics.AngularMomentum.up_down.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {Jx Jy Jz : E →ₗ[ℂ] E}
  (h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz) (v : E) :
  (PhyslibQuantumMechanics.AngularMomentum.up Jx Jy)
      ((PhyslibQuantumMechanics.AngularMomentum.down Jx Jy) v) =
    PhyslibQuantumMechanics.AngularMomentum.sq Jx Jy Jz v - Jz (Jz v) + ↑ħ • Jz v
```

Hypotheses:

- `h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz`

### `PhyslibQuantumMechanics.AngularMomentum.sq_up`

`J²` commutes with `J₊`.

```lean
theorem PhyslibQuantumMechanics.AngularMomentum.sq_up.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {Jx Jy Jz : E →ₗ[ℂ] E}
  (h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz) (v : E) :
  PhyslibQuantumMechanics.AngularMomentum.sq Jx Jy Jz
      ((PhyslibQuantumMechanics.AngularMomentum.up Jx Jy) v) =
    (PhyslibQuantumMechanics.AngularMomentum.up Jx Jy)
      (PhyslibQuantumMechanics.AngularMomentum.sq Jx Jy Jz v)
```

Hypotheses:

- `h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz`

### `PhyslibQuantumMechanics.AngularMomentum.sq_down`

`J²` commutes with `J₋`.

```lean
theorem PhyslibQuantumMechanics.AngularMomentum.sq_down.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {Jx Jy Jz : E →ₗ[ℂ] E}
  (h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz) (v : E) :
  PhyslibQuantumMechanics.AngularMomentum.sq Jx Jy Jz
      ((PhyslibQuantumMechanics.AngularMomentum.down Jx Jy) v) =
    (PhyslibQuantumMechanics.AngularMomentum.down Jx Jy)
      (PhyslibQuantumMechanics.AngularMomentum.sq Jx Jy Jz v)
```

Hypotheses:

- `h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz`

### `PhyslibQuantumMechanics.AngularMomentum.inner_down_up`

```lean
theorem PhyslibQuantumMechanics.AngularMomentum.inner_down_up.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {Jx Jy : E →ₗ[ℂ] E}
  (sx : ∀ (v w : E), inner ℂ (Jx v) w = inner ℂ v (Jx w))
  (sy : ∀ (v w : E), inner ℂ (Jy v) w = inner ℂ v (Jy w)) (v w : E) :
  inner ℂ ((PhyslibQuantumMechanics.AngularMomentum.up Jx Jy) v) w =
    inner ℂ v ((PhyslibQuantumMechanics.AngularMomentum.down Jx Jy) w)
```

Hypotheses:

- `sx : ∀ (v w : E), inner ℂ (Jx v) w = inner ℂ v (Jx w)`
- `sy : ∀ (v w : E), inner ℂ (Jy v) w = inner ℂ v (Jy w)`

### `PhyslibQuantumMechanics.AngularMomentum.inner_up_down`

```lean
theorem PhyslibQuantumMechanics.AngularMomentum.inner_up_down.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {Jx Jy : E →ₗ[ℂ] E}
  (sx : ∀ (v w : E), inner ℂ (Jx v) w = inner ℂ v (Jx w))
  (sy : ∀ (v w : E), inner ℂ (Jy v) w = inner ℂ v (Jy w)) (v w : E) :
  inner ℂ ((PhyslibQuantumMechanics.AngularMomentum.down Jx Jy) v) w =
    inner ℂ v ((PhyslibQuantumMechanics.AngularMomentum.up Jx Jy) w)
```

Hypotheses:

- `sx : ∀ (v w : E), inner ℂ (Jx v) w = inner ℂ v (Jx w)`
- `sy : ∀ (v w : E), inner ℂ (Jy v) w = inner ℂ v (Jy w)`

### `PhyslibQuantumMechanics.AngularMomentum.norm_up_sq`

`‖J₊ψ‖² = ħ²(λ - m(m+1)) ‖ψ‖²`.

```lean
theorem PhyslibQuantumMechanics.AngularMomentum.norm_up_sq.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {Jx Jy Jz : E →ₗ[ℂ] E}
  (h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz)
  (sx : ∀ (v w : E), inner ℂ (Jx v) w = inner ℂ v (Jx w))
  (sy : ∀ (v w : E), inner ℂ (Jy v) w = inner ℂ v (Jy w)) {ψ : E} {l2 m : ℝ}
  (h2 : PhyslibQuantumMechanics.AngularMomentum.sq Jx Jy Jz ψ = ↑(ħ ^ 2 * l2) • ψ)
  (hz : Jz ψ = ↑(ħ * m) • ψ) :
  ‖(PhyslibQuantumMechanics.AngularMomentum.up Jx Jy) ψ‖ ^ 2 = ħ ^ 2 * (l2 - m * (m + 1)) * ‖ψ‖ ^ 2
```

Hypotheses:

- `h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz`
- `sx : ∀ (v w : E), inner ℂ (Jx v) w = inner ℂ v (Jx w)`
- `sy : ∀ (v w : E), inner ℂ (Jy v) w = inner ℂ v (Jy w)`
- `h2 : PhyslibQuantumMechanics.AngularMomentum.sq Jx Jy Jz ψ = ↑(ħ ^ 2 * l2) • ψ`
- `hz : Jz ψ = ↑(ħ * m) • ψ`

### `PhyslibQuantumMechanics.AngularMomentum.norm_down_sq`

`‖J₋ψ‖² = ħ²(λ - m(m-1)) ‖ψ‖²`.

```lean
theorem PhyslibQuantumMechanics.AngularMomentum.norm_down_sq.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {Jx Jy Jz : E →ₗ[ℂ] E}
  (h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz)
  (sx : ∀ (v w : E), inner ℂ (Jx v) w = inner ℂ v (Jx w))
  (sy : ∀ (v w : E), inner ℂ (Jy v) w = inner ℂ v (Jy w)) {ψ : E} {l2 m : ℝ}
  (h2 : PhyslibQuantumMechanics.AngularMomentum.sq Jx Jy Jz ψ = ↑(ħ ^ 2 * l2) • ψ)
  (hz : Jz ψ = ↑(ħ * m) • ψ) :
  ‖(PhyslibQuantumMechanics.AngularMomentum.down Jx Jy) ψ‖ ^ 2 =
    ħ ^ 2 * (l2 - m * (m - 1)) * ‖ψ‖ ^ 2
```

Hypotheses:

- `h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz`
- `sx : ∀ (v w : E), inner ℂ (Jx v) w = inner ℂ v (Jx w)`
- `sy : ∀ (v w : E), inner ℂ (Jy v) w = inner ℂ v (Jy w)`
- `h2 : PhyslibQuantumMechanics.AngularMomentum.sq Jx Jy Jz ψ = ↑(ħ ^ 2 * l2) • ψ`
- `hz : Jz ψ = ↑(ħ * m) • ψ`

### `PhyslibQuantumMechanics.AngularMomentum.sq_eigenvalue_le`

**The `z` component is bounded by the length**: `m² ≤ λ`.

```lean
theorem PhyslibQuantumMechanics.AngularMomentum.sq_eigenvalue_le.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {Jx Jy Jz : E →ₗ[ℂ] E}
  (h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz) (hħ : ħ ≠ 0)
  (sx : ∀ (v w : E), inner ℂ (Jx v) w = inner ℂ v (Jx w))
  (sy : ∀ (v w : E), inner ℂ (Jy v) w = inner ℂ v (Jy w)) {ψ : E} (hψ : ψ ≠ 0) {l2 m : ℝ}
  (h2 : PhyslibQuantumMechanics.AngularMomentum.sq Jx Jy Jz ψ = ↑(ħ ^ 2 * l2) • ψ)
  (hz : Jz ψ = ↑(ħ * m) • ψ) : m ^ 2 ≤ l2
```

Hypotheses:

- `h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz`
- `hħ : ħ ≠ 0`
- `sx : ∀ (v w : E), inner ℂ (Jx v) w = inner ℂ v (Jx w)`
- `sy : ∀ (v w : E), inner ℂ (Jy v) w = inner ℂ v (Jy w)`
- `hψ : ψ ≠ 0`
- `h2 : PhyslibQuantumMechanics.AngularMomentum.sq Jx Jy Jz ψ = ↑(ħ ^ 2 * l2) • ψ`
- `hz : Jz ψ = ↑(ħ * m) • ψ`

### `PhyslibQuantumMechanics.AngularMomentum.up_state`

One step up keeps `λ` and adds one to `m`.

```lean
theorem PhyslibQuantumMechanics.AngularMomentum.up_state.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {Jx Jy Jz : E →ₗ[ℂ] E}
  (h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz) {ψ : E} {l2 m : ℝ}
  (h2 : PhyslibQuantumMechanics.AngularMomentum.sq Jx Jy Jz ψ = ↑(ħ ^ 2 * l2) • ψ)
  (hz : Jz ψ = ↑(ħ * m) • ψ) :
  PhyslibQuantumMechanics.AngularMomentum.sq Jx Jy Jz
        ((PhyslibQuantumMechanics.AngularMomentum.up Jx Jy) ψ) =
      ↑(ħ ^ 2 * l2) • (PhyslibQuantumMechanics.AngularMomentum.up Jx Jy) ψ ∧
    Jz ((PhyslibQuantumMechanics.AngularMomentum.up Jx Jy) ψ) =
      ↑(ħ * (m + 1)) • (PhyslibQuantumMechanics.AngularMomentum.up Jx Jy) ψ
```

Hypotheses:

- `h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz`
- `h2 : PhyslibQuantumMechanics.AngularMomentum.sq Jx Jy Jz ψ = ↑(ħ ^ 2 * l2) • ψ`
- `hz : Jz ψ = ↑(ħ * m) • ψ`

### `PhyslibQuantumMechanics.AngularMomentum.down_state`

One step down keeps `λ` and takes one from `m`.

```lean
theorem PhyslibQuantumMechanics.AngularMomentum.down_state.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {Jx Jy Jz : E →ₗ[ℂ] E}
  (h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz) {ψ : E} {l2 m : ℝ}
  (h2 : PhyslibQuantumMechanics.AngularMomentum.sq Jx Jy Jz ψ = ↑(ħ ^ 2 * l2) • ψ)
  (hz : Jz ψ = ↑(ħ * m) • ψ) :
  PhyslibQuantumMechanics.AngularMomentum.sq Jx Jy Jz
        ((PhyslibQuantumMechanics.AngularMomentum.down Jx Jy) ψ) =
      ↑(ħ ^ 2 * l2) • (PhyslibQuantumMechanics.AngularMomentum.down Jx Jy) ψ ∧
    Jz ((PhyslibQuantumMechanics.AngularMomentum.down Jx Jy) ψ) =
      ↑(ħ * (m - 1)) • (PhyslibQuantumMechanics.AngularMomentum.down Jx Jy) ψ
```

Hypotheses:

- `h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz`
- `h2 : PhyslibQuantumMechanics.AngularMomentum.sq Jx Jy Jz ψ = ↑(ħ ^ 2 * l2) • ψ`
- `hz : Jz ψ = ↑(ħ * m) • ψ`

### `PhyslibQuantumMechanics.AngularMomentum.exists_top`

Climbing from `ψ` ends at a top state: some `k` steps up give a nonzero state that one more
step sends to zero, so `λ = l(l+1)` with `l = m + k`.

```lean
theorem PhyslibQuantumMechanics.AngularMomentum.exists_top.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {Jx Jy Jz : E →ₗ[ℂ] E}
  (h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz) (hħ : ħ ≠ 0)
  (sx : ∀ (v w : E), inner ℂ (Jx v) w = inner ℂ v (Jx w))
  (sy : ∀ (v w : E), inner ℂ (Jy v) w = inner ℂ v (Jy w)) {ψ : E} (hψ : ψ ≠ 0) {l2 m : ℝ}
  (h2 : PhyslibQuantumMechanics.AngularMomentum.sq Jx Jy Jz ψ = ↑(ħ ^ 2 * l2) • ψ)
  (hz : Jz ψ = ↑(ħ * m) • ψ) :
  ∃ k φ,
    φ ≠ 0 ∧
      PhyslibQuantumMechanics.AngularMomentum.sq Jx Jy Jz φ = ↑(ħ ^ 2 * l2) • φ ∧
        Jz φ = ↑(ħ * (m + ↑k)) • φ ∧ l2 = (m + ↑k) * (m + ↑k + 1)
```

Hypotheses:

- `h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz`
- `hħ : ħ ≠ 0`
- `sx : ∀ (v w : E), inner ℂ (Jx v) w = inner ℂ v (Jx w)`
- `sy : ∀ (v w : E), inner ℂ (Jy v) w = inner ℂ v (Jy w)`
- `hψ : ψ ≠ 0`
- `h2 : PhyslibQuantumMechanics.AngularMomentum.sq Jx Jy Jz ψ = ↑(ħ ^ 2 * l2) • ψ`
- `hz : Jz ψ = ↑(ħ * m) • ψ`

### `PhyslibQuantumMechanics.AngularMomentum.exists_bottom`

Descending from `ψ` ends at a bottom state, so `λ = l'(l'-1)` with `l' = m - k`.

```lean
theorem PhyslibQuantumMechanics.AngularMomentum.exists_bottom.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {Jx Jy Jz : E →ₗ[ℂ] E}
  (h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz) (hħ : ħ ≠ 0)
  (sx : ∀ (v w : E), inner ℂ (Jx v) w = inner ℂ v (Jx w))
  (sy : ∀ (v w : E), inner ℂ (Jy v) w = inner ℂ v (Jy w)) {ψ : E} (hψ : ψ ≠ 0) {l2 m : ℝ}
  (h2 : PhyslibQuantumMechanics.AngularMomentum.sq Jx Jy Jz ψ = ↑(ħ ^ 2 * l2) • ψ)
  (hz : Jz ψ = ↑(ħ * m) • ψ) : ∃ k, l2 = (m - ↑k) * (m - ↑k - 1)
```

Hypotheses:

- `h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz`
- `hħ : ħ ≠ 0`
- `sx : ∀ (v w : E), inner ℂ (Jx v) w = inner ℂ v (Jx w)`
- `sy : ∀ (v w : E), inner ℂ (Jy v) w = inner ℂ v (Jy w)`
- `hψ : ψ ≠ 0`
- `h2 : PhyslibQuantumMechanics.AngularMomentum.sq Jx Jy Jz ψ = ↑(ħ ^ 2 * l2) • ψ`
- `hz : Jz ψ = ↑(ħ * m) • ψ`

### `PhyslibQuantumMechanics.AngularMomentum.spin_spectrum`

**The allowed values.** Let `ψ ≠ 0` be sharp in `J²`, with value `ħ²λ`, and in `Jz`, with value
`ħm`. Then there is a whole number `N = 2l` with `λ = l(l+1)`; `m = l - k` for some
`k = 0, …, N`; and for each `k = 0, …, N` the value `m = l - k` occurs.

```lean
theorem PhyslibQuantumMechanics.AngularMomentum.spin_spectrum.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {Jx Jy Jz : E →ₗ[ℂ] E}
  (h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz) (hħ : ħ ≠ 0)
  (sx : ∀ (v w : E), inner ℂ (Jx v) w = inner ℂ v (Jx w))
  (sy : ∀ (v w : E), inner ℂ (Jy v) w = inner ℂ v (Jy w)) {ψ : E} (hψ : ψ ≠ 0) {l2 m : ℝ}
  (h2 : PhyslibQuantumMechanics.AngularMomentum.sq Jx Jy Jz ψ = ↑(ħ ^ 2 * l2) • ψ)
  (hz : Jz ψ = ↑(ħ * m) • ψ) :
  ∃ N,
    l2 = ↑N / 2 * (↑N / 2 + 1) ∧
      (∃ k ≤ N, m = ↑N / 2 - ↑k) ∧
        ∀ k ≤ N,
          ∃ φ,
            φ ≠ 0 ∧
              PhyslibQuantumMechanics.AngularMomentum.sq Jx Jy Jz φ = ↑(ħ ^ 2 * l2) • φ ∧
                Jz φ = ↑(ħ * (↑N / 2 - ↑k)) • φ
```

Hypotheses:

- `h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz`
- `hħ : ħ ≠ 0`
- `sx : ∀ (v w : E), inner ℂ (Jx v) w = inner ℂ v (Jx w)`
- `sy : ∀ (v w : E), inner ℂ (Jy v) w = inner ℂ v (Jy w)`
- `hψ : ψ ≠ 0`
- `h2 : PhyslibQuantumMechanics.AngularMomentum.sq Jx Jy Jz ψ = ↑(ħ ^ 2 * l2) • ψ`
- `hz : Jz ψ = ↑(ħ * m) • ψ`

## Selection rules

### `PhyslibQuantumMechanics.AngularMomentum.dirac_identity`

**Dirac's identity.** Let `[Jᵢ, Jⱼ] = c εᵢⱼₖ Jₖ`, `[Jᵢ, Vⱼ] = c εᵢⱼₖ Vₖ` and `J · V = 0`. With
`T = J²`, `[T, [T, V_z]] = -2c² (T V_z + V_z T)`. For `c = iħ` the factor is `2ħ²`.

```lean
theorem PhyslibQuantumMechanics.AngularMomentum.dirac_identity.{u_1} {A : Type u_1} [Ring A] [Algebra ℂ A]
  (c : ℂ) {Jx Jy Jz Vx Vy Vz : A} (jxy : Jx * Jy - Jy * Jx = c • Jz)
  (jyz : Jy * Jz - Jz * Jy = c • Jx) (jzx : Jz * Jx - Jx * Jz = c • Jy) (xx : Jx * Vx - Vx * Jx = 0)
  (yy : Jy * Vy - Vy * Jy = 0) (zz : Jz * Vz - Vz * Jz = 0) (xy : Jx * Vy - Vy * Jx = c • Vz)
  (yz : Jy * Vz - Vz * Jy = c • Vx) (zx : Jz * Vx - Vx * Jz = c • Vy)
  (yx : Jy * Vx - Vx * Jy = -(c • Vz)) (zy : Jz * Vy - Vy * Jz = -(c • Vx))
  (xz : Jx * Vz - Vz * Jx = -(c • Vy)) (dot : Jx * Vx + Jy * Vy + Jz * Vz = 0) :
  have T := Jx * Jx + Jy * Jy + Jz * Jz;
  T * (T * Vz) - 2 • (T * (Vz * T)) + Vz * T * T = -(2 * c ^ 2) • (T * Vz + Vz * T)
```

Hypotheses:

- `jxy : Jx * Jy - Jy * Jx = c • Jz`
- `jyz : Jy * Jz - Jz * Jy = c • Jx`
- `jzx : Jz * Jx - Jx * Jz = c • Jy`
- `xx : Jx * Vx - Vx * Jx = 0`
- `yy : Jy * Vy - Vy * Jy = 0`
- `zz : Jz * Vz - Vz * Jz = 0`
- `xy : Jx * Vy - Vy * Jx = c • Vz`
- `yz : Jy * Vz - Vz * Jy = c • Vx`
- `zx : Jz * Vx - Vx * Jz = c • Vy`
- `yx : Jy * Vx - Vx * Jy = -(c • Vz)`
- `zy : Jz * Vy - Vy * Jz = -(c • Vx)`
- `xz : Jx * Vz - Vz * Jx = -(c • Vy)`
- `dot : Jx * Vx + Jy * Vy + Jz * Vz = 0`

### `PhyslibQuantumMechanics.AngularMomentum.selection_rule_m`

**Rule for `m`.** If `[Jz, Vz] = 0`, a nonzero matrix element of `Vz` between states with
`Jz = ħm` and `Jz = ħm'` needs `m' = m`.

```lean
theorem PhyslibQuantumMechanics.AngularMomentum.selection_rule_m.{u_1} {ħ : ℝ} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Jz Vz : E →ₗ[ℂ] E} (hħ : ħ ≠ 0)
  (sz : ∀ (v w : E), inner ℂ (Jz v) w = inner ℂ v (Jz w)) (hc : ∀ (v : E), Jz (Vz v) = Vz (Jz v))
  {φ ψ : E} {m m' : ℝ} (hφ : Jz φ = ↑(ħ * m') • φ) (hψ : Jz ψ = ↑(ħ * m) • ψ)
  (hne : inner ℂ φ (Vz ψ) ≠ 0) : m' = m
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `sz : ∀ (v w : E), inner ℂ (Jz v) w = inner ℂ v (Jz w)`
- `hc : ∀ (v : E), Jz (Vz v) = Vz (Jz v)`
- `hφ : Jz φ = ↑(ħ * m') • φ`
- `hψ : Jz ψ = ↑(ħ * m) • ψ`
- `hne : inner ℂ φ (Vz ψ) ≠ 0`

### `PhyslibQuantumMechanics.AngularMomentum.selection_rule_of_dirac`

If `[J², [J², V]] = 2ħ²(J² V + V J²)`, a nonzero matrix element of `V` between `l` and `l'` needs
`l' = l + 1`, `l = l' + 1`, or `l = l' = 0`.

```lean
theorem PhyslibQuantumMechanics.AngularMomentum.selection_rule_of_dirac.{u_1} {ħ : ℝ} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {J2 W : E →ₗ[ℂ] E} (hħ : ħ ≠ 0)
  (s2 : ∀ (v w : E), inner ℂ (J2 v) w = inner ℂ v (J2 w))
  (hD :
    ∀ (v : E),
      J2 (J2 (W v)) - 2 • J2 (W (J2 v)) + W (J2 (J2 v)) = ↑(2 * ħ ^ 2) • (J2 (W v) + W (J2 v)))
  {φ ψ : E} {l l' : ℕ} (hφ : J2 φ = ↑(ħ ^ 2 * (↑l' * (↑l' + 1))) • φ)
  (hψ : J2 ψ = ↑(ħ ^ 2 * (↑l * (↑l + 1))) • ψ) (hne : inner ℂ φ (W ψ) ≠ 0) :
  l' = l + 1 ∨ l = l' + 1 ∨ l = 0 ∧ l' = 0
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `s2 : ∀ (v w : E), inner ℂ (J2 v) w = inner ℂ v (J2 w)`
- `hD : ∀ (v : E), J2 (J2 (W v)) - 2 • J2 (W (J2 v)) + W (J2 (J2 v)) = ↑(2 * ħ ^ 2) • (J2 (W v) + W (J2 v))`
- `hφ : J2 φ = ↑(ħ ^ 2 * (↑l' * (↑l' + 1))) • φ`
- `hψ : J2 ψ = ↑(ħ ^ 2 * (↑l * (↑l + 1))) • ψ`
- `hne : inner ℂ φ (W ψ) ≠ 0`

### `PhyslibQuantumMechanics.AngularMomentum.selection_rule_l`

**Rule for `l`.** Let `Vx, Vy, Vz` be a vector operator for `J` (`[Jᵢ, Vⱼ] = iħ εᵢⱼₖ Vₖ`) with
`J · V = 0`, as the position of a particle is for its orbital angular momentum. A nonzero matrix
element of `Vz` between states with `J² = ħ²l(l+1)` and `J² = ħ²l'(l'+1)` needs `l' = l + 1`,
`l = l' + 1`, or `l = l' = 0`.

```lean
theorem PhyslibQuantumMechanics.AngularMomentum.selection_rule_l.{u_1} {ħ : ℝ} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Jx Jy Jz Vx Vy Vz : Module.End ℂ E} (hħ : ħ ≠ 0)
  (h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz)
  (sx : ∀ (v w : E), inner ℂ (Jx v) w = inner ℂ v (Jx w))
  (sy : ∀ (v w : E), inner ℂ (Jy v) w = inner ℂ v (Jy w))
  (sz : ∀ (v w : E), inner ℂ (Jz v) w = inner ℂ v (Jz w)) (xx : Jx * Vx - Vx * Jx = 0)
  (yy : Jy * Vy - Vy * Jy = 0) (zz : Jz * Vz - Vz * Jz = 0)
  (xy : Jx * Vy - Vy * Jx = (Complex.I * ↑ħ) • Vz) (yz : Jy * Vz - Vz * Jy = (Complex.I * ↑ħ) • Vx)
  (zx : Jz * Vx - Vx * Jz = (Complex.I * ↑ħ) • Vy)
  (yx : Jy * Vx - Vx * Jy = -((Complex.I * ↑ħ) • Vz))
  (zy : Jz * Vy - Vy * Jz = -((Complex.I * ↑ħ) • Vx))
  (xz : Jx * Vz - Vz * Jx = -((Complex.I * ↑ħ) • Vy)) (dot : Jx * Vx + Jy * Vy + Jz * Vz = 0)
  {φ ψ : E} {l l' : ℕ} (hφ : (Jx * Jx + Jy * Jy + Jz * Jz) φ = ↑(ħ ^ 2 * (↑l' * (↑l' + 1))) • φ)
  (hψ : (Jx * Jx + Jy * Jy + Jz * Jz) ψ = ↑(ħ ^ 2 * (↑l * (↑l + 1))) • ψ)
  (hne : inner ℂ φ (Vz ψ) ≠ 0) : l' = l + 1 ∨ l = l' + 1 ∨ l = 0 ∧ l' = 0
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `h : PhyslibQuantumMechanics.AngularMomentum.IsAngularMomentum ħ Jx Jy Jz`
- `sx : ∀ (v w : E), inner ℂ (Jx v) w = inner ℂ v (Jx w)`
- `sy : ∀ (v w : E), inner ℂ (Jy v) w = inner ℂ v (Jy w)`
- `sz : ∀ (v w : E), inner ℂ (Jz v) w = inner ℂ v (Jz w)`
- `xx : Jx * Vx - Vx * Jx = 0`
- `yy : Jy * Vy - Vy * Jy = 0`
- `zz : Jz * Vz - Vz * Jz = 0`
- `xy : Jx * Vy - Vy * Jx = (Complex.I * ↑ħ) • Vz`
- `yz : Jy * Vz - Vz * Jy = (Complex.I * ↑ħ) • Vx`
- `zx : Jz * Vx - Vx * Jz = (Complex.I * ↑ħ) • Vy`
- `yx : Jy * Vx - Vx * Jy = -((Complex.I * ↑ħ) • Vz)`
- `zy : Jz * Vy - Vy * Jz = -((Complex.I * ↑ħ) • Vx)`
- `xz : Jx * Vz - Vz * Jx = -((Complex.I * ↑ħ) • Vy)`
- `dot : Jx * Vx + Jy * Vy + Jz * Vz = 0`
- `hφ : (Jx * Jx + Jy * Jy + Jz * Jz) φ = ↑(ħ ^ 2 * (↑l' * (↑l' + 1))) • φ`
- `hψ : (Jx * Jx + Jy * Jy + Jz * Jz) ψ = ↑(ħ ^ 2 * (↑l * (↑l + 1))) • ψ`
- `hne : inner ℂ φ (Vz ψ) ≠ 0`
