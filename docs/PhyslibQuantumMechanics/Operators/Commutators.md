# Commutators and shared eigenstates

Module `PhyslibQuantumMechanics.Operators.Commutators`, source [`PhyslibQuantumMechanics/Operators/Commutators.lean`](../../../PhyslibQuantumMechanics/Operators/Commutators.lean).

## Overview

What a commutator says about states in which two quantities are both sharp, and the commutators of
functions of `x` with `p = -iħ d/dx` and `T = -(ħ²/2m) d²/dx²`, acting on smooth waves.

## Key results

* `no_common_eigenvector` : if `[A, B] = c` with `c ≠ 0`, no state is an eigenvector of both.
* `commute_of_common_basis` : if a set of common eigenvectors spans the space, then `AB = BA`.
* `no_finite_canonical_pair` : no finite matrices satisfy `[X, P] = iħ`.
* `comm_function_momentum`, `comm_potential_kinetic` : `[F(x), p] f = iħ F' f` and
  `[V, T] f = (ħ²/2m)(V'' f + 2V' f')`.
* `comm_momentum_potential` : for a constant force, `V = -F₀x`, `[p, V] f = iħ F₀ f`.
* `norm_mul_norm_ge` : if `⟨a, b⟩ - ⟨b, a⟩ = ic`, then `|c|/2 ≤ ‖a‖‖b‖`.
* `mirror_momentum` : the mirror and the momentum do not commute, yet both have the constant wave as
  an eigenvector.
* `planeWave_end_term` : for a plane wave on `[0, D]` the end term of `p` accounts for the whole of
  `⟨[x, p]⟩ = iħ`.
* `exchange_pair` : `(ψ₁₂ ± ψ₂₁)/√2` are the eigenstates of the exchange of two coordinates.
* `example_matrices` : two commuting 3×3 matrices and their shared basis.

## A. General statements

### `PhyslibQuantumMechanics.Commutators.no_common_eigenvector`

**Two quantities that cannot both be sharp.** If `(AB - BA) v = c v` with `c ≠ 0`, then a common
eigenvector of `A` and `B` must be zero. So no state has sharp `x` and `p`.

```lean
theorem PhyslibQuantumMechanics.Commutators.no_common_eigenvector.{u_1} {E : Type u_1} [AddCommGroup E]
  [Module ℂ E] {A B : E →ₗ[ℂ] E} {c a b : ℂ} (hc : c ≠ 0) {v : E} (h : A (B v) - B (A v) = c • v)
  (hA : A v = a • v) (hB : B v = b • v) : v = 0
```

Hypotheses:

- `hc : c ≠ 0`
- `h : A (B v) - B (A v) = c • v`
- `hA : A v = a • v`
- `hB : B v = b • v`

### `PhyslibQuantumMechanics.Commutators.commute_of_common_basis`

**A full set of common eigenvectors forces the commutator to vanish.**

```lean
theorem PhyslibQuantumMechanics.Commutators.commute_of_common_basis.{u_1, u_2} {E : Type u_1}
  [AddCommGroup E] [Module ℂ E] {ι : Type u_2} {A B : E →ₗ[ℂ] E} {e : ι → E}
  (he : Submodule.span ℂ (Set.range e) = ⊤) {a b : ι → ℂ} (hA : ∀ (i : ι), A (e i) = a i • e i)
  (hB : ∀ (i : ι), B (e i) = b i • e i) : A ∘ₗ B = B ∘ₗ A
```

Hypotheses:

- `he : Submodule.span ℂ (Set.range e) = ⊤`
- `hA : ∀ (i : ι), A (e i) = a i • e i`
- `hB : ∀ (i : ι), B (e i) = b i • e i`

### `PhyslibQuantumMechanics.Commutators.no_finite_canonical_pair`

**No finite matrices satisfy `[X, P] = iħ`**, because a commutator has trace zero.

```lean
theorem PhyslibQuantumMechanics.Commutators.no_finite_canonical_pair.{u_2} {n : Type u_2} [Fintype n]
  [DecidableEq n] [Nonempty n] {ħ : ℝ} (hħ : ħ ≠ 0) (X P : Matrix n n ℂ) :
  X * P - P * X ≠ (Complex.I * ↑ħ) • 1
```

Hypotheses:

- `[Nonempty n]`
- `hħ : ħ ≠ 0`

### `PhyslibQuantumMechanics.Commutators.norm_mul_norm_ge`

**Lower bound from a commutator.** With `a = (A - ⟨A⟩)ψ` and `b = (B - ⟨B⟩)ψ` for symmetric
`A`, `B`, `⟨a, b⟩ - ⟨b, a⟩` is the average of `[A, B]`. If it is `ic` then `|c|/2 ≤ ΔA ΔB`. For a
constant force `F₀`, `[p, H] = iħF₀` gives `Δp ΔE ≥ ħ|F₀|/2`.

```lean
theorem PhyslibQuantumMechanics.Commutators.norm_mul_norm_ge.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {a b : E} {c : ℝ} (h : inner ℂ a b - inner ℂ b a = Complex.I * ↑c) :
  |c| / 2 ≤ ‖a‖ * ‖b‖
```

Hypotheses:

- `h : inner ℂ a b - inner ℂ b a = Complex.I * ↑c`

## B. Functions of `x` with `p` and `T`

### `PhyslibQuantumMechanics.Commutators.momentum`

`p f = -iħ f'`.

```lean
def PhyslibQuantumMechanics.Commutators.momentum (ħ : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ
```

Definition:

```lean
noncomputable def momentum (ħ : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ := -(I * ħ) * deriv f x
```

### `PhyslibQuantumMechanics.Commutators.kinetic`

`T f = -(ħ²/2m) f''`.

```lean
def PhyslibQuantumMechanics.Commutators.kinetic (ħ m : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ
```

Definition:

```lean
noncomputable def kinetic (ħ m : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * deriv (deriv f) x
```

### `PhyslibQuantumMechanics.Commutators.comm_function_momentum`

`[F(x), p] f = iħ F' f`.

```lean
theorem PhyslibQuantumMechanics.Commutators.comm_function_momentum {ħ : ℝ} {f f' : ℝ → ℂ} {V V' : ℝ → ℝ}
  (dV : ∀ (x : ℝ), HasDerivAt V (V' x) x) (df : ∀ (x : ℝ), HasDerivAt f (f' x) x) (x : ℝ) :
  ↑(V x) * PhyslibQuantumMechanics.Commutators.momentum ħ f x -
      PhyslibQuantumMechanics.Commutators.momentum ħ (fun y => ↑(V y) * f y) x =
    Complex.I * ↑ħ * (↑(V' x) * f x)
```

Hypotheses:

- `dV : ∀ (x : ℝ), HasDerivAt V (V' x) x`
- `df : ∀ (x : ℝ), HasDerivAt f (f' x) x`

### `PhyslibQuantumMechanics.Commutators.comm_potential_kinetic`

`[V, T] f = (ħ²/2m)(V'' f + 2V' f')`.

```lean
theorem PhyslibQuantumMechanics.Commutators.comm_potential_kinetic {ħ m : ℝ} {f f' f'' : ℝ → ℂ}
  {V V' V'' : ℝ → ℝ} (dV : ∀ (x : ℝ), HasDerivAt V (V' x) x)
  (dV' : ∀ (x : ℝ), HasDerivAt V' (V'' x) x) (df : ∀ (x : ℝ), HasDerivAt f (f' x) x)
  (df' : ∀ (x : ℝ), HasDerivAt f' (f'' x) x) (x : ℝ) :
  ↑(V x) * PhyslibQuantumMechanics.Commutators.kinetic ħ m f x -
      PhyslibQuantumMechanics.Commutators.kinetic ħ m (fun y => ↑(V y) * f y) x =
    ↑(ħ ^ 2 / (2 * m)) * (↑(V'' x) * f x + 2 * ↑(V' x) * f' x)
```

Hypotheses:

- `dV : ∀ (x : ℝ), HasDerivAt V (V' x) x`
- `dV' : ∀ (x : ℝ), HasDerivAt V' (V'' x) x`
- `df : ∀ (x : ℝ), HasDerivAt f (f' x) x`
- `df' : ∀ (x : ℝ), HasDerivAt f' (f'' x) x`

### `PhyslibQuantumMechanics.Commutators.comm_momentum_potential`

**A constant force.** For `V(x) = -F₀ x`, `[p, V] f = iħ F₀ f`. Since `p` commutes with `T`, this
is `[p, H]`.

```lean
theorem PhyslibQuantumMechanics.Commutators.comm_momentum_potential {ħ : ℝ} {f f' : ℝ → ℂ} (F₀ : ℝ)
  (df : ∀ (x : ℝ), HasDerivAt f (f' x) x) (x : ℝ) :
  PhyslibQuantumMechanics.Commutators.momentum ħ (fun y => ↑(-F₀ * y) * f y) x -
      ↑(-F₀ * x) * PhyslibQuantumMechanics.Commutators.momentum ħ f x =
    Complex.I * ↑ħ * ↑F₀ * f x
```

Hypotheses:

- `df : ∀ (x : ℝ), HasDerivAt f (f' x) x`

## C. The mirror

### `PhyslibQuantumMechanics.Commutators.mirror`

The mirror `(Πf)(x) = f(-x)`.

```lean
def PhyslibQuantumMechanics.Commutators.mirror (f : ℝ → ℂ) (x : ℝ) : ℂ
```

Definition:

```lean
def mirror (f : ℝ → ℂ) (x : ℝ) : ℂ := f (-x)
```

### `PhyslibQuantumMechanics.Commutators.momentum_mirror`

`p Π = -Π p`.

```lean
theorem PhyslibQuantumMechanics.Commutators.momentum_mirror {ħ : ℝ} {f f' : ℝ → ℂ}
  (df : ∀ (x : ℝ), HasDerivAt f (f' x) x) (x : ℝ) :
  PhyslibQuantumMechanics.Commutators.momentum ħ (PhyslibQuantumMechanics.Commutators.mirror f) x =
    -PhyslibQuantumMechanics.Commutators.mirror (PhyslibQuantumMechanics.Commutators.momentum ħ f) x
```

Hypotheses:

- `df : ∀ (x : ℝ), HasDerivAt f (f' x) x`

### `PhyslibQuantumMechanics.Commutators.mirror_momentum`

**A shared eigenvector without commuting.** The constant wave is an eigenvector of the mirror
(value 1) and of the momentum (value 0), but the two do not commute: on `f(x) = x` they give
opposite results.

```lean
theorem PhyslibQuantumMechanics.Commutators.mirror_momentum {ħ : ℝ} (hħ : ħ ≠ 0) :
  ((PhyslibQuantumMechanics.Commutators.mirror fun x => 1) = fun x => 1) ∧
    ((PhyslibQuantumMechanics.Commutators.momentum ħ fun x => 1) = fun x => 0) ∧
      PhyslibQuantumMechanics.Commutators.momentum ħ
          (PhyslibQuantumMechanics.Commutators.mirror fun x => ↑x) 0 ≠
        PhyslibQuantumMechanics.Commutators.mirror
          (PhyslibQuantumMechanics.Commutators.momentum ħ fun x => ↑x) 0
```

Hypotheses:

- `hħ : ħ ≠ 0`

## D. A plane wave on a closed interval

### `PhyslibQuantumMechanics.Commutators.planeWave_end_term`

**Where `iħ` comes from.** For `φ = e^{ikx}` on `[0, D]`, `x φ` leaves the periodic waves, so
`p` is not symmetric on it. The end term `∫ φ* p(xφ) - ∫ (pφ)* xφ = -iħD` is minus the whole
commutator average `∫ φ* [x, p] φ = iħD`, while `∫ φ* x pφ` and `∫ (pφ)* xφ` are equal.

```lean
theorem PhyslibQuantumMechanics.Commutators.planeWave_end_term (ħ k D : ℝ) :
  have φ := fun x => Complex.exp (↑(k * x) * Complex.I);
  have xφ := fun x => ↑x * φ x;
  (∀ (x : ℝ), PhyslibQuantumMechanics.Commutators.momentum ħ φ x = ↑ħ * ↑k * φ x) ∧
    ∫ (x : ℝ) in 0..D,
          (starRingEnd ℂ) (φ x) * (↑x * PhyslibQuantumMechanics.Commutators.momentum ħ φ x) =
        ∫ (x : ℝ) in 0..D,
          (starRingEnd ℂ) (PhyslibQuantumMechanics.Commutators.momentum ħ φ x) * xφ x ∧
      (∫ (x : ℝ) in 0..D,
              (starRingEnd ℂ) (φ x) * PhyslibQuantumMechanics.Commutators.momentum ħ xφ x) -
            ∫ (x : ℝ) in 0..D,
              (starRingEnd ℂ) (PhyslibQuantumMechanics.Commutators.momentum ħ φ x) * xφ x =
          -(Complex.I * ↑ħ * ↑D) ∧
        ∫ (x : ℝ) in 0..D,
            (starRingEnd ℂ) (φ x) *
              (↑x * PhyslibQuantumMechanics.Commutators.momentum ħ φ x -
                PhyslibQuantumMechanics.Commutators.momentum ħ xφ x) =
          Complex.I * ↑ħ * ↑D
```

## E. Exchange, and an example

### `PhyslibQuantumMechanics.Commutators.exchange_pair`

**Exchange of two coordinates.** Let `u(x,y) = g(x)h(y)` and let the exchange swap `x` and `y`.
Then `(u ± u∘swap)/√2` are eigenstates with values `±1`.

```lean
theorem PhyslibQuantumMechanics.Commutators.exchange_pair (g h : ℝ → ℂ) (s : ℂ) :
  have u := fun p => g p.1 * h p.2;
  (∀ (p : ℝ × ℝ), s * (u p.swap + u p.swap.swap) = 1 * (s * (u p + u p.swap))) ∧
    ∀ (p : ℝ × ℝ), s * (u p.swap - u p.swap.swap) = -1 * (s * (u p - u p.swap))
```

### `PhyslibQuantumMechanics.Commutators.example_matrices`

**A shared basis.** `A = diag(1, 1, -1)` and `B`, which exchanges the first two states and
leaves the third, commute. `(1, 1, 0)`, `(1, -1, 0)` and `(0, 0, 1)` are eigenvectors of both, with
the pairs of values `(1, 1)`, `(1, -1)` and `(-1, 1)`, which tell the three apart.

```lean
theorem PhyslibQuantumMechanics.Commutators.example_matrices :
  have A := !![1, 0, 0; 0, 1, 0; 0, 0, -1];
  have B := !![0, 1, 0; 1, 0, 0; 0, 0, 1];
  A * B = B * A ∧
    (A.mulVec ![1, 1, 0] = ![1, 1, 0] ∧ B.mulVec ![1, 1, 0] = ![1, 1, 0]) ∧
      (A.mulVec ![1, -1, 0] = ![1, -1, 0] ∧ B.mulVec ![1, -1, 0] = -![1, -1, 0]) ∧
        A.mulVec ![0, 0, 1] = -![0, 0, 1] ∧ B.mulVec ![0, 0, 1] = ![0, 0, 1]
```
