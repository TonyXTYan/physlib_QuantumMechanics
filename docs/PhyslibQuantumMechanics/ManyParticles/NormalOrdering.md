# Normal ordering of boson operators

Module `PhyslibQuantumMechanics.ManyParticles.NormalOrdering`, source [`PhyslibQuantumMechanics/ManyParticles/NormalOrdering.lean`](../../../PhyslibQuantumMechanics/ManyParticles/NormalOrdering.lean).

When an annihilation operator passes a creation operator there are two terms. The operators
either exchange places or disappear as a pair, leaving their scalar commutator. In a product
`xᵐ yⁿ` there are `choose(m,k) choose(n,k) k!` ways to remove `k` pairs. This counts the choices
of the two sets of positions and the bijection between them.

`normal_order_powers` gives the operator identity in any algebra with `xy = yx + c • 1`.
It requires no state. All sums are finite. The descending factorial `n.descFactorial k`
equals `choose(n,k) k!` and vanishes for `k > n`.

## Applications

* `normal_order_product` multiplies two monomials already in normal order.
* `BosonModes.ann_pow_mul_cre_pow` uses a single mode and
  `BosonModes.superpose_pow_mul_superposeCre_pow` uses any finite superposition.
* `BosonModes.number_pow` puts powers of `N = a†a` in normal order, for example
  `N² = (a†)²a² + N`. The coefficients are Stirling numbers of the second kind.
  `BosonModes.inner_number_pow` gives every number moment in terms of `‖aᵏ v‖²`.
* `Fock.lower_pow_raise_pow_vacuum` evaluates the product on the vacuum in the Fock space
  of finite combinations of number states.

### `PhyslibQuantumMechanics.ManyParticles.mul_pow_of_scalar_commutator`

Moving `x` past `n` copies of `y` when their commutator is the scalar `c`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.mul_pow_of_scalar_commutator.{u_1, u_2} {R : Type u_1}
  {A : Type u_2} [CommSemiring R] [Semiring A] [Algebra R A] {x y : A} {c : R}
  (h : x * y = y * x + c • 1) (n : ℕ) : x * y ^ n = y ^ n * x + n • c • y ^ (n - 1)
```

Hypotheses:

- `h : x * y = y * x + c • 1`

### `PhyslibQuantumMechanics.ManyParticles.normal_order_powers`

**Normal ordering of two powers** when `xy = yx + c • 1`. The term with index `k` removes
`k` pairs, each giving a factor `c`. Terms beyond `min m n` vanish.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.normal_order_powers.{u_1, u_2} {R : Type u_1} {A : Type u_2}
  [CommSemiring R] [Semiring A] [Algebra R A] {x y : A} {c : R} (h : x * y = y * x + c • 1)
  (m n : ℕ) :
  x ^ m * y ^ n =
    ∑ k ∈ Finset.range (m + 1),
      (m.choose k * n.descFactorial k) • c ^ k • (y ^ (n - k) * x ^ (m - k))
```

Hypotheses:

- `h : x * y = y * x + c • 1`

### `PhyslibQuantumMechanics.ManyParticles.normal_order_product`

Multiplication of two normally ordered monomials, assuming only `xy = yx + c • 1`.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.normal_order_product.{u_1, u_2} {R : Type u_1} {A : Type u_2}
  [CommSemiring R] [Semiring A] [Algebra R A] {x y : A} {c : R} (h : x * y = y * x + c • 1)
  (r m n s : ℕ) :
  y ^ r * x ^ m * (y ^ n * x ^ s) =
    ∑ k ∈ Finset.range (m + 1),
      (m.choose k * n.descFactorial k) • c ^ k • (y ^ (r + (n - k)) * x ^ (m - k + s))
```

Hypotheses:

- `h : x * y = y * x + c • 1`

### `PhyslibQuantumMechanics.ManyParticles.normal_order_powers_apply`

Given `xy = yx + c • 1` and `x v = 0`, only the term with `k = m` can contribute.
For `m > n` even this term vanishes.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.normal_order_powers_apply.{u_1, u_2} {R : Type u_1}
  {V : Type u_2} [CommSemiring R] [AddCommMonoid V] [Module R V] {x y : Module.End R V} {c : R}
  (h : x * y = y * x + c • 1) {v : V} (hv : x v = 0) (m n : ℕ) :
  (x ^ m * y ^ n) v = n.descFactorial m • c ^ m • (y ^ (n - m)) v
```

Hypotheses:

- `h : x * y = y * x + c • 1`
- `hv : x v = 0`

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.ann_pow_mul_cre_pow`

In one boson mode the scalar commutator is one. No assumption on the state is needed.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.ann_pow_mul_cre_pow.{u_1, u_2} {B : Type u_1}
  {E : Type u_2} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (p : B) (m n : ℕ) :
  M.ann p ^ m * M.cre p ^ n =
    ∑ k ∈ Finset.range (m + 1),
      (m.choose k * n.descFactorial k) • (M.cre p ^ (n - k) * M.ann p ^ (m - k))
```

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.superpose_pow_mul_superposeCre_pow`

Normal ordering in a finite superposition of modes. The weights need not be normalised.
Each removed pair contributes the sum of their squared moduli.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.superpose_pow_mul_superposeCre_pow.{u_1, u_2}
  {B : Type u_1} {E : Type u_2} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (S : Finset B) (u : B → ℂ) (m n : ℕ) :
  M.superpose S u ^ m * M.superposeCre S u ^ n =
    ∑ k ∈ Finset.range (m + 1),
      (m.choose k * n.descFactorial k) •
        ↑(∑ i ∈ S, ‖u i‖ ^ 2) ^ k • (M.superposeCre S u ^ (n - k) * M.superpose S u ^ (m - k))
```

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.number_pow`

**Powers of the number operator** in normal order. The coefficient of `(a†)ᵏ aᵏ` in `Nᵐ`
is a Stirling number of the second kind. This is an identity on the whole mode space.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.number_pow.{u_1, u_2} {B : Type u_1} {E : Type u_2}
  [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (p : B) (m : ℕ) :
  (M.cre p * M.ann p) ^ m =
    ∑ k ∈ Finset.range (m + 1), m.stirlingSecond k • (M.cre p ^ k * M.ann p ^ k)
```

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.inner_ann_pow`

Moving a power of the annihilation operator across the inner product.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.inner_ann_pow.{u_1, u_2} {B : Type u_1}
  {E : Type u_2} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (p : B) (k : ℕ) (v w : E) :
  inner ℂ ((M.ann p ^ k) v) w = inner ℂ v ((M.cre p ^ k) w)
```

### `PhyslibQuantumMechanics.ManyParticles.BosonModes.inner_number_pow`

Every ordinary number moment is a sum of factorial moments. The vector `v` need not be a
number state or have unit norm.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.BosonModes.inner_number_pow.{u_1, u_2} {B : Type u_1}
  {E : Type u_2} [DecidableEq B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : PhyslibQuantumMechanics.ManyParticles.BosonModes B E) (p : B) (m : ℕ) (v : E) :
  inner ℂ v (((M.cre p * M.ann p) ^ m) v) =
    ∑ k ∈ Finset.range (m + 1), ↑(m.stirlingSecond k) * ↑(‖(M.ann p ^ k) v‖ ^ 2)
```

### `PhyslibQuantumMechanics.ManyParticles.Fock.lower_pow_raise_pow_vacuum`

On the Fock vacuum, `m` annihilations after `n` creations give the falling factorial
`n(n-1)⋯(n-m+1)` times the state with `n-m` creations.

```lean
theorem PhyslibQuantumMechanics.ManyParticles.Fock.lower_pow_raise_pow_vacuum.{u_1, u_2} {B : Type u_1}
  {F : Type u_2} [DecidableEq B] (p : B) (m n : ℕ) :
  (PhyslibQuantumMechanics.ManyParticles.Fock.lower p ^ m *
        PhyslibQuantumMechanics.ManyParticles.Fock.raise p ^ n)
      (PhyslibQuantumMechanics.ManyParticles.Fock.ket (∅, 0)) =
    n.descFactorial m •
      (PhyslibQuantumMechanics.ManyParticles.Fock.raise p ^ (n - m))
        (PhyslibQuantumMechanics.ManyParticles.Fock.ket (∅, 0))
```
