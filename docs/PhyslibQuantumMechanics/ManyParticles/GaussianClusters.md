# Sums over oscillator levels as Gaussian clusters

Module `PhyslibQuantumMechanics.ManyParticles.GaussianClusters`, source [`PhyslibQuantumMechanics/ManyParticles/GaussianClusters.lean`](../../../PhyslibQuantumMechanics/ManyParticles/GaussianClusters.lean).

## Overview

Take the product waves `W_n(x) = ∏ ψ_{nᵢ}(xᵢ)` of oscillators along `d` axes and weights that depend on
`z ∏ τᵢ^{nᵢ}` only, such as the Bose-Einstein occupations `zq/(1 - zq)` with `q = ∏ τᵢ^{nᵢ}`. Expanding the
weight in powers of `z` turns the sum over all levels into a sum of Gaussians, one for each power:

  `∑ₙ (∑ₗ (z qₙ)^{eₗ}) Wₙ(x) Wₙ(y) = ∑ₗ z^{eₗ} K_{τ^{eₗ}}(x, y)`,

with Mehler's kernel `K`. For a trapped Bose gas the term with `z^l` belongs to clusters of `l` atoms
that swap places; for a pair source with a Gaussian pair amplitude the powers count the orders of the
gain. The formula assumes positive oscillator lengths, `0 ≤ τᵢ < 1`, positive integer exponents
and summability of `|z|^{eₗ}`. For `eₗ = a·l + b` with positive integers `a, b`, the sum converges
for `|z| < 1` and its leading term is the first Gaussian.

## Key results

* `hasSum_waveD` : Mehler's formula for `d` axes.
* `hasSum_clusters` : the formula above.
* `abs_clusters_sub_le`, `tendsto_clusters` : the leading term for the arithmetic progression above.
* `mehlerD_ratio` : `K(x, y)/√(K(x, x)K(y, y)) = exp(-∑ᵢ τᵢ/(1-τᵢ²) (xᵢ-yᵢ)²/ξᵢ²)`.

## A. Several axes

### `PhyslibQuantumMechanics.Oscillator.hasSum_prod_axes`

A product of sums is the sum of the products over all choices.

```lean
theorem PhyslibQuantumMechanics.Oscillator.hasSum_prod_axes {d : ℕ} {f : Fin d → ℕ → ℝ} {a : Fin d → ℝ}
  (h : ∀ (i : Fin d), HasSum (f i) (a i)) : HasSum (fun n => ∏ i, f i (n i)) (∏ i, a i)
```

Hypotheses:

- `h : ∀ (i : Fin d), HasSum (f i) (a i)`

### `PhyslibQuantumMechanics.Oscillator.waveD`

The product wave with `nᵢ` quanta along axis `i`, with lengths `ξᵢ`.

```lean
def PhyslibQuantumMechanics.Oscillator.waveD {d : ℕ} (ξ : Fin d → ℝ) (n : Fin d → ℕ) (x : Fin d → ℝ) : ℝ
```

Definition:

```lean
noncomputable def waveD (ξ : Fin d → ℝ) (n : Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ i, hermiteWave (ξ i) (n i) (x i)
```

### `PhyslibQuantumMechanics.Oscillator.boltzD`

The weight `∏ τᵢ^{nᵢ}`.

```lean
def PhyslibQuantumMechanics.Oscillator.boltzD {d : ℕ} (τ : Fin d → ℝ) (n : Fin d → ℕ) : ℝ
```

Definition:

```lean
def boltzD (τ : Fin d → ℝ) (n : Fin d → ℕ) : ℝ := ∏ i, τ i ^ n i
```

### `PhyslibQuantumMechanics.Oscillator.mehlerD`

Mehler's kernel for `d` axes.

```lean
def PhyslibQuantumMechanics.Oscillator.mehlerD {d : ℕ} (ξ τ x y : Fin d → ℝ) : ℝ
```

Definition:

```lean
noncomputable def mehlerD (ξ τ x y : Fin d → ℝ) : ℝ := ∏ i, mehler (ξ i) (τ i) (x i) (y i)
```

### `PhyslibQuantumMechanics.Oscillator.boltzD_pow`

```lean
theorem PhyslibQuantumMechanics.Oscillator.boltzD_pow {d : ℕ} (τ : Fin d → ℝ) (n : Fin d → ℕ) (k : ℕ) :
  PhyslibQuantumMechanics.Oscillator.boltzD τ n ^ k =
    PhyslibQuantumMechanics.Oscillator.boltzD (fun i => τ i ^ k) n
```

### `PhyslibQuantumMechanics.Oscillator.boltzD_nonneg`

```lean
theorem PhyslibQuantumMechanics.Oscillator.boltzD_nonneg {d : ℕ} {τ : Fin d → ℝ}
  (h : ∀ (i : Fin d), 0 ≤ τ i) (n : Fin d → ℕ) : 0 ≤ PhyslibQuantumMechanics.Oscillator.boltzD τ n
```

Hypotheses:

- `h : ∀ (i : Fin d), 0 ≤ τ i`

### `PhyslibQuantumMechanics.Oscillator.boltzD_le_one`

```lean
theorem PhyslibQuantumMechanics.Oscillator.boltzD_le_one {d : ℕ} {τ : Fin d → ℝ}
  (h : ∀ (i : Fin d), 0 ≤ τ i) (h1 : ∀ (i : Fin d), τ i < 1) (n : Fin d → ℕ) :
  PhyslibQuantumMechanics.Oscillator.boltzD τ n ≤ 1
```

Hypotheses:

- `h : ∀ (i : Fin d), 0 ≤ τ i`
- `h1 : ∀ (i : Fin d), τ i < 1`

### `PhyslibQuantumMechanics.Oscillator.hasSum_waveD`

**Mehler's formula for `d` axes.**

```lean
theorem PhyslibQuantumMechanics.Oscillator.hasSum_waveD {d : ℕ} {ξ τ : Fin d → ℝ}
  (hξ : ∀ (i : Fin d), 0 < ξ i) (h : ∀ (i : Fin d), |τ i| < 1) (x y : Fin d → ℝ) :
  HasSum
    (fun n =>
      PhyslibQuantumMechanics.Oscillator.boltzD τ n *
        (PhyslibQuantumMechanics.Oscillator.waveD ξ n x *
          PhyslibQuantumMechanics.Oscillator.waveD ξ n y))
    (PhyslibQuantumMechanics.Oscillator.mehlerD ξ τ x y)
```

Hypotheses:

- `hξ : ∀ (i : Fin d), 0 < ξ i`
- `h : ∀ (i : Fin d), |τ i| < 1`

### `PhyslibQuantumMechanics.Oscillator.mehlerD_pos`

```lean
theorem PhyslibQuantumMechanics.Oscillator.mehlerD_pos {d : ℕ} {ξ τ : Fin d → ℝ}
  (hξ : ∀ (i : Fin d), 0 < ξ i) (h : ∀ (i : Fin d), |τ i| < 1) (x y : Fin d → ℝ) :
  0 < PhyslibQuantumMechanics.Oscillator.mehlerD ξ τ x y
```

Hypotheses:

- `hξ : ∀ (i : Fin d), 0 < ξ i`
- `h : ∀ (i : Fin d), |τ i| < 1`

### `PhyslibQuantumMechanics.Oscillator.mehlerD_ratio`

**Coherence for `d` axes**: it depends only on the distance along each axis.

```lean
theorem PhyslibQuantumMechanics.Oscillator.mehlerD_ratio {d : ℕ} {ξ τ : Fin d → ℝ}
  (hξ : ∀ (i : Fin d), 0 < ξ i) (h : ∀ (i : Fin d), |τ i| < 1) (x y : Fin d → ℝ) :
  PhyslibQuantumMechanics.Oscillator.mehlerD ξ τ x y /
      √(PhyslibQuantumMechanics.Oscillator.mehlerD ξ τ x x *
          PhyslibQuantumMechanics.Oscillator.mehlerD ξ τ y y) =
    Real.exp (-∑ i, τ i / (1 - τ i ^ 2) * (x i - y i) ^ 2 / ξ i ^ 2)
```

Hypotheses:

- `hξ : ∀ (i : Fin d), 0 < ξ i`
- `h : ∀ (i : Fin d), |τ i| < 1`

## B. Clusters

### `PhyslibQuantumMechanics.Oscillator.abs_pow_lt_one`

```lean
theorem PhyslibQuantumMechanics.Oscillator.abs_pow_lt_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) {k : ℕ}
  (hk : 1 ≤ k) : |t ^ k| < 1
```

Hypotheses:

- `h0 : 0 ≤ t`
- `h1 : t < 1`
- `hk : 1 ≤ k`

### `PhyslibQuantumMechanics.Oscillator.clusterBound`

The sum `S(x, y) = ∑ₙ qₙ |Wₙ(x) Wₙ(y)|` that bounds every cluster.

```lean
def PhyslibQuantumMechanics.Oscillator.clusterBound {d : ℕ} (ξ τ x y : Fin d → ℝ) : ℝ
```

Definition:

```lean
noncomputable def clusterBound (ξ τ x y : Fin d → ℝ) : ℝ :=
  ∑' n, boltzD τ n * |waveD ξ n x * waveD ξ n y|
```

### `PhyslibQuantumMechanics.Oscillator.summable_bound`

```lean
theorem PhyslibQuantumMechanics.Oscillator.summable_bound {d : ℕ} {ξ τ : Fin d → ℝ}
  (hξ : ∀ (i : Fin d), 0 < ξ i) (h0 : ∀ (i : Fin d), 0 ≤ τ i) (h1 : ∀ (i : Fin d), τ i < 1)
  (x y : Fin d → ℝ) :
  Summable fun n =>
    PhyslibQuantumMechanics.Oscillator.boltzD τ n *
      |PhyslibQuantumMechanics.Oscillator.waveD ξ n x *
          PhyslibQuantumMechanics.Oscillator.waveD ξ n y|
```

Hypotheses:

- `hξ : ∀ (i : Fin d), 0 < ξ i`
- `h0 : ∀ (i : Fin d), 0 ≤ τ i`
- `h1 : ∀ (i : Fin d), τ i < 1`

### `PhyslibQuantumMechanics.Oscillator.abs_mehlerD_pow_le`

Every cluster is at most `S(x, y)`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.abs_mehlerD_pow_le {d : ℕ} {ξ τ : Fin d → ℝ}
  (hξ : ∀ (i : Fin d), 0 < ξ i) (h0 : ∀ (i : Fin d), 0 ≤ τ i) (h1 : ∀ (i : Fin d), τ i < 1)
  (x y : Fin d → ℝ) {k : ℕ} (hk : 1 ≤ k) :
  |PhyslibQuantumMechanics.Oscillator.mehlerD ξ (fun i => τ i ^ k) x y| ≤
    PhyslibQuantumMechanics.Oscillator.clusterBound ξ τ x y
```

Hypotheses:

- `hξ : ∀ (i : Fin d), 0 < ξ i`
- `h0 : ∀ (i : Fin d), 0 ≤ τ i`
- `h1 : ∀ (i : Fin d), τ i < 1`
- `hk : 1 ≤ k`

### `PhyslibQuantumMechanics.Oscillator.hasSum_clusters`

**The sum over levels as a sum over clusters.**

```lean
theorem PhyslibQuantumMechanics.Oscillator.hasSum_clusters {d : ℕ} {ξ τ : Fin d → ℝ} {z : ℝ} {e : ℕ → ℕ}
  (hξ : ∀ (i : Fin d), 0 < ξ i) (h0 : ∀ (i : Fin d), 0 ≤ τ i) (h1 : ∀ (i : Fin d), τ i < 1)
  (he : ∀ (l : ℕ), 1 ≤ e l) (hz : Summable fun l => |z| ^ e l) (x y : Fin d → ℝ) :
  HasSum
    (fun n =>
      (∑' (l : ℕ), (z * PhyslibQuantumMechanics.Oscillator.boltzD τ n) ^ e l) *
        (PhyslibQuantumMechanics.Oscillator.waveD ξ n x *
          PhyslibQuantumMechanics.Oscillator.waveD ξ n y))
    (∑' (l : ℕ), z ^ e l * PhyslibQuantumMechanics.Oscillator.mehlerD ξ (fun i => τ i ^ e l) x y)
```

Hypotheses:

- `hξ : ∀ (i : Fin d), 0 < ξ i`
- `h0 : ∀ (i : Fin d), 0 ≤ τ i`
- `h1 : ∀ (i : Fin d), τ i < 1`
- `he : ∀ (l : ℕ), 1 ≤ e l`
- `hz : Summable fun l => |z| ^ e l`

### `PhyslibQuantumMechanics.Oscillator.abs_clusters_sub_le`

**Only the first cluster is left for small `z`**: the others add at most `S ∑_{l ≥ 1} |z|^{eₗ}`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.abs_clusters_sub_le {d : ℕ} {ξ τ : Fin d → ℝ} {z : ℝ} {e : ℕ → ℕ}
  (hξ : ∀ (i : Fin d), 0 < ξ i) (h0 : ∀ (i : Fin d), 0 ≤ τ i) (h1 : ∀ (i : Fin d), τ i < 1)
  (he : ∀ (l : ℕ), 1 ≤ e l) (hz : Summable fun l => |z| ^ e l) (x y : Fin d → ℝ) :
  |∑' (l : ℕ), z ^ e l * PhyslibQuantumMechanics.Oscillator.mehlerD ξ (fun i => τ i ^ e l) x y -
        z ^ e 0 * PhyslibQuantumMechanics.Oscillator.mehlerD ξ (fun i => τ i ^ e 0) x y| ≤
    PhyslibQuantumMechanics.Oscillator.clusterBound ξ τ x y * ∑' (l : ℕ), |z| ^ e (l + 1)
```

Hypotheses:

- `hξ : ∀ (i : Fin d), 0 < ξ i`
- `h0 : ∀ (i : Fin d), 0 ≤ τ i`
- `h1 : ∀ (i : Fin d), τ i < 1`
- `he : ∀ (l : ℕ), 1 ≤ e l`
- `hz : Summable fun l => |z| ^ e l`

### `PhyslibQuantumMechanics.Oscillator.tendsto_clusters`

**The limit of small `z`**, of either sign, for the exponents `eₗ = a l + b`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.tendsto_clusters {d : ℕ} {ξ τ : Fin d → ℝ}
  (hξ : ∀ (i : Fin d), 0 < ξ i) (h0 : ∀ (i : Fin d), 0 ≤ τ i) (h1 : ∀ (i : Fin d), τ i < 1)
  {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (x y : Fin d → ℝ) :
  Filter.Tendsto
    (fun z =>
      (∑' (l : ℕ),
          z ^ (a * l + b) *
            PhyslibQuantumMechanics.Oscillator.mehlerD ξ (fun i => τ i ^ (a * l + b)) x y) /
        z ^ b)
    (nhdsWithin 0 {0}ᶜ) (nhds (PhyslibQuantumMechanics.Oscillator.mehlerD ξ (fun i => τ i ^ b) x y))
```

Hypotheses:

- `hξ : ∀ (i : Fin d), 0 < ξ i`
- `h0 : ∀ (i : Fin d), 0 ≤ τ i`
- `h1 : ∀ (i : Fin d), τ i < 1`
- `ha : 1 ≤ a`
- `hb : 1 ≤ b`
