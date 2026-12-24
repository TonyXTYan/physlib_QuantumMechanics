# Two identical particles

Module `PhyslibQuantumMechanics.ManyParticles.TwoIdentical`, source [`PhyslibQuantumMechanics/ManyParticles/TwoIdentical.lean`](../../../PhyslibQuantumMechanics/ManyParticles/TwoIdentical.lean).

## Overview

`pair s φ` is the wave `(φ₀(x) φ₁(y) + s φ₁(x) φ₀(y))/√2` of two particles in the states `φ₀` and
`φ₁`, with `s = 1` for the symmetric and `s = -1` for the antisymmetric one. Every mean value needed
here reduces to one-particle integrals `el μ F i j = ∫ φᵢ* F φⱼ`.

## Key results

* `swap_eigenvalue` : a swap that squares to one has only the eigenvalues `±1`.
* `pair_swap`, `pair_diagonal`, `pair_same_state` : exchange symmetry; the antisymmetric wave is
  zero where the particles meet, and vanishes if both states are the same.
* `pair_mean` : the mean of `∑ⱼ cⱼ Fⱼ(x) Gⱼ(y)`.
* `pair_normalised` : the pair is normalised when `φ₀`, `φ₁` are orthonormal.
* `pair_both_in_region` : the chance to find both in a region is `p₀ p₁ + s |S|²`, with `S` the
  overlap integral over the region.
* `pair_distance_sq` : `⟨(x-y)²⟩ = ⟨x²⟩₀ + ⟨x²⟩₁ - 2⟨x⟩₀⟨x⟩₁ - 2s |x₀₁|²`.

### `PhyslibQuantumMechanics.TwoIdentical.swap_eigenvalue`

**Swapping twice does nothing**, so the swap has only the eigenvalues `1` and `-1`.

```lean
theorem PhyslibQuantumMechanics.TwoIdentical.swap_eigenvalue.{u_1} {V : Type u_1} [AddCommGroup V]
  [Module ℂ V] {P : V →ₗ[ℂ] V} (hP : ∀ (v : V), P (P v) = v) {c : ℂ} {v : V} (hv : v ≠ 0)
  (h : P v = c • v) : c = 1 ∨ c = -1
```

Hypotheses:

- `hP : ∀ (v : V), P (P v) = v`
- `hv : v ≠ 0`
- `h : P v = c • v`

### `PhyslibQuantumMechanics.TwoIdentical.pair`

`(φ₀(x) φ₁(y) + s φ₁(x) φ₀(y))/√2`.

```lean
def PhyslibQuantumMechanics.TwoIdentical.pair.{u_1} {α : Type u_1} (s : ℝ) (φ : Fin 2 → α → ℂ)
  (x y : α) : ℂ
```

Definition:

```lean
noncomputable def pair (s : ℝ) (φ : Fin 2 → α → ℂ) (x y : α) : ℂ :=
  (1 / √2 : ℝ) * (φ 0 x * φ 1 y + s * (φ 1 x * φ 0 y))
```

### `PhyslibQuantumMechanics.TwoIdentical.pair_swap`

Exchange multiplies the pair by `s`, when `s² = 1`.

```lean
theorem PhyslibQuantumMechanics.TwoIdentical.pair_swap.{u_1} {α : Type u_1} {s : ℝ} (hs : s ^ 2 = 1)
  (φ : Fin 2 → α → ℂ) (x y : α) :
  PhyslibQuantumMechanics.TwoIdentical.pair s φ y x =
    ↑s * PhyslibQuantumMechanics.TwoIdentical.pair s φ x y
```

Hypotheses:

- `hs : s ^ 2 = 1`

### `PhyslibQuantumMechanics.TwoIdentical.pair_diagonal`

The antisymmetric pair is zero where the particles meet.

```lean
theorem PhyslibQuantumMechanics.TwoIdentical.pair_diagonal.{u_1} {α : Type u_1} (φ : Fin 2 → α → ℂ)
  (x : α) : PhyslibQuantumMechanics.TwoIdentical.pair (-1) φ x x = 0
```

### `PhyslibQuantumMechanics.TwoIdentical.pair_same_state`

**Exclusion.** The antisymmetric pair is zero if both particles are in the same state.

```lean
theorem PhyslibQuantumMechanics.TwoIdentical.pair_same_state.{u_1} {α : Type u_1} {φ : Fin 2 → α → ℂ}
  (h : φ 0 = φ 1) (x y : α) : PhyslibQuantumMechanics.TwoIdentical.pair (-1) φ x y = 0
```

Hypotheses:

- `h : φ 0 = φ 1`

### `PhyslibQuantumMechanics.TwoIdentical.el`

`∫ φᵢ* F φⱼ`.

```lean
def PhyslibQuantumMechanics.TwoIdentical.el.{u_1} {α : Type u_1} [MeasurableSpace α]
  (μ : MeasureTheory.Measure α) (φ : Fin 2 → α → ℂ) (F : α → ℂ) (i j : Fin 2) : ℂ
```

Definition:

```lean
noncomputable def el (φ : Fin 2 → α → ℂ) (F : α → ℂ) (i j : Fin 2) : ℂ :=
  ∫ x, conj (φ i x) * F x * φ j x ∂μ
```

### `PhyslibQuantumMechanics.TwoIdentical.pair_mean`

**Means of a pair.** For finitely many products `cⱼ Fⱼ(x) Gⱼ(y)`,
`∫∫ (∑ cⱼ Fⱼ Gⱼ) |Ψ|² = ∑ cⱼ ½ (F₀₀G₁₁ + s F₀₁G₁₀ + s F₁₀G₀₁ + s² F₁₁G₀₀)`.

```lean
theorem PhyslibQuantumMechanics.TwoIdentical.pair_mean.{u_1, u_2} {α : Type u_1} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} {ι : Type u_2} (S : Finset ι) (s : ℝ) (φ : Fin 2 → α → ℂ)
  (c : ι → ℂ) (F G : ι → α → ℂ)
  (hF :
    ∀ j ∈ S,
      ∀ (a b : Fin 2),
        MeasureTheory.Integrable (fun x => (starRingEnd ℂ) (φ a x) * F j x * φ b x) μ)
  (hG :
    ∀ j ∈ S,
      ∀ (a b : Fin 2),
        MeasureTheory.Integrable (fun x => (starRingEnd ℂ) (φ a x) * G j x * φ b x) μ) :
  ∫ (x : α),
      ∫ (y : α),
        (∑ j ∈ S, c j * F j x * G j y) *
          ((starRingEnd ℂ) (PhyslibQuantumMechanics.TwoIdentical.pair s φ x y) *
            PhyslibQuantumMechanics.TwoIdentical.pair s φ x y) ∂μ ∂μ =
    ∑ j ∈ S,
      c j *
        (1 / 2 *
          (PhyslibQuantumMechanics.TwoIdentical.el μ φ (F j) 0 0 *
                  PhyslibQuantumMechanics.TwoIdentical.el μ φ (G j) 1 1 +
                ↑s *
                  (PhyslibQuantumMechanics.TwoIdentical.el μ φ (F j) 0 1 *
                    PhyslibQuantumMechanics.TwoIdentical.el μ φ (G j) 1 0) +
              ↑s *
                (PhyslibQuantumMechanics.TwoIdentical.el μ φ (F j) 1 0 *
                  PhyslibQuantumMechanics.TwoIdentical.el μ φ (G j) 0 1) +
            ↑s ^ 2 *
              (PhyslibQuantumMechanics.TwoIdentical.el μ φ (F j) 1 1 *
                PhyslibQuantumMechanics.TwoIdentical.el μ φ (G j) 0 0)))
```

Hypotheses:

- `hF : ∀ j ∈ S, ∀ (a b : Fin 2), MeasureTheory.Integrable (fun x => (starRingEnd ℂ) (φ a x) * F j x * φ b x) μ`
- `hG : ∀ j ∈ S, ∀ (a b : Fin 2), MeasureTheory.Integrable (fun x => (starRingEnd ℂ) (φ a x) * G j x * φ b x) μ`

### `PhyslibQuantumMechanics.TwoIdentical.pair_weight`

The weight of a pair with no operator: `½ (N₀₀N₁₁ + s N₀₁N₁₀ + s N₁₀N₀₁ + s² N₁₁N₀₀)`.

```lean
theorem PhyslibQuantumMechanics.TwoIdentical.pair_weight.{u_1} {α : Type u_1} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} (s : ℝ) (φ : Fin 2 → α → ℂ)
  (h : ∀ (a b : Fin 2), MeasureTheory.Integrable (fun x => (starRingEnd ℂ) (φ a x) * φ b x) μ) :
  ∫ (x : α),
      ∫ (y : α),
        (starRingEnd ℂ) (PhyslibQuantumMechanics.TwoIdentical.pair s φ x y) *
          PhyslibQuantumMechanics.TwoIdentical.pair s φ x y ∂μ ∂μ =
    1 / 2 *
      (PhyslibQuantumMechanics.TwoIdentical.el μ φ 1 0 0 *
              PhyslibQuantumMechanics.TwoIdentical.el μ φ 1 1 1 +
            ↑s *
              (PhyslibQuantumMechanics.TwoIdentical.el μ φ 1 0 1 *
                PhyslibQuantumMechanics.TwoIdentical.el μ φ 1 1 0) +
          ↑s *
            (PhyslibQuantumMechanics.TwoIdentical.el μ φ 1 1 0 *
              PhyslibQuantumMechanics.TwoIdentical.el μ φ 1 0 1) +
        ↑s ^ 2 *
          (PhyslibQuantumMechanics.TwoIdentical.el μ φ 1 1 1 *
            PhyslibQuantumMechanics.TwoIdentical.el μ φ 1 0 0))
```

Hypotheses:

- `h : ∀ (a b : Fin 2), MeasureTheory.Integrable (fun x => (starRingEnd ℂ) (φ a x) * φ b x) μ`

### `PhyslibQuantumMechanics.TwoIdentical.pair_normalised`

**Normalisation.** If `φ₀` and `φ₁` are orthonormal and `s² = 1`, the pair has total weight
one.

```lean
theorem PhyslibQuantumMechanics.TwoIdentical.pair_normalised.{u_1} {α : Type u_1} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} {s : ℝ} (hs : s ^ 2 = 1) (φ : Fin 2 → α → ℂ)
  (h : ∀ (a b : Fin 2), MeasureTheory.Integrable (fun x => (starRingEnd ℂ) (φ a x) * φ b x) μ)
  (ho :
    ∀ (a b : Fin 2), PhyslibQuantumMechanics.TwoIdentical.el μ φ 1 a b = if a = b then 1 else 0) :
  ∫ (x : α),
      ∫ (y : α),
        (starRingEnd ℂ) (PhyslibQuantumMechanics.TwoIdentical.pair s φ x y) *
          PhyslibQuantumMechanics.TwoIdentical.pair s φ x y ∂μ ∂μ =
    1
```

Hypotheses:

- `hs : s ^ 2 = 1`
- `h : ∀ (a b : Fin 2), MeasureTheory.Integrable (fun x => (starRingEnd ℂ) (φ a x) * φ b x) μ`
- `ho : ∀ (a b : Fin 2), PhyslibQuantumMechanics.TwoIdentical.el μ φ 1 a b = if a = b then 1 else 0`

### `PhyslibQuantumMechanics.TwoIdentical.pair_both_in_region`

**Both in one region.** With `μ` restricted to the region, `p₀`, `p₁` the one-particle
probabilities and `S = ∫ φ₀* φ₁` over the region, the chance is `p₀ p₁ + s |S|²`. For
`p₀ = p₁ = 1/2` it is `1/4 + s |S|²`.

```lean
theorem PhyslibQuantumMechanics.TwoIdentical.pair_both_in_region.{u_1} {α : Type u_1} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} {s : ℝ} (hs : s ^ 2 = 1) (φ : Fin 2 → α → ℂ) (R : Set α)
  (h :
    ∀ (a b : Fin 2),
      MeasureTheory.Integrable (fun x => (starRingEnd ℂ) (φ a x) * φ b x) (μ.restrict R)) :
  ∫ (x : α) in R,
      ∫ (y : α) in R,
        (starRingEnd ℂ) (PhyslibQuantumMechanics.TwoIdentical.pair s φ x y) *
          PhyslibQuantumMechanics.TwoIdentical.pair s φ x y ∂μ ∂μ =
    PhyslibQuantumMechanics.TwoIdentical.el (μ.restrict R) φ 1 0 0 *
        PhyslibQuantumMechanics.TwoIdentical.el (μ.restrict R) φ 1 1 1 +
      ↑s *
        (PhyslibQuantumMechanics.TwoIdentical.el (μ.restrict R) φ 1 0 1 *
          (starRingEnd ℂ) (PhyslibQuantumMechanics.TwoIdentical.el (μ.restrict R) φ 1 0 1))
```

Hypotheses:

- `hs : s ^ 2 = 1`
- `h : ∀ (a b : Fin 2), MeasureTheory.Integrable (fun x => (starRingEnd ℂ) (φ a x) * φ b x) (μ.restrict R)`

### `PhyslibQuantumMechanics.TwoIdentical.pair_distance_sq`

**Mean square distance.** On the line, for orthonormal `φ₀`, `φ₁`,
`⟨(x-y)²⟩ = ⟨x²⟩₀ + ⟨x²⟩₁ - 2⟨x⟩₀⟨x⟩₁ - 2s |x₀₁|²`: the symmetric pair is closer together than two
different particles, the antisymmetric one farther apart.

```lean
theorem PhyslibQuantumMechanics.TwoIdentical.pair_distance_sq {s : ℝ} (hs : s ^ 2 = 1) (φ : Fin 2 → ℝ → ℂ)
  (h0 :
    ∀ (a b : Fin 2),
      MeasureTheory.Integrable (fun x => (starRingEnd ℂ) (φ a x) * φ b x) MeasureTheory.volume)
  (h1 :
    ∀ (a b : Fin 2),
      MeasureTheory.Integrable (fun x => (starRingEnd ℂ) (φ a x) * ↑x * φ b x) MeasureTheory.volume)
  (h2 :
    ∀ (a b : Fin 2),
      MeasureTheory.Integrable (fun x => (starRingEnd ℂ) (φ a x) * ↑x ^ 2 * φ b x)
        MeasureTheory.volume)
  (ho :
    ∀ (a b : Fin 2),
      PhyslibQuantumMechanics.TwoIdentical.el MeasureTheory.volume φ 1 a b =
        if a = b then 1 else 0) :
  ∫ (x : ℝ) (y : ℝ),
      (↑x - ↑y) ^ 2 *
        ((starRingEnd ℂ) (PhyslibQuantumMechanics.TwoIdentical.pair s φ x y) *
          PhyslibQuantumMechanics.TwoIdentical.pair s φ x y) =
    PhyslibQuantumMechanics.TwoIdentical.el MeasureTheory.volume φ (fun x => ↑x ^ 2) 0 0 +
          PhyslibQuantumMechanics.TwoIdentical.el MeasureTheory.volume φ (fun x => ↑x ^ 2) 1 1 -
        2 *
          (PhyslibQuantumMechanics.TwoIdentical.el MeasureTheory.volume φ (fun x => ↑x) 0 0 *
            PhyslibQuantumMechanics.TwoIdentical.el MeasureTheory.volume φ (fun x => ↑x) 1 1) -
      2 * ↑s *
        (PhyslibQuantumMechanics.TwoIdentical.el MeasureTheory.volume φ (fun x => ↑x) 0 1 *
          (starRingEnd ℂ)
            (PhyslibQuantumMechanics.TwoIdentical.el MeasureTheory.volume φ (fun x => ↑x) 0 1))
```

Hypotheses:

- `hs : s ^ 2 = 1`
- `h0 : ∀ (a b : Fin 2), MeasureTheory.Integrable (fun x => (starRingEnd ℂ) (φ a x) * φ b x) MeasureTheory.volume`
- `h1 : ∀ (a b : Fin 2), MeasureTheory.Integrable (fun x => (starRingEnd ℂ) (φ a x) * ↑x * φ b x) MeasureTheory.volume`
- `h2 : ∀ (a b : Fin 2), MeasureTheory.Integrable (fun x => (starRingEnd ℂ) (φ a x) * ↑x ^ 2 * φ b x) MeasureTheory.volume`
- `ho : ∀ (a b : Fin 2), PhyslibQuantumMechanics.TwoIdentical.el MeasureTheory.volume φ 1 a b = if a = b then 1 else 0`
