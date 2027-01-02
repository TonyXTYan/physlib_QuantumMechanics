# A state with no bound part leaves every other state again and again

Module `PhyslibQuantumMechanics.Dynamics.WeakReturn`, source [`PhyslibQuantumMechanics/Dynamics/WeakReturn.lean`](../../../PhyslibQuantumMechanics/Dynamics/WeakReturn.lean).

## Overview

A bound state only turns its phase, so it stays where it is. This file shows the opposite for a
state at right angles to all bound states: there are later and later times at which its overlap with
every fixed state goes to zero. Nothing is assumed about the motion except that it repeats the same
symmetry `W` of the state space in each time step.

## Key results

* `exists_mean` : the mean of `|⟪f, Wⁿ ψ⟫|²` over the time has a limit point `⟪ψ, C ψ⟫`, where `C`
  is a compact map that commutes with `W`.
* `tendsto_mean_zero` : **without a bound part the mean is zero.**
* `exists_weakly_null` : **so there are times at which every overlap goes to zero.**

## Hypotheses

The space is complete, and separable for the last result. A bound state is a vector `v` with
`W v = c v` for a number `c`.

### The mean overlap with a sequence of states

### `PhyslibQuantumMechanics.Dynamics.WeakReturn.form`

The mean of `⟪x, gₙ⟫⟪gₙ, y⟫` over the first `N` steps.

```lean
def PhyslibQuantumMechanics.Dynamics.WeakReturn.form.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (g : ℕ → H) (N : ℕ) (x y : H) : ℂ
```

Definition:

```lean
def form (g : ℕ → H) (N : ℕ) (x y : H) : ℂ := (N : ℂ)⁻¹ * ∑ n ∈ range N, ⟪x, g n⟫_ℂ * ⟪g n, y⟫_ℂ
```

### `PhyslibQuantumMechanics.Dynamics.WeakReturn.norm_form_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakReturn.norm_form_le.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {g : ℕ → H} {M : ℝ} (hg : ∀ (n : ℕ), ‖g n‖ ≤ M) (N : ℕ) (x y : H) :
  ‖PhyslibQuantumMechanics.Dynamics.WeakReturn.form g N x y‖ ≤ M ^ 2 * ‖x‖ * ‖y‖
```

Hypotheses:

- `hg : ∀ (n : ℕ), ‖g n‖ ≤ M`

### `PhyslibQuantumMechanics.Dynamics.WeakReturn.form_add_left`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakReturn.form_add_left.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {g : ℕ → H} (N : ℕ) (x x' y : H) :
  PhyslibQuantumMechanics.Dynamics.WeakReturn.form g N (x + x') y =
    PhyslibQuantumMechanics.Dynamics.WeakReturn.form g N x y +
      PhyslibQuantumMechanics.Dynamics.WeakReturn.form g N x' y
```

### `PhyslibQuantumMechanics.Dynamics.WeakReturn.form_smul_left`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakReturn.form_smul_left.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {g : ℕ → H} (N : ℕ) (c : ℂ) (x y : H) :
  PhyslibQuantumMechanics.Dynamics.WeakReturn.form g N (c • x) y =
    (starRingEnd ℂ) c * PhyslibQuantumMechanics.Dynamics.WeakReturn.form g N x y
```

### `PhyslibQuantumMechanics.Dynamics.WeakReturn.form_add_right`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakReturn.form_add_right.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {g : ℕ → H} (N : ℕ) (x y y' : H) :
  PhyslibQuantumMechanics.Dynamics.WeakReturn.form g N x (y + y') =
    PhyslibQuantumMechanics.Dynamics.WeakReturn.form g N x y +
      PhyslibQuantumMechanics.Dynamics.WeakReturn.form g N x y'
```

### `PhyslibQuantumMechanics.Dynamics.WeakReturn.form_smul_right`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakReturn.form_smul_right.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {g : ℕ → H} (N : ℕ) (c : ℂ) (x y : H) :
  PhyslibQuantumMechanics.Dynamics.WeakReturn.form g N x (c • y) =
    c * PhyslibQuantumMechanics.Dynamics.WeakReturn.form g N x y
```

### `PhyslibQuantumMechanics.Dynamics.WeakReturn.form_symm`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakReturn.form_symm.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {g : ℕ → H} (N : ℕ) (x y : H) :
  (starRingEnd ℂ) (PhyslibQuantumMechanics.Dynamics.WeakReturn.form g N x y) =
    PhyslibQuantumMechanics.Dynamics.WeakReturn.form g N y x
```

### `PhyslibQuantumMechanics.Dynamics.WeakReturn.chance`

The mean chance to find `x` in the states `gₙ`.

```lean
def PhyslibQuantumMechanics.Dynamics.WeakReturn.chance.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (g : ℕ → H) (N : ℕ) (x : H) : ℝ
```

Definition:

```lean
def chance (g : ℕ → H) (N : ℕ) (x : H) : ℝ := (N : ℝ)⁻¹ * ∑ n ∈ range N, ‖⟪g n, x⟫_ℂ‖ ^ 2
```

### `PhyslibQuantumMechanics.Dynamics.WeakReturn.form_self`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakReturn.form_self.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {g : ℕ → H} (N : ℕ) (x : H) :
  PhyslibQuantumMechanics.Dynamics.WeakReturn.form g N x x =
    ↑(PhyslibQuantumMechanics.Dynamics.WeakReturn.chance g N x)
```

### `PhyslibQuantumMechanics.Dynamics.WeakReturn.chance_nonneg`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakReturn.chance_nonneg.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {g : ℕ → H} (N : ℕ) (x : H) :
  0 ≤ PhyslibQuantumMechanics.Dynamics.WeakReturn.chance g N x
```

### `PhyslibQuantumMechanics.Dynamics.WeakReturn.norm_form_sq_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakReturn.norm_form_sq_le.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {g : ℕ → H} (N : ℕ) (x y : H) :
  ‖PhyslibQuantumMechanics.Dynamics.WeakReturn.form g N x y‖ ^ 2 ≤
    PhyslibQuantumMechanics.Dynamics.WeakReturn.chance g N x *
      PhyslibQuantumMechanics.Dynamics.WeakReturn.chance g N y
```

### `PhyslibQuantumMechanics.Dynamics.WeakReturn.sum_chance_le`

Orthogonal states share the chances, so these add up to a bounded number.

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakReturn.sum_chance_le.{u_1, u_2} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {g : ℕ → H} {M : ℝ} (hg : ∀ (n : ℕ), ‖g n‖ ≤ M)
  {ι : Type u_2} [Fintype ι] {e : ι → H} (he : Orthonormal ℂ e) (N : ℕ) :
  ∑ i, PhyslibQuantumMechanics.Dynamics.WeakReturn.chance g N (e i) ≤ M ^ 2
```

Hypotheses:

- `hg : ∀ (n : ℕ), ‖g n‖ ≤ M`
- `he : Orthonormal ℂ e`

### A limit of the means

### `PhyslibQuantumMechanics.Dynamics.WeakReturn.exists_limit`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakReturn.exists_limit {a : ℕ → ℂ} {R : ℝ}
  (ha : ∀ (n : ℕ), ‖a n‖ ≤ R) (𝒰 : Ultrafilter ℕ) : ∃ z, Filter.Tendsto a (↑𝒰) (nhds z)
```

Hypotheses:

- `ha : ∀ (n : ℕ), ‖a n‖ ≤ R`

### `PhyslibQuantumMechanics.Dynamics.WeakReturn.exists_mean`

**The means have a limit `⟪x, C y⟫`**, for a bounded map `C`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakReturn.exists_mean.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {g : ℕ → H} {M : ℝ} [CompleteSpace H] (hg : ∀ (n : ℕ), ‖g n‖ ≤ M)
  (𝒰 : Ultrafilter ℕ) :
  ∃ C,
    ∀ (x y : H),
      Filter.Tendsto (fun N => PhyslibQuantumMechanics.Dynamics.WeakReturn.form g N x y) (↑𝒰)
        (nhds (inner ℂ (C x) y))
```

Hypotheses:

- `[CompleteSpace H]`
- `hg : ∀ (n : ℕ), ‖g n‖ ≤ M`

### `PhyslibQuantumMechanics.Dynamics.WeakReturn.tendsto_chance`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakReturn.tendsto_chance.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {g : ℕ → H} {C : H →L[ℂ] H} {𝒰 : Ultrafilter ℕ}
  (hC :
    ∀ (x y : H),
      Filter.Tendsto (fun N => PhyslibQuantumMechanics.Dynamics.WeakReturn.form g N x y) (↑𝒰)
        (nhds (inner ℂ (C x) y)))
  (x : H) :
  Filter.Tendsto (fun N => PhyslibQuantumMechanics.Dynamics.WeakReturn.chance g N x) (↑𝒰)
    (nhds (inner ℂ (C x) x).re)
```

Hypotheses:

- `hC : ∀ (x y : H), Filter.Tendsto (fun N => PhyslibQuantumMechanics.Dynamics.WeakReturn.form g N x y) (↑𝒰) (nhds (inner ℂ (C x) y))`

### `PhyslibQuantumMechanics.Dynamics.WeakReturn.isSymmetric_mean`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakReturn.isSymmetric_mean.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {g : ℕ → H} {C : H →L[ℂ] H} {𝒰 : Ultrafilter ℕ}
  (hC :
    ∀ (x y : H),
      Filter.Tendsto (fun N => PhyslibQuantumMechanics.Dynamics.WeakReturn.form g N x y) (↑𝒰)
        (nhds (inner ℂ (C x) y))) :
  (↑C).IsSymmetric
```

Hypotheses:

- `hC : ∀ (x y : H), Filter.Tendsto (fun N => PhyslibQuantumMechanics.Dynamics.WeakReturn.form g N x y) (↑𝒰) (nhds (inner ℂ (C x) y))`

### `PhyslibQuantumMechanics.Dynamics.WeakReturn.mean_nonneg`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakReturn.mean_nonneg.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {g : ℕ → H} {C : H →L[ℂ] H} {𝒰 : Ultrafilter ℕ}
  (hC :
    ∀ (x y : H),
      Filter.Tendsto (fun N => PhyslibQuantumMechanics.Dynamics.WeakReturn.form g N x y) (↑𝒰)
        (nhds (inner ℂ (C x) y)))
  (x : H) : 0 ≤ (inner ℂ (C x) x).re
```

Hypotheses:

- `hC : ∀ (x y : H), Filter.Tendsto (fun N => PhyslibQuantumMechanics.Dynamics.WeakReturn.form g N x y) (↑𝒰) (nhds (inner ℂ (C x) y))`

### `PhyslibQuantumMechanics.Dynamics.WeakReturn.norm_mean_sq_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakReturn.norm_mean_sq_le.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {g : ℕ → H} {C : H →L[ℂ] H} {𝒰 : Ultrafilter ℕ}
  (hC :
    ∀ (x y : H),
      Filter.Tendsto (fun N => PhyslibQuantumMechanics.Dynamics.WeakReturn.form g N x y) (↑𝒰)
        (nhds (inner ℂ (C x) y)))
  (x y : H) : ‖inner ℂ (C x) y‖ ^ 2 ≤ (inner ℂ (C x) x).re * (inner ℂ (C y) y).re
```

Hypotheses:

- `hC : ∀ (x y : H), Filter.Tendsto (fun N => PhyslibQuantumMechanics.Dynamics.WeakReturn.form g N x y) (↑𝒰) (nhds (inner ℂ (C x) y))`

### `PhyslibQuantumMechanics.Dynamics.WeakReturn.sum_mean_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakReturn.sum_mean_le.{u_1, u_2} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {g : ℕ → H} {M : ℝ} {C : H →L[ℂ] H}
  {𝒰 : Ultrafilter ℕ}
  (hC :
    ∀ (x y : H),
      Filter.Tendsto (fun N => PhyslibQuantumMechanics.Dynamics.WeakReturn.form g N x y) (↑𝒰)
        (nhds (inner ℂ (C x) y)))
  (hg : ∀ (n : ℕ), ‖g n‖ ≤ M) {ι : Type u_2} [Fintype ι] {e : ι → H} (he : Orthonormal ℂ e) :
  ∑ i, (inner ℂ (C (e i)) (e i)).re ≤ M ^ 2
```

Hypotheses:

- `hC : ∀ (x y : H), Filter.Tendsto (fun N => PhyslibQuantumMechanics.Dynamics.WeakReturn.form g N x y) (↑𝒰) (nhds (inner ℂ (C x) y))`
- `hg : ∀ (n : ℕ), ‖g n‖ ≤ M`
- `he : Orthonormal ℂ e`

### `PhyslibQuantumMechanics.Dynamics.WeakReturn.exists_finite`

Outside a space with finitely many directions the mean is small.

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakReturn.exists_finite.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {g : ℕ → H} {M : ℝ} {C : H →L[ℂ] H}
  {𝒰 : Ultrafilter ℕ}
  (hC :
    ∀ (x y : H),
      Filter.Tendsto (fun N => PhyslibQuantumMechanics.Dynamics.WeakReturn.form g N x y) (↑𝒰)
        (nhds (inner ℂ (C x) y)))
  (hg : ∀ (n : ℕ), ‖g n‖ ≤ M) {«δ» : ℝ} (hδ : 0 < «δ») :
  ∃ n e,
    Orthonormal ℂ e ∧
      ∀ (v : H), (∀ (i : Fin n), inner ℂ (e i) v = 0) → (inner ℂ (C v) v).re ≤ «δ» * ‖v‖ ^ 2
```

Hypotheses:

- `hC : ∀ (x y : H), Filter.Tendsto (fun N => PhyslibQuantumMechanics.Dynamics.WeakReturn.form g N x y) (↑𝒰) (nhds (inner ℂ (C x) y))`
- `hg : ∀ (n : ℕ), ‖g n‖ ≤ M`
- `hδ : 0 < «δ»`

### `PhyslibQuantumMechanics.Dynamics.WeakReturn.isCompact_mean`

**The mean is a compact map.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakReturn.isCompact_mean.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {g : ℕ → H} {M : ℝ} {C : H →L[ℂ] H}
  {𝒰 : Ultrafilter ℕ}
  (hC :
    ∀ (x y : H),
      Filter.Tendsto (fun N => PhyslibQuantumMechanics.Dynamics.WeakReturn.form g N x y) (↑𝒰)
        (nhds (inner ℂ (C x) y)))
  [CompleteSpace H] (hg : ∀ (n : ℕ), ‖g n‖ ≤ M) : IsCompactOperator ⇑C
```

Hypotheses:

- `hC : ∀ (x y : H), Filter.Tendsto (fun N => PhyslibQuantumMechanics.Dynamics.WeakReturn.form g N x y) (↑𝒰) (nhds (inner ℂ (C x) y))`
- `[CompleteSpace H]`
- `hg : ∀ (n : ℕ), ‖g n‖ ≤ M`

### A motion in steps

### `PhyslibQuantumMechanics.Dynamics.WeakReturn.back`

The state `f` taken `n` steps back.

```lean
def PhyslibQuantumMechanics.Dynamics.WeakReturn.back.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (W : H ≃ₗᵢ[ℂ] H) (f : H) (n : ℕ) : H
```

Definition:

```lean
def back (f : H) (n : ℕ) : H := W.symm^[n] f
```

### `PhyslibQuantumMechanics.Dynamics.WeakReturn.norm_back`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakReturn.norm_back.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (W : H ≃ₗᵢ[ℂ] H) (f : H) (n : ℕ) :
  ‖PhyslibQuantumMechanics.Dynamics.WeakReturn.back W f n‖ = ‖f‖
```

### `PhyslibQuantumMechanics.Dynamics.WeakReturn.inner_back`

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakReturn.inner_back.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (W : H ≃ₗᵢ[ℂ] H) (f x : H) (n : ℕ) :
  inner ℂ (PhyslibQuantumMechanics.Dynamics.WeakReturn.back W f n) x = inner ℂ f ((⇑W)^[n] x)
```

### `PhyslibQuantumMechanics.Dynamics.WeakReturn.mean_commute`

The limit doesn't change from one step to the next.

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakReturn.mean_commute.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {C : H →L[ℂ] H} {𝒰 : Ultrafilter ℕ} (W : H ≃ₗᵢ[ℂ] H) {f : H}
  (h𝒰 : ↑𝒰 ≤ Filter.atTop)
  (hC :
    ∀ (x y : H),
      Filter.Tendsto
        (fun N =>
          PhyslibQuantumMechanics.Dynamics.WeakReturn.form
            (PhyslibQuantumMechanics.Dynamics.WeakReturn.back W f) N x y)
        (↑𝒰) (nhds (inner ℂ (C x) y)))
  (x : H) : C (W x) = W (C x)
```

Hypotheses:

- `h𝒰 : ↑𝒰 ≤ Filter.atTop`
- `hC : ∀ (x y : H), Filter.Tendsto (fun N => PhyslibQuantumMechanics.Dynamics.WeakReturn.form (PhyslibQuantumMechanics.Dynamics.WeakReturn.back W f) N x y) (↑𝒰) (nhds (inner ℂ (C x) y))`

### `PhyslibQuantumMechanics.Dynamics.WeakReturn.orthogonal_of_finite`

A space with finitely many directions that `W` keeps is made of bound states.

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakReturn.orthogonal_of_finite.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (W : H ≃ₗᵢ[ℂ] H) {S : Submodule ℂ H}
  [FiniteDimensional ℂ ↥S] (hS : ∀ x ∈ S, W x ∈ S) {ψ : H}
  (hψ : ∀ (v : H) (c : ℂ), W v = c • v → inner ℂ v ψ = 0) : ψ ∈ Sᗮ
```

Hypotheses:

- `[FiniteDimensional ℂ ↥S]`
- `hS : ∀ x ∈ S, W x ∈ S`
- `hψ : ∀ (v : H) (c : ℂ), W v = c • v → inner ℂ v ψ = 0`

### `PhyslibQuantumMechanics.Dynamics.WeakReturn.tendsto_mean_zero`

**Without a bound part the mean chance to return to any state is zero.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakReturn.tendsto_mean_zero.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (W : H ≃ₗᵢ[ℂ] H) [CompleteSpace H] {ψ : H}
  (hψ : ∀ (v : H) (c : ℂ), W v = c • v → inner ℂ v ψ = 0) (f : H) :
  Filter.Tendsto
    (fun N =>
      PhyslibQuantumMechanics.Dynamics.WeakReturn.chance
        (PhyslibQuantumMechanics.Dynamics.WeakReturn.back W f) N ψ)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `[CompleteSpace H]`
- `hψ : ∀ (v : H) (c : ℂ), W v = c • v → inner ℂ v ψ = 0`

### `PhyslibQuantumMechanics.Dynamics.WeakReturn.exists_weakly_null`

**There are later and later times at which a state without a bound part has no overlap with
anything.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.WeakReturn.exists_weakly_null.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (W : H ≃ₗᵢ[ℂ] H) [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {ψ : H}
  (hψ : ∀ (v : H) (c : ℂ), W v = c • v → inner ℂ v ψ = 0) :
  ∃ n,
    Filter.Tendsto n Filter.atTop Filter.atTop ∧
      ∀ (f : H), Filter.Tendsto (fun j => inner ℂ f ((⇑W)^[n j] ψ)) Filter.atTop (nhds 0)
```

Hypotheses:

- `[CompleteSpace H]`
- `[TopologicalSpace.SeparableSpace H]`
- `hψ : ∀ (v : H) (c : ℂ), W v = c • v → inner ℂ v ψ = 0`
