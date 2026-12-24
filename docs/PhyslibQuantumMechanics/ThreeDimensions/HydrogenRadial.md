# Radial averages in hydrogen

Module `PhyslibQuantumMechanics.ThreeDimensions.HydrogenRadial`, source [`PhyslibQuantumMechanics/ThreeDimensions/HydrogenRadial.lean`](../../../PhyslibQuantumMechanics/ThreeDimensions/HydrogenRadial.lean).

## Overview

Lengths are in units of the Bohr radius and energies in units of the ground-state energy, so the
radial wave `u = rR` with quantum numbers `n`, `l` obeys
`u'' = (l(l+1)/r² - 2/r + 1/n²) u`. The shell probability density is `u²`.

## Key results

* `effective_potential_min` : `l(l+1)/r² - 2/r ≥ -1/(l(l+1))`, reached at `r = l(l+1)`.
* `ground_shell_max`, `ground_mean` : for the ground state the shell probability is largest at
  `r = 1` and `⟨r⟩ = 3/2`.
* `ground_inside` : `P(r < b) = 1 - (2b² + 2b + 1) e^{-2b}`.
* `twoS_normalised`, `twoS_mean`, `twoS_node` : the 2s state has a node at `r = 2` and mean radius
  `6`.
* `mean_radius` : `⟨r⟩ = (3n² - l(l+1))/2` and `⟨1/r⟩ = 1/n²` for every wave `r C(r) e^{-r/n}`, `C` a
  polynomial, that solves the radial equation and is normalised.
* `nodeless_shell_max`, `nodeless_mean` : for `u ∝ rⁿ e^{-r/n}` the largest shell is at `n²` and the
  mean radius is `(2n+1)n/2`.
* `dipole_one_two` : the matrix element of `z` between 1s and 2p is `4!(2/3)⁵/√18 ≈ 0.745`.

## A. The effective potential

### `PhyslibQuantumMechanics.HydrogenRadial.effective_potential_min`

**Floor of the effective potential.** With `Λ = l(l+1) > 0`,
`Λ/r² - 2/r ≥ -1/Λ`, with equality only at `r = Λ`.

```lean
theorem PhyslibQuantumMechanics.HydrogenRadial.effective_potential_min {Λ r : ℝ} (hΛ : 0 < Λ) (hr : 0 < r) :
  -1 / Λ ≤ Λ / r ^ 2 - 2 / r ∧ (Λ / r ^ 2 - 2 / r = -1 / Λ ↔ r = Λ)
```

Hypotheses:

- `hΛ : 0 < Λ`
- `hr : 0 < r`

## B. Integrals

### `PhyslibQuantumMechanics.HydrogenRadial.integral_pow_mul_exp`

`∫₀^∞ rᵏ e^{-cr} dr = k!/c^{k+1}`.

```lean
theorem PhyslibQuantumMechanics.HydrogenRadial.integral_pow_mul_exp {c : ℝ} (hc : 0 < c) (k : ℕ) :
  ∫ (r : ℝ) in Set.Ioi 0, r ^ k * Real.exp (-c * r) = ↑k.factorial / c ^ (k + 1)
```

Hypotheses:

- `hc : 0 < c`

### `PhyslibQuantumMechanics.HydrogenRadial.integrableOn_pow_mul_exp`

```lean
theorem PhyslibQuantumMechanics.HydrogenRadial.integrableOn_pow_mul_exp {c : ℝ} (hc : 0 < c) (k : ℕ) :
  MeasureTheory.IntegrableOn (fun r => r ^ k * Real.exp (-c * r)) (Set.Ioi 0) MeasureTheory.volume
```

Hypotheses:

- `hc : 0 < c`

## C. The ground state

### `PhyslibQuantumMechanics.HydrogenRadial.ground_shell_max`

**Largest shell.** The shell probability `4r² e^{-2r}` is at most its value at `r = 1`.

```lean
theorem PhyslibQuantumMechanics.HydrogenRadial.ground_shell_max {r : ℝ} (hr : 0 ≤ r) :
  4 * r ^ 2 * Real.exp (-2 * r) ≤ 4 * 1 ^ 2 * Real.exp (-2 * 1)
```

Hypotheses:

- `hr : 0 ≤ r`

### `PhyslibQuantumMechanics.HydrogenRadial.ground_normalised`

The ground state is normalised.

```lean
theorem PhyslibQuantumMechanics.HydrogenRadial.ground_normalised :
  ∫ (r : ℝ) in Set.Ioi 0, 4 * (r ^ 2 * Real.exp (-2 * r)) = 1
```

### `PhyslibQuantumMechanics.HydrogenRadial.ground_mean`

**Mean radius of the ground state**, `3/2`.

```lean
theorem PhyslibQuantumMechanics.HydrogenRadial.ground_mean :
  ∫ (r : ℝ) in Set.Ioi 0, r * (4 * (r ^ 2 * Real.exp (-2 * r))) = 3 / 2
```

### `PhyslibQuantumMechanics.HydrogenRadial.ground_inside`

**Probability inside radius `b`**, `1 - (2b² + 2b + 1) e^{-2b}`.

```lean
theorem PhyslibQuantumMechanics.HydrogenRadial.ground_inside (b : ℝ) :
  ∫ (r : ℝ) in 0..b, 4 * (r ^ 2 * Real.exp (-2 * r)) =
    1 - (2 * b ^ 2 + 2 * b + 1) * Real.exp (-2 * b)
```

### `PhyslibQuantumMechanics.HydrogenRadial.ground_inside_one`

Inside one Bohr radius: `1 - 5e^{-2}`.

```lean
theorem PhyslibQuantumMechanics.HydrogenRadial.ground_inside_one :
  ∫ (r : ℝ) in 0..1, 4 * (r ^ 2 * Real.exp (-2 * r)) = 1 - 5 * Real.exp (-2)
```

## D. The 2s state

### `PhyslibQuantumMechanics.HydrogenRadial.twoS`

The 2s wave `u = r(1 - r/2) e^{-r/2}/√2`.

```lean
def PhyslibQuantumMechanics.HydrogenRadial.twoS (r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def twoS (r : ℝ) : ℝ := 1 / √2 * (r * (1 - r / 2) * exp (-r / 2))
```

### `PhyslibQuantumMechanics.HydrogenRadial.twoS_node`

**Its node** is at `r = 2`.

```lean
theorem PhyslibQuantumMechanics.HydrogenRadial.twoS_node {r : ℝ} (hr : 0 < r) :
  PhyslibQuantumMechanics.HydrogenRadial.twoS r = 0 ↔ r = 2
```

Hypotheses:

- `hr : 0 < r`

### `PhyslibQuantumMechanics.HydrogenRadial.twoS_sq`

```lean
theorem PhyslibQuantumMechanics.HydrogenRadial.twoS_sq (r : ℝ) :
  PhyslibQuantumMechanics.HydrogenRadial.twoS r ^ 2 =
    1 / 2 * (r ^ 2 * Real.exp (-1 * r)) - 1 / 2 * (r ^ 3 * Real.exp (-1 * r)) +
      1 / 8 * (r ^ 4 * Real.exp (-1 * r))
```

### `PhyslibQuantumMechanics.HydrogenRadial.integral_three`

```lean
theorem PhyslibQuantumMechanics.HydrogenRadial.integral_three (k : ℕ) (a b c : ℝ) :
  ∫ (r : ℝ) in Set.Ioi 0,
      a * (r ^ k * Real.exp (-1 * r)) - b * (r ^ (k + 1) * Real.exp (-1 * r)) +
        c * (r ^ (k + 2) * Real.exp (-1 * r)) =
    a * ↑k.factorial - b * ↑(k + 1).factorial + c * ↑(k + 2).factorial
```

### `PhyslibQuantumMechanics.HydrogenRadial.twoS_normalised`

The 2s state is normalised.

```lean
theorem PhyslibQuantumMechanics.HydrogenRadial.twoS_normalised :
  ∫ (r : ℝ) in Set.Ioi 0, PhyslibQuantumMechanics.HydrogenRadial.twoS r ^ 2 = 1
```

### `PhyslibQuantumMechanics.HydrogenRadial.twoS_mean`

**Mean radius of the 2s state**, `6`.

```lean
theorem PhyslibQuantumMechanics.HydrogenRadial.twoS_mean :
  ∫ (r : ℝ) in Set.Ioi 0, r * PhyslibQuantumMechanics.HydrogenRadial.twoS r ^ 2 = 6
```

### `PhyslibQuantumMechanics.HydrogenRadial.density_ratio_at_origin`

**At the nucleus** the 1s density is eight times the 2s density: `R₁₀(0)² = 4`,
`R₂₀(0)² = 1/2`, as limits of `(u/r)²`.

```lean
theorem PhyslibQuantumMechanics.HydrogenRadial.density_ratio_at_origin :
  Filter.Tendsto
    (fun r => (2 * (r * Real.exp (-r))) ^ 2 / PhyslibQuantumMechanics.HydrogenRadial.twoS r ^ 2)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 8)
```

## E. The mean radius of every state

### `PhyslibQuantumMechanics.HydrogenRadial.tendsto_poly_mul_exp`

```lean
theorem PhyslibQuantumMechanics.HydrogenRadial.tendsto_poly_mul_exp (P : Polynomial ℝ) {c : ℝ}
  (hc : 0 < c) :
  Filter.Tendsto (fun r => Polynomial.eval r P * Real.exp (-c * r)) Filter.atTop (nhds 0)
```

Hypotheses:

- `hc : 0 < c`

### `PhyslibQuantumMechanics.HydrogenRadial.integrableOn_poly_mul_exp`

```lean
theorem PhyslibQuantumMechanics.HydrogenRadial.integrableOn_poly_mul_exp (P : Polynomial ℝ) {c : ℝ}
  (hc : 0 < c) :
  MeasureTheory.IntegrableOn (fun r => Polynomial.eval r P * Real.exp (-c * r)) (Set.Ioi 0)
    MeasureTheory.volume
```

Hypotheses:

- `hc : 0 < c`

### `PhyslibQuantumMechanics.HydrogenRadial.mean_radius`

**Mean radius.** Let `u = r C(r) e^{-r/n}` with a polynomial `C` solve
`u'' = (Λ/r² - 2/r + 1/n²) u` for `r > 0`, `Λ = l(l+1)`, and let `∫₀^∞ u² = 1`. Then
`⟨1/r⟩ = 1/n²` and `⟨r⟩ = (3n² - Λ)/2`. The proof integrates the derivatives of
`r u'² - r W u² - u u'` and `r² u'² - r² W u² - 2r u u' + u²`, `W = u''/u`, which vanish at both
ends.

```lean
theorem PhyslibQuantumMechanics.HydrogenRadial.mean_radius (C : Polynomial ℝ) {n : ℝ} (Λ : ℝ) (hn : 0 < n)
  {u u' : ℝ → ℝ} (hu : ∀ (r : ℝ), u r = r * Polynomial.eval r C * Real.exp (-(1 / n) * r))
  (hu' : ∀ (r : ℝ), HasDerivAt u (u' r) r)
  (heq : ∀ (r : ℝ), 0 < r → HasDerivAt u' ((Λ / r ^ 2 - 2 / r + 1 / n ^ 2) * u r) r)
  (h1 : ∫ (r : ℝ) in Set.Ioi 0, u r ^ 2 = 1) :
  ∫ (r : ℝ) in Set.Ioi 0, u r ^ 2 / r = 1 / n ^ 2 ∧
    ∫ (r : ℝ) in Set.Ioi 0, r * u r ^ 2 = (3 * n ^ 2 - Λ) / 2
```

Hypotheses:

- `hn : 0 < n`
- `hu : ∀ (r : ℝ), u r = r * Polynomial.eval r C * Real.exp (-(1 / n) * r)`
- `hu' : ∀ (r : ℝ), HasDerivAt u (u' r) r`
- `heq : ∀ (r : ℝ), 0 < r → HasDerivAt u' ((Λ / r ^ 2 - 2 / r + 1 / n ^ 2) * u r) r`
- `h1 : ∫ (r : ℝ) in Set.Ioi 0, u r ^ 2 = 1`

## F. States without nodes

### `PhyslibQuantumMechanics.HydrogenRadial.nodeless_shell_max`

**Largest shell of a nodeless state.** `(rⁿ e^{-r/n})²` is largest at `r = n²`.

```lean
theorem PhyslibQuantumMechanics.HydrogenRadial.nodeless_shell_max {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
  (hr : 0 ≤ r) : (r ^ n * Real.exp (-(r / ↑n))) ^ 2 ≤ ((↑n ^ 2) ^ n * Real.exp (-(↑n ^ 2 / ↑n))) ^ 2
```

Hypotheses:

- `hn : 1 ≤ n`
- `hr : 0 ≤ r`

### `PhyslibQuantumMechanics.HydrogenRadial.nodeless_mean`

**Mean radius of a nodeless state**, `(2n+1)n/2`, as the ratio of `∫ r u²` to `∫ u²`.

```lean
theorem PhyslibQuantumMechanics.HydrogenRadial.nodeless_mean {n : ℕ} (hn : 1 ≤ n) :
  (∫ (r : ℝ) in Set.Ioi 0, r ^ (2 * n + 1) * Real.exp (-(2 / ↑n) * r)) /
      ∫ (r : ℝ) in Set.Ioi 0, r ^ (2 * n) * Real.exp (-(2 / ↑n) * r) =
    (2 * ↑n + 1) * ↑n / 2
```

Hypotheses:

- `hn : 1 ≤ n`

## G. The dipole between 1s and 2p

### `PhyslibQuantumMechanics.HydrogenRadial.dipole_one_two`

**The matrix element of `z` between 1s and 2p**: the radial integral
`∫ r³ R₁₀ R₂₁ dr` with `R₁₀ = 2e^{-r}`, `R₂₁ = r e^{-r/2}/√24`, times the angular factor `1/√3`, is
`4! (2/3)⁵/√18`.

```lean
theorem PhyslibQuantumMechanics.HydrogenRadial.dipole_one_two :
  1 / √3 * ∫ (r : ℝ) in Set.Ioi 0, r ^ 3 * (2 * Real.exp (-r)) * (r * Real.exp (-r / 2) / √24) =
    24 * (2 / 3) ^ 5 / √18
```

### `PhyslibQuantumMechanics.HydrogenRadial.dipole_value`

Its value lies between `0.744` and `0.746`.

```lean
theorem PhyslibQuantumMechanics.HydrogenRadial.dipole_value :
  0.744 < 24 * (2 / 3) ^ 5 / √18 ∧ 24 * (2 / 3) ^ 5 / √18 < 0.746
```

### `PhyslibQuantumMechanics.HydrogenRadial.dipole_beat`

**The beat between 1s and 2p.** With equal weights and relative phase `θ`, the cross term of the
mean of `z` is `2 · ½ · z₁₂ cos θ`, so `⟨z⟩` swings with amplitude `z₁₂`.

```lean
theorem PhyslibQuantumMechanics.HydrogenRadial.dipole_beat (z θ : ℝ) :
  (1 / √2) ^ 2 * 0 + (1 / √2) ^ 2 * 0 + 2 * (1 / √2 * (1 / √2)) * z * Real.cos θ = z * Real.cos θ
```
