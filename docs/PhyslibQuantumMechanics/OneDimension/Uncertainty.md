# Uncertainty relations for wave functions on the line

Module `PhyslibQuantumMechanics.OneDimension.Uncertainty`, source [`PhyslibQuantumMechanics/OneDimension/Uncertainty.lean`](../../../PhyslibQuantumMechanics/OneDimension/Uncertainty.lean).

## Overview

For a wave `f` and a real function `F`, the spreads of `F(x)` and of `p = -iħ d/dx` obey
`ΔF Δp ≥ (ħ/2) |⟨F'⟩|`. The proof is the classical one: the integral of
`|λ (F-a) f + (f' - iqf)|²` is never negative, so its discriminant in `λ` is not positive.

## Key results

* `sq_integral_deriv_le` : `(∫ F' |f|²)² ≤ 4 ∫ (F-a)² |f|² ∫ |f' - iqf|²` for all real `a`, `q`.
* `position_momentum` : **`Δx Δp ≥ ħ/2`** for a normalised wave.
* `kinetic_ge` : the kinetic energy is at least `ħ²/(8m (Δx)²)`.
* `x_sq_momentum` : `Δ(x²) Δp ≥ ħ |⟨x⟩|`.
* `ring_wave` : on a periodic ring of length `D` a wave `e^{ikx}/√D` with `kD = 2πn` for integral `n` has `Δp = 0` and `Δx = D/√12`, so
  the relation for the line does not hold there.

## Hypotheses

`f` has derivative `f'` everywhere, and `F² |f|²`, `F |f|²`, `|f|²`, `|f'|²`, `f* f'`,
`F f* f'` and `F' |f|²` are integrable. The boundary terms at `±∞` then vanish by themselves.

### `PhyslibQuantumMechanics.Uncertainty.Nice`

Integrability of everything that enters the relation for `F` and `f`.

```lean
structure PhyslibQuantumMechanics.Uncertainty.Nice (F F' : ℝ → ℝ) (f f' : ℝ → ℂ) : Prop
```

Definition:

```lean
structure Nice (F F' : ℝ → ℝ) (f f' : ℝ → ℂ) : Prop where
  /-- `|f|²` -/
  norm : Integrable fun x => normSq (f x)
  /-- `|f'|²` -/
  slope : Integrable fun x => normSq (f' x)
  /-- `f* f'` -/
  mixed : Integrable fun x => conj (f x) * f' x
  /-- `F |f|²` -/
  first : Integrable fun x => F x * normSq (f x)
  /-- `F² |f|²` -/
  second : Integrable fun x => F x ^ 2 * normSq (f x)
  /-- `F f* f'` -/
  cross : Integrable fun x => (F x : ℂ) * (conj (f x) * f' x)
  /-- `F' |f|²` -/
  rate : Integrable fun x => F' x * normSq (f x)
```

### `PhyslibQuantumMechanics.Uncertainty.hasDerivAt_normSq`

```lean
theorem PhyslibQuantumMechanics.Uncertainty.hasDerivAt_normSq {f f' : ℝ → ℂ}
  (df : ∀ (x : ℝ), HasDerivAt f (f' x) x) (x : ℝ) :
  HasDerivAt (fun x => Complex.normSq (f x)) (2 * ((starRingEnd ℂ) (f x) * f' x).re) x
```

Hypotheses:

- `df : ∀ (x : ℝ), HasDerivAt f (f' x) x`

### `PhyslibQuantumMechanics.Uncertainty.integral_cross`

Integration by parts: `2 ∫ (F-a) Re(f* f') = -∫ F' |f|²`.

```lean
theorem PhyslibQuantumMechanics.Uncertainty.integral_cross {f f' : ℝ → ℂ} {F F' : ℝ → ℝ}
  (df : ∀ (x : ℝ), HasDerivAt f (f' x) x) (dF : ∀ (x : ℝ), HasDerivAt F (F' x) x)
  (h : PhyslibQuantumMechanics.Uncertainty.Nice F F' f f') (a : ℝ) :
  2 * ∫ (x : ℝ), (F x - a) * ((starRingEnd ℂ) (f x) * f' x).re =
    -∫ (x : ℝ), F' x * Complex.normSq (f x)
```

Hypotheses:

- `df : ∀ (x : ℝ), HasDerivAt f (f' x) x`
- `dF : ∀ (x : ℝ), HasDerivAt F (F' x) x`
- `h : PhyslibQuantumMechanics.Uncertainty.Nice F F' f f'`

### `PhyslibQuantumMechanics.Uncertainty.integrable_slope_sub`

The spread of the momentum, `∫ |f' - iqf|²`, exists.

```lean
theorem PhyslibQuantumMechanics.Uncertainty.integrable_slope_sub {f f' : ℝ → ℂ} {F F' : ℝ → ℝ}
  (h : PhyslibQuantumMechanics.Uncertainty.Nice F F' f f') (q : ℝ) :
  MeasureTheory.Integrable (fun x => Complex.normSq (f' x - Complex.I * ↑q * f x))
    MeasureTheory.volume
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Uncertainty.Nice F F' f f'`

### `PhyslibQuantumMechanics.Uncertainty.integrable_combination`

```lean
theorem PhyslibQuantumMechanics.Uncertainty.integrable_combination {f f' : ℝ → ℂ} {F F' : ℝ → ℝ}
  (h : PhyslibQuantumMechanics.Uncertainty.Nice F F' f f') (a q l : ℝ) :
  MeasureTheory.Integrable
    (fun x => Complex.normSq (↑l * ↑(F x - a) * f x + (f' x - Complex.I * ↑q * f x)))
    MeasureTheory.volume
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Uncertainty.Nice F F' f f'`

### `PhyslibQuantumMechanics.Uncertainty.integral_combination`

The integral behind the relation:
`∫ |l(F-a) f + (f' - iqf)|² = l² ∫ (F-a)²|f|² - l ∫ F'|f|² + ∫ |f' - iqf|²`.

```lean
theorem PhyslibQuantumMechanics.Uncertainty.integral_combination {f f' : ℝ → ℂ} {F F' : ℝ → ℝ}
  (df : ∀ (x : ℝ), HasDerivAt f (f' x) x) (dF : ∀ (x : ℝ), HasDerivAt F (F' x) x)
  (h : PhyslibQuantumMechanics.Uncertainty.Nice F F' f f') (a q l : ℝ) :
  ∫ (x : ℝ), Complex.normSq (↑l * ↑(F x - a) * f x + (f' x - Complex.I * ↑q * f x)) =
    (∫ (x : ℝ), (F x - a) ^ 2 * Complex.normSq (f x)) * (l * l) +
        (-∫ (x : ℝ), F' x * Complex.normSq (f x)) * l +
      ∫ (x : ℝ), Complex.normSq (f' x - Complex.I * ↑q * f x)
```

Hypotheses:

- `df : ∀ (x : ℝ), HasDerivAt f (f' x) x`
- `dF : ∀ (x : ℝ), HasDerivAt F (F' x) x`
- `h : PhyslibQuantumMechanics.Uncertainty.Nice F F' f f'`

### `PhyslibQuantumMechanics.Uncertainty.sq_integral_deriv_le`

**The general relation.** `(∫ F' |f|²)² ≤ 4 ∫ (F-a)² |f|² · ∫ |f' - iqf|²`.

```lean
theorem PhyslibQuantumMechanics.Uncertainty.sq_integral_deriv_le {f f' : ℝ → ℂ} {F F' : ℝ → ℝ}
  (df : ∀ (x : ℝ), HasDerivAt f (f' x) x) (dF : ∀ (x : ℝ), HasDerivAt F (F' x) x)
  (h : PhyslibQuantumMechanics.Uncertainty.Nice F F' f f') (a q : ℝ) :
  (∫ (x : ℝ), F' x * Complex.normSq (f x)) ^ 2 ≤
    (4 * ∫ (x : ℝ), (F x - a) ^ 2 * Complex.normSq (f x)) *
      ∫ (x : ℝ), Complex.normSq (f' x - Complex.I * ↑q * f x)
```

Hypotheses:

- `df : ∀ (x : ℝ), HasDerivAt f (f' x) x`
- `dF : ∀ (x : ℝ), HasDerivAt F (F' x) x`
- `h : PhyslibQuantumMechanics.Uncertainty.Nice F F' f f'`

### `PhyslibQuantumMechanics.Uncertainty.spread_mul_spread_ge`

The same with square roots and `ħ`: `(ħ/2) |⟨F'⟩| ≤ ΔF Δp`.

```lean
theorem PhyslibQuantumMechanics.Uncertainty.spread_mul_spread_ge {f f' : ℝ → ℂ} {F F' : ℝ → ℝ}
  (df : ∀ (x : ℝ), HasDerivAt f (f' x) x) (dF : ∀ (x : ℝ), HasDerivAt F (F' x) x)
  (h : PhyslibQuantumMechanics.Uncertainty.Nice F F' f f') (a q : ℝ) {ħ : ℝ} (hħ : 0 ≤ ħ) :
  ħ / 2 * |∫ (x : ℝ), F' x * Complex.normSq (f x)| ≤
    √(∫ (x : ℝ), (F x - a) ^ 2 * Complex.normSq (f x)) *
      (ħ * √(∫ (x : ℝ), Complex.normSq (f' x - Complex.I * ↑q * f x)))
```

Hypotheses:

- `df : ∀ (x : ℝ), HasDerivAt f (f' x) x`
- `dF : ∀ (x : ℝ), HasDerivAt F (F' x) x`
- `h : PhyslibQuantumMechanics.Uncertainty.Nice F F' f f'`
- `hħ : 0 ≤ ħ`

### `PhyslibQuantumMechanics.Uncertainty.position_momentum`

**Heisenberg's relation.** `ħ/2 ≤ Δx Δp` for a normalised wave, with
`(Δx)² = ∫ (x-a)² |f|²` and `(Δp)² = ħ² ∫ |f' - iqf|²`. Take `a = ⟨x⟩` and `ħq = ⟨p⟩`; the relation
holds for every other choice too.

```lean
theorem PhyslibQuantumMechanics.Uncertainty.position_momentum {f f' : ℝ → ℂ}
  (df : ∀ (x : ℝ), HasDerivAt f (f' x) x)
  (h : PhyslibQuantumMechanics.Uncertainty.Nice (fun x => x) (fun x => 1) f f')
  (hn : ∫ (x : ℝ), Complex.normSq (f x) = 1) (a q : ℝ) {ħ : ℝ} (hħ : 0 ≤ ħ) :
  ħ / 2 ≤
    √(∫ (x : ℝ), (x - a) ^ 2 * Complex.normSq (f x)) *
      (ħ * √(∫ (x : ℝ), Complex.normSq (f' x - Complex.I * ↑q * f x)))
```

Hypotheses:

- `df : ∀ (x : ℝ), HasDerivAt f (f' x) x`
- `h : PhyslibQuantumMechanics.Uncertainty.Nice (fun x => x) (fun x => 1) f f'`
- `hn : ∫ (x : ℝ), Complex.normSq (f x) = 1`
- `hħ : 0 ≤ ħ`

### `PhyslibQuantumMechanics.Uncertainty.eq_gaussian_of_minimum`

**Only Gaussians reach the minimum.** Let a normalised wave with continuous slope have
`Δx Δp = ħ/2`, that is `4 ∫ (x-a)²|f|² ∫ |f' - iqf|² = 1`. Then with `l = 1/(2(Δx)²)`,
`f(x) = f(a) e^{-l(x-a)²/2 + iq(x-a)}`.

```lean
theorem PhyslibQuantumMechanics.Uncertainty.eq_gaussian_of_minimum {f f' : ℝ → ℂ}
  (df : ∀ (x : ℝ), HasDerivAt f (f' x) x) (cf : Continuous f')
  (h : PhyslibQuantumMechanics.Uncertainty.Nice (fun x => x) (fun x => 1) f f')
  (hn : ∫ (x : ℝ), Complex.normSq (f x) = 1) (a q : ℝ)
  (heq :
    (4 * ∫ (x : ℝ), (x - a) ^ 2 * Complex.normSq (f x)) *
        ∫ (x : ℝ), Complex.normSq (f' x - Complex.I * ↑q * f x) =
      1)
  (x : ℝ) :
  f x =
    f a *
      Complex.exp
        (↑(-(1 / (2 * ∫ (y : ℝ), (y - a) ^ 2 * Complex.normSq (f y)) * (x - a) ^ 2 / 2)) +
          Complex.I * ↑q * (↑x - ↑a))
```

Hypotheses:

- `df : ∀ (x : ℝ), HasDerivAt f (f' x) x`
- `cf : Continuous f'`
- `h : PhyslibQuantumMechanics.Uncertainty.Nice (fun x => x) (fun x => 1) f f'`
- `hn : ∫ (x : ℝ), Complex.normSq (f x) = 1`
- `heq : (4 * ∫ (x : ℝ), (x - a) ^ 2 * Complex.normSq (f x)) * ∫ (x : ℝ), Complex.normSq (f' x - Complex.I * ↑q * f x) = 1`

### `PhyslibQuantumMechanics.Uncertainty.kinetic_ge`

**Kinetic energy of a confined wave.** `ħ²/(8m (Δx)²) ≤ (ħ²/2m) ∫ |f'|²`.

```lean
theorem PhyslibQuantumMechanics.Uncertainty.kinetic_ge {f f' : ℝ → ℂ}
  (df : ∀ (x : ℝ), HasDerivAt f (f' x) x)
  (h : PhyslibQuantumMechanics.Uncertainty.Nice (fun x => x) (fun x => 1) f f')
  (hn : ∫ (x : ℝ), Complex.normSq (f x) = 1) (a ħ : ℝ) {m : ℝ} (hm : 0 < m)
  (hx : 0 < ∫ (x : ℝ), (x - a) ^ 2 * Complex.normSq (f x)) :
  ħ ^ 2 / (8 * m * ∫ (x : ℝ), (x - a) ^ 2 * Complex.normSq (f x)) ≤
    ħ ^ 2 / (2 * m) * ∫ (x : ℝ), Complex.normSq (f' x)
```

Hypotheses:

- `df : ∀ (x : ℝ), HasDerivAt f (f' x) x`
- `h : PhyslibQuantumMechanics.Uncertainty.Nice (fun x => x) (fun x => 1) f f'`
- `hn : ∫ (x : ℝ), Complex.normSq (f x) = 1`
- `hm : 0 < m`
- `hx : 0 < ∫ (x : ℝ), (x - a) ^ 2 * Complex.normSq (f x)`

### `PhyslibQuantumMechanics.Uncertainty.x_sq_momentum`

**`x²` and `p`**: `ħ |⟨x⟩| ≤ Δ(x²) Δp`. For a wave centred at `0` the bound is zero, although
`x²` and `p` do not commute.

```lean
theorem PhyslibQuantumMechanics.Uncertainty.x_sq_momentum {f f' : ℝ → ℂ}
  (df : ∀ (x : ℝ), HasDerivAt f (f' x) x)
  (h : PhyslibQuantumMechanics.Uncertainty.Nice (fun x => x ^ 2) (fun x => 2 * x) f f') (a q : ℝ)
  {ħ : ℝ} (hħ : 0 ≤ ħ) :
  ħ * |∫ (x : ℝ), x * Complex.normSq (f x)| ≤
    √(∫ (x : ℝ), (x ^ 2 - a) ^ 2 * Complex.normSq (f x)) *
      (ħ * √(∫ (x : ℝ), Complex.normSq (f' x - Complex.I * ↑q * f x)))
```

Hypotheses:

- `df : ∀ (x : ℝ), HasDerivAt f (f' x) x`
- `h : PhyslibQuantumMechanics.Uncertainty.Nice (fun x => x ^ 2) (fun x => 2 * x) f f'`
- `hħ : 0 ≤ ħ`

### `PhyslibQuantumMechanics.Uncertainty.ring_wave`

The interval identities hold for every real `k`. For a periodic momentum eigenstate on a ring
one also needs `kD = 2πn` with integer `n`. In particular `k = 0` gives sharp momentum and
position variance `D²/12`, so the line bound fails there.

```lean
theorem PhyslibQuantumMechanics.Uncertainty.ring_wave {D : ℝ} (hD : 0 < D) (k : ℝ) :
  (∀ (x : ℝ),
      Complex.normSq
          (Complex.I * ↑k * Complex.exp (↑(k * x) * Complex.I) -
            Complex.I * ↑k * Complex.exp (↑(k * x) * Complex.I)) =
        0) ∧
    ∫ (x : ℝ) in 0..D, x * Complex.normSq (↑(1 / √D) * Complex.exp (↑(k * x) * Complex.I)) = D / 2 ∧
      ∫ (x : ℝ) in 0..D,
            (x - D / 2) ^ 2 * Complex.normSq (↑(1 / √D) * Complex.exp (↑(k * x) * Complex.I)) =
          D ^ 2 / 12 ∧
        √(D ^ 2 / 12) = D / √12
```

Hypotheses:

- `hD : 0 < D`
