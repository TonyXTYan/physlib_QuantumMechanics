# The effective range of two relativistic particles that meet at a point

Module `PhyslibQuantumMechanics.QuantumFields.RelativisticRange`, source [`PhyslibQuantumMechanics/QuantumFields/RelativisticRange.lean`](../../../PhyslibQuantumMechanics/QuantumFields/RelativisticRange.lean).

## Overview

Two equal particles of mass `m` collide at a point and can do so again before they part. At a low
momentum `k` only two numbers of the collision matter: the scattering length `a` and the effective
range `r`, in `k cot δ = -1/a + r k²/2`. A point has no size, and for Newtonian particles the range
is zero. This file works out what relativity adds.

Relativistic particles get a range of about one Compton wavelength `1/m`, whatever the strength of
the contact. Repeated collisions of the pair give three quarters of it. The two exchanges, in which
new particles are made for a moment, give the rest.

## Key results

* `tendsto_principalValue` : the sum over the momenta in between, compared with its value at rest.
  The pole at `p = k` is cut out on both sides and the gap closes.
* `repeated_range` : `r = 4/(π m) - 1/(a m²)` from repeated collisions, with an error bound.
* `exchange_bounds` : the two exchanges, averaged over the directions.
* `oneLoop_range` : **`r = 16/(3π m) - 1/(a m²)` at one loop**, with an error bound.

## Hypotheses

Units have `ħ = c = 1`. The mass is positive and the scattering length isn't zero. The amplitude is
that of a `φ⁴` contact between equal particles without spin. The rules of perturbation theory that
give its three terms are taken from the textbooks, not proved here: `repeated` and `oneLoop` are
definitions. What is proved is the value of their integrals and the size of what is left out at low
momentum. The term `1/(a m²)` comes from the energy in the normalisation of the amplitude. The value
`16/(3π)` was found by [Jia, hep-th/0401171](https://arxiv.org/abs/hep-th/0401171).

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.shell`

The energy of a particle of mass `m` and momentum `p`, with `c = 1`.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.shell (m p : ℝ) : ℝ
```

Definition:

```lean
def shell (m p : ℝ) : ℝ := √(p ^ 2 + m ^ 2)
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.shell_pos`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.shell_pos {m : ℝ} (hm : 0 < m) (p : ℝ) :
  0 < PhyslibQuantumMechanics.QuantumFields.Relativistic.shell m p
```

Hypotheses:

- `hm : 0 < m`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.shell_sq`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.shell_sq (m p : ℝ) :
  PhyslibQuantumMechanics.QuantumFields.Relativistic.shell m p ^ 2 = p ^ 2 + m ^ 2
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.hasDerivAt_shell`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.hasDerivAt_shell {m : ℝ} (hm : 0 < m) (p : ℝ) :
  HasDerivAt (PhyslibQuantumMechanics.QuantumFields.Relativistic.shell m)
    (p / PhyslibQuantumMechanics.QuantumFields.Relativistic.shell m p) p
```

Hypotheses:

- `hm : 0 < m`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.continuous_shell`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.continuous_shell (m : ℝ) :
  Continuous (PhyslibQuantumMechanics.QuantumFields.Relativistic.shell m)
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.tendsto_shell_div`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.tendsto_shell_div (m : ℝ) :
  Filter.Tendsto (fun p => PhyslibQuantumMechanics.QuantumFields.Relativistic.shell m p / p)
    Filter.atTop (nhds 1)
```

### Above threshold

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.above`

An antiderivative of `1/(E_p (p² - k²))`.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.above (m k p : ℝ) : ℝ
```

Definition:

```lean
def above (m k p : ℝ) : ℝ :=
  (2 * k * shell m k)⁻¹ *
    log ((shell m k * p - k * shell m p) / (shell m k * p + k * shell m p))
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.num_mul_den`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.num_mul_den (m k p : ℝ) :
  (PhyslibQuantumMechanics.QuantumFields.Relativistic.shell m k * p -
        k * PhyslibQuantumMechanics.QuantumFields.Relativistic.shell m p) *
      (PhyslibQuantumMechanics.QuantumFields.Relativistic.shell m k * p +
        k * PhyslibQuantumMechanics.QuantumFields.Relativistic.shell m p) =
    m ^ 2 * (p ^ 2 - k ^ 2)
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.hasDerivAt_above`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.hasDerivAt_above {m k p : ℝ} (hm : 0 < m)
  (hk : 0 < k) (hp : 0 ≤ p) (hpk : p ≠ k) :
  HasDerivAt (PhyslibQuantumMechanics.QuantumFields.Relativistic.above m k)
    (1 / (PhyslibQuantumMechanics.QuantumFields.Relativistic.shell m p * (p ^ 2 - k ^ 2))) p
```

Hypotheses:

- `hm : 0 < m`
- `hk : 0 < k`
- `hp : 0 ≤ p`
- `hpk : p ≠ k`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.above_zero`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.above_zero {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
  PhyslibQuantumMechanics.QuantumFields.Relativistic.above m k 0 = 0
```

Hypotheses:

- `hm : 0 < m`
- `hk : 0 < k`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.arsinh_eq_log`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.arsinh_eq_log {m : ℝ} (hm : 0 < m) (k : ℝ) :
  Real.arsinh (k / m) =
    Real.log ((PhyslibQuantumMechanics.QuantumFields.Relativistic.shell m k + k) / m)
```

Hypotheses:

- `hm : 0 < m`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.tendsto_above`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.tendsto_above {m k : ℝ} (hm : 0 < m)
  (hk : 0 < k) :
  Filter.Tendsto (PhyslibQuantumMechanics.QuantumFields.Relativistic.above m k) Filter.atTop
    (nhds
      (-(Real.arsinh (k / m) / (k * PhyslibQuantumMechanics.QuantumFields.Relativistic.shell m k))))
```

Hypotheses:

- `hm : 0 < m`
- `hk : 0 < k`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.tendsto_gap`

The jump across the pole goes away as the gap around it closes.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.tendsto_gap {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
  Filter.Tendsto
    (fun ε =>
      PhyslibQuantumMechanics.QuantumFields.Relativistic.above m k (k - ε) -
        PhyslibQuantumMechanics.QuantumFields.Relativistic.above m k (k + ε))
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
```

Hypotheses:

- `hm : 0 < m`
- `hk : 0 < k`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.tendsto_principalValue`

**The sum over the momenta in between, compared with its value at rest.** Both sides of the pole
at `p = k` are cut off at the same distance `ε`, which then goes to `0`.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.tendsto_principalValue {m k : ℝ} (hm : 0 < m)
  (hk : 0 < k) :
  Filter.Tendsto
    (fun ε =>
      (∫ (p : ℝ) in 0..k - ε,
          1 / (PhyslibQuantumMechanics.QuantumFields.Relativistic.shell m p * (p ^ 2 - k ^ 2))) +
        ∫ (p : ℝ) in Set.Ioi (k + ε),
          1 / (PhyslibQuantumMechanics.QuantumFields.Relativistic.shell m p * (p ^ 2 - k ^ 2)))
    (nhdsWithin 0 (Set.Ioi 0))
    (nhds
      (-(Real.arsinh (k / m) / (k * PhyslibQuantumMechanics.QuantumFields.Relativistic.shell m k))))
```

Hypotheses:

- `hm : 0 < m`
- `hk : 0 < k`

### Size of the corrections for slow particles

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.sqrt_one_add_le`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.sqrt_one_add_le (x : ℝ) :
  √(1 + x ^ 2) ≤ 1 + x ^ 2 / 2
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.le_sqrt_one_add`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.le_sqrt_one_add (x : ℝ) :
  1 + x ^ 2 / 2 - x ^ 4 / 8 ≤ √(1 + x ^ 2)
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.arsinh_le_self`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.arsinh_le_self {x : ℝ} (hx : 0 ≤ x) :
  Real.arsinh x ≤ x
```

Hypotheses:

- `hx : 0 ≤ x`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.le_arsinh`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.le_arsinh {x : ℝ} (hx : 0 ≤ x) :
  x - x ^ 3 / 6 ≤ Real.arsinh x
```

Hypotheses:

- `hx : 0 ≤ x`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.shell_eq`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.shell_eq {m : ℝ} (hm : 0 < m) (k : ℝ) :
  PhyslibQuantumMechanics.QuantumFields.Relativistic.shell m k = m * √(1 + (k / m) ^ 2)
```

Hypotheses:

- `hm : 0 < m`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.repeated`

`k cot δ` for the repeated collisions of one pair, with the scattering length `a`. The second
term is the sum over the momenta in between, compared with its value at rest.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.repeated (m a k : ℝ) : ℝ
```

Definition:

```lean
def repeated (m a k : ℝ) : ℝ := -(shell m k / (m * a)) + 2 / π * (k * arsinh (k / m))
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.repeated_eq`

The second term of `repeated` is the limit in `tendsto_principalValue`, with the factors that
the relativistic normalisation and the conservation of probability give it.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.repeated_eq {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
  (a : ℝ) :
  PhyslibQuantumMechanics.QuantumFields.Relativistic.repeated m a k =
    PhyslibQuantumMechanics.QuantumFields.Relativistic.shell m k *
      (-(1 / (m * a)) -
        2 / Real.pi *
          (k ^ 2 *
            -(Real.arsinh (k / m) /
                (k * PhyslibQuantumMechanics.QuantumFields.Relativistic.shell m k))))
```

Hypotheses:

- `hm : 0 < m`
- `hk : 0 < k`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.repeated_range`

**The effective range from repeated collisions** is `4/(π m) - 1/(a m²)`.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.repeated_range {m k a : ℝ} (hm : 0 < m)
  (ha : a ≠ 0) (hk : 0 ≤ k) :
  |PhyslibQuantumMechanics.QuantumFields.Relativistic.repeated m a k -
        (-(1 / a) + (4 / (Real.pi * m) - 1 / (a * m ^ 2)) / 2 * k ^ 2)| ≤
    (1 / (3 * Real.pi) + 1 / (8 * (|a| * m))) * (k ^ 4 / m ^ 3)
```

Hypotheses:

- `hm : 0 < m`
- `ha : a ≠ 0`
- `hk : 0 ≤ k`

### The two exchanges

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.exchangeLog`

The weight of one exchange, at the momentum transfer `τ = -t/m²`.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.exchangeLog (τ : ℝ) : ℝ
```

Definition:

```lean
def exchangeLog (τ : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, log (1 + x * (1 - x) * τ)
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.log_le_and_ge`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.log_le_and_ge {y : ℝ} (hy : 0 ≤ y) :
  Real.log (1 + y) ≤ y ∧ y - y ^ 2 / 2 ≤ Real.log (1 + y)
```

Hypotheses:

- `hy : 0 ≤ y`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.exchangeLog_bounds`

For a small momentum transfer one exchange has the weight `τ/6`.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.exchangeLog_bounds {τ : ℝ} (hτ : 0 ≤ τ) :
  PhyslibQuantumMechanics.QuantumFields.Relativistic.exchangeLog τ ≤ τ / 6 ∧
    τ / 6 - τ ^ 2 / 60 ≤ PhyslibQuantumMechanics.QuantumFields.Relativistic.exchangeLog τ
```

Hypotheses:

- `hτ : 0 ≤ τ`

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.continuousOn_exchangeLog`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.continuousOn_exchangeLog :
  ContinuousOn PhyslibQuantumMechanics.QuantumFields.Relativistic.exchangeLog (Set.Ici 0)
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.exchange`

The two exchanges averaged over the directions of the particles that come out.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.exchange (m k : ℝ) : ℝ
```

Definition:

```lean
def exchange (m k : ℝ) : ℝ := ∫ z in (-1 : ℝ)..1, exchangeLog (2 * (k / m) ^ 2 * (1 - z))
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.exchange_bounds`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.exchange_bounds (m k : ℝ) :
  PhyslibQuantumMechanics.QuantumFields.Relativistic.exchange m k ≤ 2 / 3 * (k / m) ^ 2 ∧
    2 / 3 * (k / m) ^ 2 - 8 / 45 * (k / m) ^ 4 ≤
      PhyslibQuantumMechanics.QuantumFields.Relativistic.exchange m k
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.exchange_nonneg`

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.exchange_nonneg (m k : ℝ) :
  0 ≤ PhyslibQuantumMechanics.QuantumFields.Relativistic.exchange m k
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.oneLoop`

`k cot δ` with the exchanges, to the order of one loop.

```lean
def PhyslibQuantumMechanics.QuantumFields.Relativistic.oneLoop (m a k : ℝ) : ℝ
```

Definition:

```lean
def oneLoop (m a k : ℝ) : ℝ := repeated m a k + shell m k / π * exchange m k
```

### `PhyslibQuantumMechanics.QuantumFields.Relativistic.oneLoop_range`

**The effective range at one loop** is `16/(3π m) - 1/(a m²)`.

```lean
theorem PhyslibQuantumMechanics.QuantumFields.Relativistic.oneLoop_range {m k a : ℝ} (hm : 0 < m)
  (ha : a ≠ 0) (hk : 0 ≤ k) :
  |PhyslibQuantumMechanics.QuantumFields.Relativistic.oneLoop m a k -
        (-(1 / a) + (16 / (3 * Real.pi * m) - 1 / (a * m ^ 2)) / 2 * k ^ 2)| ≤
    (2 / (3 * Real.pi) + 1 / (8 * (|a| * m))) * (k ^ 4 / m ^ 3)
```

Hypotheses:

- `hm : 0 < m`
- `ha : a ≠ 0`
- `hk : 0 ≤ k`
