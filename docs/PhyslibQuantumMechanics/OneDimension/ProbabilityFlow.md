# Flow of probability, and Ehrenfest's theorem for wave functions

Module `PhyslibQuantumMechanics.OneDimension.ProbabilityFlow`, source [`PhyslibQuantumMechanics/OneDimension/ProbabilityFlow.lean`](../../../PhyslibQuantumMechanics/OneDimension/ProbabilityFlow.lean).

## Overview

`Ψ(x,t)` solves `iħ ∂Ψ/∂t = -(ħ²/2m) ∂²Ψ/∂x² + V Ψ` with a real potential `V(x)`. The density is
`ρ = |Ψ|²` and the current is `j = (ħ/m) Im(Ψ* ∂Ψ/∂x)`.

## Key results

* `current_real`, `current_planeWave` : a real wave carries no current, and `A e^{ikx}` carries
  `|A|² ħk/m`.
* `continuity` : `∂ρ/∂t = -∂j/∂x`.
* `hasDerivAt_bin`, `bin_const_of_walls` : the probability in `[a, b]` changes by `j(a) - j(b)`, and
  is constant between walls.
* `hasDerivAt_moment` : `d/dt ∫ f ρ = ∫ f' j` on the whole line.
* `total_probability_const` : the norm is constant for decaying waves.
* `ehrenfest_position`, `ehrenfest_momentum` : `m d⟨x⟩/dt = ⟨p⟩` and `d⟨p⟩/dt = -⟨V'⟩`.
* `hasDerivAt_spread_sq` : `d(Δx)²/dt = 2 ∫ (x - ⟨x⟩) j`, and `re_inner_deviation` identifies the
  right side with `(2/m) Re⟨(x-⟨x⟩)Ψ, (p-⟨p⟩)Ψ⟩`.
* `spring_motion`, `uniform_force_motion` : the solutions of the two equations of motion.
* `separation`, `separated_time` : a product `ψ(x) f(t)` solves the equation only with one constant
  `E`, and then `f(t) = f(0) e^{-iEt/ħ}`.

## Hypotheses

The derivatives of `Ψ` are given functions with `HasDerivAt` statements. On the whole line the
decay of the wave enters through integrability: `Moment` lists what is needed for one weight `f`.
For `⟨p⟩` the rate of change of `∂Ψ/∂x` is a hypothesis as well (it is the `x` derivative of the
equation).

### `PhyslibQuantumMechanics.Flow.rate`

`-(i/ħ) (-(ħ²/2m) y₂ + v y)`, the rate of change of the wave.

```lean
def PhyslibQuantumMechanics.Flow.rate (ħ m v : ℝ) (y y₂ : ℂ) : ℂ
```

Definition:

```lean
noncomputable def rate (ħ m v : ℝ) (y y₂ : ℂ) : ℂ :=
  -(I / ħ) * (-((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * y₂ + v * y)
```

### `PhyslibQuantumMechanics.Flow.IsWave`

The wave equation: `Ψ₁`, `Ψ₂` are the first two `x` derivatives of `Ψ`, and the `t` derivative
is `-(i/ħ) (-(ħ²/2m) Ψ₂ + V Ψ)`.

```lean
structure PhyslibQuantumMechanics.Flow.IsWave (ħ m : ℝ) (V : ℝ → ℝ) (Ψ Ψ₁ Ψ₂ : ℝ → ℝ → ℂ) : Prop
```

Definition:

```lean
structure IsWave (ħ m : ℝ) (V : ℝ → ℝ) (Ψ Ψ₁ Ψ₂ : ℝ → ℝ → ℂ) : Prop where
  /-- first derivative in `x` -/
  dx : ∀ x t, HasDerivAt (fun y => Ψ y t) (Ψ₁ x t) x
  /-- second derivative in `x` -/
  dxx : ∀ x t, HasDerivAt (fun y => Ψ₁ y t) (Ψ₂ x t) x
  /-- the Schrödinger equation -/
  dt : ∀ x t, HasDerivAt (fun s => Ψ x s) (rate ħ m (V x) (Ψ x t) (Ψ₂ x t)) t
```

### `PhyslibQuantumMechanics.Flow.ihbar_mul_rate`

The rate is the Schrödinger equation: `iħ · rate = -(ħ²/2m) y₂ + v y`.

```lean
theorem PhyslibQuantumMechanics.Flow.ihbar_mul_rate {ħ m : ℝ} (hħ : ħ ≠ 0) (v : ℝ) (y y₂ : ℂ) :
  Complex.I * ↑ħ * PhyslibQuantumMechanics.Flow.rate ħ m v y y₂ = -↑(ħ ^ 2 / (2 * m)) * y₂ + ↑v * y
```

Hypotheses:

- `hħ : ħ ≠ 0`

### `PhyslibQuantumMechanics.Flow.density`

The density `|Ψ|²`.

```lean
def PhyslibQuantumMechanics.Flow.density (Ψ : ℝ → ℝ → ℂ) (x t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def density (Ψ : ℝ → ℝ → ℂ) (x t : ℝ) : ℝ := normSq (Ψ x t)
```

### `PhyslibQuantumMechanics.Flow.current`

The current `(ħ/m) Im(Ψ* Ψ₁)`.

```lean
def PhyslibQuantumMechanics.Flow.current (ħ m : ℝ) (Ψ Ψ₁ : ℝ → ℝ → ℂ) (x t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def current (ħ m : ℝ) (Ψ Ψ₁ : ℝ → ℝ → ℂ) (x t : ℝ) : ℝ :=
  ħ / m * (conj (Ψ x t) * Ψ₁ x t).im
```

### `PhyslibQuantumMechanics.Flow.divergence`

The divergence of the current, `(ħ/m) Im(Ψ* Ψ₂)`.

```lean
def PhyslibQuantumMechanics.Flow.divergence (ħ m : ℝ) (Ψ Ψ₂ : ℝ → ℝ → ℂ) (x t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def divergence (ħ m : ℝ) (Ψ Ψ₂ : ℝ → ℝ → ℂ) (x t : ℝ) : ℝ :=
  ħ / m * (conj (Ψ x t) * Ψ₂ x t).im
```

## A. Current and continuity

### `PhyslibQuantumMechanics.Flow.current_real`

**A real wave carries no current.**

```lean
theorem PhyslibQuantumMechanics.Flow.current_real {u u' : ℝ → ℝ} (ħ m x : ℝ) :
  ħ / m * ((starRingEnd ℂ) ↑(u x) * ↑(u' x)).im = 0
```

### `PhyslibQuantumMechanics.Flow.current_planeWave`

The plane wave `A e^{ikx}` carries the current `|A|² ħk/m`.

```lean
theorem PhyslibQuantumMechanics.Flow.current_planeWave (ħ m k x : ℝ) (A : ℂ) :
  ħ / m *
      ((starRingEnd ℂ) (A * Complex.exp (↑(k * x) * Complex.I)) *
          (Complex.I * ↑k * (A * Complex.exp (↑(k * x) * Complex.I)))).im =
    Complex.normSq A * (ħ * k / m)
```

### `PhyslibQuantumMechanics.Flow.hasDerivAt_re`

```lean
theorem PhyslibQuantumMechanics.Flow.hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
  HasDerivAt (fun x => (f x).re) f'.re x
```

Hypotheses:

- `h : HasDerivAt f f' x`

### `PhyslibQuantumMechanics.Flow.hasDerivAt_im`

```lean
theorem PhyslibQuantumMechanics.Flow.hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
  HasDerivAt (fun x => (f x).im) f'.im x
```

Hypotheses:

- `h : HasDerivAt f f' x`

### `PhyslibQuantumMechanics.Flow.hasDerivAt_im_conj_mul`

`Im(f* g)` has derivative `Im(f'* g + f* g')`.

```lean
theorem PhyslibQuantumMechanics.Flow.hasDerivAt_im_conj_mul {f g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ}
  (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
  HasDerivAt (fun x => ((starRingEnd ℂ) (f x) * g x).im)
    ((starRingEnd ℂ) f' * g x + (starRingEnd ℂ) (f x) * g').im x
```

Hypotheses:

- `hf : HasDerivAt f f' x`
- `hg : HasDerivAt g g' x`

### `PhyslibQuantumMechanics.Flow.hasDerivAt_re_conj_mul`

`Re(f* g)` has derivative `Re(f'* g + f* g')`.

```lean
theorem PhyslibQuantumMechanics.Flow.hasDerivAt_re_conj_mul {f g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ}
  (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
  HasDerivAt (fun x => ((starRingEnd ℂ) (f x) * g x).re)
    ((starRingEnd ℂ) f' * g x + (starRingEnd ℂ) (f x) * g').re x
```

Hypotheses:

- `hf : HasDerivAt f f' x`
- `hg : HasDerivAt g g' x`

### `PhyslibQuantumMechanics.Flow.hasDerivAt_density`

The density changes at the rate `-∂j/∂x`.

```lean
theorem PhyslibQuantumMechanics.Flow.hasDerivAt_density {ħ m : ℝ} {V : ℝ → ℝ} {Ψ Ψ₁ Ψ₂ : ℝ → ℝ → ℂ}
  (hħ : ħ ≠ 0) (h : PhyslibQuantumMechanics.Flow.IsWave ħ m V Ψ Ψ₁ Ψ₂) (x t : ℝ) :
  HasDerivAt (fun s => PhyslibQuantumMechanics.Flow.density Ψ x s)
    (-PhyslibQuantumMechanics.Flow.divergence ħ m Ψ Ψ₂ x t) t
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `h : PhyslibQuantumMechanics.Flow.IsWave ħ m V Ψ Ψ₁ Ψ₂`

### `PhyslibQuantumMechanics.Flow.hasDerivAt_current`

The current has the `x` derivative `(ħ/m) Im(Ψ* Ψ₂)`.

```lean
theorem PhyslibQuantumMechanics.Flow.hasDerivAt_current {ħ m : ℝ} {V : ℝ → ℝ} {Ψ Ψ₁ Ψ₂ : ℝ → ℝ → ℂ}
  (h : PhyslibQuantumMechanics.Flow.IsWave ħ m V Ψ Ψ₁ Ψ₂) (x t : ℝ) :
  HasDerivAt (fun y => PhyslibQuantumMechanics.Flow.current ħ m Ψ Ψ₁ y t)
    (PhyslibQuantumMechanics.Flow.divergence ħ m Ψ Ψ₂ x t) x
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Flow.IsWave ħ m V Ψ Ψ₁ Ψ₂`

### `PhyslibQuantumMechanics.Flow.continuity`

**Continuity equation**, `∂ρ/∂t = -∂j/∂x`.

```lean
theorem PhyslibQuantumMechanics.Flow.continuity {ħ m : ℝ} {V : ℝ → ℝ} {Ψ Ψ₁ Ψ₂ : ℝ → ℝ → ℂ} (hħ : ħ ≠ 0)
  (h : PhyslibQuantumMechanics.Flow.IsWave ħ m V Ψ Ψ₁ Ψ₂) (x t : ℝ) :
  deriv (fun s => PhyslibQuantumMechanics.Flow.density Ψ x s) t =
    -deriv (fun y => PhyslibQuantumMechanics.Flow.current ħ m Ψ Ψ₁ y t) x
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `h : PhyslibQuantumMechanics.Flow.IsWave ħ m V Ψ Ψ₁ Ψ₂`

## B. Probability in a bin

### `PhyslibQuantumMechanics.Flow.hasDerivAt_bin`

**Probability in a bin.** For a wave that is smooth in `x` and `t` together,
`d/dt ∫ₐᵇ |Ψ|² = j(a) - j(b)`.

```lean
theorem PhyslibQuantumMechanics.Flow.hasDerivAt_bin {ħ m : ℝ} {V : ℝ → ℝ} {Ψ Ψ₁ Ψ₂ : ℝ → ℝ → ℂ} (hħ : ħ ≠ 0)
  (h : PhyslibQuantumMechanics.Flow.IsWave ħ m V Ψ Ψ₁ Ψ₂) (hc : Continuous fun p => Ψ p.1 p.2)
  (hc₂ : Continuous fun p => Ψ₂ p.1 p.2) (a b t : ℝ) :
  HasDerivAt (fun s => ∫ (x : ℝ) in a..b, PhyslibQuantumMechanics.Flow.density Ψ x s)
    (PhyslibQuantumMechanics.Flow.current ħ m Ψ Ψ₁ a t -
      PhyslibQuantumMechanics.Flow.current ħ m Ψ Ψ₁ b t)
    t
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `h : PhyslibQuantumMechanics.Flow.IsWave ħ m V Ψ Ψ₁ Ψ₂`
- `hc : Continuous fun p => Ψ p.1 p.2`
- `hc₂ : Continuous fun p => Ψ₂ p.1 p.2`

### `PhyslibQuantumMechanics.Flow.bin_const_of_walls`

**Between walls the total probability is constant.**

```lean
theorem PhyslibQuantumMechanics.Flow.bin_const_of_walls {ħ m : ℝ} {V : ℝ → ℝ} {Ψ Ψ₁ Ψ₂ : ℝ → ℝ → ℂ}
  (hħ : ħ ≠ 0) (h : PhyslibQuantumMechanics.Flow.IsWave ħ m V Ψ Ψ₁ Ψ₂)
  (hc : Continuous fun p => Ψ p.1 p.2) (hc₂ : Continuous fun p => Ψ₂ p.1 p.2) {a b : ℝ}
  (ha : ∀ (t : ℝ), Ψ a t = 0) (hb : ∀ (t : ℝ), Ψ b t = 0) (t : ℝ) :
  ∫ (x : ℝ) in a..b, PhyslibQuantumMechanics.Flow.density Ψ x t =
    ∫ (x : ℝ) in a..b, PhyslibQuantumMechanics.Flow.density Ψ x 0
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `h : PhyslibQuantumMechanics.Flow.IsWave ħ m V Ψ Ψ₁ Ψ₂`
- `hc : Continuous fun p => Ψ p.1 p.2`
- `hc₂ : Continuous fun p => Ψ₂ p.1 p.2`
- `ha : ∀ (t : ℝ), Ψ a t = 0`
- `hb : ∀ (t : ℝ), Ψ b t = 0`

## C. Averages on the whole line

### `PhyslibQuantumMechanics.Flow.Moment`

What is needed at time `t` to follow the average `∫ f |Ψ|²` of a weight `f` with derivative
`f'`: the averages exist, and the rate of change is dominated near `t` by one integrable
function.

```lean
structure PhyslibQuantumMechanics.Flow.Moment (ħ m : ℝ) (Ψ Ψ₁ Ψ₂ : ℝ → ℝ → ℂ) (f f' : ℝ → ℝ) (t : ℝ) : Prop
```

Definition:

```lean
structure Moment (ħ m : ℝ) (Ψ Ψ₁ Ψ₂ : ℝ → ℝ → ℂ) (f f' : ℝ → ℝ) (t : ℝ) : Prop where
  /-- the average exists -/
  average : Integrable fun x => f x * density Ψ x t
  /-- measurability for nearby times -/
  meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x => f x * density Ψ x s) volume
  /-- domination for nearby times -/
  dominated : ∃ g : ℝ → ℝ, Integrable g ∧
    ∃ s ∈ 𝓝 t, ∀ x, ∀ τ ∈ s, ‖f x * divergence ħ m Ψ Ψ₂ x τ‖ ≤ g x
  /-- measurability of the rate -/
  meas' : AEStronglyMeasurable (fun x => f x * divergence ħ m Ψ Ψ₂ x t) volume
  /-- the average of the flow exists -/
  flow : Integrable fun x => f' x * current ħ m Ψ Ψ₁ x t
  /-- the edge term dies out -/
  edge : Integrable fun x => f x * current ħ m Ψ Ψ₁ x t
```

### `PhyslibQuantumMechanics.Flow.hasDerivAt_moment`

**Averages follow the current.** `d/dt ∫ f |Ψ|² = ∫ f' j`.

```lean
theorem PhyslibQuantumMechanics.Flow.hasDerivAt_moment {ħ m : ℝ} {V : ℝ → ℝ} {Ψ Ψ₁ Ψ₂ : ℝ → ℝ → ℂ}
  (hħ : ħ ≠ 0) (h : PhyslibQuantumMechanics.Flow.IsWave ħ m V Ψ Ψ₁ Ψ₂) {f f' : ℝ → ℝ}
  (df : ∀ (x : ℝ), HasDerivAt f (f' x) x) {t : ℝ}
  (hM : PhyslibQuantumMechanics.Flow.Moment ħ m Ψ Ψ₁ Ψ₂ f f' t) :
  HasDerivAt (fun s => ∫ (x : ℝ), f x * PhyslibQuantumMechanics.Flow.density Ψ x s)
    (∫ (x : ℝ), f' x * PhyslibQuantumMechanics.Flow.current ħ m Ψ Ψ₁ x t) t
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `h : PhyslibQuantumMechanics.Flow.IsWave ħ m V Ψ Ψ₁ Ψ₂`
- `df : ∀ (x : ℝ), HasDerivAt f (f' x) x`
- `hM : PhyslibQuantumMechanics.Flow.Moment ħ m Ψ Ψ₁ Ψ₂ f f' t`

### `PhyslibQuantumMechanics.Flow.total_probability_const`

**Total probability is constant** for a wave that decays as `Moment` asks with `f = 1`.

```lean
theorem PhyslibQuantumMechanics.Flow.total_probability_const {ħ m : ℝ} {V : ℝ → ℝ} {Ψ Ψ₁ Ψ₂ : ℝ → ℝ → ℂ}
  (hħ : ħ ≠ 0) (h : PhyslibQuantumMechanics.Flow.IsWave ħ m V Ψ Ψ₁ Ψ₂)
  (hM : ∀ (t : ℝ), PhyslibQuantumMechanics.Flow.Moment ħ m Ψ Ψ₁ Ψ₂ (fun x => 1) (fun x => 0) t)
  (t : ℝ) :
  ∫ (x : ℝ), PhyslibQuantumMechanics.Flow.density Ψ x t =
    ∫ (x : ℝ), PhyslibQuantumMechanics.Flow.density Ψ x 0
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `h : PhyslibQuantumMechanics.Flow.IsWave ħ m V Ψ Ψ₁ Ψ₂`
- `hM : ∀ (t : ℝ), PhyslibQuantumMechanics.Flow.Moment ħ m Ψ Ψ₁ Ψ₂ (fun x => 1) (fun x => 0) t`

## D. Ehrenfest's theorem

### `PhyslibQuantumMechanics.Flow.meanX`

The mean position `∫ x |Ψ|²`.

```lean
def PhyslibQuantumMechanics.Flow.meanX (Ψ : ℝ → ℝ → ℂ) (t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def meanX (Ψ : ℝ → ℝ → ℂ) (t : ℝ) : ℝ := ∫ x, x * density Ψ x t
```

### `PhyslibQuantumMechanics.Flow.meanP`

The mean momentum `∫ ħ Im(Ψ* Ψ₁)`; see `integral_momentum_eq`.

```lean
def PhyslibQuantumMechanics.Flow.meanP (ħ : ℝ) (Ψ Ψ₁ : ℝ → ℝ → ℂ) (t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def meanP (ħ : ℝ) (Ψ Ψ₁ : ℝ → ℝ → ℂ) (t : ℝ) : ℝ :=
  ∫ x, ħ * (conj (Ψ x t) * Ψ₁ x t).im
```

### `PhyslibQuantumMechanics.Flow.m_mul_current`

```lean
theorem PhyslibQuantumMechanics.Flow.m_mul_current {ħ m : ℝ} {Ψ Ψ₁ : ℝ → ℝ → ℂ} (hm : m ≠ 0) (x t : ℝ) :
  m * PhyslibQuantumMechanics.Flow.current ħ m Ψ Ψ₁ x t = ħ * ((starRingEnd ℂ) (Ψ x t) * Ψ₁ x t).im
```

Hypotheses:

- `hm : m ≠ 0`

### `PhyslibQuantumMechanics.Flow.integral_momentum_eq`

`⟨p⟩ = ∫ Ψ* (-iħ ∂Ψ/∂x)` is real for a decaying wave and equals `meanP`.

```lean
theorem PhyslibQuantumMechanics.Flow.integral_momentum_eq {ħ m : ℝ} {V : ℝ → ℝ} {Ψ Ψ₁ Ψ₂ : ℝ → ℝ → ℂ}
  (h : PhyslibQuantumMechanics.Flow.IsWave ħ m V Ψ Ψ₁ Ψ₂) (t : ℝ)
  (h1 : MeasureTheory.Integrable (fun x => (starRingEnd ℂ) (Ψ x t) * Ψ₁ x t) MeasureTheory.volume)
  (h2 :
    MeasureTheory.Integrable (fun x => PhyslibQuantumMechanics.Flow.density Ψ x t)
      MeasureTheory.volume) :
  ∫ (x : ℝ), (starRingEnd ℂ) (Ψ x t) * (-(Complex.I * ↑ħ) * Ψ₁ x t) =
    ↑(PhyslibQuantumMechanics.Flow.meanP ħ Ψ Ψ₁ t)
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Flow.IsWave ħ m V Ψ Ψ₁ Ψ₂`
- `h1 : MeasureTheory.Integrable (fun x => (starRingEnd ℂ) (Ψ x t) * Ψ₁ x t) MeasureTheory.volume`
- `h2 : MeasureTheory.Integrable (fun x => PhyslibQuantumMechanics.Flow.density Ψ x t) MeasureTheory.volume`

### `PhyslibQuantumMechanics.Flow.ehrenfest_position`

**Ehrenfest, position.** `m d⟨x⟩/dt = ⟨p⟩`.

```lean
theorem PhyslibQuantumMechanics.Flow.ehrenfest_position {ħ m : ℝ} {V : ℝ → ℝ} {Ψ Ψ₁ Ψ₂ : ℝ → ℝ → ℂ}
  (hħ : ħ ≠ 0) (hm : m ≠ 0) (h : PhyslibQuantumMechanics.Flow.IsWave ħ m V Ψ Ψ₁ Ψ₂) {t : ℝ}
  (hM : PhyslibQuantumMechanics.Flow.Moment ħ m Ψ Ψ₁ Ψ₂ (fun x => x) (fun x => 1) t) :
  HasDerivAt (PhyslibQuantumMechanics.Flow.meanX Ψ)
    (PhyslibQuantumMechanics.Flow.meanP ħ Ψ Ψ₁ t / m) t
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hm : m ≠ 0`
- `h : PhyslibQuantumMechanics.Flow.IsWave ħ m V Ψ Ψ₁ Ψ₂`
- `hM : PhyslibQuantumMechanics.Flow.Moment ħ m Ψ Ψ₁ Ψ₂ (fun x => x) (fun x => 1) t`

### `PhyslibQuantumMechanics.Flow.momentumFlow`

The momentum flow `(ħ²/2m) (Re(Ψ* Ψ₂) - |Ψ₁|²)`.

```lean
def PhyslibQuantumMechanics.Flow.momentumFlow (ħ m : ℝ) (Ψ Ψ₁ Ψ₂ : ℝ → ℝ → ℂ) (x t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def momentumFlow (ħ m : ℝ) (Ψ Ψ₁ Ψ₂ : ℝ → ℝ → ℂ) (x t : ℝ) : ℝ :=
  ħ ^ 2 / (2 * m) * ((conj (Ψ x t) * Ψ₂ x t).re - normSq (Ψ₁ x t))
```

### `PhyslibQuantumMechanics.Flow.momentumFlow'`

The derivative `(ħ²/2m) Re(Ψ* Ψ₃ - Ψ₂* Ψ₁)` of the momentum flow.

```lean
def PhyslibQuantumMechanics.Flow.momentumFlow' (ħ m : ℝ) (Ψ Ψ₁ Ψ₂ Ψ₃ : ℝ → ℝ → ℂ) (x t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def momentumFlow' (ħ m : ℝ) (Ψ Ψ₁ Ψ₂ Ψ₃ : ℝ → ℝ → ℂ) (x t : ℝ) : ℝ :=
  ħ ^ 2 / (2 * m) * ((conj (Ψ x t) * Ψ₃ x t).re - (conj (Ψ₂ x t) * Ψ₁ x t).re)
```

### `PhyslibQuantumMechanics.Flow.hasDerivAt_momentumFlow`

```lean
theorem PhyslibQuantumMechanics.Flow.hasDerivAt_momentumFlow {ħ m : ℝ} {V : ℝ → ℝ} {Ψ Ψ₁ Ψ₂ Ψ₃ : ℝ → ℝ → ℂ}
  (h : PhyslibQuantumMechanics.Flow.IsWave ħ m V Ψ Ψ₁ Ψ₂)
  (d₃ : ∀ (x t : ℝ), HasDerivAt (fun y => Ψ₂ y t) (Ψ₃ x t) x) (x t : ℝ) :
  HasDerivAt (fun y => PhyslibQuantumMechanics.Flow.momentumFlow ħ m Ψ Ψ₁ Ψ₂ y t)
    (PhyslibQuantumMechanics.Flow.momentumFlow' ħ m Ψ Ψ₁ Ψ₂ Ψ₃ x t) x
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Flow.IsWave ħ m V Ψ Ψ₁ Ψ₂`
- `d₃ : ∀ (x t : ℝ), HasDerivAt (fun y => Ψ₂ y t) (Ψ₃ x t) x`

### `PhyslibQuantumMechanics.Flow.hasDerivAt_momentum_density`

**The momentum density** changes at the rate `-V' |Ψ|²` plus the derivative of the momentum
flow.

```lean
theorem PhyslibQuantumMechanics.Flow.hasDerivAt_momentum_density {ħ m : ℝ} {V V' : ℝ → ℝ}
  {Ψ Ψ₁ Ψ₂ Ψ₃ : ℝ → ℝ → ℂ} (hħ : ħ ≠ 0) (h : PhyslibQuantumMechanics.Flow.IsWave ħ m V Ψ Ψ₁ Ψ₂)
  (dt₁ :
    ∀ (x t : ℝ),
      HasDerivAt (fun s => Ψ₁ x s)
        (PhyslibQuantumMechanics.Flow.rate ħ m (V x) (Ψ₁ x t) (Ψ₃ x t) -
          Complex.I / ↑ħ * (↑(V' x) * Ψ x t))
        t)
  (x t : ℝ) :
  HasDerivAt (fun s => ħ * ((starRingEnd ℂ) (Ψ x s) * Ψ₁ x s).im)
    (-(V' x * PhyslibQuantumMechanics.Flow.density Ψ x t) +
      PhyslibQuantumMechanics.Flow.momentumFlow' ħ m Ψ Ψ₁ Ψ₂ Ψ₃ x t)
    t
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `h : PhyslibQuantumMechanics.Flow.IsWave ħ m V Ψ Ψ₁ Ψ₂`
- `dt₁ : ∀ (x t : ℝ), HasDerivAt (fun s => Ψ₁ x s) (PhyslibQuantumMechanics.Flow.rate ħ m (V x) (Ψ₁ x t) (Ψ₃ x t) - Complex.I / ↑ħ * (↑(V' x) * Ψ x t)) t`

### `PhyslibQuantumMechanics.Flow.ehrenfest_momentum`

**Ehrenfest, momentum.** `d⟨p⟩/dt = -⟨V'⟩`. The wave has a third `x` derivative `Ψ₃`, its slope
obeys the `x` derivative of the equation, the momentum flow dies out at both ends, and the rate is
dominated near `t`.

```lean
theorem PhyslibQuantumMechanics.Flow.ehrenfest_momentum {ħ m : ℝ} {V V' : ℝ → ℝ} {Ψ Ψ₁ Ψ₂ Ψ₃ : ℝ → ℝ → ℂ}
  (hħ : ħ ≠ 0) (h : PhyslibQuantumMechanics.Flow.IsWave ħ m V Ψ Ψ₁ Ψ₂)
  (d₃ : ∀ (x t : ℝ), HasDerivAt (fun y => Ψ₂ y t) (Ψ₃ x t) x)
  (dt₁ :
    ∀ (x t : ℝ),
      HasDerivAt (fun s => Ψ₁ x s)
        (PhyslibQuantumMechanics.Flow.rate ħ m (V x) (Ψ₁ x t) (Ψ₃ x t) -
          Complex.I / ↑ħ * (↑(V' x) * Ψ x t))
        t)
  {t : ℝ}
  (hp :
    MeasureTheory.Integrable (fun x => ħ * ((starRingEnd ℂ) (Ψ x t) * Ψ₁ x t).im)
      MeasureTheory.volume)
  (hmeas :
    ∀ᶠ (s : ℝ) in nhds t,
      MeasureTheory.AEStronglyMeasurable (fun x => ħ * ((starRingEnd ℂ) (Ψ x s) * Ψ₁ x s).im)
        MeasureTheory.volume)
  (hf :
    MeasureTheory.Integrable (fun x => V' x * PhyslibQuantumMechanics.Flow.density Ψ x t)
      MeasureTheory.volume)
  (hS :
    MeasureTheory.Integrable (fun x => PhyslibQuantumMechanics.Flow.momentumFlow ħ m Ψ Ψ₁ Ψ₂ x t)
      MeasureTheory.volume)
  (hS' :
    MeasureTheory.Integrable
      (fun x => PhyslibQuantumMechanics.Flow.momentumFlow' ħ m Ψ Ψ₁ Ψ₂ Ψ₃ x t) MeasureTheory.volume)
  (hdom :
    ∃ g,
      MeasureTheory.Integrable g MeasureTheory.volume ∧
        ∃ s ∈ nhds t,
          ∀ (x τ : ℝ),
            τ ∈ s →
              ‖-(V' x * PhyslibQuantumMechanics.Flow.density Ψ x τ) +
                    PhyslibQuantumMechanics.Flow.momentumFlow' ħ m Ψ Ψ₁ Ψ₂ Ψ₃ x τ‖ ≤
                g x) :
  HasDerivAt (PhyslibQuantumMechanics.Flow.meanP ħ Ψ Ψ₁)
    (-∫ (x : ℝ), V' x * PhyslibQuantumMechanics.Flow.density Ψ x t) t
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `h : PhyslibQuantumMechanics.Flow.IsWave ħ m V Ψ Ψ₁ Ψ₂`
- `d₃ : ∀ (x t : ℝ), HasDerivAt (fun y => Ψ₂ y t) (Ψ₃ x t) x`
- `dt₁ : ∀ (x t : ℝ), HasDerivAt (fun s => Ψ₁ x s) (PhyslibQuantumMechanics.Flow.rate ħ m (V x) (Ψ₁ x t) (Ψ₃ x t) - Complex.I / ↑ħ * (↑(V' x) * Ψ x t)) t`
- `hp : MeasureTheory.Integrable (fun x => ħ * ((starRingEnd ℂ) (Ψ x t) * Ψ₁ x t).im) MeasureTheory.volume`
- `hmeas : ∀ᶠ (s : ℝ) in nhds t, MeasureTheory.AEStronglyMeasurable (fun x => ħ * ((starRingEnd ℂ) (Ψ x s) * Ψ₁ x s).im) MeasureTheory.volume`
- `hf : MeasureTheory.Integrable (fun x => V' x * PhyslibQuantumMechanics.Flow.density Ψ x t) MeasureTheory.volume`
- `hS : MeasureTheory.Integrable (fun x => PhyslibQuantumMechanics.Flow.momentumFlow ħ m Ψ Ψ₁ Ψ₂ x t) MeasureTheory.volume`
- `hS' : MeasureTheory.Integrable (fun x => PhyslibQuantumMechanics.Flow.momentumFlow' ħ m Ψ Ψ₁ Ψ₂ Ψ₃ x t) MeasureTheory.volume`
- `hdom : ∃ g, MeasureTheory.Integrable g MeasureTheory.volume ∧ ∃ s ∈ nhds t, ∀ (x τ : ℝ), τ ∈ s → ‖-(V' x * PhyslibQuantumMechanics.Flow.density Ψ x τ) + PhyslibQuantumMechanics.Flow.momentumFlow' ħ m Ψ Ψ₁ Ψ₂ Ψ₃ x τ‖ ≤ g x`

## E. The width of a wave

### `PhyslibQuantumMechanics.Flow.hasDerivAt_spread_sq`

**Rate of change of the width.** With `X = ⟨x⟩`, `d(⟨x²⟩ - ⟨x⟩²)/dt = 2 ∫ (x - X) j`. For a real
wave this is zero, since `j = 0`.

```lean
theorem PhyslibQuantumMechanics.Flow.hasDerivAt_spread_sq {ħ m : ℝ} {V : ℝ → ℝ} {Ψ Ψ₁ Ψ₂ : ℝ → ℝ → ℂ}
  (hħ : ħ ≠ 0) (h : PhyslibQuantumMechanics.Flow.IsWave ħ m V Ψ Ψ₁ Ψ₂) {t : ℝ}
  (hM : PhyslibQuantumMechanics.Flow.Moment ħ m Ψ Ψ₁ Ψ₂ (fun x => x) (fun x => 1) t)
  (hM2 : PhyslibQuantumMechanics.Flow.Moment ħ m Ψ Ψ₁ Ψ₂ (fun x => x ^ 2) (fun x => 2 * x) t) :
  HasDerivAt
    (fun s =>
      (∫ (x : ℝ), x ^ 2 * PhyslibQuantumMechanics.Flow.density Ψ x s) -
        PhyslibQuantumMechanics.Flow.meanX Ψ s ^ 2)
    (2 *
      ∫ (x : ℝ),
        (x - PhyslibQuantumMechanics.Flow.meanX Ψ t) *
          PhyslibQuantumMechanics.Flow.current ħ m Ψ Ψ₁ x t)
    t
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `h : PhyslibQuantumMechanics.Flow.IsWave ħ m V Ψ Ψ₁ Ψ₂`
- `hM : PhyslibQuantumMechanics.Flow.Moment ħ m Ψ Ψ₁ Ψ₂ (fun x => x) (fun x => 1) t`
- `hM2 : PhyslibQuantumMechanics.Flow.Moment ħ m Ψ Ψ₁ Ψ₂ (fun x => x ^ 2) (fun x => 2 * x) t`

### `PhyslibQuantumMechanics.Flow.re_inner_deviation`

**The overlap of the two deviations.** `Re⟨(x-X)Ψ, (p-P)Ψ⟩ = m ∫ (x - X) j` when `X = ⟨x⟩` and
`Ψ` is normalised. With `hasDerivAt_spread_sq` it is `(m/2) d(Δx)²/dt`.

```lean
theorem PhyslibQuantumMechanics.Flow.re_inner_deviation {ħ m : ℝ} {Ψ Ψ₁ : ℝ → ℝ → ℂ} (hm : m ≠ 0) (P : ℝ)
  {t : ℝ} (hn : ∫ (x : ℝ), PhyslibQuantumMechanics.Flow.density Ψ x t = 1)
  (hρ :
    MeasureTheory.Integrable (fun x => PhyslibQuantumMechanics.Flow.density Ψ x t)
      MeasureTheory.volume)
  (hx :
    MeasureTheory.Integrable (fun x => x * PhyslibQuantumMechanics.Flow.density Ψ x t)
      MeasureTheory.volume)
  (hj :
    MeasureTheory.Integrable
      (fun x =>
        (x - PhyslibQuantumMechanics.Flow.meanX Ψ t) *
          PhyslibQuantumMechanics.Flow.current ħ m Ψ Ψ₁ x t)
      MeasureTheory.volume) :
  ∫ (x : ℝ),
      ((starRingEnd ℂ) (↑(x - PhyslibQuantumMechanics.Flow.meanX Ψ t) * Ψ x t) *
          (-(Complex.I * ↑ħ) * Ψ₁ x t - ↑P * Ψ x t)).re =
    m *
      ∫ (x : ℝ),
        (x - PhyslibQuantumMechanics.Flow.meanX Ψ t) *
          PhyslibQuantumMechanics.Flow.current ħ m Ψ Ψ₁ x t
```

Hypotheses:

- `hm : m ≠ 0`
- `hn : ∫ (x : ℝ), PhyslibQuantumMechanics.Flow.density Ψ x t = 1`
- `hρ : MeasureTheory.Integrable (fun x => PhyslibQuantumMechanics.Flow.density Ψ x t) MeasureTheory.volume`
- `hx : MeasureTheory.Integrable (fun x => x * PhyslibQuantumMechanics.Flow.density Ψ x t) MeasureTheory.volume`
- `hj : MeasureTheory.Integrable (fun x => (x - PhyslibQuantumMechanics.Flow.meanX Ψ t) * PhyslibQuantumMechanics.Flow.current ħ m Ψ Ψ₁ x t) MeasureTheory.volume`

## F. Two equations of motion

### `PhyslibQuantumMechanics.Flow.spring_motion`

**A spring.** If `X' = P/m` and `P' = -mω² X`, the centre moves as the classical ball:
`X(t) = X(0) cos ωt + (P(0)/mω) sin ωt`. For `V = mω²x²/2` the mean force `-⟨V'⟩` is
`-mω²⟨x⟩`.

```lean
theorem PhyslibQuantumMechanics.Flow.spring_motion {m ω : ℝ} (hm : m ≠ 0) (hω : ω ≠ 0) {X P : ℝ → ℝ}
  (hX : ∀ (t : ℝ), HasDerivAt X (P t / m) t) (hP : ∀ (t : ℝ), HasDerivAt P (-(m * ω ^ 2 * X t)) t)
  (t : ℝ) : X t = X 0 * Real.cos (ω * t) + P 0 / (m * ω) * Real.sin (ω * t)
```

Hypotheses:

- `hm : m ≠ 0`
- `hω : ω ≠ 0`
- `hX : ∀ (t : ℝ), HasDerivAt X (P t / m) t`
- `hP : ∀ (t : ℝ), HasDerivAt P (-(m * ω ^ 2 * X t)) t`

### `PhyslibQuantumMechanics.Flow.uniform_force_motion`

**A uniform force.** If `X' = P/m` and `P' = F`, then `P(t) = P(0) + Ft` and
`X(t) = X(0) + P(0)t/m + Ft²/2m`, whatever the shape of the wave.

```lean
theorem PhyslibQuantumMechanics.Flow.uniform_force_motion {m : ℝ} (hm : m ≠ 0) {F : ℝ} {X P : ℝ → ℝ}
  (hX : ∀ (t : ℝ), HasDerivAt X (P t / m) t) (hP : ∀ (t : ℝ), HasDerivAt P F t) (t : ℝ) :
  P t = P 0 + F * t ∧ X t = X 0 + P 0 * t / m + F * t ^ 2 / (2 * m)
```

Hypotheses:

- `hm : m ≠ 0`
- `hX : ∀ (t : ℝ), HasDerivAt X (P t / m) t`
- `hP : ∀ (t : ℝ), HasDerivAt P F t`

### `PhyslibQuantumMechanics.Flow.mean_uniform_force`

**A uniform force on every shape.** For `V' = -F` and a normalised wave, the mean force is `F`,
so the hypotheses of `uniform_force_motion` follow from the two Ehrenfest theorems.

```lean
theorem PhyslibQuantumMechanics.Flow.mean_uniform_force {Ψ : ℝ → ℝ → ℂ} (F : ℝ) {t : ℝ}
  (hn : ∫ (x : ℝ), PhyslibQuantumMechanics.Flow.density Ψ x t = 1) :
  -∫ (x : ℝ), -F * PhyslibQuantumMechanics.Flow.density Ψ x t = F
```

Hypotheses:

- `hn : ∫ (x : ℝ), PhyslibQuantumMechanics.Flow.density Ψ x t = 1`

## G. Separation of variables

### `PhyslibQuantumMechanics.Flow.separation`

**One constant.** Let `h` be the function `Hψ`. If `iħ ψ(x) f'(t) = h(x) f(t)` for all `x`, `t`
and the product is not identically zero, there is one number `E` with `iħ f' = E f` and
`h = E ψ`.

```lean
theorem PhyslibQuantumMechanics.Flow.separation {ħ : ℝ} {ψ h f f' : ℝ → ℂ}
  (hs : ∀ (x t : ℝ), Complex.I * ↑ħ * (ψ x * f' t) = h x * f t) {x₀ t₀ : ℝ} (hx : ψ x₀ ≠ 0)
  (ht : f t₀ ≠ 0) : ∃ E, (∀ (t : ℝ), Complex.I * ↑ħ * f' t = E * f t) ∧ ∀ (x : ℝ), h x = E * ψ x
```

Hypotheses:

- `hs : ∀ (x t : ℝ), Complex.I * ↑ħ * (ψ x * f' t) = h x * f t`
- `hx : ψ x₀ ≠ 0`
- `ht : f t₀ ≠ 0`

### `PhyslibQuantumMechanics.Flow.separated_time`

The factor in time is `f(t) = f(0) e^{-iEt/ħ}`.

```lean
theorem PhyslibQuantumMechanics.Flow.separated_time {ħ : ℝ} (hħ : ħ ≠ 0) {E : ℂ} {f f' : ℝ → ℂ}
  (df : ∀ (t : ℝ), HasDerivAt f (f' t) t) (h : ∀ (t : ℝ), Complex.I * ↑ħ * f' t = E * f t) (t : ℝ) :
  f t = f 0 * Complex.exp (-(Complex.I * E / ↑ħ) * ↑t)
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `df : ∀ (t : ℝ), HasDerivAt f (f' t) t`
- `h : ∀ (t : ℝ), Complex.I * ↑ħ * f' t = E * f t`
