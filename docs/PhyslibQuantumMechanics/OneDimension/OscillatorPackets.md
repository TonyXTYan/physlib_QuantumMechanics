# Harmonic oscillator: no other levels, moving packets, sudden changes

Module `PhyslibQuantumMechanics.OneDimension.OscillatorPackets`, source [`PhyslibQuantumMechanics/OneDimension/OscillatorPackets.lean`](../../../PhyslibQuantumMechanics/OneDimension/OscillatorPackets.lean).

## Overview

The oscillator `Q`, its levels `ψₙ` and its length `ξ = √(ħ/mω)` are Physlib's.

## Key results

* `eq_zero_of_orthogonal` : a continuous square-integrable wave orthogonal to every level is zero.
  This uses Physlib's Fourier argument, with Fourier inversion for continuous functions in the last
  step, so no form of Plancherel's theorem is assumed.
* `integral_normSq_lower`, `energy_ge_half` : `∫ |af|² = ⟨H⟩/ħω - 1/2`, so `⟨H⟩ ≥ ħω/2`.
* `energies_are_levels`, `level_unique` : a wave with square-integrable slope that solves the
  stationary equation has `E = Eₙ` for some `n`, and is a multiple of `ψₙ`.
* `energies_with_wall` : an odd solution, the continuation of a wave behind a wall at `x = 0`, has
  `E = (2k + 3/2)ħω`.
* `lower_displaced`, `overlap_displaced` : the ground state moved by `d` is an eigenstate of `a` with
  `α = d/(√2 ξ)`, and its amplitudes are `e^{-α²/2} αⁿ/√n!`.
* `swinging_packet` : it solves the equation of motion as a packet of fixed width at `d cos ωt`.
* `poisson_mean`, `poisson_variance`, `mean_energy_displaced`, `energy_spread_displaced` : mean number `n̄ = α²`, energy
  `(n̄ + 1/2)ħω`, spread `√n̄ ħω`.
* `sudden_overlap` : ground states of widths `a` and `b`, moved by `d`, overlap with probability
  `(2ab/(a²+b²)) e^{-d²/(a²+b²)}`.
* `width_after_jump` : `⟨x²⟩` after a sudden change of frequency.
* `ncard_shell`, `ncard_plane` : `(N+1)(N+2)/2` states with `N` quanta in space, `N+1` in a plane.

## A. No other levels

### `PhyslibQuantumMechanics.Oscillator.eq_zero_of_orthogonal`

**Completeness for continuous waves.** A continuous square-integrable wave that is orthogonal to
every level is zero.

```lean
theorem PhyslibQuantumMechanics.Oscillator.eq_zero_of_orthogonal
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) {f : ℝ → ℂ} (cf : Continuous f)
  (hf : QuantumMechanics.OneDimension.HilbertSpace.MemHS f)
  (ho : ∀ (n : ℕ), ∫ (x : ℝ), Q.eigenfunction n x * f x = 0) : f = 0
```

Hypotheses:

- `cf : Continuous f`
- `hf : QuantumMechanics.OneDimension.HilbertSpace.MemHS f`
- `ho : ∀ (n : ℕ), ∫ (x : ℝ), Q.eigenfunction n x * f x = 0`

### `PhyslibQuantumMechanics.Oscillator.orthogonal_of_energy_ne`

`Eₙ ∫ ψₙ f = E ∫ ψₙ f` for a solution `f` with energy `E`: the levels and any other solution
with square-integrable `f` and `f'` are orthogonal unless the energies agree.

```lean
theorem PhyslibQuantumMechanics.Oscillator.orthogonal_of_energy_ne
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) {f f' f'' : ℝ → ℂ} {E : ℝ}
  (d1 : ∀ (x : ℝ), HasDerivAt f (f' x) x) (d2 : ∀ (x : ℝ), HasDerivAt f' (f'' x) x)
  (hf : QuantumMechanics.OneDimension.HilbertSpace.MemHS f)
  (hf' : QuantumMechanics.OneDimension.HilbertSpace.MemHS f')
  (he :
    ∀ (x : ℝ),
      -↑↑Constants.ℏ ^ 2 / (2 * ↑Q.m) * f'' x + 1 / 2 * ↑Q.m * ↑Q.ω ^ 2 * ↑x ^ 2 * f x = ↑E * f x)
  {n : ℕ} (hE : E ≠ Q.eigenValue n) : ∫ (x : ℝ), Q.eigenfunction n x * f x = 0
```

Hypotheses:

- `d1 : ∀ (x : ℝ), HasDerivAt f (f' x) x`
- `d2 : ∀ (x : ℝ), HasDerivAt f' (f'' x) x`
- `hf : QuantumMechanics.OneDimension.HilbertSpace.MemHS f`
- `hf' : QuantumMechanics.OneDimension.HilbertSpace.MemHS f'`
- `he : ∀ (x : ℝ), -↑↑Constants.ℏ ^ 2 / (2 * ↑Q.m) * f'' x + 1 / 2 * ↑Q.m * ↑Q.ω ^ 2 * ↑x ^ 2 * f x = ↑E * f x`
- `hE : E ≠ Q.eigenValue n`

### `PhyslibQuantumMechanics.Oscillator.energies_are_levels`

**No other energies.** A nonzero wave with square-integrable `f` and `f'` that solves
`-ħ²/(2m) f'' + mω²x²/2 f = E f` has `E = (n + 1/2)ħω` for some `n`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.energies_are_levels
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) {f f' f'' : ℝ → ℂ} {E : ℝ}
  (d1 : ∀ (x : ℝ), HasDerivAt f (f' x) x) (d2 : ∀ (x : ℝ), HasDerivAt f' (f'' x) x)
  (hf : QuantumMechanics.OneDimension.HilbertSpace.MemHS f)
  (hf' : QuantumMechanics.OneDimension.HilbertSpace.MemHS f') (h0 : f ≠ 0)
  (he :
    ∀ (x : ℝ),
      -↑↑Constants.ℏ ^ 2 / (2 * ↑Q.m) * f'' x + 1 / 2 * ↑Q.m * ↑Q.ω ^ 2 * ↑x ^ 2 * f x = ↑E * f x) :
  ∃ n, E = (↑n + 1 / 2) * ↑Constants.ℏ * Q.ω
```

Hypotheses:

- `d1 : ∀ (x : ℝ), HasDerivAt f (f' x) x`
- `d2 : ∀ (x : ℝ), HasDerivAt f' (f'' x) x`
- `hf : QuantumMechanics.OneDimension.HilbertSpace.MemHS f`
- `hf' : QuantumMechanics.OneDimension.HilbertSpace.MemHS f'`
- `h0 : f ≠ 0`
- `he : ∀ (x : ℝ), -↑↑Constants.ℏ ^ 2 / (2 * ↑Q.m) * f'' x + 1 / 2 * ↑Q.m * ↑Q.ω ^ 2 * ↑x ^ 2 * f x = ↑E * f x`

### `PhyslibQuantumMechanics.Oscillator.level_unique`

**Each level is single.** Such a wave with `E = Eₙ` is `c ψₙ`, `c = ∫ ψₙ f`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.level_unique
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) {f f' f'' : ℝ → ℂ}
  (d1 : ∀ (x : ℝ), HasDerivAt f (f' x) x) (d2 : ∀ (x : ℝ), HasDerivAt f' (f'' x) x)
  (hf : QuantumMechanics.OneDimension.HilbertSpace.MemHS f)
  (hf' : QuantumMechanics.OneDimension.HilbertSpace.MemHS f') {n : ℕ}
  (he :
    ∀ (x : ℝ),
      -↑↑Constants.ℏ ^ 2 / (2 * ↑Q.m) * f'' x + 1 / 2 * ↑Q.m * ↑Q.ω ^ 2 * ↑x ^ 2 * f x =
        ↑(Q.eigenValue n) * f x) :
  f = fun x => (∫ (y : ℝ), Q.eigenfunction n y * f y) * Q.eigenfunction n x
```

Hypotheses:

- `d1 : ∀ (x : ℝ), HasDerivAt f (f' x) x`
- `d2 : ∀ (x : ℝ), HasDerivAt f' (f'' x) x`
- `hf : QuantumMechanics.OneDimension.HilbertSpace.MemHS f`
- `hf' : QuantumMechanics.OneDimension.HilbertSpace.MemHS f'`
- `he : ∀ (x : ℝ), -↑↑Constants.ℏ ^ 2 / (2 * ↑Q.m) * f'' x + 1 / 2 * ↑Q.m * ↑Q.ω ^ 2 * ↑x ^ 2 * f x = ↑(Q.eigenValue n) * f x`

### `PhyslibQuantumMechanics.Oscillator.energies_with_wall`

**A spring with a wall at the centre.** A wave behind the wall vanishes at `x = 0` and continues
to an odd solution on the whole line. Odd solutions have `E = (2k + 3/2)ħω`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.energies_with_wall
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) {f f' f'' : ℝ → ℂ} {E : ℝ}
  (d1 : ∀ (x : ℝ), HasDerivAt f (f' x) x) (d2 : ∀ (x : ℝ), HasDerivAt f' (f'' x) x)
  (hf : QuantumMechanics.OneDimension.HilbertSpace.MemHS f)
  (hf' : QuantumMechanics.OneDimension.HilbertSpace.MemHS f') (h0 : f ≠ 0)
  (hodd : ∀ (x : ℝ), f (-x) = -f x)
  (he :
    ∀ (x : ℝ),
      -↑↑Constants.ℏ ^ 2 / (2 * ↑Q.m) * f'' x + 1 / 2 * ↑Q.m * ↑Q.ω ^ 2 * ↑x ^ 2 * f x = ↑E * f x) :
  ∃ k, E = (2 * ↑k + 3 / 2) * ↑Constants.ℏ * Q.ω
```

Hypotheses:

- `d1 : ∀ (x : ℝ), HasDerivAt f (f' x) x`
- `d2 : ∀ (x : ℝ), HasDerivAt f' (f'' x) x`
- `hf : QuantumMechanics.OneDimension.HilbertSpace.MemHS f`
- `hf' : QuantumMechanics.OneDimension.HilbertSpace.MemHS f'`
- `h0 : f ≠ 0`
- `hodd : ∀ (x : ℝ), f (-x) = -f x`
- `he : ∀ (x : ℝ), -↑↑Constants.ℏ ^ 2 / (2 * ↑Q.m) * f'' x + 1 / 2 * ↑Q.m * ↑Q.ω ^ 2 * ↑x ^ 2 * f x = ↑E * f x`

### `PhyslibQuantumMechanics.Oscillator.eigenfunction_odd_zero`

The odd levels do vanish at the wall.

```lean
theorem PhyslibQuantumMechanics.Oscillator.eigenfunction_odd_zero
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (k : ℕ) : Q.eigenfunction (2 * k + 1) 0 = 0
```

### `PhyslibQuantumMechanics.Oscillator.integral_normSq_lower`

**Energy and the lowering operator.** For a normalised wave,
`∫ |a f|² = ⟨H⟩/(ħω) - 1/2` with `⟨H⟩ = (ħ²/2m) ∫ |f'|² + (mω²/2) ∫ x²|f|²`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.integral_normSq_lower
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) {f f' : ℝ → ℂ}
  (df : ∀ (x : ℝ), HasDerivAt f (f' x) x)
  (h : PhyslibQuantumMechanics.Uncertainty.Nice (fun x => x) (fun x => 1) f f')
  (hn : ∫ (x : ℝ), Complex.normSq (f x) = 1) :
  ∫ (x : ℝ), Complex.normSq (PhyslibQuantumMechanics.Oscillator.lower Q f x) =
    ((↑Constants.ℏ ^ 2 / (2 * Q.m) * ∫ (x : ℝ), Complex.normSq (f' x)) +
          1 / 2 * Q.m * Q.ω ^ 2 * ∫ (x : ℝ), x ^ 2 * Complex.normSq (f x)) /
        (↑Constants.ℏ * Q.ω) -
      1 / 2
```

Hypotheses:

- `df : ∀ (x : ℝ), HasDerivAt f (f' x) x`
- `h : PhyslibQuantumMechanics.Uncertainty.Nice (fun x => x) (fun x => 1) f f'`
- `hn : ∫ (x : ℝ), Complex.normSq (f x) = 1`

### `PhyslibQuantumMechanics.Oscillator.energy_ge_half`

**The lowest mean energy.** `⟨H⟩ ≥ ħω/2` for every normalised wave.

```lean
theorem PhyslibQuantumMechanics.Oscillator.energy_ge_half
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) {f f' : ℝ → ℂ}
  (df : ∀ (x : ℝ), HasDerivAt f (f' x) x)
  (h : PhyslibQuantumMechanics.Uncertainty.Nice (fun x => x) (fun x => 1) f f')
  (hn : ∫ (x : ℝ), Complex.normSq (f x) = 1) :
  ↑Constants.ℏ * Q.ω / 2 ≤
    (↑Constants.ℏ ^ 2 / (2 * Q.m) * ∫ (x : ℝ), Complex.normSq (f' x)) +
      1 / 2 * Q.m * Q.ω ^ 2 * ∫ (x : ℝ), x ^ 2 * Complex.normSq (f x)
```

Hypotheses:

- `df : ∀ (x : ℝ), HasDerivAt f (f' x) x`
- `h : PhyslibQuantumMechanics.Uncertainty.Nice (fun x => x) (fun x => 1) f f'`
- `hn : ∫ (x : ℝ), Complex.normSq (f x) = 1`

## B. The displaced ground state

### `PhyslibQuantumMechanics.Oscillator.alpha`

`α = d/(√2 ξ)`.

```lean
def PhyslibQuantumMechanics.Oscillator.alpha (Q : QuantumMechanics.OneDimension.HarmonicOscillator)
  (d : ℝ) : ℝ
```

Definition:

```lean
noncomputable def alpha (d : ℝ) : ℝ := d / (√2 * Q.ξ)
```

### `PhyslibQuantumMechanics.Oscillator.displaced`

The ground state moved by `d`.

```lean
def PhyslibQuantumMechanics.Oscillator.displaced (Q : QuantumMechanics.OneDimension.HarmonicOscillator)
  (d x : ℝ) : ℂ
```

Definition:

```lean
noncomputable def displaced (d x : ℝ) : ℂ := Q.eigenfunction 0 (x - d)
```

### `PhyslibQuantumMechanics.Oscillator.hasDerivAt_displaced`

```lean
theorem PhyslibQuantumMechanics.Oscillator.hasDerivAt_displaced
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (d x : ℝ) :
  HasDerivAt (PhyslibQuantumMechanics.Oscillator.displaced Q d)
    (-↑((x - d) / Q.ξ ^ 2) * PhyslibQuantumMechanics.Oscillator.displaced Q d x) x
```

### `PhyslibQuantumMechanics.Oscillator.lower_displaced`

**The displaced ground state is an eigenstate of `a`**, with eigenvalue `α = d/(√2 ξ)`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.lower_displaced
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (d x : ℝ) :
  PhyslibQuantumMechanics.Oscillator.lower Q (PhyslibQuantumMechanics.Oscillator.displaced Q d) x =
    ↑(PhyslibQuantumMechanics.Oscillator.alpha Q d) *
      PhyslibQuantumMechanics.Oscillator.displaced Q d x
```

### `PhyslibQuantumMechanics.Oscillator.memHS_displaced`

```lean
theorem PhyslibQuantumMechanics.Oscillator.memHS_displaced
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (d : ℝ) :
  QuantumMechanics.OneDimension.HilbertSpace.MemHS
    (PhyslibQuantumMechanics.Oscillator.displaced Q d)
```

### `PhyslibQuantumMechanics.Oscillator.integral_raise_mul`

`∫ (b ψₙ) f = ∫ ψₙ (a f)` for the displaced ground state `f`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.integral_raise_mul
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (n : ℕ) (d : ℝ) :
  ∫ (x : ℝ),
      PhyslibQuantumMechanics.Oscillator.raise Q (Q.eigenfunction n) x *
        PhyslibQuantumMechanics.Oscillator.displaced Q d x =
    ∫ (x : ℝ),
      Q.eigenfunction n x *
        PhyslibQuantumMechanics.Oscillator.lower Q
          (PhyslibQuantumMechanics.Oscillator.displaced Q d) x
```

### `PhyslibQuantumMechanics.Oscillator.eigenfunction_zero_eq`

```lean
theorem PhyslibQuantumMechanics.Oscillator.eigenfunction_zero_eq
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (x : ℝ) :
  Q.eigenfunction 0 x = ↑(1 / √(√Real.pi * Q.ξ) * Real.exp (-(1 / (2 * Q.ξ ^ 2)) * x ^ 2))
```

### `PhyslibQuantumMechanics.Oscillator.integral_gaussian_mul`

`∫ e^{-x²/2a²} e^{-(x-d)²/2b²} dx = √(2π) ab/√(a²+b²) · e^{-d²/2(a²+b²)}`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.integral_gaussian_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
  (d : ℝ) :
  ∫ (x : ℝ), Real.exp (-(1 / (2 * a ^ 2)) * x ^ 2) * Real.exp (-(1 / (2 * b ^ 2)) * (x - d) ^ 2) =
    √(2 * Real.pi) * (a * b / √(a ^ 2 + b ^ 2)) * Real.exp (-(d ^ 2 / (2 * (a ^ 2 + b ^ 2))))
```

Hypotheses:

- `ha : 0 < a`
- `hb : 0 < b`

### `PhyslibQuantumMechanics.Oscillator.overlap_displaced_zero`

`⟨0|displaced⟩ = e^{-α²/2}`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.overlap_displaced_zero
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (d : ℝ) :
  ∫ (x : ℝ), Q.eigenfunction 0 x * PhyslibQuantumMechanics.Oscillator.displaced Q d x =
    ↑(Real.exp (-(PhyslibQuantumMechanics.Oscillator.alpha Q d ^ 2 / 2)))
```

### `PhyslibQuantumMechanics.Oscillator.overlap_displaced`

**Amplitudes of the displaced ground state**: `⟨n|displaced⟩ = e^{-α²/2} αⁿ/√n!`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.overlap_displaced
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (d : ℝ) (n : ℕ) :
  ∫ (x : ℝ), Q.eigenfunction n x * PhyslibQuantumMechanics.Oscillator.displaced Q d x =
    ↑(Real.exp (-(PhyslibQuantumMechanics.Oscillator.alpha Q d ^ 2 / 2)) *
          PhyslibQuantumMechanics.Oscillator.alpha Q d ^ n /
        √↑n.factorial)
```

### `PhyslibQuantumMechanics.Oscillator.probability_displaced`

**Poisson weights.** The probability of level `n` is `e^{-n̄} n̄ⁿ/n!` with `n̄ = α²`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.probability_displaced
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (d : ℝ) (n : ℕ) :
  ‖∫ (x : ℝ), Q.eigenfunction n x * PhyslibQuantumMechanics.Oscillator.displaced Q d x‖ ^ 2 =
    Real.exp (-PhyslibQuantumMechanics.Oscillator.alpha Q d ^ 2) *
        (PhyslibQuantumMechanics.Oscillator.alpha Q d ^ 2) ^ n /
      ↑n.factorial
```

### `PhyslibQuantumMechanics.Oscillator.swinging_packet`

**The packet swings with fixed width.** With `s² = ħ/(mω) = ξ²`, the wave
`Ψ = e^{-(x - d cos ωt)²/2s²} e^{-iωt/2 - i(xd sin ωt - d² sin ωt cos ωt/2)/s²}` solves
`iħ ∂ₜΨ = -ħ²/(2m) ∂ₓ²Ψ + mω²x²/2 Ψ`, with the two `x` derivatives given explicitly.

```lean
theorem PhyslibQuantumMechanics.Oscillator.swinging_packet
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (d x t : ℝ) :
  have Ψ := fun x t =>
    Complex.exp
      (↑(-(x - d * Real.cos (Q.ω * t)) ^ 2 / (2 * Q.ξ ^ 2)) -
        ↑(Q.ω * t / 2 +
              (x * d * Real.sin (Q.ω * t) - d ^ 2 * Real.sin (Q.ω * t) * Real.cos (Q.ω * t) / 2) /
                Q.ξ ^ 2) *
          Complex.I);
  ∃ Ψ₁ Ψ₂,
    (∀ (y : ℝ), HasDerivAt (fun y => Ψ y t) (Ψ₁ y) y) ∧
      (∀ (y : ℝ), HasDerivAt Ψ₁ (Ψ₂ y) y) ∧
        ∃ Ψt,
          HasDerivAt (fun u => Ψ x u) Ψt t ∧
            Complex.I * ↑↑Constants.ℏ * Ψt =
              -↑↑Constants.ℏ ^ 2 / (2 * ↑Q.m) * Ψ₂ x + 1 / 2 * ↑Q.m * ↑Q.ω ^ 2 * ↑x ^ 2 * Ψ x t
```

## C. Poisson statistics

### `PhyslibQuantumMechanics.Oscillator.poisson_total`

The weights `e^{-λ} λⁿ/n!` add up to one.

```lean
theorem PhyslibQuantumMechanics.Oscillator.poisson_total (l : ℝ) :
  HasSum (fun n => Real.exp (-l) * l ^ n / ↑n.factorial) 1
```

### `PhyslibQuantumMechanics.Oscillator.poisson_mean`

**Mean number** `n̄ = λ`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.poisson_mean (l : ℝ) :
  HasSum (fun n => ↑n * (Real.exp (-l) * l ^ n / ↑n.factorial)) l
```

### `PhyslibQuantumMechanics.Oscillator.poisson_mean_sq`

`⟨n²⟩ = n̄² + n̄`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.poisson_mean_sq (l : ℝ) :
  HasSum (fun n => ↑n ^ 2 * (Real.exp (-l) * l ^ n / ↑n.factorial)) (l ^ 2 + l)
```

### `PhyslibQuantumMechanics.Oscillator.poisson_variance`

**Variance of the number** equals the mean: `∑ (n - n̄)² pₙ = n̄`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.poisson_variance (l : ℝ) :
  HasSum (fun n => (↑n - l) ^ 2 * (Real.exp (-l) * l ^ n / ↑n.factorial)) l
```

### `PhyslibQuantumMechanics.Oscillator.mean_energy_displaced`

**Mean energy of the packet**, `(n̄ + 1/2)ħω`, `n̄ = α²`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.mean_energy_displaced
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (d : ℝ) :
  HasSum
    (fun n =>
      Q.eigenValue n *
        ‖∫ (x : ℝ), Q.eigenfunction n x * PhyslibQuantumMechanics.Oscillator.displaced Q d x‖ ^ 2)
    ((PhyslibQuantumMechanics.Oscillator.alpha Q d ^ 2 + 1 / 2) * ↑Constants.ℏ * Q.ω)
```

### `PhyslibQuantumMechanics.Oscillator.energy_spread_displaced`

**Spread of its energy**, `(ΔE)² = n̄ (ħω)²`, so `ΔE = √n̄ ħω`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.energy_spread_displaced
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (d : ℝ) :
  HasSum
    (fun n =>
      (Q.eigenValue n -
            (PhyslibQuantumMechanics.Oscillator.alpha Q d ^ 2 + 1 / 2) * ↑Constants.ℏ * Q.ω) ^
          2 *
        ‖∫ (x : ℝ), Q.eigenfunction n x * PhyslibQuantumMechanics.Oscillator.displaced Q d x‖ ^ 2)
    (PhyslibQuantumMechanics.Oscillator.alpha Q d ^ 2 * (↑Constants.ℏ * Q.ω) ^ 2)
```

## D. A sudden change

### `PhyslibQuantumMechanics.Oscillator.sudden_overlap`

**Ground state to ground state.** Ground states of widths `a` and `b`, the second moved by `d`,
overlap with probability `(2ab/(a²+b²)) e^{-d²/(a²+b²)}`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.sudden_overlap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d : ℝ) :
  (∫ (x : ℝ),
        1 / √(√Real.pi * a) * Real.exp (-(1 / (2 * a ^ 2)) * x ^ 2) *
          (1 / √(√Real.pi * b) * Real.exp (-(1 / (2 * b ^ 2)) * (x - d) ^ 2))) ^
      2 =
    2 * a * b / (a ^ 2 + b ^ 2) * Real.exp (-(d ^ 2 / (a ^ 2 + b ^ 2)))
```

Hypotheses:

- `ha : 0 < a`
- `hb : 0 < b`

### `PhyslibQuantumMechanics.Oscillator.sudden_overlap_ratio`

With `r = ω'/ω` the widths obey `a² = r b²` and the factor is `2√r/(1+r)`; if `d` is measured in
units of `b`, the exponent is `-d²/(1+r)`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.sudden_overlap_ratio {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
  (d : ℝ) :
  2 * (√r * b) * b / ((√r * b) ^ 2 + b ^ 2) * Real.exp (-((d * b) ^ 2 / ((√r * b) ^ 2 + b ^ 2))) =
    2 * √r / (1 + r) * Real.exp (-(d ^ 2 / (1 + r)))
```

Hypotheses:

- `hb : 0 < b`
- `hr : 0 < r`

### `PhyslibQuantumMechanics.Oscillator.energy_after_jump`

**Energy just after the jump** from `ω` to `ω' = rω` in the old ground state, where
`⟨p²⟩/2m = ħω/4` and `mω²⟨x²⟩/2 = ħω/4`: `⟨H'⟩ = (ħω/4)(1 + r²)`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.energy_after_jump {ħ m ω r x2 p2 : ℝ}
  (hp : p2 / (2 * m) = ħ * ω / 4) (hx : m * ω ^ 2 * x2 / 2 = ħ * ω / 4) :
  p2 / (2 * m) + m * (r * ω) ^ 2 * x2 / 2 = ħ * ω / 4 * (1 + r ^ 2)
```

Hypotheses:

- `hp : p2 / (2 * m) = ħ * ω / 4`
- `hx : m * ω ^ 2 * x2 / 2 = ħ * ω / 4`

### `PhyslibQuantumMechanics.Oscillator.width_after_jump`

**The width after the jump.** The second moments `w = ⟨x²⟩`, `p = ⟨p²⟩` and
`c = ⟨xp + px⟩/2` of any state in a spring of frequency `ω` obey `w' = 2c/m`, `c' = p/m - mω²w`,
`p' = -2mω²c`. If `c(0) = 0`, then `w(t) = w(0) cos² ωt + (p(0)/m²ω²) sin² ωt`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.width_after_jump {m ω : ℝ} (hm : m ≠ 0) (hω : ω ≠ 0)
  {w p c : ℝ → ℝ} (dw : ∀ (t : ℝ), HasDerivAt w (2 * c t / m) t)
  (dc : ∀ (t : ℝ), HasDerivAt c (p t / m - m * ω ^ 2 * w t) t)
  (dp : ∀ (t : ℝ), HasDerivAt p (-(2 * m * ω ^ 2 * c t)) t) (h0 : c 0 = 0) (t : ℝ) :
  w t = w 0 * Real.cos (ω * t) ^ 2 + p 0 / (m * ω) ^ 2 * Real.sin (ω * t) ^ 2
```

Hypotheses:

- `hm : m ≠ 0`
- `hω : ω ≠ 0`
- `dw : ∀ (t : ℝ), HasDerivAt w (2 * c t / m) t`
- `dc : ∀ (t : ℝ), HasDerivAt c (p t / m - m * ω ^ 2 * w t) t`
- `dp : ∀ (t : ℝ), HasDerivAt p (-(2 * m * ω ^ 2 * c t)) t`
- `h0 : c 0 = 0`

## E. Counting in two and three dimensions

### `PhyslibQuantumMechanics.Oscillator.ncard_plane`

**A plane trap**: `N + 1` states `(a, b)` with `a + b = N`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.ncard_plane (N : ℕ) : {p | p.1 + p.2 = N}.ncard = N + 1
```

### `PhyslibQuantumMechanics.Oscillator.ncard_shell`

**A round trap**: `(N+1)(N+2)/2` states `(a, b, c)` with `a + b + c = N`.

```lean
theorem PhyslibQuantumMechanics.Oscillator.ncard_shell (N : ℕ) :
  {p | p.1 + p.2.1 + p.2.2 = N}.ncard = (N + 1) * (N + 2) / 2
```

### `PhyslibQuantumMechanics.Oscillator.uneven_trap`

**An uneven trap splits a shell.** With frequency `ω` in the plane and `ω' ≠ ω` along the axis,
two states of the same shell have the same energy exactly when they have the same number of axial
quanta.

```lean
theorem PhyslibQuantumMechanics.Oscillator.uneven_trap {ħ ω ω' : ℝ} (hħ : ħ ≠ 0) (h : ω' ≠ ω)
  {a b c a' b' c' : ℕ} (hN : a + b + c = a' + b' + c') :
  ħ * ω * (↑a + 1 / 2) + ħ * ω * (↑b + 1 / 2) + ħ * ω' * (↑c + 1 / 2) =
      ħ * ω * (↑a' + 1 / 2) + ħ * ω * (↑b' + 1 / 2) + ħ * ω' * (↑c' + 1 / 2) ↔
    c = c'
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `h : ω' ≠ ω`
- `hN : a + b + c = a' + b' + c'`
