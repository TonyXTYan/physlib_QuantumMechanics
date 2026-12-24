# Early quantum theory: spectra, Compton shift, matter waves, the falling orbit

Module `PhyslibQuantumMechanics.Foundations.EarlyQuantum`, source [`PhyslibQuantumMechanics/Foundations/EarlyQuantum.lean`](../../../PhyslibQuantumMechanics/Foundations/EarlyQuantum.lean).

## Overview

Short results from the start of quantum theory, and the classical waves they are compared with. The
conservation laws, the radiated power of an orbiting charge and the equation of motion of a chain
are inputs.

## Key results

* `tendsto_planck_ratio_zero`, `tendsto_planck_ratio_atTop` : `y/(eʸ-1)`, the ratio of Planck's
  curve to the classical one, tends to `1` as `y → 0` and to `0` as `y → ∞`.
* `classical_energy_diverges` : `f²` is not integrable on `(0, ∞)`.
* `compton_shift` : `λ' - λ = (h/mc)(1 - cos θ)` from energy and momentum conservation.
* `compton_energy_ratio` : `E'/E = 1/(1 + a(1 - cos θ))` with `a = E/mc²`.
* `wavelength_mass`, `wavelength_energy` : `λ = h/√(2mK)` goes as `1/√m`, and four times the energy
  halves it.
* `falling_orbit`, `lifetime` : `r² r' = -A` gives `r³ = rᵢ³ - 3At`, and the orbit ends after
  `rᵢ³/(3A)`.
* `standing_wave` : `sin kx cos ωt` solves the wave equation when `ω = vk`.
* `free_end` : a free end selects `kL = (n + 1/2)π`.
* `chain_wave`, `chain_speed` : a chain of masses slows the wave by `sinc(kd/2)`.

## A. Thermal light

### `PhyslibQuantumMechanics.EarlyQuantum.tendsto_planck_ratio_zero`

`y/(eʸ - 1) → 1` as `y → 0`: at low frequency Planck's curve is the classical one.

```lean
theorem PhyslibQuantumMechanics.EarlyQuantum.tendsto_planck_ratio_zero :
  Filter.Tendsto (fun y => y / (Real.exp y - 1)) (nhdsWithin 0 {0}ᶜ) (nhds 1)
```

### `PhyslibQuantumMechanics.EarlyQuantum.tendsto_planck_ratio_atTop`

`y/(eʸ - 1) → 0` as `y → ∞`: at high frequency Planck's curve falls far below the classical
one.

```lean
theorem PhyslibQuantumMechanics.EarlyQuantum.tendsto_planck_ratio_atTop :
  Filter.Tendsto (fun y => y / (Real.exp y - 1)) Filter.atTop (nhds 0)
```

### `PhyslibQuantumMechanics.EarlyQuantum.classical_energy_diverges`

**The classical spectrum holds infinite energy**: `f²` is not integrable on `(0, ∞)`.

```lean
theorem PhyslibQuantumMechanics.EarlyQuantum.classical_energy_diverges :
  ¬MeasureTheory.IntegrableOn (fun f => f ^ 2) (Set.Ioi 0) MeasureTheory.volume
```

## B. The Compton shift

### `PhyslibQuantumMechanics.EarlyQuantum.compton_shift`

**Compton shift.** A photon of wavelength `l` hits an electron at rest and leaves at angle `θ`
with wavelength `l'`; the electron leaves with momentum `(px, py)`. Conservation of momentum and
energy gives `l' - l = (h/mc)(1 - cos θ)`.

```lean
theorem PhyslibQuantumMechanics.EarlyQuantum.compton_shift {h m c l l' θ px py : ℝ} (hh : h ≠ 0)
  (hm : m ≠ 0) (hc : c ≠ 0) (hl : l ≠ 0) (hl' : l' ≠ 0) (hx : h / l = h / l' * Real.cos θ + px)
  (hy : 0 = h / l' * Real.sin θ + py)
  (hE : h * c / l + m * c ^ 2 = h * c / l' + √((px ^ 2 + py ^ 2) * c ^ 2 + (m * c ^ 2) ^ 2)) :
  l' - l = h / (m * c) * (1 - Real.cos θ)
```

Hypotheses:

- `hh : h ≠ 0`
- `hm : m ≠ 0`
- `hc : c ≠ 0`
- `hl : l ≠ 0`
- `hl' : l' ≠ 0`
- `hx : h / l = h / l' * Real.cos θ + px`
- `hy : 0 = h / l' * Real.sin θ + py`
- `hE : h * c / l + m * c ^ 2 = h * c / l' + √((px ^ 2 + py ^ 2) * c ^ 2 + (m * c ^ 2) ^ 2)`

### `PhyslibQuantumMechanics.EarlyQuantum.compton_energy_ratio`

**Energy left after the collision.** With `E = hc/l`, `E' = hc/l'` and `a = E/mc²`,
`E'/E = 1/(1 + a(1 - cos θ))`.

```lean
theorem PhyslibQuantumMechanics.EarlyQuantum.compton_energy_ratio {h m c l l' θ : ℝ} (hh : h ≠ 0)
  (hm : m ≠ 0) (hc : c ≠ 0) (hl : l ≠ 0) (hl' : l' ≠ 0)
  (hs : l' - l = h / (m * c) * (1 - Real.cos θ)) :
  h * c / l' / (h * c / l) = 1 / (1 + h * c / l / (m * c ^ 2) * (1 - Real.cos θ))
```

Hypotheses:

- `hh : h ≠ 0`
- `hm : m ≠ 0`
- `hc : c ≠ 0`
- `hl : l ≠ 0`
- `hl' : l' ≠ 0`
- `hs : l' - l = h / (m * c) * (1 - Real.cos θ)`

### `PhyslibQuantumMechanics.EarlyQuantum.compton_half`

A photon with `E = mc²` scattered by 90 degrees keeps half its energy.

```lean
theorem PhyslibQuantumMechanics.EarlyQuantum.compton_half :
  1 / (1 + 1 * (1 - Real.cos (Real.pi / 2))) = 1 / 2
```

## C. Matter waves

### `PhyslibQuantumMechanics.EarlyQuantum.wavelength`

The wavelength of a particle of mass `m` and kinetic energy `K`.

```lean
def PhyslibQuantumMechanics.EarlyQuantum.wavelength (h m K : ℝ) : ℝ
```

Definition:

```lean
noncomputable def wavelength (h m K : ℝ) : ℝ := h / √(2 * m * K)
```

### `PhyslibQuantumMechanics.EarlyQuantum.wavelength_mass`

At fixed kinetic energy the wavelength goes as `1/√m`.

```lean
theorem PhyslibQuantumMechanics.EarlyQuantum.wavelength_mass {h m M K : ℝ} (hh : h ≠ 0) (hm : 0 < m)
  (hM : 0 < M) (hK : 0 < K) :
  PhyslibQuantumMechanics.EarlyQuantum.wavelength h M K /
      PhyslibQuantumMechanics.EarlyQuantum.wavelength h m K =
    √(m / M)
```

Hypotheses:

- `hh : h ≠ 0`
- `hm : 0 < m`
- `hM : 0 < M`
- `hK : 0 < K`

### `PhyslibQuantumMechanics.EarlyQuantum.wavelength_energy`

Four times the kinetic energy halves the wavelength.

```lean
theorem PhyslibQuantumMechanics.EarlyQuantum.wavelength_energy (h m K : ℝ) :
  PhyslibQuantumMechanics.EarlyQuantum.wavelength h m (4 * K) =
    PhyslibQuantumMechanics.EarlyQuantum.wavelength h m K / 2
```

## D. The falling orbit

### `PhyslibQuantumMechanics.EarlyQuantum.falling_orbit`

**A radiating orbit.** If the radius obeys `r² r' = -A` up to time `T`, then
`r³ = r(0)³ - 3At`.

```lean
theorem PhyslibQuantumMechanics.EarlyQuantum.falling_orbit {r r' : ℝ → ℝ} {A T : ℝ}
  (hc : ContinuousOn r (Set.Icc 0 T)) (hd : ∀ t ∈ Set.Ico 0 T, HasDerivAt r (r' t) t)
  (hr : ∀ t ∈ Set.Ico 0 T, r t ^ 2 * r' t = -A) (t : ℝ) :
  t ∈ Set.Icc 0 T → r t ^ 3 = r 0 ^ 3 - 3 * A * t
```

Hypotheses:

- `hc : ContinuousOn r (Set.Icc 0 T)`
- `hd : ∀ t ∈ Set.Ico 0 T, HasDerivAt r (r' t) t`
- `hr : ∀ t ∈ Set.Ico 0 T, r t ^ 2 * r' t = -A`
- `t ∈ Set.Icc 0 T`

### `PhyslibQuantumMechanics.EarlyQuantum.lifetime`

**Its lifetime** is `r(0)³/(3A)`.

```lean
theorem PhyslibQuantumMechanics.EarlyQuantum.lifetime {r r' : ℝ → ℝ} {A T : ℝ} (hA : A ≠ 0) (hT : 0 ≤ T)
  (hc : ContinuousOn r (Set.Icc 0 T)) (hd : ∀ t ∈ Set.Ico 0 T, HasDerivAt r (r' t) t)
  (hr : ∀ t ∈ Set.Ico 0 T, r t ^ 2 * r' t = -A) (h0 : r T = 0) : T = r 0 ^ 3 / (3 * A)
```

Hypotheses:

- `hA : A ≠ 0`
- `hT : 0 ≤ T`
- `hc : ContinuousOn r (Set.Icc 0 T)`
- `hd : ∀ t ∈ Set.Ico 0 T, HasDerivAt r (r' t) t`
- `hr : ∀ t ∈ Set.Ico 0 T, r t ^ 2 * r' t = -A`
- `h0 : r T = 0`

### `PhyslibQuantumMechanics.EarlyQuantum.lifetime_double`

Twice the radius gives eight times the lifetime.

```lean
theorem PhyslibQuantumMechanics.EarlyQuantum.lifetime_double (R A : ℝ) :
  (2 * R) ^ 3 / (3 * A) = 8 * (R ^ 3 / (3 * A))
```

## E. Classical waves

### `PhyslibQuantumMechanics.EarlyQuantum.hasDerivAt_sin_mul`

```lean
theorem PhyslibQuantumMechanics.EarlyQuantum.hasDerivAt_sin_mul (k x : ℝ) :
  HasDerivAt (fun x => Real.sin (k * x)) (k * Real.cos (k * x)) x
```

### `PhyslibQuantumMechanics.EarlyQuantum.hasDerivAt_cos_mul`

```lean
theorem PhyslibQuantumMechanics.EarlyQuantum.hasDerivAt_cos_mul (k x : ℝ) :
  HasDerivAt (fun x => Real.cos (k * x)) (-(k * Real.sin (k * x))) x
```

### `PhyslibQuantumMechanics.EarlyQuantum.standing_wave`

**A standing wave.** `y = sin kx cos ωt` solves `∂²y/∂t² = v² ∂²y/∂x²` when `ω = vk`.

```lean
theorem PhyslibQuantumMechanics.EarlyQuantum.standing_wave (v k x t : ℝ) :
  deriv (deriv fun t => Real.sin (k * x) * Real.cos (v * k * t)) t =
    v ^ 2 * deriv (deriv fun x => Real.sin (k * x) * Real.cos (v * k * t)) x
```

### `PhyslibQuantumMechanics.EarlyQuantum.standing_eq_travelling`

A standing wave is two travelling waves, one each way.

```lean
theorem PhyslibQuantumMechanics.EarlyQuantum.standing_eq_travelling (k ω x t : ℝ) :
  Real.sin (k * x - ω * t) + Real.sin (k * x + ω * t) = 2 * (Real.sin (k * x) * Real.cos (ω * t))
```

### `PhyslibQuantumMechanics.EarlyQuantum.free_end`

**A free end.** The slope `k cos kL` of `sin kx` vanishes at `x = L > 0`, `k > 0`, exactly when
`kL = (n + 1/2)π` for some `n = 0, 1, …`.

```lean
theorem PhyslibQuantumMechanics.EarlyQuantum.free_end {k L : ℝ} (hk : 0 < k) (hL : 0 < L) :
  k * Real.cos (k * L) = 0 ↔ ∃ n, k * L = (↑n + 1 / 2) * Real.pi
```

Hypotheses:

- `hk : 0 < k`
- `hL : 0 < L`

### `PhyslibQuantumMechanics.EarlyQuantum.chain_wave`

**A chain of masses.** With `m uⱼ'' = K (uⱼ₊₁ + uⱼ₋₁ - 2uⱼ)`, the wave `uⱼ = cos(kjd - ωt)`
solves the equation of motion when `ω² = 4 (K/m) sin²(kd/2)`.

```lean
theorem PhyslibQuantumMechanics.EarlyQuantum.chain_wave {m K k d ω : ℝ} (hm : m ≠ 0)
  (hω : ω ^ 2 = 4 * (K / m) * Real.sin (k * d / 2) ^ 2) (j t : ℝ) :
  m * deriv (deriv fun t => Real.cos (k * (j * d) - ω * t)) t =
    K *
      (Real.cos (k * ((j + 1) * d) - ω * t) + Real.cos (k * ((j - 1) * d) - ω * t) -
        2 * Real.cos (k * (j * d) - ω * t))
```

Hypotheses:

- `hm : m ≠ 0`
- `hω : ω ^ 2 = 4 * (K / m) * Real.sin (k * d / 2) ^ 2`

### `PhyslibQuantumMechanics.EarlyQuantum.chain_speed`

**Its speed.** For `0 < kd/2 < π` the wave moves at `ω/k = v sinc(kd/2)`, where `v = d√(K/m)` is
the speed of long waves.

```lean
theorem PhyslibQuantumMechanics.EarlyQuantum.chain_speed {m K k d ω : ℝ} (hk : 0 < k) (hd : 0 < d)
  (hkd : k * d / 2 < Real.pi) (hω0 : 0 ≤ ω) (hω : ω ^ 2 = 4 * (K / m) * Real.sin (k * d / 2) ^ 2) :
  ω / k = d * √(K / m) * Real.sinc (k * d / 2)
```

Hypotheses:

- `hk : 0 < k`
- `hd : 0 < d`
- `hkd : k * d / 2 < Real.pi`
- `hω0 : 0 ≤ ω`
- `hω : ω ^ 2 = 4 * (K / m) * Real.sin (k * d / 2) ^ 2`
