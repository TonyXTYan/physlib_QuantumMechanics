# A wave as a function of its direction and its energy

Module `PhyslibQuantumMechanics.Dynamics.EnergyRays`, source [`PhyslibQuantumMechanics/Dynamics/EnergyRays.lean`](../../../PhyslibQuantumMechanics/Dynamics/EnergyRays.lean).

## Overview

A wave vector `ξ` has a direction `σ` and an energy `E = |ξ|²`. This file writes a wave as one
function of the energy for each direction, and takes the Fourier transform in the energy. The new
variable is a time: it says when a wave with this direction passes the centre. A wave that lives
near
the centre passes it at about the time zero, so the transform falls off fast in the time.

## Key results

* `lintegral_rays` : integrals over space as integrals over directions and energies.
* `Window`, `ray` : a smooth limit for the energy, and the wave in one direction.
* `lintegral_ray`, `lintegral_ray_le` : the size of a wave from its rays.
* `exists_ray_tail` : **the share of the time `|s| ≥ a` falls off like `1/a²`**, and it is bounded
  by
  the wave vectors' first two derivatives.

## Hypotheses

Any finite dimension except zero. The energies are limited to an interval `[p, q]` with `p > 0`.

### Directions and energies

### `PhyslibQuantumMechanics.Dynamics.EnergyRays.Direction`

The directions in space.

```lean
abbrev PhyslibQuantumMechanics.Dynamics.EnergyRays.Direction.{u_1} (V : Type u_1) [NormedAddCommGroup V] :
  Set V
```

Definition:

```lean
abbrev Direction := sphere (0 : V) 1
```

### `PhyslibQuantumMechanics.Dynamics.EnergyRays.directions`

The size of a set of directions.

```lean
abbrev PhyslibQuantumMechanics.Dynamics.EnergyRays.directions.{u_1} (V : Type u_1) [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
  MeasureTheory.Measure ↑(PhyslibQuantumMechanics.Dynamics.EnergyRays.Direction V)
```

Definition:

```lean
abbrev directions : Measure (Direction V) := (volume : Measure V).toSphere
```

### `PhyslibQuantumMechanics.Dynamics.EnergyRays.weight`

How many wave vectors have the energy `E`.

```lean
def PhyslibQuantumMechanics.Dynamics.EnergyRays.weight.{u_1} (V : Type u_1) [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (E : ℝ) : ℝ
```

Definition:

```lean
def weight (E : ℝ) : ℝ := E ^ ((Module.finrank ℝ V - 2 : ℝ) / 2) / 2
```

### `PhyslibQuantumMechanics.Dynamics.EnergyRays.weight_pos`

```lean
theorem PhyslibQuantumMechanics.Dynamics.EnergyRays.weight_pos.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {E : ℝ} (hE : 0 < E) :
  0 < PhyslibQuantumMechanics.Dynamics.EnergyRays.weight V E
```

Hypotheses:

- `hE : 0 < E`

### `PhyslibQuantumMechanics.Dynamics.EnergyRays.weight_eq`

```lean
theorem PhyslibQuantumMechanics.Dynamics.EnergyRays.weight_eq.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {E : ℝ} (hE : 0 < E) (hd : 0 < Module.finrank ℝ V) :
  |1 / (2 * √E)| * √E ^ (Module.finrank ℝ V - 1) =
    PhyslibQuantumMechanics.Dynamics.EnergyRays.weight V E
```

Hypotheses:

- `hE : 0 < E`
- `hd : 0 < Module.finrank ℝ V`

### `PhyslibQuantumMechanics.Dynamics.EnergyRays.continuousOn_weight`

```lean
theorem PhyslibQuantumMechanics.Dynamics.EnergyRays.continuousOn_weight.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
  ContinuousOn (PhyslibQuantumMechanics.Dynamics.EnergyRays.weight V) (Set.Ioi 0)
```

### `PhyslibQuantumMechanics.Dynamics.EnergyRays.measurable_ray_point`

```lean
theorem PhyslibQuantumMechanics.Dynamics.EnergyRays.measurable_ray_point.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] : Measurable fun z => √z.2 • ↑z.1
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.EnergyRays.lintegral_rays`

**An integral over all wave vectors is one over directions and energies.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.EnergyRays.lintegral_rays.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Nontrivial V] {g : V → ENNReal} (hg : Measurable g) :
  ∫⁻ (σ : ↑(PhyslibQuantumMechanics.Dynamics.EnergyRays.Direction V)),
      ∫⁻ (E : ℝ) in Set.Ioi 0,
        ENNReal.ofReal (PhyslibQuantumMechanics.Dynamics.EnergyRays.weight V E) *
          g (√E • ↑σ) ∂PhyslibQuantumMechanics.Dynamics.EnergyRays.directions V =
    ∫⁻ (x : V), g x
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`
- `hg : Measurable g`

### Limits for the energy

### `PhyslibQuantumMechanics.Dynamics.EnergyRays.Window`

A smooth function that is zero outside the energies `[p, q]`.

```lean
structure PhyslibQuantumMechanics.Dynamics.EnergyRays.Window : Type
```

Definition:

```lean
structure Window where
  /-- the function -/
  c : ℝ → ℝ
  /-- the lowest energy -/
  p : ℝ
  /-- the highest energy -/
  q : ℝ
  /-- it is smooth -/
  smooth : ContDiff ℝ ∞ c
  /-- the lowest energy is positive -/
  p_pos : 0 < p
  /-- outside there is nothing -/
  zero : ∀ E, E ∉ Icc p q → c E = 0
```

### `PhyslibQuantumMechanics.Dynamics.EnergyRays.Window.eventually_zero`

```lean
theorem PhyslibQuantumMechanics.Dynamics.EnergyRays.Window.eventually_zero
  (W : PhyslibQuantumMechanics.Dynamics.EnergyRays.Window) {E : ℝ} (hE : E ∉ Set.Icc W.p W.q) :
  W.c =ᶠ[nhds E] 0
```

Hypotheses:

- `hE : E ∉ Set.Icc W.p W.q`

### `PhyslibQuantumMechanics.Dynamics.EnergyRays.Window.contDiff_smul`

A function that is smooth for positive energies is smooth within the window.

```lean
theorem PhyslibQuantumMechanics.Dynamics.EnergyRays.Window.contDiff_smul.{u_2}
  (W : PhyslibQuantumMechanics.Dynamics.EnergyRays.Window) {F : Type u_2} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {g : ℝ → F} (hg : ∀ (E : ℝ), 0 < E → ContDiffAt ℝ (↑⊤) g E) :
  ContDiff ℝ ↑⊤ fun E => W.c E • g E
```

Hypotheses:

- `hg : ∀ (E : ℝ), 0 < E → ContDiffAt ℝ (↑⊤) g E`

### `PhyslibQuantumMechanics.Dynamics.EnergyRays.Window.slope`

The change of a window with the energy.

```lean
def PhyslibQuantumMechanics.Dynamics.EnergyRays.Window.slope
  (W : PhyslibQuantumMechanics.Dynamics.EnergyRays.Window) :
  PhyslibQuantumMechanics.Dynamics.EnergyRays.Window
```

Definition:

```lean
def slope : Window where
  c := deriv W.c
  p := W.p
  q := W.q
  smooth := (contDiff_infty_iff_deriv.1 W.smooth).2
  p_pos := W.p_pos
  zero E hE := by rw [(W.eventually_zero hE).deriv_eq]; simp
```

### `PhyslibQuantumMechanics.Dynamics.EnergyRays.Window.contDiffAt_root`

```lean
theorem PhyslibQuantumMechanics.Dynamics.EnergyRays.Window.contDiffAt_root {E : ℝ} (hE : 0 < E) :
  ContDiffAt ℝ (↑⊤) (fun E => (2 * √E)⁻¹) E
```

Hypotheses:

- `hE : 0 < E`

### `PhyslibQuantumMechanics.Dynamics.EnergyRays.Window.half`

A window over the speed.

```lean
def PhyslibQuantumMechanics.Dynamics.EnergyRays.Window.half
  (W : PhyslibQuantumMechanics.Dynamics.EnergyRays.Window) :
  PhyslibQuantumMechanics.Dynamics.EnergyRays.Window
```

Definition:

```lean
def half : Window where
  c E := W.c E * (2 * √E)⁻¹
  p := W.p
  q := W.q
  smooth := W.contDiff_smul fun _ hE => contDiffAt_root hE
  p_pos := W.p_pos
  zero E hE := by rw [W.zero E hE, zero_mul]
```

### `PhyslibQuantumMechanics.Dynamics.EnergyRays.Window.hasCompactSupport`

```lean
theorem PhyslibQuantumMechanics.Dynamics.EnergyRays.Window.hasCompactSupport.{u_2}
  (W : PhyslibQuantumMechanics.Dynamics.EnergyRays.Window) {F : Type u_2} [NormedAddCommGroup F]
  [NormedSpace ℝ F] (g : ℝ → F) : HasCompactSupport fun E => W.c E • g E
```

### `PhyslibQuantumMechanics.Dynamics.EnergyRays.Window.exists_bound`

A window is bounded by the number of wave vectors.

```lean
theorem PhyslibQuantumMechanics.Dynamics.EnergyRays.Window.exists_bound.{u_1} (V : Type u_1)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (W : PhyslibQuantumMechanics.Dynamics.EnergyRays.Window) :
  ∃ K,
    0 ≤ K ∧
      ∀ (E : ℝ), 0 < E → W.c E ^ 2 ≤ K * PhyslibQuantumMechanics.Dynamics.EnergyRays.weight V E
```

### The wave in one direction

### `PhyslibQuantumMechanics.Dynamics.EnergyRays.contDiffAt_point`

```lean
theorem PhyslibQuantumMechanics.Dynamics.EnergyRays.contDiffAt_point.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (h : SchwartzMap V ℂ) (σ : V) {E : ℝ}
  (hE : 0 < E) : ContDiffAt ℝ (↑⊤) (fun E => h (√E • σ)) E
```

Hypotheses:

- `hE : 0 < E`

### `PhyslibQuantumMechanics.Dynamics.EnergyRays.ray`

The wave `h` in the direction `σ`, as a function of the energy.

```lean
def PhyslibQuantumMechanics.Dynamics.EnergyRays.ray.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (W : PhyslibQuantumMechanics.Dynamics.EnergyRays.Window)
  (h : SchwartzMap V ℂ) (σ : V) : SchwartzMap ℝ ℂ
```

Definition:

```lean
def ray (W : Window) (h : 𝓢(V, ℂ)) (σ : V) : 𝓢(ℝ, ℂ) :=
  (W.hasCompactSupport fun E => h (√E • σ)).toSchwartzMap
    (W.contDiff_smul fun _ hE => contDiffAt_point h σ hE)
```

### `PhyslibQuantumMechanics.Dynamics.EnergyRays.ray_apply`

```lean
theorem PhyslibQuantumMechanics.Dynamics.EnergyRays.ray_apply.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (W : PhyslibQuantumMechanics.Dynamics.EnergyRays.Window)
  (h : SchwartzMap V ℂ) (σ : V) (E : ℝ) :
  (PhyslibQuantumMechanics.Dynamics.EnergyRays.ray W h σ) E = W.c E • h (√E • σ)
```

### `PhyslibQuantumMechanics.Dynamics.EnergyRays.ray_add`

```lean
theorem PhyslibQuantumMechanics.Dynamics.EnergyRays.ray_add.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (W : PhyslibQuantumMechanics.Dynamics.EnergyRays.Window)
  (h h' : SchwartzMap V ℂ) (σ : V) :
  PhyslibQuantumMechanics.Dynamics.EnergyRays.ray W (h + h') σ =
    PhyslibQuantumMechanics.Dynamics.EnergyRays.ray W h σ +
      PhyslibQuantumMechanics.Dynamics.EnergyRays.ray W h' σ
```

### `PhyslibQuantumMechanics.Dynamics.EnergyRays.ray_smul`

```lean
theorem PhyslibQuantumMechanics.Dynamics.EnergyRays.ray_smul.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (W : PhyslibQuantumMechanics.Dynamics.EnergyRays.Window) (c : ℂ)
  (h : SchwartzMap V ℂ) (σ : V) :
  PhyslibQuantumMechanics.Dynamics.EnergyRays.ray W (c • h) σ =
    c • PhyslibQuantumMechanics.Dynamics.EnergyRays.ray W h σ
```

### `PhyslibQuantumMechanics.Dynamics.EnergyRays.deriv_ray`

How a ray changes with the energy.

```lean
theorem PhyslibQuantumMechanics.Dynamics.EnergyRays.deriv_ray.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (W : PhyslibQuantumMechanics.Dynamics.EnergyRays.Window)
  (h : SchwartzMap V ℂ) (σ : V) :
  (SchwartzMap.derivCLM ℝ ℂ) (PhyslibQuantumMechanics.Dynamics.EnergyRays.ray W h σ) =
    PhyslibQuantumMechanics.Dynamics.EnergyRays.ray W.slope h σ +
      PhyslibQuantumMechanics.Dynamics.EnergyRays.ray W.half (LineDeriv.lineDerivOp σ h) σ
```

### `PhyslibQuantumMechanics.Dynamics.EnergyRays.lintegral_ray_le`

The size of a wave from its rays.

```lean
theorem PhyslibQuantumMechanics.Dynamics.EnergyRays.lintegral_ray_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Nontrivial V] (W : PhyslibQuantumMechanics.Dynamics.EnergyRays.Window) {K : ℝ}
  (hK : ∀ (E : ℝ), 0 < E → W.c E ^ 2 ≤ K * PhyslibQuantumMechanics.Dynamics.EnergyRays.weight V E)
  {g : V → ENNReal} (hg : Measurable g) :
  ∫⁻ (σ : ↑(PhyslibQuantumMechanics.Dynamics.EnergyRays.Direction V)),
      ∫⁻ (E : ℝ),
        ENNReal.ofReal (W.c E ^ 2) *
          g (√E • ↑σ) ∂PhyslibQuantumMechanics.Dynamics.EnergyRays.directions V ≤
    ENNReal.ofReal K * ∫⁻ (x : V), g x
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`
- `hK : ∀ (E : ℝ), 0 < E → W.c E ^ 2 ≤ K * PhyslibQuantumMechanics.Dynamics.EnergyRays.weight V E`
- `hg : Measurable g`

### `PhyslibQuantumMechanics.Dynamics.EnergyRays.lintegral_ray`

The same with equality when the window is that of the wave vectors, times `χ`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.EnergyRays.lintegral_ray.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Nontrivial V] (W : PhyslibQuantumMechanics.Dynamics.EnergyRays.Window) {χ : ℝ → ℝ}
  (hχ :
    ∀ (E : ℝ), 0 < E → W.c E ^ 2 = χ E ^ 2 * PhyslibQuantumMechanics.Dynamics.EnergyRays.weight V E)
  (mχ : Measurable χ) {g : V → ENNReal} (hg : Measurable g) :
  ∫⁻ (σ : ↑(PhyslibQuantumMechanics.Dynamics.EnergyRays.Direction V)),
      ∫⁻ (E : ℝ),
        ENNReal.ofReal (W.c E ^ 2) *
          g (√E • ↑σ) ∂PhyslibQuantumMechanics.Dynamics.EnergyRays.directions V =
    ∫⁻ (x : V), ENNReal.ofReal (χ (‖x‖ ^ 2) ^ 2) * g x
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`
- `hχ : ∀ (E : ℝ), 0 < E → W.c E ^ 2 = χ E ^ 2 * PhyslibQuantumMechanics.Dynamics.EnergyRays.weight V E`
- `mχ : Measurable χ`
- `hg : Measurable g`

### The Fourier transform in the energy

### `PhyslibQuantumMechanics.Dynamics.EnergyRays.eLpNorm_sq`

```lean
theorem PhyslibQuantumMechanics.Dynamics.EnergyRays.eLpNorm_sq.{u_2} {α : Type u_2} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} {f : α → ℂ} (hf : MeasureTheory.AEStronglyMeasurable f μ) :
  MeasureTheory.eLpNorm f 2 μ ^ 2 = ∫⁻ (x : α), ‖f x‖ₑ ^ 2 ∂μ
```

Hypotheses:

- `hf : MeasureTheory.AEStronglyMeasurable f μ`

### `PhyslibQuantumMechanics.Dynamics.EnergyRays.lintegral_fourier`

The transform keeps the size.

```lean
theorem PhyslibQuantumMechanics.Dynamics.EnergyRays.lintegral_fourier (F : SchwartzMap ℝ ℂ) :
  ∫⁻ (s : ℝ), ‖(FourierTransform.fourier F) s‖ₑ ^ 2 = ∫⁻ (E : ℝ), ‖F E‖ₑ ^ 2
```

### `PhyslibQuantumMechanics.Dynamics.EnergyRays.lintegral_fourier_tail`

A smooth function has little at long times.

```lean
theorem PhyslibQuantumMechanics.Dynamics.EnergyRays.lintegral_fourier_tail (F : SchwartzMap ℝ ℂ) {a : ℝ}
  (ha : 0 < a) :
  ∫⁻ (s : ℝ) in {s | a ≤ |s|}, ‖(FourierTransform.fourier F) s‖ₑ ^ 2 ≤
    ENNReal.ofReal (a ^ 4)⁻¹ *
      ∫⁻ (E : ℝ), ‖((SchwartzMap.derivCLM ℝ ℂ) ((SchwartzMap.derivCLM ℝ ℂ) F)) E‖ₑ ^ 2
```

Hypotheses:

- `ha : 0 < a`
