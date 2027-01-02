# Waves that move out and waves that move in

Module `PhyslibQuantumMechanics.Dynamics.OutgoingWaves`, source [`PhyslibQuantumMechanics/Dynamics/OutgoingWaves.lean`](../../../PhyslibQuantumMechanics/Dynamics/OutgoingWaves.lean).

## Overview

`EnergyRays` writes a wave as a function of its direction and of the time at which it passes the
centre. This file uses that time to split a wave in two. The part that has passed the centre moves
out, and the other part still moves in. The free motion shifts the time, so a part that moves out
leaves the centre at a known rate.

## Key results

* `passing` : a wave as a function of its direction and its time.
* `passing_phases` : **the free motion shifts the time.**
* `outgoing`, `incoming`, `outgoing_add_incoming` : the two parts of a wave.
* `norm_near_outgoing_le` : **the share of an outgoing wave near the centre falls off like `1/θ²`.**
* `tendsto_incoming` : after a long time nothing moves in.

## Hypotheses

Any finite dimension except zero. The energies are limited to an interval without the energy zero.

### The size of smooth waves

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size`

The square of the size of a function.

```lean
def PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size.{u_2} {α : Type u_2} [MeasurableSpace α]
  (μ : MeasureTheory.Measure α) (f : α → ℂ) : ENNReal
```

Definition:

```lean
def size {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size_toLp`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size_toLp.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (f : SchwartzMap V ℂ) :
  PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size MeasureTheory.volume ⇑f =
    ENNReal.ofReal (‖f.toLp 2 MeasureTheory.volume‖ ^ 2)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size_coe`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size_coe.{u_2} {α : Type u_2} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} (f : ↥(MeasureTheory.Lp ℂ 2 μ)) :
  PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size μ ↑↑f = ENNReal.ofReal (‖f‖ ^ 2)
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.enorm_sq_eq`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.enorm_sq_eq (z : ℂ) :
  ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2)
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size_fourier`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size_fourier.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (f : SchwartzMap V ℂ) :
  PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size MeasureTheory.volume
      ⇑(FourierTransform.fourier f) =
    PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size MeasureTheory.volume ⇑f
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.lintegral_sum_sq_le`

A family of smooth waves, each no larger than `u` in size.

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.lintegral_sum_sq_le.{u_1, u_2} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {ι : Type u_2} (s : Finset ι) (g : ι → SchwartzMap V ℂ) {B : ENNReal}
  (hg :
    ∀ i ∈ s, PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size MeasureTheory.volume ⇑(g i) ≤ B) :
  ∫⁻ (x : V), ENNReal.ofReal ((∑ i ∈ s, ‖(g i) x‖) ^ 2) ≤ ↑s.card ^ 2 * B
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hg : ∀ i ∈ s, PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size MeasureTheory.volume ⇑(g i) ≤ B`

### A wave near the centre has little at long times

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.axis`

A basis of directions.

```lean
abbrev PhyslibQuantumMechanics.Dynamics.OutgoingWaves.axis.{u_1} (V : Type u_1) [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V
```

Definition:

```lean
abbrev axis : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V := stdOrthonormalBasis ℝ V
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.expand`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.expand.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (σ : V) :
  σ =
    ∑ j,
      inner ℝ ((PhyslibQuantumMechanics.Dynamics.OutgoingWaves.axis V) j) σ •
        (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.axis V) j
```

Hypotheses:

- `[FiniteDimensional ℝ V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.norm_lineDeriv_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.norm_lineDeriv_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {σ : V} (hσ : ‖σ‖ = 1)
  (h : SchwartzMap V ℂ) (x : V) :
  ‖(LineDeriv.lineDerivOp σ h) x‖ ≤
    ∑ j, ‖(LineDeriv.lineDerivOp ((PhyslibQuantumMechanics.Dynamics.OutgoingWaves.axis V) j) h) x‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `hσ : ‖σ‖ = 1`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.norm_lineDeriv₂_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.norm_lineDeriv₂_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {σ : V} (hσ : ‖σ‖ = 1)
  (h : SchwartzMap V ℂ) (x : V) :
  ‖(LineDeriv.lineDerivOp σ (LineDeriv.lineDerivOp σ h)) x‖ ≤
    ∑ i,
      ‖(LineDeriv.lineDerivOp ((PhyslibQuantumMechanics.Dynamics.OutgoingWaves.axis V) i.1)
            (LineDeriv.lineDerivOp ((PhyslibQuantumMechanics.Dynamics.OutgoingWaves.axis V) i.2) h))
          x‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `hσ : ‖σ‖ = 1`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near`

The share of a wave near the centre, `1/(1 + r²)`.

```lean
def PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  (x : V) : ℝ
```

Definition:

```lean
def near (x : V) : ℝ := (1 + ‖x‖ ^ 2) ^ (-1 : ℝ)
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near_eq`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near_eq.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  (x : V) : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x = (1 + ‖x‖ ^ 2)⁻¹
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near_pos`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near_pos.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  (x : V) : 0 < PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near_le_one`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near_le_one.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] (x : V) : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x ≤ 1
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near_growth`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near_growth.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
  Function.HasTemperateGrowth fun x => ↑(PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x)
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearby`

The wave `u` near the centre.

```lean
def PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearby.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (u : SchwartzMap V ℂ) : SchwartzMap V ℂ
```

Definition:

```lean
def nearby (u : 𝓢(V, ℂ)) : 𝓢(V, ℂ) := smulLeftCLM ℂ (fun x => (near x : ℂ)) u
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.norm_nearby`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.norm_nearby.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u : SchwartzMap V ℂ) (x : V) :
  ‖(PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearby u) x‖ =
    PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x * ‖u x‖
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearMap`

The wave near the centre, for every wave.

```lean
def PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearMap.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
  ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Definition:

```lean
def nearMap : Wave V →L[ℂ] Wave V :=
  times (fun x => (near x : ℂ)) 1 near_growth.1.continuous.aestronglyMeasurable fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (near_pos x).le]; exact near_le_one x
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearMap_smooth`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearMap_smooth.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (u : SchwartzMap V ℂ) :
  PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearMap (u.toLp 2 MeasureTheory.volume) =
    (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearby u).toLp 2 MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.coord_growth`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.coord_growth.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (m : V) :
  Function.HasTemperateGrowth fun x => inner ℝ x m
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.coord`

Multiplying by a coordinate, in the units of the Fourier transform.

```lean
def PhyslibQuantumMechanics.Dynamics.OutgoingWaves.coord.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (j : Fin (Module.finrank ℝ V))
  (v : SchwartzMap V ℂ) : SchwartzMap V ℂ
```

Definition:

```lean
def coord (j : Fin (Module.finrank ℝ V)) (v : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  -(2 * Real.pi * Complex.I) • smulLeftCLM ℂ (inner ℝ · (axis V j)) v
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.lineDeriv_fourier`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.lineDeriv_fourier.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (j : Fin (Module.finrank ℝ V)) (v : SchwartzMap V ℂ) :
  LineDeriv.lineDerivOp ((PhyslibQuantumMechanics.Dynamics.OutgoingWaves.axis V) j)
      (FourierTransform.fourier v) =
    FourierTransform.fourier (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.coord j v)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.norm_coord_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.norm_coord_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (j : Fin (Module.finrank ℝ V)) (v : SchwartzMap V ℂ) (x : V) :
  ‖(PhyslibQuantumMechanics.Dynamics.OutgoingWaves.coord j v) x‖ ≤ 2 * Real.pi * (‖x‖ * ‖v x‖)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size_le_of_norm_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size_le_of_norm_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {f u : SchwartzMap V ℂ} {B : ℝ} (h : ∀ (x : V), ‖f x‖ ≤ B * ‖u x‖) :
  PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size MeasureTheory.volume ⇑f ≤
    ENNReal.ofReal (B ^ 2) *
      PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size MeasureTheory.volume ⇑u
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `h : ∀ (x : V), ‖f x‖ ≤ B * ‖u x‖`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.twice`

A number large enough for two derivatives.

```lean
def PhyslibQuantumMechanics.Dynamics.OutgoingWaves.twice : ℝ
```

Definition:

```lean
def twice : ℝ := (2 * Real.pi) ^ 2
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.one_le_twice`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.one_le_twice :
  1 ≤ PhyslibQuantumMechanics.Dynamics.OutgoingWaves.twice
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.pi_le_twice`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.pi_le_twice :
  2 * Real.pi ≤ PhyslibQuantumMechanics.Dynamics.OutgoingWaves.twice
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size_derivs`

The derivatives of the transform of a wave near the centre are no larger than the wave.

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size_derivs.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (u : SchwartzMap V ℂ) :
  PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size MeasureTheory.volume
        ⇑(FourierTransform.fourier (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearby u)) ≤
      ENNReal.ofReal (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.twice ^ 2) *
        PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size MeasureTheory.volume ⇑u ∧
    (∀ (j : Fin (Module.finrank ℝ V)),
        PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size MeasureTheory.volume
            ⇑(LineDeriv.lineDerivOp ((PhyslibQuantumMechanics.Dynamics.OutgoingWaves.axis V) j)
                (FourierTransform.fourier
                  (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearby u))) ≤
          ENNReal.ofReal (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.twice ^ 2) *
            PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size MeasureTheory.volume ⇑u) ∧
      ∀ (i j : Fin (Module.finrank ℝ V)),
        PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size MeasureTheory.volume
            ⇑(LineDeriv.lineDerivOp ((PhyslibQuantumMechanics.Dynamics.OutgoingWaves.axis V) i)
                (LineDeriv.lineDerivOp ((PhyslibQuantumMechanics.Dynamics.OutgoingWaves.axis V) j)
                  (FourierTransform.fourier
                    (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearby u)))) ≤
          ENNReal.ofReal (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.twice ^ 2) *
            PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size MeasureTheory.volume ⇑u
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.norm_sq_add_four_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.norm_sq_add_four_le (a b c d : ℂ) :
  ‖a + b + (c + d)‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + (‖c‖ ^ 2 + ‖d‖ ^ 2))
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.lintegral_ray_sum_le`

A ray whose wave is bounded by a few smooth ones.

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.lintegral_ray_sum_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Nontrivial V] (W : PhyslibQuantumMechanics.Dynamics.EnergyRays.Window) :
  ∃ K,
    K ≠ ⊤ ∧
      ∀ {ι : Type} [inst : Fintype ι] (g : ι → SchwartzMap V ℂ) (f : V → SchwartzMap V ℂ),
        (∀ (σ : ↑(PhyslibQuantumMechanics.Dynamics.EnergyRays.Direction V)) (x : V),
            ‖(f ↑σ) x‖ ≤ ∑ i, ‖(g i) x‖) →
          ∀ (B : ENNReal),
            (∀ (i : ι),
                PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size MeasureTheory.volume ⇑(g i) ≤
                  B) →
              ∫⁻ (σ : ↑(PhyslibQuantumMechanics.Dynamics.EnergyRays.Direction V)),
                  ∫⁻ (E : ℝ),
                    ‖(PhyslibQuantumMechanics.Dynamics.EnergyRays.ray W (f ↑σ) ↑σ) E‖ₑ ^
                      2 ∂PhyslibQuantumMechanics.Dynamics.EnergyRays.directions V ≤
                K * (↑(Fintype.card ι) ^ 2 * B)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.lintegral_add_four`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.lintegral_add_four.{u_2} {α : Type u_2}
  [MeasurableSpace α] {μ : MeasureTheory.Measure α} {f₁ f₂ f₃ f₄ : α → ENNReal} (h₁ : Measurable f₁)
  (h₂ : Measurable f₂) (h₃ : Measurable f₃) :
  ∫⁻ (a : α), f₁ a + f₂ a + (f₃ a + f₄ a) ∂μ =
    ∫⁻ (a : α), f₁ a ∂μ + ∫⁻ (a : α), f₂ a ∂μ + (∫⁻ (a : α), f₃ a ∂μ + ∫⁻ (a : α), f₄ a ∂μ)
```

Hypotheses:

- `h₁ : Measurable f₁`
- `h₂ : Measurable f₂`
- `h₃ : Measurable f₃`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.measurable_ray_sq`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.measurable_ray_sq.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (W : PhyslibQuantumMechanics.Dynamics.EnergyRays.Window) (g : SchwartzMap V ℂ) :
  Measurable fun z => ‖(PhyslibQuantumMechanics.Dynamics.EnergyRays.ray W g ↑z.1) z.2‖ₑ ^ 2
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.measurable_slope`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.measurable_slope.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (h : SchwartzMap V ℂ) : Measurable fun p => (fderiv ℝ (⇑h) p.1) p.2
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.measurable_on_ray`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.measurable_on_ray.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {k : V × V → ℂ} (hk : Measurable k) : Measurable fun z => k (√z.2 • ↑z.1, ↑z.1)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hk : Measurable k`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.measurable_ray_deriv_sq`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.measurable_ray_deriv_sq.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (W : PhyslibQuantumMechanics.Dynamics.EnergyRays.Window) (h : SchwartzMap V ℂ) :
  Measurable fun z =>
    ‖(PhyslibQuantumMechanics.Dynamics.EnergyRays.ray W (LineDeriv.lineDerivOp (↑z.1) h) ↑z.1)
          z.2‖ₑ ^
      2
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.raySize`

The size of a ray in one direction.

```lean
def PhyslibQuantumMechanics.Dynamics.OutgoingWaves.raySize.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (W : PhyslibQuantumMechanics.Dynamics.EnergyRays.Window)
  (g : SchwartzMap V ℂ) (σ : V) : ENNReal
```

Definition:

```lean
def raySize (W : Window) (g : 𝓢(V, ℂ)) (σ : V) : ℝ≥0∞ := ∫⁻ E, ‖ray W g σ E‖ₑ ^ 2
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.measurable_raySize`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.measurable_raySize.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (W : PhyslibQuantumMechanics.Dynamics.EnergyRays.Window) (g : SchwartzMap V ℂ) :
  Measurable fun σ => PhyslibQuantumMechanics.Dynamics.OutgoingWaves.raySize W g ↑σ
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.measurable_raySize_deriv`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.measurable_raySize_deriv.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (W : PhyslibQuantumMechanics.Dynamics.EnergyRays.Window) (h : SchwartzMap V ℂ) :
  Measurable fun σ =>
    PhyslibQuantumMechanics.Dynamics.OutgoingWaves.raySize W (LineDeriv.lineDerivOp (↑σ) h) ↑σ
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.lintegral_second_le`

The second derivative of a ray in the energy.

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.lintegral_second_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (W : PhyslibQuantumMechanics.Dynamics.EnergyRays.Window) (h : SchwartzMap V ℂ) (σ : V) :
  ∫⁻ (E : ℝ),
      ‖((SchwartzMap.derivCLM ℝ ℂ)
              ((SchwartzMap.derivCLM ℝ ℂ) (PhyslibQuantumMechanics.Dynamics.EnergyRays.ray W h σ)))
            E‖ₑ ^
        2 ≤
    4 *
      (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.raySize W.slope.slope h σ +
          PhyslibQuantumMechanics.Dynamics.OutgoingWaves.raySize W.slope.half
            (LineDeriv.lineDerivOp σ h) σ +
        (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.raySize W.half.slope
            (LineDeriv.lineDerivOp σ h) σ +
          PhyslibQuantumMechanics.Dynamics.OutgoingWaves.raySize W.half.half
            (LineDeriv.lineDerivOp σ (LineDeriv.lineDerivOp σ h)) σ))
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.exists_ray_tail`

**A wave near the centre passes it at about the time zero.** The share at the times `|s| ≥ a`
falls off like `1/a⁴` in the chance, so like `1/a²` in the wave.

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.exists_ray_tail.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Nontrivial V] (W : PhyslibQuantumMechanics.Dynamics.EnergyRays.Window) :
  ∃ C,
    0 ≤ C ∧
      ∀ (u : SchwartzMap V ℂ) {a : ℝ},
        0 < a →
          ∫⁻ (σ : ↑(PhyslibQuantumMechanics.Dynamics.EnergyRays.Direction V)),
              ∫⁻ (s : ℝ) in {s | a ≤ |s|},
                ‖(FourierTransform.fourier
                        (PhyslibQuantumMechanics.Dynamics.EnergyRays.ray W
                          (FourierTransform.fourier
                            (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearby u))
                          ↑σ))
                      s‖ₑ ^
                  2 ∂PhyslibQuantumMechanics.Dynamics.EnergyRays.directions V ≤
            ENNReal.ofReal (C * (a ^ 4)⁻¹) *
              PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size MeasureTheory.volume ⇑u
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`

### A wave as a function of direction and time

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Passing`

The functions of a direction and a time.

```lean
abbrev PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Passing.{u_1} (V : Type u_1) [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
  AddSubgroup
    (↑(PhyslibQuantumMechanics.Dynamics.EnergyRays.Direction V) ×
        ℝ →ₘ[(PhyslibQuantumMechanics.Dynamics.EnergyRays.directions V).prod MeasureTheory.volume]
      ℂ)
```

Definition:

```lean
abbrev Passing := Lp ℂ 2 ((directions V).prod (volume : Measure ℝ))
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.pass`

The transform of a ray, as a function of both variables.

```lean
def PhyslibQuantumMechanics.Dynamics.OutgoingWaves.pass.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (W : PhyslibQuantumMechanics.Dynamics.EnergyRays.Window)
  (h : SchwartzMap V ℂ) (z : ↑(PhyslibQuantumMechanics.Dynamics.EnergyRays.Direction V) × ℝ) : ℂ
```

Definition:

```lean
def pass (W : Window) (h : 𝓢(V, ℂ)) (z : Direction V × ℝ) : ℂ := 𝓕 (ray W h z.1) z.2
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.stronglyMeasurable_pass`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.stronglyMeasurable_pass.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (W : PhyslibQuantumMechanics.Dynamics.EnergyRays.Window) (h : SchwartzMap V ℂ) :
  MeasureTheory.StronglyMeasurable (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.pass W h)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size_pass`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size_pass.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (W : PhyslibQuantumMechanics.Dynamics.EnergyRays.Window) (h : SchwartzMap V ℂ) :
  PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size
      ((PhyslibQuantumMechanics.Dynamics.EnergyRays.directions V).prod MeasureTheory.volume)
      (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.pass W h) =
    ∫⁻ (σ : ↑(PhyslibQuantumMechanics.Dynamics.EnergyRays.Direction V)),
      ∫⁻ (E : ℝ),
        ‖(PhyslibQuantumMechanics.Dynamics.EnergyRays.ray W h ↑σ) E‖ₑ ^
          2 ∂PhyslibQuantumMechanics.Dynamics.EnergyRays.directions V
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.later`

The shift of the time by `a`, as a map of directions and times.

```lean
def PhyslibQuantumMechanics.Dynamics.OutgoingWaves.later.{u_1} (V : Type u_1) [NormedAddCommGroup V]
  [MeasurableSpace V] (a : ℝ) :
  ↑(PhyslibQuantumMechanics.Dynamics.EnergyRays.Direction V) × ℝ ≃ᵐ
    ↑(PhyslibQuantumMechanics.Dynamics.EnergyRays.Direction V) × ℝ
```

Definition:

```lean
def later (a : ℝ) : Direction V × ℝ ≃ᵐ Direction V × ℝ :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (MeasurableEquiv.addRight (-a))
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.measurePreserving_later`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.measurePreserving_later.{u_1} (V : Type u_1)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (a : ℝ) :
  MeasureTheory.MeasurePreserving (⇑(PhyslibQuantumMechanics.Dynamics.OutgoingWaves.later V a))
    ((PhyslibQuantumMechanics.Dynamics.EnergyRays.directions V).prod MeasureTheory.volume)
    ((PhyslibQuantumMechanics.Dynamics.EnergyRays.directions V).prod MeasureTheory.volume)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.wait`

A wave seen at a later time.

```lean
def PhyslibQuantumMechanics.Dynamics.OutgoingWaves.wait.{u_1} (V : Type u_1) [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (a : ℝ) :
  ↥(PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Passing V) ≃ₗᵢ[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Passing V)
```

Definition:

```lean
def wait (a : ℝ) : Passing V ≃ₗᵢ[ℂ] Passing V := transport _ (measurePreserving_later V a)
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.wait_ae`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.wait_ae.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (a : ℝ)
  (f : ↥(PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Passing V)) :
  ↑↑((PhyslibQuantumMechanics.Dynamics.OutgoingWaves.wait V a)
          f) =ᵐ[(PhyslibQuantumMechanics.Dynamics.EnergyRays.directions V).prod
      MeasureTheory.volume]
    fun z => ↑↑f (z.1, z.2 + a)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.phaseSmooth`

A wave vector's phase on a smooth wave.

```lean
def PhyslibQuantumMechanics.Dynamics.OutgoingWaves.phaseSmooth.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (θ : ℝ) (h : SchwartzMap V ℂ) : SchwartzMap V ℂ
```

Definition:

```lean
def phaseSmooth (θ : ℝ) (h : 𝓢(V, ℂ)) : 𝓢(V, ℂ) := smulLeftCLM ℂ (phase θ) h
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.phase_growth`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.phase_growth.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (θ : ℝ) :
  Function.HasTemperateGrowth (PhyslibQuantumMechanics.Dynamics.FreeWaves.phase θ)
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.phases_smooth`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.phases_smooth.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (θ : ℝ) (h : SchwartzMap V ℂ) :
  (PhyslibQuantumMechanics.Dynamics.FreeWaves.phases θ) (h.toLp 2 MeasureTheory.volume) =
    (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.phaseSmooth θ h).toLp 2 MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies`

A band of energies: a smooth function `χ` between `0` and `1`, and the window that belongs to
it.

```lean
structure PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.{u_1} (V : Type u_1) [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] : Type
```

Definition:

```lean
structure Energies where
  /-- the window -/
  W : Window
  /-- the share of each energy -/
  χ : ℝ → ℝ
  /-- it is smooth -/
  smooth : ContDiff ℝ ∞ χ
  /-- it is between `0` and `1` -/
  nonneg : ∀ E, 0 ≤ χ E
  /-- it is between `0` and `1` -/
  le_one : ∀ E, χ E ≤ 1
  /-- the window counts the wave vectors -/
  sq_eq : ∀ E, 0 < E → W.c E ^ 2 = χ E ^ 2 * weight V E
  /-- outside the window the share is zero -/
  zero : ∀ E, E ∉ Icc W.p W.q → χ E = 0
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.share`

The share of each wave vector.

```lean
def PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.share.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V) (ξ : V) : ℂ
```

Definition:

```lean
def share (ξ : V) : ℂ := ((B.χ (‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ)
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.continuous_share`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.continuous_share.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V) : Continuous B.share
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.norm_share_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.norm_share_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V) (ξ : V) : ‖B.share ξ‖ ≤ 1
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.shares`

The map that takes the share of each wave vector.

```lean
def PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.shares.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V) :
  ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Definition:

```lean
def shares : Wave V →L[ℂ] Wave V :=
  times B.share 1 B.continuous_share.aestronglyMeasurable B.norm_share_le
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.size_pass_eq`

**The transform keeps the size**, apart from the share of each energy.

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.size_pass_eq.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V) [Nontrivial V]
  (h : SchwartzMap V ℂ) :
  PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size
      ((PhyslibQuantumMechanics.Dynamics.EnergyRays.directions V).prod MeasureTheory.volume)
      (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.pass B.W h) =
    ∫⁻ (x : V), ENNReal.ofReal (B.χ (‖x‖ ^ 2) ^ 2) * ‖h x‖ₑ ^ 2
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.size_pass_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.size_pass_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V) [Nontrivial V]
  (h : SchwartzMap V ℂ) :
  PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size
      ((PhyslibQuantumMechanics.Dynamics.EnergyRays.directions V).prod MeasureTheory.volume)
      (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.pass B.W h) ≤
    PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size MeasureTheory.volume ⇑h
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.memLp_pass`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.memLp_pass.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V) [Nontrivial V]
  (h : SchwartzMap V ℂ) :
  MeasureTheory.MemLp (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.pass B.W h) 2
    ((PhyslibQuantumMechanics.Dynamics.EnergyRays.directions V).prod MeasureTheory.volume)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.passSmooth`

The transform of a smooth wave.

```lean
def PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.passSmooth.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V) [Nontrivial V] :
  SchwartzMap V ℂ →ₗ[ℂ] ↥(PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Passing V)
```

Definition:

```lean
def passSmooth : 𝓢(V, ℂ) →ₗ[ℂ] Passing V where
  toFun h := (B.memLp_pass h).toLp
  map_add' h h' := by
    rw [← MemLp.toLp_add]
    congr 1
    funext z
    change 𝓕 (ray B.W (h + h') z.1) z.2 = 𝓕 (ray B.W h z.1) z.2 + 𝓕 (ray B.W h' z.1) z.2
    rw [ray_add, FourierTransform.fourier_add]
    rfl
  map_smul' c h := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    congr 1
    funext z
    change 𝓕 (ray B.W (c • h) z.1) z.2 = c • 𝓕 (ray B.W h z.1) z.2
    rw [ray_smul, FourierTransform.fourier_smul]
    rfl
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.norm_passSmooth_sq`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.norm_passSmooth_sq.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V) [Nontrivial V]
  (h : SchwartzMap V ℂ) :
  ENNReal.ofReal (‖B.passSmooth h‖ ^ 2) =
    PhyslibQuantumMechanics.Dynamics.OutgoingWaves.size
      ((PhyslibQuantumMechanics.Dynamics.EnergyRays.directions V).prod MeasureTheory.volume)
      (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.pass B.W h)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.norm_passSmooth_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.norm_passSmooth_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V) [Nontrivial V]
  (h : SchwartzMap V ℂ) :
  ‖B.passSmooth h‖ ≤ 1 * ‖(SchwartzMap.toLpCLM ℂ ℂ 2 MeasureTheory.volume) h‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.passing`

**A wave as a function of its direction and of the time at which it passes the centre.** Here
the wave is given by its wave vectors.

```lean
def PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.passing.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V) [Nontrivial V] :
  ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Passing V)
```

Definition:

```lean
def passing : Wave V →L[ℂ] Passing V :=
  B.passSmooth.extendOfNorm (toLpCLM ℂ (E := V) ℂ 2 volume).toLinearMap
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.passing_smooth`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.passing_smooth.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V) [Nontrivial V]
  (h : SchwartzMap V ℂ) : B.passing (h.toLp 2 MeasureTheory.volume) = B.passSmooth h
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.norm_passing_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.norm_passing_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V) [Nontrivial V]
  (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) : ‖B.passing x‖ ≤ ‖x‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.inner_passing_self`

The size of a wave in this form.

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.inner_passing_self.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V) [Nontrivial V]
  (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  inner ℂ (B.passing x) (B.passing x) = inner ℂ x (B.shares x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.adjoint_passing`

**From the directions and times back to the wave.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.adjoint_passing.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V) [Nontrivial V]
  (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  (ContinuousLinearMap.adjoint B.passing) (B.passing x) = B.shares x
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`

### The free motion shifts the time

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.pass_phase`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.pass_phase.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V) (θ : ℝ) (h : SchwartzMap V ℂ)
  (z : ↑(PhyslibQuantumMechanics.Dynamics.EnergyRays.Direction V) × ℝ) :
  PhyslibQuantumMechanics.Dynamics.OutgoingWaves.pass B.W
      (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.phaseSmooth θ h) z =
    PhyslibQuantumMechanics.Dynamics.OutgoingWaves.pass B.W h (z.1, z.2 + θ / (2 * Real.pi))
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.passing_phases`

**The free motion shifts the time at which a wave passes the centre.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.passing_phases.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V) [Nontrivial V]
  (θ : ℝ) (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  B.passing ((PhyslibQuantumMechanics.Dynamics.FreeWaves.phases θ) x) =
    (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.wait V (θ / (2 * Real.pi))) (B.passing x)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`

### The two parts of a wave

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.during`

A set of times, as a map.

```lean
def PhyslibQuantumMechanics.Dynamics.OutgoingWaves.during.{u_1} (V : Type u_1) [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (T : Set ℝ)
  (hT : MeasurableSet T) :
  ↥(PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Passing V) →L[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Passing V)
```

Definition:

```lean
def during (T : Set ℝ) (hT : MeasurableSet T) : Passing V →L[ℂ] Passing V :=
  mult (fun z => T.indicator (fun _ => 1) z.2) 1
    (((measurable_const.indicator hT).comp measurable_snd).aestronglyMeasurable)
    fun z => by by_cases h : z.2 ∈ T <;> simp [h]
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.during_ae`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.during_ae.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {T : Set ℝ}
  (hT : MeasurableSet T) (f : ↥(PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Passing V)) :
  ↑↑((PhyslibQuantumMechanics.Dynamics.OutgoingWaves.during V T hT)
          f) =ᵐ[(PhyslibQuantumMechanics.Dynamics.EnergyRays.directions V).prod
      MeasureTheory.volume]
    fun z => T.indicator (fun x => 1) z.2 * ↑↑f z
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hT : MeasurableSet T`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.norm_during_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.norm_during_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {T : Set ℝ} (hT : MeasurableSet T)
  (f : ↥(PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Passing V)) :
  ‖(PhyslibQuantumMechanics.Dynamics.OutgoingWaves.during V T hT) f‖ ≤ ‖f‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hT : MeasurableSet T`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.inner_during`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.inner_during.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {T : Set ℝ} (hT : MeasurableSet T)
  (f g : ↥(PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Passing V)) :
  inner ℂ ((PhyslibQuantumMechanics.Dynamics.OutgoingWaves.during V T hT) f) g =
    inner ℂ f ((PhyslibQuantumMechanics.Dynamics.OutgoingWaves.during V T hT) g)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hT : MeasurableSet T`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.norm_during_sq`

What is left at the times of `T`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.norm_during_sq.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {T : Set ℝ} (hT : MeasurableSet T)
  (f : ↥(PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Passing V)) :
  ENNReal.ofReal (‖(PhyslibQuantumMechanics.Dynamics.OutgoingWaves.during V T hT) f‖ ^ 2) =
    ∫⁻ (z : ↑(PhyslibQuantumMechanics.Dynamics.EnergyRays.Direction V) × ℝ) in Set.univ ×ˢ T,
      ‖↑↑f z‖ₑ ^
        2 ∂(PhyslibQuantumMechanics.Dynamics.EnergyRays.directions V).prod MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hT : MeasurableSet T`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.norm_during_wait`

A shifted wave at the times of `T` is the wave at the shifted times.

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.norm_during_wait.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {T T' : Set ℝ} (hT : MeasurableSet T) (hT' : MeasurableSet T') {a : ℝ}
  (h : ∀ s ∈ T, s + a ∈ T') (f : ↥(PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Passing V)) :
  ‖(PhyslibQuantumMechanics.Dynamics.OutgoingWaves.during V T hT)
        ((PhyslibQuantumMechanics.Dynamics.OutgoingWaves.wait V a) f)‖ ≤
    ‖(PhyslibQuantumMechanics.Dynamics.OutgoingWaves.during V T' hT') f‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hT : MeasurableSet T`
- `hT' : MeasurableSet T'`
- `h : ∀ s ∈ T, s + a ∈ T'`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.tendsto_during_Ioi`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.tendsto_during_Ioi.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (f : ↥(PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Passing V)) :
  Filter.Tendsto
    (fun a => ‖(PhyslibQuantumMechanics.Dynamics.OutgoingWaves.during V (Set.Ioi a) ⋯) f‖)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.tendsto_during_Iic`

There is no time before all others.

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.tendsto_during_Iic.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (f : ↥(PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Passing V)) :
  Filter.Tendsto
    (fun a => ‖(PhyslibQuantumMechanics.Dynamics.OutgoingWaves.during V (Set.Iic (-a)) ⋯) f‖)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.part`

The part of a wave that passes the centre at the times `-s` with `s` in `T`.

```lean
def PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.part.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Nontrivial V] (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V)
  (T : Set ℝ) (hT : MeasurableSet T) :
  ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Definition:

```lean
def part (T : Set ℝ) (hT : MeasurableSet T) : Wave V →L[ℂ] Wave V :=
  (Lp.fourierTransformₗᵢ V ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    ContinuousLinearMap.adjoint B.passing ∘L during V T hT ∘L B.passing ∘L
      (Lp.fourierTransformₗᵢ V ℂ).toContinuousLinearEquiv.toContinuousLinearMap
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.part_apply`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.part_apply.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Nontrivial V] (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V)
  {T : Set ℝ} (hT : MeasurableSet T) (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  (B.part T hT) x =
    FourierTransformInv.fourierInv
      ((ContinuousLinearMap.adjoint B.passing)
        ((PhyslibQuantumMechanics.Dynamics.OutgoingWaves.during V T hT)
          (B.passing (FourierTransform.fourier x))))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`
- `hT : MeasurableSet T`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.inner_part`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.inner_part.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Nontrivial V] (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V)
  {T : Set ℝ} (hT : MeasurableSet T) (x y : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  inner ℂ ((B.part T hT) x) y =
    inner ℂ
      ((PhyslibQuantumMechanics.Dynamics.OutgoingWaves.during V T hT)
        (B.passing (FourierTransform.fourier x)))
      (B.passing (FourierTransform.fourier y))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`
- `hT : MeasurableSet T`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.inner_part_comm`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.inner_part_comm.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Nontrivial V] (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V)
  {T : Set ℝ} (hT : MeasurableSet T) (x y : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  inner ℂ ((B.part T hT) x) y = inner ℂ x ((B.part T hT) y)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`
- `hT : MeasurableSet T`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.norm_part_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.norm_part_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Nontrivial V] (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V)
  {T : Set ℝ} (hT : MeasurableSet T) (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  ‖(B.part T hT) x‖ ≤
    ‖(PhyslibQuantumMechanics.Dynamics.OutgoingWaves.during V T hT)
        (B.passing (FourierTransform.fourier x))‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`
- `hT : MeasurableSet T`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.outgoing`

The part of a wave that has passed the centre and moves out.

```lean
def PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.outgoing.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Nontrivial V] (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V) :
  ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Definition:

```lean
def outgoing : Wave V →L[ℂ] Wave V := B.part (Iic 0) measurableSet_Iic
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.incoming`

The part that still moves in.

```lean
def PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.incoming.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Nontrivial V] (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V) :
  ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V) →L[ℂ]
    ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Definition:

```lean
def incoming : Wave V →L[ℂ] Wave V := B.part (Ioi 0) measurableSet_Ioi
```

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.outgoing_add_incoming`

**Together they make up the wave**, apart from the share of each energy.

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.outgoing_add_incoming.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Nontrivial V] (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  B.outgoing x + B.incoming x =
    FourierTransformInv.fourierInv (B.shares (FourierTransform.fourier x))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.exists_tail`

What a wave near the centre has at long times.

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.exists_tail.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Nontrivial V] (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V) :
  ∃ C,
    0 ≤ C ∧
      ∀ (u : SchwartzMap V ℂ) {a : ℝ},
        0 < a →
          ∀ {T : Set ℝ} (hT : MeasurableSet T),
            (∀ s ∈ T, a ≤ |s|) →
              ‖(PhyslibQuantumMechanics.Dynamics.OutgoingWaves.during V T hT)
                    (B.passing
                      (FourierTransform.fourier
                        (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearMap
                          (u.toLp 2 MeasureTheory.volume))))‖ ≤
                C * (a ^ 2)⁻¹ * ‖u.toLp 2 MeasureTheory.volume‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.inner_nearMap`

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.inner_nearMap.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (x y : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  inner ℂ (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearMap x) y =
    inner ℂ x (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearMap y)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.norm_near_part_le`

A part of a wave near the centre after the free motion.

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.norm_near_part_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Nontrivial V] (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V)
  {C a : ℝ} {T : Set ℝ} (hT : MeasurableSet T) {θ : ℝ}
  (h :
    ∀ (u : SchwartzMap V ℂ),
      ‖(PhyslibQuantumMechanics.Dynamics.OutgoingWaves.during V T hT)
            (B.passing
              (FourierTransform.fourier
                ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (-θ))
                  (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearMap
                    (u.toLp 2 MeasureTheory.volume)))))‖ ≤
        C * (a ^ 2)⁻¹ * ‖u.toLp 2 MeasureTheory.volume‖)
  (hC : 0 ≤ C) (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  ‖PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearMap
        ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift θ) ((B.part T hT) x))‖ ≤
    C * (a ^ 2)⁻¹ * ‖x‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`
- `hT : MeasurableSet T`
- `h : ∀ (u : SchwartzMap V ℂ), ‖(PhyslibQuantumMechanics.Dynamics.OutgoingWaves.during V T hT) (B.passing (FourierTransform.fourier ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (-θ)) (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearMap (u.toLp 2 MeasureTheory.volume)))))‖ ≤ C * (a ^ 2)⁻¹ * ‖u.toLp 2 MeasureTheory.volume‖`
- `hC : 0 ≤ C`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.exists_near_le`

**The share of an outgoing wave near the centre falls off like `1/θ²`**, and so does that of an
incoming wave before.

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.exists_near_le.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Nontrivial V] (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V) :
  ∃ C,
    0 ≤ C ∧
      ∀ (θ : ℝ),
        0 < θ →
          ∀ (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)),
            ‖PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearMap
                    ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift θ) (B.outgoing x))‖ ≤
                C * (θ ^ 2)⁻¹ * ‖x‖ ∧
              ‖PhyslibQuantumMechanics.Dynamics.OutgoingWaves.nearMap
                    ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (-θ)) (B.incoming x))‖ ≤
                C * (θ ^ 2)⁻¹ * ‖x‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.tendsto_incoming`

**After a long time nothing moves in.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.tendsto_incoming.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Nontrivial V] (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  Filter.Tendsto (fun θ => B.incoming ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift θ) x))
    Filter.atTop (nhds 0)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`

### `PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.tendsto_outgoing`

A long time ago nothing moved out.

```lean
theorem PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies.tendsto_outgoing.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Nontrivial V] (B : PhyslibQuantumMechanics.Dynamics.OutgoingWaves.Energies V)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  Filter.Tendsto (fun θ => B.outgoing ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (-θ)) x))
    Filter.atTop (nhds 0)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Nontrivial V]`
