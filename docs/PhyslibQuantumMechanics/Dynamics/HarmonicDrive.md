# From a monochromatic electric field to the two driving phases of a Bragg pulse

Module `PhyslibQuantumMechanics.Dynamics.HarmonicDrive`, source [`PhyslibQuantumMechanics/Dynamics/HarmonicDrive.lean`](../../../PhyslibQuantumMechanics/Dynamics/HarmonicDrive.lean).

Use the y component of Physlib's vacuum wave along +x, at a fixed reference point.
Its real field is A cos(ωt − kx + θ). With the time convention exp(−iωt), the phase
at the reference point is kx − θ. Sampling the same monochromatic wave a quarter
period later supplies the imaginary part, so the sign follows even for nonzero θ.

The electric dipole interaction and the rotating-wave approximation are inputs.
For a real signed dipole projection d, we take the absorption coefficient to be
−d/(2ħ) times the complex carrier. In SI, A is in V/m, d in C m, ħ in J s, k in
rad/m and all frequencies in rad/s. Energies in the equations are divided by ħ.
The phase reference is fixed throughout the pulse. We do not calculate the dipole
matrix element, the recoil energies or the error of discarding the other frequency.

### `PhyslibQuantumMechanics.Bragg.HarmonicBeam`

A y-polarised free-space wave travelling along +x. The offset θ has the
sign used by Physlib's `harmonicWaveX`. The wave number is strictly positive.

```lean
structure PhyslibQuantumMechanics.Bragg.HarmonicBeam : Type
```

Definition:

```lean
structure HarmonicBeam where
  k : ℝ
  amplitude : ℝ
  offset : ℝ
  k_pos : 0 < k
```

### `PhyslibQuantumMechanics.Bragg.HarmonicBeam.omega`

Angular frequency ω = k c in vacuum.

```lean
def PhyslibQuantumMechanics.Bragg.HarmonicBeam.omega (b : PhyslibQuantumMechanics.Bragg.HarmonicBeam)
  (V : Electromagnetism.FreeSpace) : ℝ
```

Definition:

```lean
noncomputable def omega : ℝ := b.k * (V.c : ℝ)
```

### `PhyslibQuantumMechanics.Bragg.HarmonicBeam.omega_pos`

Positive wave number in free space gives positive angular frequency.

```lean
theorem PhyslibQuantumMechanics.Bragg.HarmonicBeam.omega_pos
  (b : PhyslibQuantumMechanics.Bragg.HarmonicBeam) (V : Electromagnetism.FreeSpace) : 0 < b.omega V
```

### `PhyslibQuantumMechanics.Bragg.HarmonicBeam.phase`

Phase of the negative-time-frequency carrier at time zero.

```lean
def PhyslibQuantumMechanics.Bragg.HarmonicBeam.phase (b : PhyslibQuantumMechanics.Bragg.HarmonicBeam)
  (r : Space) : ℝ
```

Definition:

```lean
noncomputable def phase : ℝ := b.k * r 0 - b.offset
```

### `PhyslibQuantumMechanics.Bragg.HarmonicBeam.field`

The y component of the real electric field. Time zero is `Time.mk 0`.

```lean
def PhyslibQuantumMechanics.Bragg.HarmonicBeam.field (b : PhyslibQuantumMechanics.Bragg.HarmonicBeam)
  (V : Electromagnetism.FreeSpace) (r : Space) (t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def field (t : ℝ) : ℝ :=
  (harmonicWaveX V b.k ![b.amplitude, 0] ![b.offset, 0]).electricField V.c ⟨t⟩ r (0 : Fin 2).succ
```

### `PhyslibQuantumMechanics.Bragg.HarmonicBeam.field_eq`

The real field is the real part of the carrier with local phase kx − θ.

```lean
theorem PhyslibQuantumMechanics.Bragg.HarmonicBeam.field_eq (b : PhyslibQuantumMechanics.Bragg.HarmonicBeam)
  (V : Electromagnetism.FreeSpace) (r : Space) (t : ℝ) :
  b.field V r t = b.amplitude * (PhyslibQuantumMechanics.Bragg.ph (b.phase r - b.omega V * t)).re
```

### `PhyslibQuantumMechanics.Bragg.HarmonicBeam.carrier`

The in-phase and quadrature samples of the unwindowed wave.
A quarter-period *advance* in the second sample selects exp(−iωt).

```lean
def PhyslibQuantumMechanics.Bragg.HarmonicBeam.carrier (b : PhyslibQuantumMechanics.Bragg.HarmonicBeam)
  (V : Electromagnetism.FreeSpace) (r : Space) (t : ℝ) : ℂ
```

Definition:

```lean
noncomputable def carrier (t : ℝ) : ℂ :=
  b.field V r t + b.field V r (t + Real.pi / (2 * b.omega V)) * I
```

### `PhyslibQuantumMechanics.Bragg.HarmonicBeam.carrier_eq`

Exact reconstruction for a single positive frequency.

```lean
theorem PhyslibQuantumMechanics.Bragg.HarmonicBeam.carrier_eq
  (b : PhyslibQuantumMechanics.Bragg.HarmonicBeam) (V : Electromagnetism.FreeSpace) (r : Space)
  (t : ℝ) :
  b.carrier V r t = ↑b.amplitude * PhyslibQuantumMechanics.Bragg.ph (b.phase r - b.omega V * t)
```

### `PhyslibQuantumMechanics.Bragg.HarmonicBeam.rabi`

Signed one-photon Rabi frequency for a real dipole projection d.
The choice Ω = −d A/ħ is the assumed coupling law.

```lean
def PhyslibQuantumMechanics.Bragg.HarmonicBeam.rabi (b : PhyslibQuantumMechanics.Bragg.HarmonicBeam)
  (d ħ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def rabi (d ħ : ℝ) : ℝ := -d * b.amplitude / ħ
```

### `PhyslibQuantumMechanics.Bragg.HarmonicBeam.drive`

The absorption coefficient retained in the rotating-wave approximation.
Stimulated emission uses its complex conjugate.

```lean
def PhyslibQuantumMechanics.Bragg.HarmonicBeam.drive (b : PhyslibQuantumMechanics.Bragg.HarmonicBeam)
  (V : Electromagnetism.FreeSpace) (r : Space) (d ħ t : ℝ) : ℂ
```

Definition:

```lean
noncomputable def drive (d ħ t : ℝ) : ℂ :=
  ((-d / (2 * ħ) : ℝ) : ℂ) * b.carrier V r t
```

### `PhyslibQuantumMechanics.Bragg.HarmonicBeam.drive_eq`

The two real samples give precisely the factor Ω exp(i(φ − ωt))/2 in `LambdaAtom`.

```lean
theorem PhyslibQuantumMechanics.Bragg.HarmonicBeam.drive_eq (b : PhyslibQuantumMechanics.Bragg.HarmonicBeam)
  (V : Electromagnetism.FreeSpace) (r : Space) (d ħ t : ℝ) :
  b.drive V r d ħ t =
    ↑(b.rabi d ħ / 2) * PhyslibQuantumMechanics.Bragg.ph (b.phase r - b.omega V * t)
```

### `PhyslibQuantumMechanics.Bragg.HarmonicBeam.carrier_mul_conj`

Absorption from the first beam and emission into the second give wave number
k₁ − k₂, angular frequency ω₁ − ω₂ and the negative of the Physlib offset difference.

```lean
theorem PhyslibQuantumMechanics.Bragg.HarmonicBeam.carrier_mul_conj
  (b : PhyslibQuantumMechanics.Bragg.HarmonicBeam) (V : Electromagnetism.FreeSpace) (r : Space)
  (b₂ : PhyslibQuantumMechanics.Bragg.HarmonicBeam) (t : ℝ) :
  b.carrier V r t * (starRingEnd ℂ) (b₂.carrier V r t) =
    ↑(b.amplitude * b₂.amplitude) *
      PhyslibQuantumMechanics.Bragg.ph
        ((b.k - b₂.k) * r.val 3 0 - (b.offset - b₂.offset) - (b.omega V - b₂.omega V) * t)
```

### `PhyslibQuantumMechanics.Bragg.DrivenBy`

The five amplitudes of a two-momentum atom with absorption coefficients `u`
and `v`. Emission uses the conjugate coefficients. These equations, the initially
empty excited states and the nonnegative loss rate are hypotheses on a solution.

```lean
structure PhyslibQuantumMechanics.Bragg.DrivenBy (Γ : ℝ) (u v : ℝ → ℂ) (E : Fin 2 → ℝ) (F : Fin 3 → ℝ) (T : ℝ)
  (c : Fin 2 → ℝ → ℂ) (x : Fin 3 → ℝ → ℂ) : Prop
```

Definition:

```lean
structure DrivenBy (Γ : ℝ) (u v : ℝ → ℂ) (E : Fin 2 → ℝ) (F : Fin 3 → ℝ) (T : ℝ)
    (c : Fin 2 → ℝ → ℂ) (x : Fin 3 → ℝ → ℂ) : Prop where
  c₀ : ∀ t ∈ Icc 0 T, HasDerivAt (c 0)
    (-(I * (E 0 * c 0 t + conj (u t) * x 0 t + conj (v t) * x 1 t))) t
  c₁ : ∀ t ∈ Icc 0 T, HasDerivAt (c 1)
    (-(I * (E 1 * c 1 t + conj (v t) * x 0 t + conj (u t) * x 2 t))) t
  x₀ : ∀ t ∈ Icc 0 T, HasDerivAt (x 0)
    (-(I * ((F 0 - Γ / 2 * I) * x 0 t + u t * c 0 t + v t * c 1 t))) t
  x₁ : ∀ t ∈ Icc 0 T, HasDerivAt (x 1)
    (-(I * ((F 1 - Γ / 2 * I) * x 1 t + v t * c 0 t))) t
  x₂ : ∀ t ∈ Icc 0 T, HasDerivAt (x 2)
    (-(I * ((F 2 - Γ / 2 * I) * x 2 t + u t * c 1 t))) t
  start : ∀ k, x k 0 = 0
  decay : 0 ≤ Γ
```

### `PhyslibQuantumMechanics.Bragg.DrivenBy.lambdaAtom`

With the dipole law of `HarmonicBeam.drive`, the field coefficients give
exactly the raising and lowering phases of `LambdaAtom`.

```lean
theorem PhyslibQuantumMechanics.Bragg.DrivenBy.lambdaAtom {Γ d₁ d₂ ħ T : ℝ} {V : Electromagnetism.FreeSpace}
  {r : Space} {a b : PhyslibQuantumMechanics.Bragg.HarmonicBeam} {E : Fin 2 → ℝ} {F : Fin 3 → ℝ}
  {c : Fin 2 → ℝ → ℂ} {x : Fin 3 → ℝ → ℂ}
  (h : PhyslibQuantumMechanics.Bragg.DrivenBy Γ (a.drive V r d₁ ħ) (b.drive V r d₂ ħ) E F T c x) :
  PhyslibQuantumMechanics.Bragg.LambdaAtom Γ (a.rabi d₁ ħ) (b.rabi d₂ ħ) (a.phase r) (b.phase r)
    (a.omega V) (b.omega V) E F T c x
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Bragg.DrivenBy Γ (a.drive V r d₁ ħ) (b.drive V r d₂ ħ) E F T c x`

### `PhyslibQuantumMechanics.Bragg.DrivenBy.norm_sub_pulse_le`

The two-beam pulse estimate at a fixed phase reference, with the optical
phase difference and beat frequency expressed in wave numbers. We assume the
rotating-wave dynamics, positive ħ, nonzero fields and dipole projections, and
the same four detuning bounds as `LambdaAtom.norm_sub_pulse_le`. The estimate
applies to any such solution during the pulse and asserts no existence result.

```lean
theorem PhyslibQuantumMechanics.Bragg.DrivenBy.norm_sub_pulse_le {Γ d₁ d₂ ħ T : ℝ}
  {V : Electromagnetism.FreeSpace} {r : Space} {a b : PhyslibQuantumMechanics.Bragg.HarmonicBeam}
  {E : Fin 2 → ℝ} {F : Fin 3 → ℝ} {c : Fin 2 → ℝ → ℂ} {x : Fin 3 → ℝ → ℂ}
  (h : PhyslibQuantumMechanics.Bragg.DrivenBy Γ (a.drive V r d₁ ħ) (b.drive V r d₂ ħ) E F T c x)
  (hħ : 0 < ħ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (ha : a.amplitude ≠ 0) (hb : b.amplitude ≠ 0)
  {Ω₁ Ω₂ D ν w s δ₂ : ℝ} (hΩ₁ : Ω₁ = a.rabi d₁ ħ) (hΩ₂ : Ω₂ = b.rabi d₂ ħ) (hD : D ≠ 0)
  (h0 : |D + F 0 - E 0 - a.omega V| ≤ ν) (h1 : |D + F 0 - E 1 - b.omega V| ≤ ν)
  (h2 : |D + F 1 - E 0 - b.omega V| ≤ ν) (h3 : |D + F 2 - E 1 - a.omega V| ≤ ν) {t : ℝ}
  (ht : t ∈ Set.Icc 0 T) (hw : w = (|Ω₁| + |Ω₂|) / 2) (hs : s = (ν + w ^ 2 / |D|) * t)
  (hδ₂ : δ₂ = (a.k - b.k) * V.c.val - (E 1 - E 0)) {q : PhyslibQuantumMechanics.Rabi.State}
  (hq :
    q =
      (PhyslibQuantumMechanics.Bragg.pulse (Ω₁ * Ω₂ / (2 * D)) δ₂
            ((a.k - b.k) * r.val 3 0 - (a.offset - b.offset)) t).mulVec
        ![c 0 0, c 1 0]) :
  ‖!₂[c 0 t -
          PhyslibQuantumMechanics.Bragg.ph (-((E 0 + (Ω₁ ^ 2 + Ω₂ ^ 2) / (4 * D) - δ₂ / 2) * t)) *
            q 0,
        c 1 t -
          PhyslibQuantumMechanics.Bragg.ph (-((E 1 + (Ω₁ ^ 2 + Ω₂ ^ 2) / (4 * D) + δ₂ / 2) * t)) *
            q 1]‖ ≤
    (w / |D|) ^ 2 * ((1 + s) * (2 + s) + Γ * t / 2) * ‖!₂[c 0 0, c 1 0]‖
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Bragg.DrivenBy Γ (a.drive V r d₁ ħ) (b.drive V r d₂ ħ) E F T c x`
- `hħ : 0 < ħ`
- `hd₁ : d₁ ≠ 0`
- `hd₂ : d₂ ≠ 0`
- `ha : a.amplitude ≠ 0`
- `hb : b.amplitude ≠ 0`
- `hΩ₁ : Ω₁ = a.rabi d₁ ħ`
- `hΩ₂ : Ω₂ = b.rabi d₂ ħ`
- `hD : D ≠ 0`
- `h0 : |D + F 0 - E 0 - a.omega V| ≤ ν`
- `h1 : |D + F 0 - E 1 - b.omega V| ≤ ν`
- `h2 : |D + F 1 - E 0 - b.omega V| ≤ ν`
- `h3 : |D + F 2 - E 1 - a.omega V| ≤ ν`
- `ht : t ∈ Set.Icc 0 T`
- `hw : w = (|Ω₁| + |Ω₂|) / 2`
- `hs : s = (ν + w ^ 2 / |D|) * t`
- `hδ₂ : δ₂ = (a.k - b.k) * V.c.val - (E 1 - E 0)`
- `hq : q = (PhyslibQuantumMechanics.Bragg.pulse (Ω₁ * Ω₂ / (2 * D)) δ₂ ((a.k - b.k) * r.val 3 0 - (a.offset - b.offset)) t).mulVec ![c 0 0, c 1 0]`
