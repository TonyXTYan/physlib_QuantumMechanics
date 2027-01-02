# A two-outcome measurement on the whole Bragg ladder

Module `PhyslibQuantumMechanics.Dynamics.BraggObservation`, source [`PhyslibQuantumMechanics/Dynamics/BraggObservation.lean`](../../../PhyslibQuantumMechanics/Dynamics/BraggObservation.lean).

## Overview

Score rung one `-1` after a pulse and every other rung `+1`. To describe this
measurement on the incoming state, evolve the unit vector on rung one backwards
for the duration of the pulse. The signed observable is the reflection that
negates this mode and fixes its orthogonal complement. It preserves norm on
the full infinite ladder.

## Key results

* `CertifiedPulse.lattice` realises the bounds at wave number `-1 + κ` for
  `|κ| ≤ 1/40000`, in units with `ħ = 1`, mass `1/2` and lattice wave number `2`.
* `IsLadderSolution.inner_eq` proves conservation of the complex inner product.
* `CertifiedPulse.port_inner` identifies the negative-port amplitude.
* `CertifiedPulse.observe_evolves` transports the observation through the pulse.
* `CertifiedPulse.observe_close` bounds the error on either input rung by
  `0.0199`. The outward and return comparisons each cost at most `0.00995`.

## Hypotheses

Use the constant effective drive of `BraggSplitter` for time `25π`. The two
central frequencies are `±Δ/2` with `|Δ| ≤ 0.0001`. The immediate neighbours
have magnitudes at least `7.99`. The strength and phase obey
`|Ω - 1/50| + |φ - θ|/50 ≤ 0.0001` for intended phase `θ`. The signed
measurement includes leakage. Detector inefficiency is a separate process.

### `PhyslibQuantumMechanics.Bragg.CertifiedPulse`

Square pulse at intended phase `θ`, with the calibration and neighbour bounds
of `splitter_one_percent`. The pulse lasts `25π`.

```lean
structure PhyslibQuantumMechanics.Bragg.CertifiedPulse (θ : ℝ) : Type
```

Definition:

```lean
structure CertifiedPulse (θ : ℝ) where
  freq : ℤ → ℝ
  drive : ℝ
  phase : ℝ
  detuning : ℝ
  calibration : |drive - 1 / 50| + 1 / 50 * |phase - θ| ≤ 0.0001
  detuning_le : |detuning| ≤ 0.0001
  atZero : freq 0 = detuning / 2
  atOne : freq 1 = -(detuning / 2)
  below : 7.99 ≤ |freq (-1)|
  above : 7.99 ≤ |freq 2|
```

### `PhyslibQuantumMechanics.Bragg.CertifiedPulse.lattice`

The lattice of `lattice_splitter`, including Doppler detuning.

```lean
def PhyslibQuantumMechanics.Bragg.CertifiedPulse.lattice {θ Ω φ κ : ℝ} (hκ : |κ| ≤ 1 / 40000)
  (hcal : |Ω - 1 / 50| + 1 / 50 * |φ - θ| ≤ 1e-4) : PhyslibQuantumMechanics.Bragg.CertifiedPulse θ
```

Definition:

```lean
def lattice {Ω φ κ : ℝ} (hκ : |κ| ≤ 1 / 40000)
    (hcal : |Ω - 1 / 50| + 1 / 50 * |φ - θ| ≤ 0.0001) : CertifiedPulse θ := by
  have hΔ : |dopplerDetuning 1 (1/2) 2 κ| ≤ 0.0001 := by
    rw [show dopplerDetuning 1 (1/2) 2 κ = -(4 * κ) by unfold dopplerDetuning; ring,
      abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hgap : 7.99 ≤ 1 * 2 ^ 2 / (1/2) - 3 / 2 * |dopplerDetuning 1 (1/2) 2 κ| := by
    linarith
  exact ⟨braggFreq 1 (1/2) 2 κ, Ω, φ, _, hcal, hΔ, braggFreq_zero .., braggFreq_one ..,
    hgap.trans (le_abs_braggFreq_neg_one ..), hgap.trans (le_abs_braggFreq_two ..)⟩
```

### `PhyslibQuantumMechanics.Bragg.CertifiedPulse.path`

Exact evolution starting from input `j` of the splitter.

```lean
def PhyslibQuantumMechanics.Bragg.CertifiedPulse.path {θ : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse θ) (j : Fin 2) :
  ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder
```

Definition:

```lean
def path (j : Fin 2) : ℝ → Ladder :=
  (exists_ladderSolution p.freq p.drive p.phase (Pi.single j 1)).choose
```

### `PhyslibQuantumMechanics.Bragg.CertifiedPulse.path_spec`

The chosen path solves the infinite ladder equations and starts on rung `j`.

```lean
theorem PhyslibQuantumMechanics.Bragg.CertifiedPulse.path_spec {θ : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse θ) (j : Fin 2) :
  PhyslibQuantumMechanics.Bragg.IsLadderSolution p.freq p.drive p.phase (p.path j) ∧
    p.path j 0 = PhyslibQuantumMechanics.Bragg.embed (Pi.single j 1)
```

### `PhyslibQuantumMechanics.Bragg.CertifiedPulse.negative`

Transition amplitude from input `j` to the only negative outcome, rung one.

```lean
def PhyslibQuantumMechanics.Bragg.CertifiedPulse.negative {θ : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse θ) (j : Fin 2) : ℂ
```

Definition:

```lean
def negative (j : Fin 2) : ℂ := p.path j (25 * Real.pi) 1
```

### `PhyslibQuantumMechanics.Bragg.IsLadderSolution.smul`

A constant complex multiple of a solution is a solution.

```lean
theorem PhyslibQuantumMechanics.Bragg.IsLadderSolution.smul {ω : ℤ → ℝ} {Ω φ : ℝ}
  {x : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder}
  (h : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ x) (c : ℂ) :
  PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ fun s => c • x s
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ x`

### `PhyslibQuantumMechanics.Bragg.IsLadderSolution.sub`

Differences of solutions obey the same homogeneous equation.

```lean
theorem PhyslibQuantumMechanics.Bragg.IsLadderSolution.sub {ω : ℤ → ℝ} {Ω φ : ℝ}
  {x y : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder}
  (hx : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ x)
  (hy : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ y) :
  PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ fun s => x s - y s
```

Hypotheses:

- `hx : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ x`
- `hy : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ y`

### `PhyslibQuantumMechanics.Bragg.IsLadderSolution.shift`

Time translation preserves the equation for a constant pulse.

```lean
theorem PhyslibQuantumMechanics.Bragg.IsLadderSolution.shift {ω : ℤ → ℝ} {Ω φ : ℝ}
  {x : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder}
  (h : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ x) (t : ℝ) :
  PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ fun s => x (s - t)
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ x`

### `PhyslibQuantumMechanics.Bragg.IsLadderSolution.inner_eq`

Inner products of two strong solutions to the same pulse are constant.

```lean
theorem PhyslibQuantumMechanics.Bragg.IsLadderSolution.inner_eq {ω : ℤ → ℝ} {Ω φ : ℝ}
  {x y : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder}
  (hx : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ x)
  (hy : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ y) (t : ℝ) :
  inner ℂ (x t) (y t) = inner ℂ (x 0) (y 0)
```

Hypotheses:

- `hx : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ x`
- `hy : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ y`

### `PhyslibQuantumMechanics.Bragg.CertifiedPulse.ket`

Unit amplitude on input rung `j`.

```lean
def PhyslibQuantumMechanics.Bragg.CertifiedPulse.ket (j : Fin 2) : ↥PhyslibQuantumMechanics.Bragg.Ladder
```

Definition:

```lean
def ket (j : Fin 2) : Ladder := embed (Pi.single j 1)
```

### `PhyslibQuantumMechanics.Bragg.CertifiedPulse.ket_eq`

In ladder coordinates the input has one nonzero entry, equal to one.

```lean
theorem PhyslibQuantumMechanics.Bragg.CertifiedPulse.ket_eq (j : Fin 2) :
  PhyslibQuantumMechanics.Bragg.CertifiedPulse.ket j = lp.single 2 (↑↑j) 1
```

### `PhyslibQuantumMechanics.Bragg.CertifiedPulse.norm_ket`

Both input vectors have unit norm.

```lean
theorem PhyslibQuantumMechanics.Bragg.CertifiedPulse.norm_ket (j : Fin 2) :
  ‖PhyslibQuantumMechanics.Bragg.CertifiedPulse.ket j‖ = 1
```

### `PhyslibQuantumMechanics.Bragg.CertifiedPulse.inner_ket`

Taking the inner product with input `j` reads out its amplitude.

```lean
theorem PhyslibQuantumMechanics.Bragg.CertifiedPulse.inner_ket (x : ↥PhyslibQuantumMechanics.Bragg.Ladder)
  (j : Fin 2) : inner ℂ (PhyslibQuantumMechanics.Bragg.CertifiedPulse.ket j) x = ↑x ↑↑j
```

### `PhyslibQuantumMechanics.Bragg.CertifiedPulse.path_zero`

Initial condition for a pulse starting on rung `j`.

```lean
theorem PhyslibQuantumMechanics.Bragg.CertifiedPulse.path_zero {θ : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse θ) (j : Fin 2) :
  p.path j 0 = PhyslibQuantumMechanics.Bragg.CertifiedPulse.ket j
```

### `PhyslibQuantumMechanics.Bragg.CertifiedPulse.port`

The initial mode which gives unit amplitude on rung one at the end of the pulse.

```lean
def PhyslibQuantumMechanics.Bragg.CertifiedPulse.port {θ : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse θ) : ↥PhyslibQuantumMechanics.Bragg.Ladder
```

Definition:

```lean
def port : Ladder := p.path 1 (0 - 25 * Real.pi)
```

### `PhyslibQuantumMechanics.Bragg.CertifiedPulse.norm_port`

The backwards propagation preserves the norm of the port.

```lean
theorem PhyslibQuantumMechanics.Bragg.CertifiedPulse.norm_port {θ : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse θ) : ‖p.port‖ = 1
```

### `PhyslibQuantumMechanics.Bragg.CertifiedPulse.port_inner`

Backwards propagation of the negative port reads out the actual transition
amplitude on any strong solution.

```lean
theorem PhyslibQuantumMechanics.Bragg.CertifiedPulse.port_inner {θ : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse θ)
  {x : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder}
  (h : PhyslibQuantumMechanics.Bragg.IsLadderSolution p.freq p.drive p.phase x) :
  inner ℂ p.port (x 0) = ↑(x (25 * Real.pi)) 1
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Bragg.IsLadderSolution p.freq p.drive p.phase x`

### `PhyslibQuantumMechanics.Bragg.CertifiedPulse.observe`

The pulled back signed observable is a linear isometry on the entire ladder.
Rung one scores `-1` and every other rung, including leakage, scores `+1`.

```lean
def PhyslibQuantumMechanics.Bragg.CertifiedPulse.observe {θ : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse θ) :
  ↥PhyslibQuantumMechanics.Bragg.Ladder ≃ₗᵢ[ℂ] ↥PhyslibQuantumMechanics.Bragg.Ladder
```

Definition:

```lean
def observe : Ladder ≃ₗᵢ[ℂ] Ladder := (ℂ ∙ p.port)ᗮ.reflection
```

### `PhyslibQuantumMechanics.Bragg.CertifiedPulse.observe_apply`

Reflection subtracts twice the projection onto the backwards propagated mode.

```lean
theorem PhyslibQuantumMechanics.Bragg.CertifiedPulse.observe_apply {θ : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse θ) (x : ↥PhyslibQuantumMechanics.Bragg.Ladder) :
  p.observe x = x - (2 * inner ℂ p.port x) • p.port
```

### `PhyslibQuantumMechanics.Bragg.CertifiedPulse.observe_ket`

On each input the reflection coefficient uses only the negative-port amplitude.

```lean
theorem PhyslibQuantumMechanics.Bragg.CertifiedPulse.observe_ket {θ : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse θ) (j : Fin 2) :
  p.observe (PhyslibQuantumMechanics.Bragg.CertifiedPulse.ket j) =
    PhyslibQuantumMechanics.Bragg.CertifiedPulse.ket j - (2 * p.negative j) • p.port
```

### `PhyslibQuantumMechanics.Bragg.CertifiedPulse.ideal`

The two columns of the ideal signed observable.

```lean
def PhyslibQuantumMechanics.Bragg.CertifiedPulse.ideal (θ : ℝ) (j : Fin 2) :
  ↥PhyslibQuantumMechanics.Bragg.Ladder
```

Definition:

```lean
def ideal (θ : ℝ) (j : Fin 2) : Ladder :=
  if j = 0 then (I * ph θ) • ket 1 else (-I * ph (-θ)) • ket 0
```

### `PhyslibQuantumMechanics.Bragg.CertifiedPulse.norm_ideal`

Each ideal signed column has norm one.

```lean
theorem PhyslibQuantumMechanics.Bragg.CertifiedPulse.norm_ideal (θ : ℝ) (j : Fin 2) :
  ‖PhyslibQuantumMechanics.Bragg.CertifiedPulse.ideal θ j‖ = 1
```

### `PhyslibQuantumMechanics.Bragg.CertifiedPulse.outputSign`

End-of-pulse sign on the output ladder, before detector inefficiency.

```lean
def PhyslibQuantumMechanics.Bragg.CertifiedPulse.outputSign :
  ↥PhyslibQuantumMechanics.Bragg.Ladder ≃ₗᵢ[ℂ] ↥PhyslibQuantumMechanics.Bragg.Ladder
```

Definition:

```lean
def outputSign : Ladder ≃ₗᵢ[ℂ] Ladder := (ℂ ∙ ket 1)ᗮ.reflection
```

### `PhyslibQuantumMechanics.Bragg.CertifiedPulse.outputSign_apply`

The output sign changes only the amplitude at rung one.

```lean
theorem PhyslibQuantumMechanics.Bragg.CertifiedPulse.outputSign_apply
  (x : ↥PhyslibQuantumMechanics.Bragg.Ladder) :
  PhyslibQuantumMechanics.Bragg.CertifiedPulse.outputSign x =
    x - (2 * ↑x 1) • PhyslibQuantumMechanics.Bragg.CertifiedPulse.ket 1
```

### `PhyslibQuantumMechanics.Bragg.CertifiedPulse.observe_evolves`

Pulling the signed outcome back to the input preserves the entire output.
Equivalently, evolving the reflected state gives the signed final wave.

```lean
theorem PhyslibQuantumMechanics.Bragg.CertifiedPulse.observe_evolves {θ : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse θ)
  {x : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder}
  (h : PhyslibQuantumMechanics.Bragg.IsLadderSolution p.freq p.drive p.phase x) :
  ∃ y,
    PhyslibQuantumMechanics.Bragg.IsLadderSolution p.freq p.drive p.phase y ∧
      y 0 = p.observe (x 0) ∧
        y (25 * Real.pi) =
          PhyslibQuantumMechanics.Bragg.CertifiedPulse.outputSign (x (25 * Real.pi))
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Bragg.IsLadderSolution p.freq p.drive p.phase x`

### `PhyslibQuantumMechanics.Bragg.CertifiedPulse.observe_close`

The change of each signed column is at most twice the state error.
Both the forward and the return through the pulse contribute.

```lean
theorem PhyslibQuantumMechanics.Bragg.CertifiedPulse.observe_close {θ : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse θ) (j : Fin 2) :
  ‖p.observe (PhyslibQuantumMechanics.Bragg.CertifiedPulse.ket j) -
        PhyslibQuantumMechanics.Bragg.CertifiedPulse.ideal θ j‖ ≤
    199e-4
```
