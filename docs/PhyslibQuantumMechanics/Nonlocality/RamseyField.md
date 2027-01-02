# Field tolerance of an internal-state Bell test

Module `PhyslibQuantumMechanics.Nonlocality.RamseyField`, source [`PhyslibQuantumMechanics/Nonlocality/RamseyField.lean`](../../../PhyslibQuantumMechanics/Nonlocality/RamseyField.lean).

Take a Zeeman doublet with opposite linear shifts, or two hyperfine clock
levels whose differential shift about zero field is quadratic. These are
effective spectra in angular frequencies. No atomic species or value of
the magnetic moment is assumed. The field offset and oscillator error
are constant during each free interval. The final pulses are resonant.

For a fixed pair of offsets, `record_score` is exact and the leading loss
at the design angles is quadratic in the total phase error. A uniform bound
on the dark-time detunings gives `robust`. The two readouts may differ.

### `PhyslibQuantumMechanics.Ramsey.Encoding`

Frequency difference ω₀ − ω₁ of the two labelled internal levels.
The factors of one half belong to each Zeeman energy.

```lean
inductive PhyslibQuantumMechanics.Ramsey.Encoding : Type
```

Definition:

```lean
inductive Encoding where
  | zeeman (γ : ℝ)
  | hyperfine (gap κ : ℝ)
```

### `PhyslibQuantumMechanics.Ramsey.level`

Angular frequency of an individual level in the effective spectrum.

```lean
def PhyslibQuantumMechanics.Ramsey.level (c : PhyslibQuantumMechanics.Ramsey.Encoding) (B : ℝ)
  (r : Fin 2) : ℝ
```

Definition:

```lean
def level (c : Encoding) (B : ℝ) (r : Fin 2) : ℝ :=
  match c with
  | .zeeman γ => if r = 0 then γ * B / 2 else -(γ * B / 2)
  | .hyperfine gap κ => if r = 0 then gap + κ * B ^ 2 else 0
```

### `PhyslibQuantumMechanics.Ramsey.detuning`

Signed detuning from the microwave oscillator, with its value at
the design field subtracted. d is the oscillator frequency error.

```lean
def PhyslibQuantumMechanics.Ramsey.detuning (c : PhyslibQuantumMechanics.Ramsey.Encoding) (B b d : ℝ) :
  ℝ
```

Definition:

```lean
def detuning (c : Encoding) (B b d : ℝ) : ℝ :=
  (level c (B + b) 0 - level c (B + b) 1) - ((level c B 0 - level c B 1) + d)
```

### `PhyslibQuantumMechanics.Ramsey.zeeman_detuning`

```lean
theorem PhyslibQuantumMechanics.Ramsey.zeeman_detuning (γ B b d : ℝ) :
  PhyslibQuantumMechanics.Ramsey.detuning (PhyslibQuantumMechanics.Ramsey.Encoding.zeeman γ) B b d =
    γ * b - d
```

### `PhyslibQuantumMechanics.Ramsey.hyperfine_detuning`

```lean
theorem PhyslibQuantumMechanics.Ramsey.hyperfine_detuning (gap κ B b d : ℝ) :
  PhyslibQuantumMechanics.Ramsey.detuning (PhyslibQuantumMechanics.Ramsey.Encoding.hyperfine gap κ)
      B b d =
    κ * (2 * B * b + b ^ 2) - d
```

### `PhyslibQuantumMechanics.Ramsey.zeeman_bound`

Linear response at a Zeeman transition.

```lean
theorem PhyslibQuantumMechanics.Ramsey.zeeman_bound (γ B b d T : ℝ) :
  |PhyslibQuantumMechanics.Ramsey.detuning (PhyslibQuantumMechanics.Ramsey.Encoding.zeeman γ) B b
          d *
        T| ≤
    (|γ| * |b| + |d|) * |T|
```

### `PhyslibQuantumMechanics.Ramsey.clock_bound`

At zero bias a clock transition only responds quadratically to field error.

```lean
theorem PhyslibQuantumMechanics.Ramsey.clock_bound (gap κ b d T : ℝ) :
  |PhyslibQuantumMechanics.Ramsey.detuning (PhyslibQuantumMechanics.Ramsey.Encoding.hyperfine gap κ)
          0 b d *
        T| ≤
    (|κ| * b ^ 2 + |d|) * |T|
```

### `PhyslibQuantumMechanics.Ramsey.fringe`

Actual phase α + ε with analysers set at the design phase α.

```lean
def PhyslibQuantumMechanics.Ramsey.fringe (α ε : ℝ) (x y : Bool) : ℝ
```

Definition:

```lean
def fringe (α ε : ℝ) (x y : Bool) : ℝ :=
  -Real.cos ((if x then α + Real.pi / 2 else α) +
    (if y then 5 * Real.pi / 4 else 3 * Real.pi / 4) - (α + ε))
```

### `PhyslibQuantumMechanics.Ramsey.record`

Record every atom with the two local discrimination channels.

```lean
def PhyslibQuantumMechanics.Ramsey.record (A B : PhyslibQuantumMechanics.AtomicBell.Readout) (α ε : ℝ) :
  PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def record (A B : Readout) (α ε : ℝ) : Fine.Table :=
  recorded A B (fringe α ε)
```

### `PhyslibQuantumMechanics.Ramsey.record_law`

```lean
theorem PhyslibQuantumMechanics.Ramsey.record_law (A B : PhyslibQuantumMechanics.AtomicBell.Readout)
  (α ε : ℝ) :
  PhyslibQuantumMechanics.Fine.Valid (PhyslibQuantumMechanics.Ramsey.record A B α ε) ∧
    PhyslibQuantumMechanics.Fine.NoSignalling (PhyslibQuantumMechanics.Ramsey.record A B α ε)
```

### `PhyslibQuantumMechanics.Ramsey.record_eq`

The recorded table is obtained from the Ramsey probabilities by
two independent local readouts, conditional on the true outcomes.

```lean
theorem PhyslibQuantumMechanics.Ramsey.record_eq (A B : PhyslibQuantumMechanics.AtomicBell.Readout)
  (α ε : ℝ) (x y a b : Bool) :
  PhyslibQuantumMechanics.Ramsey.record A B α ε x y a b =
    PhyslibQuantumMechanics.AtomicBell.observed A B
      (PhyslibQuantumMechanics.Ramsey.prob (if x = true then α + Real.pi / 2 else α)
        (if y = true then 5 * Real.pi / 4 else 3 * Real.pi / 4) (α + ε))
      (if a = true then 1 else 0) (if b = true then 1 else 0)
```

### `PhyslibQuantumMechanics.Ramsey.record_score`

The dark-time phase error multiplies the ideal contrast by cos ε.
The readout biases also produce a constant contribution to the score.

```lean
theorem PhyslibQuantumMechanics.Ramsey.record_score (A B : PhyslibQuantumMechanics.AtomicBell.Readout)
  (α ε : ℝ) :
  PhyslibQuantumMechanics.Fine.score (PhyslibQuantumMechanics.Ramsey.record A B α ε) false false =
    2 * A.offset * B.offset + 2 * √2 * A.gain * B.gain * Real.cos ε
```

### `PhyslibQuantumMechanics.Ramsey.robust`

The two integrated detuning errors may have either sign.

```lean
theorem PhyslibQuantumMechanics.Ramsey.robust (A B : PhyslibQuantumMechanics.AtomicBell.Readout)
  (hA : 0 ≤ A.gain) (hB : 0 ≤ B.gain) (α δ₁ δ₂ T₁ T₂ e₁ e₂ : ℝ) (h₁ : |δ₁ * T₁| ≤ e₁)
  (h₂ : |δ₂ * T₂| ≤ e₂) :
  2 * A.offset * B.offset + 2 * √2 * A.gain * B.gain * (1 - (e₁ + e₂) ^ 2 / 2) ≤
    PhyslibQuantumMechanics.Fine.score
      (PhyslibQuantumMechanics.Ramsey.record A B α (δ₁ * T₁ + δ₂ * T₂)) false false
```

Hypotheses:

- `hA : 0 ≤ A.gain`
- `hB : 0 ≤ B.gain`
- `h₁ : |δ₁ * T₁| ≤ e₁`
- `h₂ : |δ₂ * T₂| ≤ e₂`

### `PhyslibQuantumMechanics.Ramsey.example_violation`

Two 0.1-radian tolerances still give a violation after shelving
errors, leakage and loss at both sites.

```lean
theorem PhyslibQuantumMechanics.Ramsey.example_violation (α δ₁ δ₂ T₁ T₂ : ℝ) (h₁ : |δ₁ * T₁| ≤ 1 / 10)
  (h₂ : |δ₂ * T₂| ≤ 1 / 10) :
  2 <
    PhyslibQuantumMechanics.Fine.score
      (PhyslibQuantumMechanics.Ramsey.record PhyslibQuantumMechanics.AtomicBell.retained
        PhyslibQuantumMechanics.AtomicBell.retained α (δ₁ * T₁ + δ₂ * T₂))
      false false
```

Hypotheses:

- `h₁ : |δ₁ * T₁| ≤ 1 / 10`
- `h₂ : |δ₂ * T₂| ≤ 1 / 10`
