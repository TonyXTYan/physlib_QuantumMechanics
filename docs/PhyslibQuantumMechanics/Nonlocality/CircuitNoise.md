# Noisy local operations and asymmetric computational readout

Module `PhyslibQuantumMechanics.Nonlocality.CircuitNoise`, source [`PhyslibQuantumMechanics/Nonlocality/CircuitNoise.lean`](../../../PhyslibQuantumMechanics/Nonlocality/CircuitNoise.lean).

Each circuit wire undergoes amplitude damping and a random Pauli Z
before analysis. Next, a depolarising channel can replace the qubit by
the maximally mixed state. The final classical readout can confuse zero
with one and vice versa at different rates.

* `kraus_complete` checks trace preservation for both phase branches.
* `damped_eq` gives the effective measurement after the Kraus sums.
* `measured_eq` reduces each recorded effect to an offset, longitudinal
  response and transverse response. `pair_nonneg` follows directly from
  the Born weights for pairs of branches.

All channel parameters describe local operations independent between
wires. A correlated gate error need not admit this description.

### `PhyslibQuantumMechanics.Circuit.blend`

Sum two effects with real weights.

```lean
def PhyslibQuantumMechanics.Circuit.blend (r s : ℝ) (A B : PhyslibQuantumMechanics.Circuit.Effect) :
  PhyslibQuantumMechanics.Circuit.Effect
```

Definition:

```lean
def blend (r s : ℝ) (A B : Effect) : Effect :=
  ⟨r * A.d₀ + s * B.d₀, r * A.d₁ + s * B.d₁, r * A.cross + s * B.cross⟩
```

### `PhyslibQuantumMechanics.Circuit.Built`

Effects formed from output rows by summing nonnegative branch weights.

```lean
inductive PhyslibQuantumMechanics.Circuit.Built : PhyslibQuantumMechanics.Circuit.Effect → Prop
```

Definition:

```lean
inductive Built : Effect → Prop
  | gate (U : Gate) (a : Bool) : Built (row U a)
  | mix {A B : Effect} {r s : ℝ} (hA : Built A) (hB : Built B)
      (hr : 0 ≤ r) (hs : 0 ≤ s) : Built (blend r s A B)
```

### `PhyslibQuantumMechanics.Circuit.blend_left`

Local branches add as probabilities on Alice's wire.

```lean
theorem PhyslibQuantumMechanics.Circuit.blend_left (r s : ℝ)
  (A B C : PhyslibQuantumMechanics.Circuit.Effect) :
  PhyslibQuantumMechanics.Circuit.pair (PhyslibQuantumMechanics.Circuit.blend r s A B) C =
    r * PhyslibQuantumMechanics.Circuit.pair A C + s * PhyslibQuantumMechanics.Circuit.pair B C
```

### `PhyslibQuantumMechanics.Circuit.blend_right`

Local branches add as probabilities on Bob's wire.

```lean
theorem PhyslibQuantumMechanics.Circuit.blend_right (r s : ℝ)
  (A B C : PhyslibQuantumMechanics.Circuit.Effect) :
  PhyslibQuantumMechanics.Circuit.pair C (PhyslibQuantumMechanics.Circuit.blend r s A B) =
    r * PhyslibQuantumMechanics.Circuit.pair C A + s * PhyslibQuantumMechanics.Circuit.pair C B
```

### `PhyslibQuantumMechanics.Circuit.pair_nonneg`

No extra positivity hypothesis on the joint probability is needed.

```lean
theorem PhyslibQuantumMechanics.Circuit.pair_nonneg {A B : PhyslibQuantumMechanics.Circuit.Effect}
  (hA : PhyslibQuantumMechanics.Circuit.Built A) (hB : PhyslibQuantumMechanics.Circuit.Built B) :
  0 ≤ PhyslibQuantumMechanics.Circuit.pair A B
```

Hypotheses:

- `hA : PhyslibQuantumMechanics.Circuit.Built A`
- `hB : PhyslibQuantumMechanics.Circuit.Built B`

### `PhyslibQuantumMechanics.Circuit.Noise`

Local channel parameters, common to both settings.

```lean
structure PhyslibQuantumMechanics.Circuit.Noise : Type
```

Definition:

```lean
structure Noise where
  /-- Decay probability from one to zero. -/
  decay : ℝ
  /-- Phase-flip probability. At 1/2 the coherence vanishes. -/
  phase : ℝ
  /-- Probability of retaining the qubit instead of replacing by I/2. -/
  keep : ℝ
  /-- Conditional probability of recording one on input zero. -/
  up : ℝ
  /-- Conditional probability of recording zero on input one. -/
  down : ℝ
  /-- All five rates are probabilities. -/
  rates : decay ∈ Set.Icc (0 : ℝ) 1 ∧ phase ∈ Set.Icc (0 : ℝ) 1 ∧
    keep ∈ Set.Icc (0 : ℝ) 1 ∧ up ∈ Set.Icc (0 : ℝ) 1 ∧ down ∈ Set.Icc (0 : ℝ) 1
```

### `PhyslibQuantumMechanics.Circuit.Noise.stay`

The no-jump Kraus matrix followed by a possible Z flip.

```lean
def PhyslibQuantumMechanics.Circuit.Noise.stay (N : PhyslibQuantumMechanics.Circuit.Noise) (z : Bool) :
  PhyslibQuantumMechanics.Circuit.Gate
```

Definition:

```lean
def stay (z : Bool) : Gate :=
  !![1, 0; 0, ((sign z * √(1 - N.decay) : ℝ) : ℂ)]
```

### `PhyslibQuantumMechanics.Circuit.Noise.jump`

Decay takes the excited state to the ground state. A subsequent Z
does not change this branch.

```lean
def PhyslibQuantumMechanics.Circuit.Noise.jump (N : PhyslibQuantumMechanics.Circuit.Noise) :
  PhyslibQuantumMechanics.Circuit.Gate
```

Definition:

```lean
def jump : Gate := !![0, (√N.decay : ℂ); 0, 0]
```

### `PhyslibQuantumMechanics.Circuit.Noise.kraus_complete`

Each of the two phase choices gives a complete instrument.

```lean
theorem PhyslibQuantumMechanics.Circuit.Noise.kraus_complete (N : PhyslibQuantumMechanics.Circuit.Noise)
  (z : Bool) : Matrix.conjTranspose (N.stay z) * N.stay z + Matrix.conjTranspose N.jump * N.jump = 1
```

### `PhyslibQuantumMechanics.Circuit.Noise.branch`

Both decay outcomes contribute to the measurement.

```lean
def PhyslibQuantumMechanics.Circuit.Noise.branch (N : PhyslibQuantumMechanics.Circuit.Noise)
  (U : PhyslibQuantumMechanics.Circuit.Gate) (a z : Bool) : PhyslibQuantumMechanics.Circuit.Effect
```

Definition:

```lean
def branch (U : Gate) (a z : Bool) : Effect :=
  blend 1 1 (row (U * N.stay z) a) (row (U * N.jump) a)
```

### `PhyslibQuantumMechanics.Circuit.Noise.damped`

The relative phase is reversed with the prescribed probability.

```lean
def PhyslibQuantumMechanics.Circuit.Noise.damped (N : PhyslibQuantumMechanics.Circuit.Noise)
  (U : PhyslibQuantumMechanics.Circuit.Gate) (a : Bool) : PhyslibQuantumMechanics.Circuit.Effect
```

Definition:

```lean
def damped (U : Gate) (a : Bool) : Effect :=
  blend (1 - N.phase) N.phase (N.branch U a false) (N.branch U a true)
```

### `PhyslibQuantumMechanics.Circuit.Noise.damped_eq`

The two decay branches add incoherently and the random phase
multiplies the remaining coherence by 1 − 2p.

```lean
theorem PhyslibQuantumMechanics.Circuit.Noise.damped_eq (N : PhyslibQuantumMechanics.Circuit.Noise)
  (U : PhyslibQuantumMechanics.Circuit.Gate) (a : Bool) :
  N.damped U a =
    { d₀ := (PhyslibQuantumMechanics.Circuit.row U a).d₀,
      d₁ :=
        (1 - N.decay) * (PhyslibQuantumMechanics.Circuit.row U a).d₁ +
          N.decay * (PhyslibQuantumMechanics.Circuit.row U a).d₀,
      cross :=
        ↑((1 - 2 * N.phase) * √(1 - N.decay)) * (PhyslibQuantumMechanics.Circuit.row U a).cross }
```

### `PhyslibQuantumMechanics.Circuit.Noise.fair`

Complete local depolarisation gives a fair bit on any projective readout.

```lean
def PhyslibQuantumMechanics.Circuit.Noise.fair : PhyslibQuantumMechanics.Circuit.Effect
```

Definition:

```lean
def fair : Effect := blend (1 / 2) (1 / 2) (row 1 false) (row 1 true)
```

### `PhyslibQuantumMechanics.Circuit.Noise.physical`

With probability 1 − keep, replace by a maximally mixed qubit.

```lean
def PhyslibQuantumMechanics.Circuit.Noise.physical (N : PhyslibQuantumMechanics.Circuit.Noise)
  (U : PhyslibQuantumMechanics.Circuit.Gate) (a : Bool) : PhyslibQuantumMechanics.Circuit.Effect
```

Definition:

```lean
def physical (U : Gate) (a : Bool) : Effect :=
  blend N.keep (1 - N.keep) (N.damped U a) fair
```

### `PhyslibQuantumMechanics.Circuit.Noise.measured`

The measured output is one bit on every trial.

```lean
def PhyslibQuantumMechanics.Circuit.Noise.measured (N : PhyslibQuantumMechanics.Circuit.Noise)
  (U : PhyslibQuantumMechanics.Circuit.Gate) (a : Bool) : PhyslibQuantumMechanics.Circuit.Effect
```

Definition:

```lean
def measured (U : Gate) (a : Bool) : Effect :=
  blend (if a then N.up else 1 - N.up) (if a then 1 - N.down else N.down)
    (N.physical U false) (N.physical U true)
```

### `PhyslibQuantumMechanics.Circuit.Noise.built`

All coefficients used in the sum of local branches are nonnegative.

```lean
theorem PhyslibQuantumMechanics.Circuit.Noise.built (N : PhyslibQuantumMechanics.Circuit.Noise)
  (U : PhyslibQuantumMechanics.Circuit.Gate) (a : Bool) :
  PhyslibQuantumMechanics.Circuit.Built (N.measured U a)
```

### `PhyslibQuantumMechanics.Circuit.Noise.gain`

Net multiplier for a centred bit before classical readout bias.

```lean
def PhyslibQuantumMechanics.Circuit.Noise.gain (N : PhyslibQuantumMechanics.Circuit.Noise) : ℝ
```

Definition:

```lean
def gain : ℝ := N.keep * (1 - N.up - N.down)
```

### `PhyslibQuantumMechanics.Circuit.Noise.offset`

Signed mean on a maximally mixed input at polar angle θ.

```lean
def PhyslibQuantumMechanics.Circuit.Noise.offset (N : PhyslibQuantumMechanics.Circuit.Noise) (θ : ℝ) : ℝ
```

Definition:

```lean
def offset (θ : ℝ) : ℝ := N.down - N.up + N.gain * N.decay * cos θ
```

### `PhyslibQuantumMechanics.Circuit.Noise.longitudinal`

Longitudinal response to Z at polar angle θ.

```lean
def PhyslibQuantumMechanics.Circuit.Noise.longitudinal (N : PhyslibQuantumMechanics.Circuit.Noise)
  (θ : ℝ) : ℝ
```

Definition:

```lean
def longitudinal (θ : ℝ) : ℝ := N.gain * (1 - N.decay) * cos θ
```

### `PhyslibQuantumMechanics.Circuit.Noise.transverse`

Transverse response at polar angle θ.

```lean
def PhyslibQuantumMechanics.Circuit.Noise.transverse (N : PhyslibQuantumMechanics.Circuit.Noise)
  (θ : ℝ) : ℝ
```

Definition:

```lean
def transverse (θ : ℝ) : ℝ := N.gain * (1 - 2 * N.phase) * √(1 - N.decay) * sin θ
```

### `PhyslibQuantumMechanics.Circuit.Noise.measured_eq`

Effective measurement coefficients including the offset from decay
and readout asymmetry.

```lean
theorem PhyslibQuantumMechanics.Circuit.Noise.measured_eq (N : PhyslibQuantumMechanics.Circuit.Noise)
  (θ φ : ℝ) (a : Bool) :
  N.measured (PhyslibQuantumMechanics.Circuit.analyser θ φ) a =
    { d₀ := (1 + PhyslibQuantumMechanics.Circuit.sign a * (N.offset θ + N.longitudinal θ)) / 2,
      d₁ := (1 + PhyslibQuantumMechanics.Circuit.sign a * (N.offset θ - N.longitudinal θ)) / 2,
      cross :=
        ↑(PhyslibQuantumMechanics.Circuit.sign a * N.transverse θ / 2) *
          PhyslibQuantumMechanics.Bragg.ph φ }
```
