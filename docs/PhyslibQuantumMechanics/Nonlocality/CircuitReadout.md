# CHSH scores of noisy circuits

Module `PhyslibQuantumMechanics.Nonlocality.CircuitReadout`, source [`PhyslibQuantumMechanics/Nonlocality/CircuitReadout.lean`](../../../PhyslibQuantumMechanics/Nonlocality/CircuitReadout.lean).

Apply separate local channels to the two wires. The joint probability
includes all Kraus branches and the classical readout assignment. Each
shot contributes exactly one bitstring.

* `probability` gives all probabilities at arbitrary measurement angles.
* `score_eq` evaluates the original CHSH circuit under the local noise.
* `contrast_iff`, `dephasing_iff` and `decay_iff` specialise the score
  to symmetric bit confusion with depolarisation, random Z flips and
  spontaneous decay. The thresholds concern these settings.

### `PhyslibQuantumMechanics.Circuit.Noise.prob`

Joint recorded probability under independent local operations.

```lean
def PhyslibQuantumMechanics.Circuit.Noise.prob (A B : PhyslibQuantumMechanics.Circuit.Noise)
  (θ φ η ψ : ℝ) (a b : Bool) : ℝ
```

Definition:

```lean
def prob (θ φ η ψ : ℝ) (a b : Bool) : ℝ :=
  pair (A.measured (analyser θ φ) a) (B.measured (analyser η ψ) b)
```

### `PhyslibQuantumMechanics.Circuit.Noise.fringe`

Correlation of the recorded bits as a function of the two axes.

```lean
def PhyslibQuantumMechanics.Circuit.Noise.fringe (A B : PhyslibQuantumMechanics.Circuit.Noise)
  (θ φ η ψ : ℝ) : ℝ
```

Definition:

```lean
def fringe (θ φ η ψ : ℝ) : ℝ :=
  A.offset θ * B.offset η + A.longitudinal θ * B.longitudinal η +
    A.transverse θ * B.transverse η * cos (φ + ψ)
```

### `PhyslibQuantumMechanics.Circuit.Noise.probability`

The singles depend on the two offsets. The product of the offsets
also contributes to the two-wire correlation.

```lean
theorem PhyslibQuantumMechanics.Circuit.Noise.probability (A B : PhyslibQuantumMechanics.Circuit.Noise)
  (θ φ η ψ : ℝ) (a b : Bool) :
  A.prob B θ φ η ψ a b =
    (1 + PhyslibQuantumMechanics.Circuit.sign a * A.offset θ +
          PhyslibQuantumMechanics.Circuit.sign b * B.offset η +
        PhyslibQuantumMechanics.Circuit.sign a * PhyslibQuantumMechanics.Circuit.sign b *
          A.fringe B θ φ η ψ) /
      4
```

### `PhyslibQuantumMechanics.Circuit.Noise.table`

Actual output distribution in the four circuits.

```lean
def PhyslibQuantumMechanics.Circuit.Noise.table (A B : PhyslibQuantumMechanics.Circuit.Noise) :
  PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def table : Fine.Table := fun x y a b => prob A B (alice x) 0 (bob y) 0 a b
```

### `PhyslibQuantumMechanics.Circuit.Noise.valid`

Every output is counted.

```lean
theorem PhyslibQuantumMechanics.Circuit.Noise.valid (A B : PhyslibQuantumMechanics.Circuit.Noise) :
  PhyslibQuantumMechanics.Fine.Valid (A.table B)
```

### `PhyslibQuantumMechanics.Circuit.Noise.noSignalling`

The readout at either wire remains independent of the remote setting.

```lean
theorem PhyslibQuantumMechanics.Circuit.Noise.noSignalling (A B : PhyslibQuantumMechanics.Circuit.Noise) :
  PhyslibQuantumMechanics.Fine.NoSignalling (A.table B)
```

### `PhyslibQuantumMechanics.Circuit.Noise.corr_eq`

Compute each recorded product mean from the full table.

```lean
theorem PhyslibQuantumMechanics.Circuit.Noise.corr_eq (A B : PhyslibQuantumMechanics.Circuit.Noise)
  (x y : Bool) :
  PhyslibQuantumMechanics.Fine.corr (A.table B) x y =
    A.fringe B (PhyslibQuantumMechanics.Circuit.alice x) 0 (PhyslibQuantumMechanics.Circuit.bob y) 0
```

### `PhyslibQuantumMechanics.Circuit.Noise.score_eq`

Fixed CHSH settings, with complete decay, phase and readout errors.
Even asymmetric readout can be used directly without correcting the bits.

```lean
theorem PhyslibQuantumMechanics.Circuit.Noise.score_eq (A B : PhyslibQuantumMechanics.Circuit.Noise) :
  PhyslibQuantumMechanics.Fine.score (A.table B) false false =
    2 *
      (A.offset 0 * B.offset (Real.pi / 4) + A.longitudinal 0 * B.longitudinal (Real.pi / 4) +
        A.transverse (Real.pi / 2) * B.transverse (Real.pi / 4))
```

### `PhyslibQuantumMechanics.Circuit.Noise.clean`

Perfect wire without noise.

```lean
def PhyslibQuantumMechanics.Circuit.Noise.clean : PhyslibQuantumMechanics.Circuit.Noise
```

Definition:

```lean
def clean : Noise := ⟨0, 0, 1, 0, 0, by norm_num⟩
```

### `PhyslibQuantumMechanics.Circuit.Noise.clean_table`

The noise-free circuit is recovered cell by cell.

```lean
theorem PhyslibQuantumMechanics.Circuit.Noise.clean_table :
  PhyslibQuantumMechanics.Circuit.Noise.clean.table PhyslibQuantumMechanics.Circuit.Noise.clean =
    PhyslibQuantumMechanics.Circuit.ideal
```

### `PhyslibQuantumMechanics.Circuit.Noise.contrast_table`

No decay or Z flip, with the same readout error for both input bits
on each wire. The two wires can have different error rates.

```lean
theorem PhyslibQuantumMechanics.Circuit.Noise.contrast_table (A B : PhyslibQuantumMechanics.Circuit.Noise)
  (ha : A.decay = 0) (hb : B.decay = 0) (hp : A.phase = 0) (hq : B.phase = 0) (hu : A.up = A.down)
  (hv : B.up = B.down) :
  A.table B = PhyslibQuantumMechanics.Fine.isotropic (A.gain * B.gain * (√2 / 2))
```

Hypotheses:

- `ha : A.decay = 0`
- `hb : B.decay = 0`
- `hp : A.phase = 0`
- `hq : B.phase = 0`
- `hu : A.up = A.down`
- `hv : B.up = B.down`

### `PhyslibQuantumMechanics.Circuit.Noise.contrast_iff`

Exact locality boundary with depolarisation and symmetric readout,
including accidental reversal of the output convention.

```lean
theorem PhyslibQuantumMechanics.Circuit.Noise.contrast_iff (A B : PhyslibQuantumMechanics.Circuit.Noise)
  (ha : A.decay = 0) (hb : B.decay = 0) (hp : A.phase = 0) (hq : B.phase = 0) (hu : A.up = A.down)
  (hv : B.up = B.down) :
  A.table B ∈ PhyslibQuantumMechanics.Fine.localPolytope ↔ |A.gain * B.gain| ≤ √2 / 2
```

Hypotheses:

- `ha : A.decay = 0`
- `hb : B.decay = 0`
- `hp : A.phase = 0`
- `hq : B.phase = 0`
- `hu : A.up = A.down`
- `hv : B.up = B.down`

### `PhyslibQuantumMechanics.Circuit.Noise.dephasing`

A random Z flip of probability p on each wire only damps the
transverse part of the score.

```lean
def PhyslibQuantumMechanics.Circuit.Noise.dephasing (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
  PhyslibQuantumMechanics.Circuit.Noise
```

Definition:

```lean
def dephasing (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : Noise :=
  ⟨0, p, 1, 0, 0, by simp [hp]⟩
```

### `PhyslibQuantumMechanics.Circuit.Noise.dephasing_iff`

At a phase-flip rate of 1/2 there is no violation. For larger rates
a second violating interval appears as both flips become deterministic.

```lean
theorem PhyslibQuantumMechanics.Circuit.Noise.dephasing_iff (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
  2 <
      PhyslibQuantumMechanics.Fine.score
        ((PhyslibQuantumMechanics.Circuit.Noise.dephasing p hp).table
          (PhyslibQuantumMechanics.Circuit.Noise.dephasing p hp))
        false false ↔
    √2 - 1 < (1 - 2 * p) ^ 2
```

Hypotheses:

- `hp : p ∈ Set.Icc 0 1`

### `PhyslibQuantumMechanics.Circuit.Noise.damping`

Pure amplitude damping with probability γ on the excited state.

```lean
def PhyslibQuantumMechanics.Circuit.Noise.damping (γ : ℝ) (hγ : γ ∈ Set.Icc 0 1) :
  PhyslibQuantumMechanics.Circuit.Noise
```

Definition:

```lean
def damping (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) : Noise :=
  ⟨γ, 0, 1, 0, 0, by simp [hγ]⟩
```

### `PhyslibQuantumMechanics.Circuit.Noise.decay_iff`

Equal amplitude damping on the two wires gives the quadratic
threshold 2γ² − 3γ + 2 > √2 for this CHSH orientation.

```lean
theorem PhyslibQuantumMechanics.Circuit.Noise.decay_iff (γ : ℝ) (hγ : γ ∈ Set.Icc 0 1) :
  2 <
      PhyslibQuantumMechanics.Fine.score
        ((PhyslibQuantumMechanics.Circuit.Noise.damping γ hγ).table
          (PhyslibQuantumMechanics.Circuit.Noise.damping γ hγ))
        false false ↔
    √2 < 2 * γ ^ 2 - 3 * γ + 2
```

Hypotheses:

- `hγ : γ ∈ Set.Icc 0 1`
