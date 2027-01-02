# Trapped-ion CHSH with state-selective fluorescence

Module `PhyslibQuantumMechanics.Nonlocality.IonBell`, source [`PhyslibQuantumMechanics/Nonlocality/IonBell.lean`](../../../PhyslibQuantumMechanics/Nonlocality/IonBell.lean).

Use equatorial carrier rotations with azimuths 0 and π/2 for Alice and
−π/4 and π/4 for Bob. The two readouts act independently conditional
on the true spin bits. Fluorescence above a fixed threshold gives false
(+1), every other result gives true (−1), including missing ions.

* `from_pulses` derives all sixteen recorded probabilities from both
  motional sidebands, the four carrier phases and the readout channels.
* `local_iff` is exact for this table including biased readouts.
* `optimal` proves optimality among equatorial analysers for nonnegative
  contrast, gain product and offset product.

An isolated common mode is assumed during preparation. Independent
analysis pulses, separate readouts and causal separation are distinct
experimental requirements. None follows from a score.

### `PhyslibQuantumMechanics.IonBell.fringe`

Equatorial correlation before fluorescence at carrier phases p and q.

```lean
def PhyslibQuantumMechanics.IonBell.fringe (θ φ p q : ℝ) : ℝ
```

Definition:

```lean
def fringe (θ φ p q : ℝ) : ℝ := contrast θ φ * cos (p + q)
```

### `PhyslibQuantumMechanics.IonBell.fair_eq`

Conditional probability after a fixed pair of carrier rotations.

```lean
theorem PhyslibQuantumMechanics.IonBell.fair_eq (θ φ p q : ℝ) (a b : Bool) :
  PhyslibQuantumMechanics.AtomicBell.fair (PhyslibQuantumMechanics.IonBell.fringe θ φ p q)
      (PhyslibQuantumMechanics.Circuit.index a) (PhyslibQuantumMechanics.Circuit.index b) =
    PhyslibQuantumMechanics.IonBell.prob θ φ (Real.pi / 2) p (Real.pi / 2) q a b
```

### `PhyslibQuantumMechanics.IonBell.table`

Alice uses the X and Y axes. Bob bisects the corresponding axes
after the Y reflection of the Bell pair.

```lean
def PhyslibQuantumMechanics.IonBell.table (A B : PhyslibQuantumMechanics.AtomicBell.Readout) (θ φ : ℝ) :
  PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def table (A B : Readout) (θ φ : ℝ) : Fine.Table :=
  recorded A B (fun x y => fringe θ φ (Circuit.alice x) (-Circuit.bob y))
```

### `PhyslibQuantumMechanics.IonBell.from_pulses`

The operational table comes from local discrimination of the spin
outcomes, including both phonon numbers and both negative decisions.

```lean
theorem PhyslibQuantumMechanics.IonBell.from_pulses (A B : PhyslibQuantumMechanics.AtomicBell.Readout)
  (ΩA tA ΩB tB : ℝ) (x y a b : Bool) :
  PhyslibQuantumMechanics.IonBell.table A B (ΩA * tA / 2) (ΩB * tB / 2) x y a b =
    ∑ r,
      ∑ s,
        PhyslibQuantumMechanics.IonBell.traceMode
              (PhyslibQuantumMechanics.Circuit.analyser (Real.pi / 2)
                (PhyslibQuantumMechanics.Circuit.alice x))
              (PhyslibQuantumMechanics.Circuit.analyser (Real.pi / 2)
                (-PhyslibQuantumMechanics.Circuit.bob y))
              (PhyslibQuantumMechanics.IonBell.sequence ΩA tA ΩB tB) r s *
            A.channel (PhyslibQuantumMechanics.Circuit.index r)
              (PhyslibQuantumMechanics.Circuit.index a) *
          B.channel (PhyslibQuantumMechanics.Circuit.index s)
            (PhyslibQuantumMechanics.Circuit.index b)
```

### `PhyslibQuantumMechanics.IonBell.valid`

```lean
theorem PhyslibQuantumMechanics.IonBell.valid (A B : PhyslibQuantumMechanics.AtomicBell.Readout) (θ φ : ℝ) :
  PhyslibQuantumMechanics.Fine.Valid (PhyslibQuantumMechanics.IonBell.table A B θ φ)
```

### `PhyslibQuantumMechanics.IonBell.no_signal`

```lean
theorem PhyslibQuantumMechanics.IonBell.no_signal (A B : PhyslibQuantumMechanics.AtomicBell.Readout)
  (θ φ : ℝ) :
  PhyslibQuantumMechanics.Fine.NoSignalling (PhyslibQuantumMechanics.IonBell.table A B θ φ)
```

### `PhyslibQuantumMechanics.IonBell.ideal`

Closing the bus and using ideal discrimination recovers the circuit
bitstring law without any conditioning on detection or on the mode.

```lean
theorem PhyslibQuantumMechanics.IonBell.ideal :
  PhyslibQuantumMechanics.IonBell.table PhyslibQuantumMechanics.AtomicBell.Readout.ideal
      PhyslibQuantumMechanics.AtomicBell.Readout.ideal (Real.pi / 4) (Real.pi / 2) =
    PhyslibQuantumMechanics.Circuit.ideal
```

### `PhyslibQuantumMechanics.IonBell.facet`

All four signed facets. Only the intended facet contains a coherent
contribution. All receive the same bias from the two instruments.

```lean
theorem PhyslibQuantumMechanics.IonBell.facet (A B : PhyslibQuantumMechanics.AtomicBell.Readout) (θ φ : ℝ)
  (x y : Bool) :
  PhyslibQuantumMechanics.Fine.score (PhyslibQuantumMechanics.IonBell.table A B θ φ) x y =
    2 * A.offset * B.offset +
      if (x || y) = true then 0
      else 2 * √2 * A.gain * B.gain * PhyslibQuantumMechanics.IonBell.contrast θ φ
```

### `PhyslibQuantumMechanics.IonBell.score`

Exact signed score at the chosen phases.

```lean
theorem PhyslibQuantumMechanics.IonBell.score (A B : PhyslibQuantumMechanics.AtomicBell.Readout) (θ φ : ℝ) :
  PhyslibQuantumMechanics.Fine.score (PhyslibQuantumMechanics.IonBell.table A B θ φ) false false =
    2 * A.offset * B.offset +
      2 * √2 * A.gain * B.gain * PhyslibQuantumMechanics.IonBell.contrast θ φ
```

### `PhyslibQuantumMechanics.IonBell.local_iff`

Characterisation by all eight CHSH inequalities for the four settings.

```lean
theorem PhyslibQuantumMechanics.IonBell.local_iff (A B : PhyslibQuantumMechanics.AtomicBell.Readout)
  (θ φ : ℝ) :
  PhyslibQuantumMechanics.IonBell.table A B θ φ ∈ PhyslibQuantumMechanics.Fine.localPolytope ↔
    |A.offset * B.offset + √2 * A.gain * B.gain * PhyslibQuantumMechanics.IonBell.contrast θ φ| ≤ 1
```

### `PhyslibQuantumMechanics.IonBell.no_transfer`

Omitting the red pulse leaves a perfectly distinguishable motional
record and gives a local model, even with biased instruments.

```lean
theorem PhyslibQuantumMechanics.IonBell.no_transfer (A B : PhyslibQuantumMechanics.AtomicBell.Readout)
  (θ : ℝ) :
  PhyslibQuantumMechanics.IonBell.table A B θ 0 ∈ PhyslibQuantumMechanics.Fine.localPolytope
```

### `PhyslibQuantumMechanics.IonBell.observedCorr`

Expected product at arbitrary equatorial phases after both readouts.

```lean
def PhyslibQuantumMechanics.IonBell.observedCorr (A B : PhyslibQuantumMechanics.AtomicBell.Readout)
  (θ φ p q : ℝ) : ℝ
```

Definition:

```lean
def observedCorr (A B : Readout) (θ φ p q : ℝ) : ℝ :=
  Bell.corr (observed A B (fair (fringe θ φ p q)))
```

### `PhyslibQuantumMechanics.IonBell.optimal`

For nonnegative contrast and gains of like sign, and with biases
of like sign, the four phases maximise the absolute equatorial score.

```lean
theorem PhyslibQuantumMechanics.IonBell.optimal (A B : PhyslibQuantumMechanics.AtomicBell.Readout) (θ φ : ℝ)
  (hv : 0 ≤ PhyslibQuantumMechanics.IonBell.contrast θ φ) (hg : 0 ≤ A.gain * B.gain)
  (hb : 0 ≤ A.offset * B.offset) (p p' q q' : ℝ) :
  |PhyslibQuantumMechanics.Bell.bellS (PhyslibQuantumMechanics.IonBell.observedCorr A B θ φ) p p' q
        q'| ≤
    PhyslibQuantumMechanics.Fine.score (PhyslibQuantumMechanics.IonBell.table A B θ φ) false false
```

Hypotheses:

- `hv : 0 ≤ PhyslibQuantumMechanics.IonBell.contrast θ φ`
- `hg : 0 ≤ A.gain * B.gain`
- `hb : 0 ≤ A.offset * B.offset`

### `PhyslibQuantumMechanics.IonBell.readout`

Survival probability 99%, followed by a threshold decision with
bright trigger probability 98% and dark trigger probability 1%. Any
positive decision is recorded once, irrespective of the photon count.

```lean
def PhyslibQuantumMechanics.IonBell.readout : PhyslibQuantumMechanics.AtomicBell.Readout
```

Definition:

```lean
def readout : Readout :=
  calibrated.impaired ⟨99 / 100, by constructor <;> norm_num⟩
    ⟨0, by constructor <;> norm_num⟩ ⟨0, by constructor <;> norm_num⟩
```

### `PhyslibQuantumMechanics.IonBell.shifted`

Blue and red half-area errors ε and δ relative to π/4 and π/2.

```lean
theorem PhyslibQuantumMechanics.IonBell.shifted (ε «δ» : ℝ) :
  PhyslibQuantumMechanics.IonBell.contrast (Real.pi / 4 + ε) (Real.pi / 2 + «δ») =
    Real.cos (2 * ε) * Real.cos «δ»
```

### `PhyslibQuantumMechanics.IonBell.robust`

Uniform guarantee at the stated fluorescence calibration. The two
half-area tolerances need no distribution or independence assumption.

```lean
theorem PhyslibQuantumMechanics.IonBell.robust {ε «δ» : ℝ} (he : |ε| ≤ 1 / 20) (hd : |«δ»| ≤ 1 / 10) :
  82 / 100 ≤
    PhyslibQuantumMechanics.CHSH.Settings.uniform.game
      (PhyslibQuantumMechanics.IonBell.table PhyslibQuantumMechanics.IonBell.readout
        PhyslibQuantumMechanics.IonBell.readout (Real.pi / 4 + ε) (Real.pi / 2 + «δ»))
```

Hypotheses:

- `he : |ε| ≤ 1 / 20`
- `hd : |«δ»| ≤ 1 / 10`

### `PhyslibQuantumMechanics.IonBell.design`

Both errors at their positive limits, every trial kept.

```lean
def PhyslibQuantumMechanics.IonBell.design : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def design : Fine.Table := table readout readout (π / 4 + 1 / 20) (π / 2 + 1 / 10)
```

### `PhyslibQuantumMechanics.IonBell.design_valid`

```lean
theorem PhyslibQuantumMechanics.IonBell.design_valid :
  PhyslibQuantumMechanics.Fine.Valid PhyslibQuantumMechanics.IonBell.design
```

### `PhyslibQuantumMechanics.IonBell.design_win`

This particular all-trial design can use the same win floor as the
photon monitor.

```lean
theorem PhyslibQuantumMechanics.IonBell.design_win :
  81 / 100 ≤
    PhyslibQuantumMechanics.CHSH.Settings.uniform.game PhyslibQuantumMechanics.IonBell.design
```
