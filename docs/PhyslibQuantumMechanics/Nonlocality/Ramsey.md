# Ramsey analysis of two entangled internal states

Module `PhyslibQuantumMechanics.Nonlocality.Ramsey`, source [`PhyslibQuantumMechanics/Nonlocality/Ramsey.lean`](../../../PhyslibQuantumMechanics/Nonlocality/Ramsey.lean).

Two selected sublevels per atom define a qubit. Before separation a
common interaction proportional to X ⊗ Y prepares the pair. During the
dark interval each atom accumulates a local relative phase. Independent
resonant microwave π/2 pulses turn the phases into populations. The
Hamiltonian during each pulse is the effective two-level Hamiltonian
of `Bragg.ham` with the port indices now labelling internal states.

* `prepare` and `delay_evol` derive the state and free evolution with ℏ = 1.
* `microwave` gives the resonant analysis pulse as a matrix exponential.
* `sequence` proves equality of all joint probabilities with the
  momentum experiment after adding the two local phases.
* `score` gives the signed score at the four ideal settings.

The interaction and the restriction to two isolated levels are assumptions.
The calculation uses a rotating frame. The drive is constant during each
pulse and the atoms evolve independently after preparation.

### `PhyslibQuantumMechanics.Ramsey.coupling`

Generator of the entangling interaction, before multiplication
by the coupling strength.

```lean
def PhyslibQuantumMechanics.Ramsey.coupling :
  PhyslibQuantumMechanics.Bell.PairState →L[ℂ] PhyslibQuantumMechanics.Bell.PairState
```

Definition:

```lean
def coupling : Bell.PairState →L[ℂ] Bell.PairState :=
  LinearMap.toContinuousLinearMap (Matrix.toLin'
    (axisMatrix 1 0 0 ⊗ₖ axisMatrix 0 1 0))
```

### `PhyslibQuantumMechanics.Ramsey.coupling_square`

```lean
theorem PhyslibQuantumMechanics.Ramsey.coupling_square :
  PhyslibQuantumMechanics.Ramsey.coupling * PhyslibQuantumMechanics.Ramsey.coupling = 1
```

### `PhyslibQuantumMechanics.Ramsey.prepare`

Entangling area π/4 sends |00⟩ to (|00⟩ + |11⟩)/√2.

```lean
theorem PhyslibQuantumMechanics.Ramsey.prepare {g t : ℝ} (h : g * t = Real.pi / 4) :
  (PhyslibQuantumMechanics.Dynamics.evol 1 (↑g • PhyslibQuantumMechanics.Ramsey.coupling) t)
      (PhyslibQuantumMechanics.SpinBell.aligned 0) =
    PhyslibQuantumMechanics.SpinBell.pair PhyslibQuantumMechanics.SpinBell.Kind.phiPlus
```

Hypotheses:

- `h : g * t = Real.pi / 4`

### `PhyslibQuantumMechanics.Ramsey.free`

Angular frequencies relative to level 0 are 0 and −δ.

```lean
def PhyslibQuantumMechanics.Ramsey.free («δ» : ℝ) :
  PhyslibQuantumMechanics.SpinHalf.State →L[ℂ] PhyslibQuantumMechanics.SpinHalf.State
```

Definition:

```lean
def free (δ : ℝ) : State →L[ℂ] State :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (diagonal ![(0 : ℂ), -δ]))
```

### `PhyslibQuantumMechanics.Ramsey.delay`

Delay in the rotating frame.

```lean
def PhyslibQuantumMechanics.Ramsey.delay (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ
```

Definition:

```lean
def delay (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, ph α]
```

### `PhyslibQuantumMechanics.Ramsey.delay_evol`

The relative phase grows at the signed detuning δ.

```lean
theorem PhyslibQuantumMechanics.Ramsey.delay_evol («δ» t : ℝ) (v : PhyslibQuantumMechanics.SpinHalf.State) :
  (PhyslibQuantumMechanics.Dynamics.evol 1 (PhyslibQuantumMechanics.Ramsey.free «δ») t) v =
    (PhyslibQuantumMechanics.Ramsey.delay («δ» * t)).mulVec v
```

### `PhyslibQuantumMechanics.Ramsey.microwave`

A square effective microwave drive at phase a, resonant during
the pulse, with Rabi frequency Ω and duration t.

```lean
theorem PhyslibQuantumMechanics.Ramsey.microwave {Ω t : ℝ} (h : 0 < Ω) (ht : Ω * t = Real.pi / 2) (a : ℝ)
  (v : PhyslibQuantumMechanics.SpinHalf.State) :
  (PhyslibQuantumMechanics.Dynamics.evol 1 (PhyslibQuantumMechanics.Bragg.ham 1 Ω 0 a) t) v =
    (PhyslibQuantumMechanics.Bragg.splitter a).mulVec v
```

Hypotheses:

- `h : 0 < Ω`
- `ht : Ω * t = Real.pi / 2`

### `PhyslibQuantumMechanics.Ramsey.dark_pair`

Independent dark intervals add their phases on the |11⟩ component.

```lean
theorem PhyslibQuantumMechanics.Ramsey.dark_pair (α β : ℝ) :
  (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (PhyslibQuantumMechanics.Ramsey.delay α)
          (PhyslibQuantumMechanics.Ramsey.delay β)).mulVec
      (PhyslibQuantumMechanics.SpinBell.pair PhyslibQuantumMechanics.SpinBell.Kind.phiPlus) =
    PhyslibQuantumMechanics.Bell.momentumPair (α + β)
```

### `PhyslibQuantumMechanics.Ramsey.prob`

Joint populations after two analysis pulses with total free phase α.

```lean
def PhyslibQuantumMechanics.Ramsey.prob (a b α : ℝ) : Fin 2 → Fin 2 → ℝ
```

Definition:

```lean
def prob (a b α : ℝ) : Fin 2 → Fin 2 → ℝ :=
  Bell.outProb (splitter a) (splitter b)
    ((delay α ⊗ₖ delay 0) *ᵥ SpinBell.pair .phiPlus)
```

### `PhyslibQuantumMechanics.Ramsey.prob_eq`

```lean
theorem PhyslibQuantumMechanics.Ramsey.prob_eq (a b α : ℝ) (i j : Fin 2) :
  PhyslibQuantumMechanics.Ramsey.prob a b α i j =
    PhyslibQuantumMechanics.Bell.outProb (PhyslibQuantumMechanics.Bragg.splitter a)
      (PhyslibQuantumMechanics.Bragg.splitter b) (PhyslibQuantumMechanics.Bell.momentumPair α) i j
```

### `PhyslibQuantumMechanics.Ramsey.sequence`

Full pulse sequence from the prepared pair. Both local delays may
be nonzero. Each station measures its own output level.

```lean
theorem PhyslibQuantumMechanics.Ramsey.sequence {g t ΩA ΩB tA tB : ℝ} (h : g * t = Real.pi / 4)
  (hA : 0 < ΩA) (hB : 0 < ΩB) (ha : ΩA * tA = Real.pi / 2) (hb : ΩB * tB = Real.pi / 2)
  (a b α β : ℝ) :
  PhyslibQuantumMechanics.Bell.outProb
      (PhyslibQuantumMechanics.Bragg.pulse ΩA 0 a tA * PhyslibQuantumMechanics.Ramsey.delay α)
      (PhyslibQuantumMechanics.Bragg.pulse ΩB 0 b tB * PhyslibQuantumMechanics.Ramsey.delay β)
      ((PhyslibQuantumMechanics.Dynamics.evol 1 (↑g • PhyslibQuantumMechanics.Ramsey.coupling) t)
        (PhyslibQuantumMechanics.SpinBell.aligned 0)) =
    PhyslibQuantumMechanics.Ramsey.prob a b (α + β)
```

Hypotheses:

- `h : g * t = Real.pi / 4`
- `hA : 0 < ΩA`
- `hB : 0 < ΩB`
- `ha : ΩA * tA = Real.pi / 2`
- `hb : ΩB * tB = Real.pi / 2`

### `PhyslibQuantumMechanics.Ramsey.pop`

```lean
theorem PhyslibQuantumMechanics.Ramsey.pop (a b α : ℝ) :
  PhyslibQuantumMechanics.Ramsey.prob a b α =
    PhyslibQuantumMechanics.AtomicBell.fair (-Real.cos (a + b - α))
```

### `PhyslibQuantumMechanics.Ramsey.score`

```lean
theorem PhyslibQuantumMechanics.Ramsey.score (α : ℝ) :
  PhyslibQuantumMechanics.Bell.bellS
      (fun a b => PhyslibQuantumMechanics.Bell.corr (PhyslibQuantumMechanics.Ramsey.prob a b α)) α
      (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) =
    2 * √2
```
