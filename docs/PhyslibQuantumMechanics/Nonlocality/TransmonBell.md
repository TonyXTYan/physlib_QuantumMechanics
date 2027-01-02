# A Bell experiment with finite relaxation and coherence times

Module `PhyslibQuantumMechanics.Nonlocality.TransmonBell`, source [`PhyslibQuantumMechanics/Nonlocality/TransmonBell.lean`](../../../PhyslibQuantumMechanics/Nonlocality/TransmonBell.lean).

* `fixed_local` tests all eight facets at the original circuit angles.
* `switch_plane` exhibits a local table and a violating table for the same
  decaying pair. The new analysers avoid Z completely.
* `window_win` gives a uniform lower bound throughout a calibration window.
  The two idles need not have matching lifetimes, delays or readout errors.

### `PhyslibQuantumMechanics.Transmon.Idle.fixed`

Keep the four original rotation circuits.

```lean
def PhyslibQuantumMechanics.Transmon.Idle.fixed (A B : PhyslibQuantumMechanics.Transmon.Idle) :
  PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def fixed : Fine.Table := A.wire.table B.wire
```

### `PhyslibQuantumMechanics.Transmon.Idle.fixed_valid`

```lean
theorem PhyslibQuantumMechanics.Transmon.Idle.fixed_valid (A B : PhyslibQuantumMechanics.Transmon.Idle) :
  PhyslibQuantumMechanics.Fine.Valid (A.fixed B)
```

### `PhyslibQuantumMechanics.Transmon.Idle.fixed_score`

```lean
theorem PhyslibQuantumMechanics.Transmon.Idle.fixed_score (A B : PhyslibQuantumMechanics.Transmon.Idle) :
  PhyslibQuantumMechanics.Fine.score (A.fixed B) false false = √2 * (A.zz B + A.xx B)
```

### `PhyslibQuantumMechanics.Transmon.Idle.fixed_local`

Exact criterion for a local model of the fixed four experiments.
The bias in the singles is retained.

```lean
theorem PhyslibQuantumMechanics.Transmon.Idle.fixed_local (A B : PhyslibQuantumMechanics.Transmon.Idle) :
  A.fixed B ∈ PhyslibQuantumMechanics.Fine.localPolytope ↔ A.zz B + A.xx B ≤ √2
```

### `PhyslibQuantumMechanics.Transmon.Idle.fresh`

No idle and perfect binary readout.

```lean
def PhyslibQuantumMechanics.Transmon.Idle.fresh : PhyslibQuantumMechanics.Transmon.Idle
```

Definition:

```lean
def fresh : Idle := ⟨0,0,0,by norm_num,by norm_num,by norm_num⟩
```

### `PhyslibQuantumMechanics.Transmon.Idle.ideal`

```lean
theorem PhyslibQuantumMechanics.Transmon.Idle.ideal :
  PhyslibQuantumMechanics.Transmon.Idle.fresh.fixed PhyslibQuantumMechanics.Transmon.Idle.fresh =
    PhyslibQuantumMechanics.Circuit.ideal
```

### `PhyslibQuantumMechanics.Transmon.Idle.delayed`

Only energy relaxation, at t/T₁ = −log(0.72) on each wire.
Coherence is then limited by relaxation, so T₂ = 2T₁.

```lean
def PhyslibQuantumMechanics.Transmon.Idle.delayed : PhyslibQuantumMechanics.Transmon.Idle
```

Definition:

```lean
def delayed : Idle :=
  ⟨-log 0.72, -log 0.72 / 2, 0,
    neg_nonneg.mpr (log_nonpos (by norm_num) (by norm_num)), by linarith, by norm_num⟩
```

### `PhyslibQuantumMechanics.Transmon.Idle.delayed_gains`

```lean
theorem PhyslibQuantumMechanics.Transmon.Idle.delayed_gains :
  PhyslibQuantumMechanics.Transmon.Idle.delayed.zz PhyslibQuantumMechanics.Transmon.Idle.delayed =
      0.5968 ∧
    PhyslibQuantumMechanics.Transmon.Idle.delayed.xx PhyslibQuantumMechanics.Transmon.Idle.delayed =
      0.72
```

### `PhyslibQuantumMechanics.Transmon.Idle.switch_plane`

The original measurements admit a local model. After changing
to the equatorial plane, the attainable score is 1.44√2 > 2.

```lean
theorem PhyslibQuantumMechanics.Transmon.Idle.switch_plane :
  PhyslibQuantumMechanics.Transmon.Idle.delayed.fixed
        PhyslibQuantumMechanics.Transmon.Idle.delayed ∈
      PhyslibQuantumMechanics.Fine.localPolytope ∧
    PhyslibQuantumMechanics.Fine.score
          (PhyslibQuantumMechanics.Transmon.Idle.delayed.tuned
            PhyslibQuantumMechanics.Transmon.Idle.delayed)
          false false =
        1.44 * √2 ∧
      2 <
        PhyslibQuantumMechanics.Fine.score
          (PhyslibQuantumMechanics.Transmon.Idle.delayed.tuned
            PhyslibQuantumMechanics.Transmon.Idle.delayed)
          false false
```

### `PhyslibQuantumMechanics.Transmon.Idle.late`

A longer idle with equal relaxation and coherence times.

```lean
def PhyslibQuantumMechanics.Transmon.Idle.late : PhyslibQuantumMechanics.Transmon.Idle
```

Definition:

```lean
def late : Idle :=
  ⟨log 2, log 2, 0, log_nonneg (by norm_num), by linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)],
    by norm_num⟩
```

### `PhyslibQuantumMechanics.Transmon.Idle.late_control`

A control for which no choice of projective axes suffices.

```lean
theorem PhyslibQuantumMechanics.Transmon.Idle.late_control :
  ¬∃
      s ∈
        PhyslibQuantumMechanics.TwoQubit.scores
          (PhyslibQuantumMechanics.Transmon.Idle.late.tensor
            PhyslibQuantumMechanics.Transmon.Idle.late),
      2 < s
```

### `PhyslibQuantumMechanics.Transmon.Idle.Window`

Each delay is at most two per cent of each lifetime.
Symmetric binary errors are at most one per cent.

```lean
def PhyslibQuantumMechanics.Transmon.Idle.Window (A : PhyslibQuantumMechanics.Transmon.Idle) : Prop
```

Definition:

```lean
def Window : Prop := A.u ≤ 0.02 ∧ A.v ≤ 0.02 ∧ A.e ≤ 0.01
```

### `PhyslibQuantumMechanics.Transmon.Idle.margin`

```lean
theorem PhyslibQuantumMechanics.Transmon.Idle.margin (A : PhyslibQuantumMechanics.Transmon.Idle)
  (ha : A.Window) : 0.98 ≤ A.q ∧ 0.98 ≤ A.c ∧ 0.98 ≤ A.g
```

Hypotheses:

- `ha : A.Window`

### `PhyslibQuantumMechanics.Transmon.Idle.window_win`

Even the original settings achieve at least 82.5% wins throughout
the window, under uniform sampling of setting pairs.

```lean
theorem PhyslibQuantumMechanics.Transmon.Idle.window_win (A B : PhyslibQuantumMechanics.Transmon.Idle)
  (ha : A.Window) (hb : B.Window) :
  0.825 ≤ PhyslibQuantumMechanics.CHSH.Settings.uniform.game (A.fixed B)
```

Hypotheses:

- `ha : A.Window`
- `hb : B.Window`

### `PhyslibQuantumMechanics.Transmon.Idle.exampleIdle`

Example at the three limits, such as a 1 μs wait with T₁ = T₂ = 50 μs.

```lean
def PhyslibQuantumMechanics.Transmon.Idle.exampleIdle : PhyslibQuantumMechanics.Transmon.Idle
```

Definition:

```lean
def exampleIdle : Idle := ⟨0.02, 0.02, 0.01, by norm_num, by norm_num, by norm_num⟩
```

### `PhyslibQuantumMechanics.Transmon.Idle.example_window`

```lean
theorem PhyslibQuantumMechanics.Transmon.Idle.example_window :
  PhyslibQuantumMechanics.Transmon.Idle.exampleIdle.Window
```
