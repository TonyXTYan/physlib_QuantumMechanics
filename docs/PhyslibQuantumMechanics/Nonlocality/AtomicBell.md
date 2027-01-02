# Local fluorescence decisions for Bell pairs

Module `PhyslibQuantumMechanics.Nonlocality.AtomicBell`, source [`PhyslibQuantumMechanics/Nonlocality/AtomicBell.lean`](../../../PhyslibQuantumMechanics/Nonlocality/AtomicBell.lean).

A fluorescent atom is assigned port 0 on a positive decision, port 1
otherwise. The two probabilities of a positive decision are calibrated
separately on a bright atom and a shelved atom. The model assumes local
channels that are independent conditional on the true pair of ports.
Every trial returns a pair of answers.

* `Readout.impaired` includes losses and state-dependent leakage into
  non-fluorescing levels. The default for both is port 1.
* `observed_eq` and `corr_eq` give the joint table and correlation of
  the actual decisions for any ideal table with two fair marginals.
* `recorded_valid` and `recorded_noSignalling` check the recorded law.
* `singlet_record` applies this readout to the two-spin experiment.

### `PhyslibQuantumMechanics.AtomicBell.Readout`

Conditional probabilities of a positive fluorescence decision given
port 0 (bright) and port 1 (shelved).

```lean
structure PhyslibQuantumMechanics.AtomicBell.Readout : Type
```

Definition:

```lean
structure Readout where
  bright : ℝ
  dark : ℝ
  bright_mem : bright ∈ Icc 0 1
  dark_mem : dark ∈ Icc 0 1
```

### `PhyslibQuantumMechanics.AtomicBell.Readout.offset`

The mean output sign on an equal mixture.

```lean
def PhyslibQuantumMechanics.AtomicBell.Readout.offset (R : PhyslibQuantumMechanics.AtomicBell.Readout) :
  ℝ
```

Definition:

```lean
def offset (R : Readout) : ℝ := R.bright + R.dark - 1
```

### `PhyslibQuantumMechanics.AtomicBell.Readout.gain`

The sign response per unit of input polarisation.

```lean
def PhyslibQuantumMechanics.AtomicBell.Readout.gain (R : PhyslibQuantumMechanics.AtomicBell.Readout) : ℝ
```

Definition:

```lean
def gain (R : Readout) : ℝ := R.bright - R.dark
```

### `PhyslibQuantumMechanics.AtomicBell.Readout.ideal`

Ideal state discrimination.

```lean
def PhyslibQuantumMechanics.AtomicBell.Readout.ideal : PhyslibQuantumMechanics.AtomicBell.Readout
```

Definition:

```lean
def ideal : Readout := ⟨1, 0, by constructor <;> norm_num, by constructor <;> norm_num⟩
```

### `PhyslibQuantumMechanics.AtomicBell.Readout.impaired`

The atom survives with probability η. Conditional on survival and
input r it leaks with probability lᵣ. Only the retained component is
tested. Leakage and loss are both kept as negative decisions.

```lean
def PhyslibQuantumMechanics.AtomicBell.Readout.impaired (R : PhyslibQuantumMechanics.AtomicBell.Readout)
  (η l₀ l₁ : ↑(Set.Icc 0 1)) : PhyslibQuantumMechanics.AtomicBell.Readout
```

Definition:

```lean
def impaired (R : Readout) (η l₀ l₁ : Icc (0 : ℝ) 1) : Readout where
  bright := η.val * (1 - l₀.val) * R.bright
  dark := η.val * (1 - l₁.val) * R.dark
  bright_mem := survives R.bright_mem η l₀
  dark_mem := survives R.dark_mem η l₁
```

### `PhyslibQuantumMechanics.AtomicBell.Readout.channel`

Probability to record i given that state r entered the readout.

```lean
def PhyslibQuantumMechanics.AtomicBell.Readout.channel (R : PhyslibQuantumMechanics.AtomicBell.Readout)
  (r i : Fin 2) : ℝ
```

Definition:

```lean
def channel (R : Readout) (r i : Fin 2) : ℝ :=
  let p := if r = 0 then R.bright else R.dark
  if i = 0 then p else 1 - p
```

### `PhyslibQuantumMechanics.AtomicBell.Readout.channel_nonneg`

```lean
theorem PhyslibQuantumMechanics.AtomicBell.Readout.channel_nonneg
  (R : PhyslibQuantumMechanics.AtomicBell.Readout) (r i : Fin 2) : 0 ≤ R.channel r i
```

### `PhyslibQuantumMechanics.AtomicBell.Readout.channel_sum`

```lean
theorem PhyslibQuantumMechanics.AtomicBell.Readout.channel_sum
  (R : PhyslibQuantumMechanics.AtomicBell.Readout) (r : Fin 2) : ∑ i, R.channel r i = 1
```

### `PhyslibQuantumMechanics.AtomicBell.observed`

Two local readouts, conditionally independent given the latent ports.
The sum includes all four ports even for two simultaneous misses.

```lean
def PhyslibQuantumMechanics.AtomicBell.observed (A B : PhyslibQuantumMechanics.AtomicBell.Readout)
  (P : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) : ℝ
```

Definition:

```lean
def observed (A B : Readout) (P : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  ∑ r, ∑ s, P r s * A.channel r i * B.channel s j
```

### `PhyslibQuantumMechanics.AtomicBell.observed_nonneg`

```lean
theorem PhyslibQuantumMechanics.AtomicBell.observed_nonneg
  (A B : PhyslibQuantumMechanics.AtomicBell.Readout) {P : Fin 2 → Fin 2 → ℝ}
  (hp : ∀ (r s : Fin 2), 0 ≤ P r s) (i j : Fin 2) :
  0 ≤ PhyslibQuantumMechanics.AtomicBell.observed A B P i j
```

Hypotheses:

- `hp : ∀ (r s : Fin 2), 0 ≤ P r s`

### `PhyslibQuantumMechanics.AtomicBell.observed_total`

```lean
theorem PhyslibQuantumMechanics.AtomicBell.observed_total (A B : PhyslibQuantumMechanics.AtomicBell.Readout)
  (P : Fin 2 → Fin 2 → ℝ) :
  ∑ i, ∑ j, PhyslibQuantumMechanics.AtomicBell.observed A B P i j = ∑ r, ∑ s, P r s
```

### `PhyslibQuantumMechanics.AtomicBell.fair`

Ideal table with zero mean on both arms.

```lean
def PhyslibQuantumMechanics.AtomicBell.fair (e : ℝ) (i j : Fin 2) : ℝ
```

Definition:

```lean
def fair (e : ℝ) (i j : Fin 2) : ℝ :=
  (1 + (if i = j then 1 else -1) * e) / 4
```

### `PhyslibQuantumMechanics.AtomicBell.observed_eq`

The bias survives averaging over the ideal ports. The response
to the ideal correlation is attenuated by the product of gains.

```lean
theorem PhyslibQuantumMechanics.AtomicBell.observed_eq (A B : PhyslibQuantumMechanics.AtomicBell.Readout)
  (e : ℝ) (i j : Fin 2) :
  PhyslibQuantumMechanics.AtomicBell.observed A B (PhyslibQuantumMechanics.AtomicBell.fair e) i j =
    ((1 + (if i = 0 then 1 else -1) * A.offset) * (1 + (if j = 0 then 1 else -1) * B.offset) +
        (if i = j then 1 else -1) * A.gain * B.gain * e) /
      4
```

### `PhyslibQuantumMechanics.AtomicBell.corr_eq`

```lean
theorem PhyslibQuantumMechanics.AtomicBell.corr_eq (A B : PhyslibQuantumMechanics.AtomicBell.Readout)
  (e : ℝ) :
  PhyslibQuantumMechanics.Bell.corr
      (PhyslibQuantumMechanics.AtomicBell.observed A B
        (PhyslibQuantumMechanics.AtomicBell.fair e)) =
    A.offset * B.offset + A.gain * B.gain * e
```

### `PhyslibQuantumMechanics.AtomicBell.recorded`

Recorded conditional table, with the bit false assigned to port 0.

```lean
def PhyslibQuantumMechanics.AtomicBell.recorded (A B : PhyslibQuantumMechanics.AtomicBell.Readout)
  (e : Bool → Bool → ℝ) : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def recorded (A B : Readout) (e : Bool → Bool → ℝ) : Fine.Table := fun x y a b =>
  observed A B (fair (e x y)) (if a then 1 else 0) (if b then 1 else 0)
```

### `PhyslibQuantumMechanics.AtomicBell.recorded_valid`

```lean
theorem PhyslibQuantumMechanics.AtomicBell.recorded_valid (A B : PhyslibQuantumMechanics.AtomicBell.Readout)
  {e : Bool → Bool → ℝ} (he : ∀ (x y : Bool), |e x y| ≤ 1) :
  PhyslibQuantumMechanics.Fine.Valid (PhyslibQuantumMechanics.AtomicBell.recorded A B e)
```

Hypotheses:

- `he : ∀ (x y : Bool), |e x y| ≤ 1`

### `PhyslibQuantumMechanics.AtomicBell.recorded_noSignalling`

```lean
theorem PhyslibQuantumMechanics.AtomicBell.recorded_noSignalling
  (A B : PhyslibQuantumMechanics.AtomicBell.Readout) (e : Bool → Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.NoSignalling (PhyslibQuantumMechanics.AtomicBell.recorded A B e)
```

### `PhyslibQuantumMechanics.AtomicBell.score`

```lean
theorem PhyslibQuantumMechanics.AtomicBell.score (A B : PhyslibQuantumMechanics.AtomicBell.Readout)
  (e : Bool → Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.score (PhyslibQuantumMechanics.AtomicBell.recorded A B e) false
      false =
    2 * A.offset * B.offset +
      A.gain * B.gain * (e false false + e false true + e true false - e true true)
```

### `PhyslibQuantumMechanics.AtomicBell.singlet_record`

Reverse the spin label on Bob's side before imperfect discrimination,
e.g. by interchanging his levels. This puts the singlet at positive score.

```lean
theorem PhyslibQuantumMechanics.AtomicBell.singlet_record (A B : PhyslibQuantumMechanics.AtomicBell.Readout)
  (x y a b : Bool) :
  ∑ r,
      ∑ s,
        (PhyslibQuantumMechanics.SpinBell.singletTable x y r !s) *
            A.channel (if r = true then 1 else 0) (if a = true then 1 else 0) *
          B.channel (if s = true then 1 else 0) (if b = true then 1 else 0) =
    PhyslibQuantumMechanics.AtomicBell.recorded A B
      (fun u v => if (u && v) = true then -(√2 / 2) else √2 / 2) x y a b
```

### `PhyslibQuantumMechanics.AtomicBell.exceeds_iff`

The criterion at the four positive-score settings, for general
asymmetric fluorescence calibration.

```lean
theorem PhyslibQuantumMechanics.AtomicBell.exceeds_iff (A B : PhyslibQuantumMechanics.AtomicBell.Readout) :
  2 <
      PhyslibQuantumMechanics.Fine.score
        (PhyslibQuantumMechanics.AtomicBell.recorded A B fun x y =>
          if (x && y) = true then -(√2 / 2) else √2 / 2)
        false false ↔
    1 < A.offset * B.offset + √2 * A.gain * B.gain
```

### `PhyslibQuantumMechanics.AtomicBell.calibrated`

A 98% bright and 1% dark trigger rate before loss.

```lean
def PhyslibQuantumMechanics.AtomicBell.calibrated : PhyslibQuantumMechanics.AtomicBell.Readout
```

Definition:

```lean
def calibrated : Readout :=
  ⟨98 / 100, 1 / 100, by constructor <;> norm_num, by constructor <;> norm_num⟩
```

### `PhyslibQuantumMechanics.AtomicBell.retained`

95% survival with 2% leakage from port 0 and 3% from port 1.

```lean
def PhyslibQuantumMechanics.AtomicBell.retained : PhyslibQuantumMechanics.AtomicBell.Readout
```

Definition:

```lean
def retained : Readout :=
  calibrated.impaired ⟨95 / 100, by constructor <;> norm_num⟩
    ⟨2 / 100, by constructor <;> norm_num⟩ ⟨3 / 100, by constructor <;> norm_num⟩
```

### `PhyslibQuantumMechanics.AtomicBell.retained_violation`

Identical independent readouts at the two stations still violate.

```lean
theorem PhyslibQuantumMechanics.AtomicBell.retained_violation :
  2 <
    PhyslibQuantumMechanics.Fine.score
      (PhyslibQuantumMechanics.AtomicBell.recorded PhyslibQuantumMechanics.AtomicBell.retained
        PhyslibQuantumMechanics.AtomicBell.retained fun x y =>
        if (x && y) = true then -(√2 / 2) else √2 / 2)
      false false
```

### `PhyslibQuantumMechanics.AtomicBell.blind`

An uninformative partner gives zero response to the correlation
and cannot violate CHSH, regardless of the second instrument.

```lean
theorem PhyslibQuantumMechanics.AtomicBell.blind (A B : PhyslibQuantumMechanics.AtomicBell.Readout)
  (h : A.bright = A.dark) (e : Bool → Bool → ℝ) :
  |PhyslibQuantumMechanics.Fine.score (PhyslibQuantumMechanics.AtomicBell.recorded A B e) false
        false| ≤
    2
```

Hypotheses:

- `h : A.bright = A.dark`
