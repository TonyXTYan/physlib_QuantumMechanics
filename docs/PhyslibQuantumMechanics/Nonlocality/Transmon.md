# Relaxation and loss of phase coherence during a superconducting qubit idle

Module `PhyslibQuantumMechanics.Nonlocality.Transmon`, source [`PhyslibQuantumMechanics/Nonlocality/Transmon.lean`](../../../PhyslibQuantumMechanics/Nonlocality/Transmon.lean).

Use the computational subspace of a transmon, with zero-temperature
relaxation and exponential dephasing in a rotating frame. The integrated
rates are u = t/T₁ and v = t/T₂. The phase-flip channel accounts for
only v − u/2, since relaxation already attenuates the off-diagonal
element. The two-level approximation, rates and readout are inputs.

* `feasible_iff` characterises the attainable transverse responses.
* `damped` derives both exponentials from the Kraus representation.
* `cell` gives all output probabilities for two independent idles,
  including the nonzero singles and symmetric readout confusion.

### `PhyslibQuantumMechanics.Transmon.Idle`

Two dimensionless exposures, with a binary misclassification
probability e for each computational basis input.

```lean
structure PhyslibQuantumMechanics.Transmon.Idle : Type
```

Definition:

```lean
structure Idle where
  u : ℝ
  v : ℝ
  e : ℝ
  relaxation : 0 ≤ u
  physical : u ≤ 2 * v
  error : e ∈ Set.Icc (0 : ℝ) (1/2)
```

### `PhyslibQuantumMechanics.Transmon.times_iff`

Positive relaxation and coherence times admit a nonnegative
pure dephasing rate exactly in the range T₂ ≤ 2T₁.

```lean
theorem PhyslibQuantumMechanics.Transmon.times_iff {t T₁ T₂ : ℝ} (ht : 0 < t) (h₁ : 0 < T₁) (h₂ : 0 < T₂) :
  t / T₁ ≤ 2 * (t / T₂) ↔ T₂ ≤ 2 * T₁
```

Hypotheses:

- `ht : 0 < t`
- `h₁ : 0 < T₁`
- `h₂ : 0 < T₂`

### `PhyslibQuantumMechanics.Transmon.feasible_iff`

A phase flip can only reduce the coherence surviving amplitude
damping. The construction works at the boundary with flip rate zero.

```lean
theorem PhyslibQuantumMechanics.Transmon.feasible_iff (u v : ℝ) :
  (∃ p ∈ Set.Icc 0 (1 / 2), (1 - 2 * p) * √(Real.exp (-u)) = Real.exp (-v)) ↔ u ≤ 2 * v
```

### `PhyslibQuantumMechanics.Transmon.Idle.q`

Excited-state survival.

```lean
def PhyslibQuantumMechanics.Transmon.Idle.q (A : PhyslibQuantumMechanics.Transmon.Idle) : ℝ
```

Definition:

```lean
def q : ℝ := exp (-A.u)
```

### `PhyslibQuantumMechanics.Transmon.Idle.c`

Coherence relative to the prepared value.

```lean
def PhyslibQuantumMechanics.Transmon.Idle.c (A : PhyslibQuantumMechanics.Transmon.Idle) : ℝ
```

Definition:

```lean
def c : ℝ := exp (-A.v)
```

### `PhyslibQuantumMechanics.Transmon.Idle.g`

Reduction of each recorded mean by symmetric bit confusion.

```lean
def PhyslibQuantumMechanics.Transmon.Idle.g (A : PhyslibQuantumMechanics.Transmon.Idle) : ℝ
```

Definition:

```lean
def g : ℝ := 1 - 2*A.e
```

### `PhyslibQuantumMechanics.Transmon.Idle.q_le`

```lean
theorem PhyslibQuantumMechanics.Transmon.Idle.q_le (A : PhyslibQuantumMechanics.Transmon.Idle) : A.q ≤ 1
```

### `PhyslibQuantumMechanics.Transmon.Idle.g_nonneg`

```lean
theorem PhyslibQuantumMechanics.Transmon.Idle.g_nonneg (A : PhyslibQuantumMechanics.Transmon.Idle) : 0 ≤ A.g
```

### `PhyslibQuantumMechanics.Transmon.Idle.coherence_bound`

```lean
theorem PhyslibQuantumMechanics.Transmon.Idle.coherence_bound (A : PhyslibQuantumMechanics.Transmon.Idle) :
  A.c ^ 2 ≤ A.q
```

### `PhyslibQuantumMechanics.Transmon.Idle.wire`

Assign every readout to one of the two bins. Any ambiguous outcomes
must already be included in the two symmetric error probabilities.

```lean
def PhyslibQuantumMechanics.Transmon.Idle.wire (A : PhyslibQuantumMechanics.Transmon.Idle) :
  PhyslibQuantumMechanics.Circuit.Noise
```

Definition:

```lean
def wire : Noise where
  decay := 1 - A.q
  phase := (1 - exp (A.u/2 - A.v))/2
  keep := 1
  up := A.e
  down := A.e
  rates := by
    have hp := exp_le_one_iff.mpr (show A.u/2 - A.v ≤ 0 by linarith [A.physical])
    have he : A.e ∈ Set.Icc (0 : ℝ) 1 := ⟨A.error.1, by linarith [A.error.2]⟩
    exact ⟨⟨sub_nonneg.mpr A.q_le, sub_le_self _ (exp_pos _).le⟩,
      ⟨by linarith, by linarith [exp_pos (A.u/2 - A.v)]⟩, ⟨zero_le_one, le_rfl⟩, he, he⟩
```

### `PhyslibQuantumMechanics.Transmon.Idle.response`

```lean
theorem PhyslibQuantumMechanics.Transmon.Idle.response (A : PhyslibQuantumMechanics.Transmon.Idle) :
  (1 - 2 * A.wire.phase) * √(1 - A.wire.decay) = A.c
```

### `PhyslibQuantumMechanics.Transmon.Idle.damped`

The effective measurement before classical assignment. Both the
jump and no-jump branches contribute on the excited input.

```lean
theorem PhyslibQuantumMechanics.Transmon.Idle.damped (A : PhyslibQuantumMechanics.Transmon.Idle)
  (U : PhyslibQuantumMechanics.Circuit.Gate) (a : Bool) :
  A.wire.damped U a =
    { d₀ := (PhyslibQuantumMechanics.Circuit.row U a).d₀,
      d₁ :=
        A.q * (PhyslibQuantumMechanics.Circuit.row U a).d₁ +
          (1 - A.q) * (PhyslibQuantumMechanics.Circuit.row U a).d₀,
      cross := ↑A.c * (PhyslibQuantumMechanics.Circuit.row U a).cross }
```

### `PhyslibQuantumMechanics.Transmon.Idle.bias`

Signed contribution to the singles from relaxation.

```lean
def PhyslibQuantumMechanics.Transmon.Idle.bias (A : PhyslibQuantumMechanics.Transmon.Idle) : ℝ
```

Definition:

```lean
def bias : ℝ := A.g * (1 - A.q)
```

### `PhyslibQuantumMechanics.Transmon.Idle.zz`

Z correlation. Decay of both excitations gives an additional
positive contribution on the Φ⁺ input.

```lean
def PhyslibQuantumMechanics.Transmon.Idle.zz (A B : PhyslibQuantumMechanics.Transmon.Idle) : ℝ
```

Definition:

```lean
def zz : ℝ := A.g * B.g * ((1-A.q)*(1-B.q) + A.q * B.q)
```

### `PhyslibQuantumMechanics.Transmon.Idle.xx`

X correlation. The Y correlation has the opposite sign.

```lean
def PhyslibQuantumMechanics.Transmon.Idle.xx (A B : PhyslibQuantumMechanics.Transmon.Idle) : ℝ
```

Definition:

```lean
def xx : ℝ := A.g * B.g * (A.c * B.c)
```

### `PhyslibQuantumMechanics.Transmon.Idle.zz_nonneg`

```lean
theorem PhyslibQuantumMechanics.Transmon.Idle.zz_nonneg (A B : PhyslibQuantumMechanics.Transmon.Idle) :
  0 ≤ A.zz B
```

### `PhyslibQuantumMechanics.Transmon.Idle.xx_nonneg`

```lean
theorem PhyslibQuantumMechanics.Transmon.Idle.xx_nonneg (A B : PhyslibQuantumMechanics.Transmon.Idle) :
  0 ≤ A.xx B
```

### `PhyslibQuantumMechanics.Transmon.Idle.offset`

```lean
theorem PhyslibQuantumMechanics.Transmon.Idle.offset (A : PhyslibQuantumMechanics.Transmon.Idle) (θ : ℝ) :
  A.wire.offset θ = A.bias * Real.cos θ
```

### `PhyslibQuantumMechanics.Transmon.Idle.fringe`

```lean
theorem PhyslibQuantumMechanics.Transmon.Idle.fringe (A B : PhyslibQuantumMechanics.Transmon.Idle)
  (θ φ η ψ : ℝ) :
  A.wire.fringe B.wire θ φ η ψ =
    A.zz B * Real.cos θ * Real.cos η + A.xx B * Real.sin θ * Real.sin η * Real.cos (φ + ψ)
```

### `PhyslibQuantumMechanics.Transmon.Idle.cell`

Each of the four probabilities, including the two biased marginals.

```lean
theorem PhyslibQuantumMechanics.Transmon.Idle.cell (A B : PhyslibQuantumMechanics.Transmon.Idle)
  (θ φ η ψ : ℝ) (a b : Bool) :
  A.wire.prob B.wire θ φ η ψ a b =
    (1 + PhyslibQuantumMechanics.Circuit.sign a * (A.bias * Real.cos θ) +
          PhyslibQuantumMechanics.Circuit.sign b * (B.bias * Real.cos η) +
        PhyslibQuantumMechanics.Circuit.sign a * PhyslibQuantumMechanics.Circuit.sign b *
          (A.zz B * Real.cos θ * Real.cos η +
            A.xx B * Real.sin θ * Real.sin η * Real.cos (φ + ψ))) /
      4
```
