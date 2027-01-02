# Independent random phases of the two copies

Module `PhyslibQuantumMechanics.Nonlocality.ActivationNoise`, source [`PhyslibQuantumMechanics/Nonlocality/ActivationNoise.lean`](../../../PhyslibQuantumMechanics/Nonlocality/ActivationNoise.lean).

The phases have finite distributions, independent of each other and
the settings. No phase label reaches the analysers. Only the product
of the mean phasors, with one conjugated, enters the observed law.
The analysers may compensate its argument by one fixed rotation.

The optimum and locality criterion concern the number-conserving tests
in `Activation.experiment`. In particular a fair random sign on either
copy destroys the violation, in contrast to any common phase.

### `PhyslibQuantumMechanics.Activation.PhaseLaw`

One copy's finite phase distribution.

```lean
structure PhyslibQuantumMechanics.Activation.PhaseLaw.{u_1} (ι : Type u_1) [Fintype ι] : Type u_1
```

Definition:

```lean
structure PhaseLaw (ι : Type*) [Fintype ι] where
  mass : ι → ℝ
  phase : ι → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1
```

### `PhyslibQuantumMechanics.Activation.PhaseLaw.mean`

First circular moment.

```lean
def PhyslibQuantumMechanics.Activation.PhaseLaw.mean.{u_1} {ι : Type u_1} [Fintype ι]
  (X : PhyslibQuantumMechanics.Activation.PhaseLaw ι) : ℂ
```

Definition:

```lean
def PhaseLaw.mean : ℂ := ∑ i, (X.mass i : ℂ) * ph (X.phase i)
```

### `PhyslibQuantumMechanics.Activation.PhaseLaw.bound`

```lean
theorem PhyslibQuantumMechanics.Activation.PhaseLaw.bound.{u_1} {ι : Type u_1} [Fintype ι]
  (X : PhyslibQuantumMechanics.Activation.PhaseLaw ι) : ‖X.mean‖ ≤ 1
```

### `PhyslibQuantumMechanics.Activation.coherence`

The surviving coherence of the alternatives A₀,B₁ and A₁,B₀.

```lean
def PhyslibQuantumMechanics.Activation.coherence.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [Fintype κ] (X : PhyslibQuantumMechanics.Activation.PhaseLaw ι)
  (Y : PhyslibQuantumMechanics.Activation.PhaseLaw κ) : ℂ
```

Definition:

```lean
def coherence : ℂ := conj X.mean * Y.mean
```

### `PhyslibQuantumMechanics.Activation.visibility`

```lean
theorem PhyslibQuantumMechanics.Activation.visibility.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [Fintype κ] (X : PhyslibQuantumMechanics.Activation.PhaseLaw ι)
  (Y : PhyslibQuantumMechanics.Activation.PhaseLaw κ) :
  ‖PhyslibQuantumMechanics.Activation.coherence X Y‖ = ‖X.mean‖ * ‖Y.mean‖
```

### `PhyslibQuantumMechanics.Activation.noisy`

Average the full Born tables with independent, setting-independent
phase probabilities.

```lean
def PhyslibQuantumMechanics.Activation.noisy.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [Fintype κ] (X : PhyslibQuantumMechanics.Activation.PhaseLaw ι)
  (Y : PhyslibQuantumMechanics.Activation.PhaseLaw κ)
  (s : PhyslibQuantumMechanics.Activation.Statistics) (p : ℝ) (θ φ η ψ : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def noisy (s : Statistics) (p : ℝ) (θ φ η ψ : Bool → ℝ) : Fine.Table := fun x y a b =>
  ∑ i, ∑ j, X.mass i * Y.mass j *
    experiment s p (X.phase i) (Y.phase j) θ φ η ψ x y a b
```

### `PhyslibQuantumMechanics.Activation.noisy_eq`

The surviving magnitude sets the visibility and the argument gives
a single setting-independent azimuth offset.

```lean
theorem PhyslibQuantumMechanics.Activation.noisy_eq.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [Fintype κ] (X : PhyslibQuantumMechanics.Activation.PhaseLaw ι)
  (Y : PhyslibQuantumMechanics.Activation.PhaseLaw κ)
  (s : PhyslibQuantumMechanics.Activation.Statistics) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
  (θ φ η ψ : Bool → ℝ) :
  PhyslibQuantumMechanics.Activation.noisy X Y s p θ φ η ψ =
    PhyslibQuantumMechanics.Activation.table (PhyslibQuantumMechanics.Activation.weight p)
      ‖PhyslibQuantumMechanics.Activation.coherence X Y‖ θ φ η fun y =>
      ψ y + (PhyslibQuantumMechanics.Activation.coherence X Y).arg
```

Hypotheses:

- `hp : p ∈ Set.Icc 0 1`

### `PhyslibQuantumMechanics.Activation.noisy_valid`

```lean
theorem PhyslibQuantumMechanics.Activation.noisy_valid.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [Fintype κ] (X : PhyslibQuantumMechanics.Activation.PhaseLaw ι)
  (Y : PhyslibQuantumMechanics.Activation.PhaseLaw κ)
  (s : PhyslibQuantumMechanics.Activation.Statistics) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
  (θ φ η ψ : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.Valid (PhyslibQuantumMechanics.Activation.noisy X Y s p θ φ η ψ) ∧
    PhyslibQuantumMechanics.Fine.NoSignalling
      (PhyslibQuantumMechanics.Activation.noisy X Y s p θ φ η ψ)
```

Hypotheses:

- `hp : p ∈ Set.Icc 0 1`

### `PhyslibQuantumMechanics.Activation.noisy_maximum`

Exact all-trial optimum, also when a source is localised or the
mean phase vanishes. The angle correction uses only the distribution.

```lean
theorem PhyslibQuantumMechanics.Activation.noisy_maximum.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [Fintype κ] (X : PhyslibQuantumMechanics.Activation.PhaseLaw ι)
  (Y : PhyslibQuantumMechanics.Activation.PhaseLaw κ)
  (s : PhyslibQuantumMechanics.Activation.Statistics) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
  IsGreatest
    {r |
      ∃ θ φ η ψ,
        |PhyslibQuantumMechanics.Fine.score
              (PhyslibQuantumMechanics.Activation.noisy X Y s p θ φ η ψ) false false| =
          r}
    (2 * (1 - PhyslibQuantumMechanics.Activation.weight p) +
      2 * PhyslibQuantumMechanics.Activation.weight p *
        √(1 + ‖PhyslibQuantumMechanics.Activation.coherence X Y‖ ^ 2))
```

Hypotheses:

- `hp : p ∈ Set.Icc 0 1`

### `PhyslibQuantumMechanics.Activation.noisy_all_local_iff`

Within the specified readout family, a violation is possible
exactly when both paths are populated and both mean phasors survive.

```lean
theorem PhyslibQuantumMechanics.Activation.noisy_all_local_iff.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [Fintype κ] (X : PhyslibQuantumMechanics.Activation.PhaseLaw ι)
  (Y : PhyslibQuantumMechanics.Activation.PhaseLaw κ)
  (s : PhyslibQuantumMechanics.Activation.Statistics) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
  (∀ (θ φ η ψ : Bool → ℝ),
      PhyslibQuantumMechanics.Activation.noisy X Y s p θ φ η ψ ∈
        PhyslibQuantumMechanics.Fine.localPolytope) ↔
    p = 0 ∨ p = 1 ∨ X.mean = 0 ∨ Y.mean = 0
```

Hypotheses:

- `hp : p ∈ Set.Icc 0 1`

### `PhyslibQuantumMechanics.Activation.fairFlip`

Independent dephasing control: randomise one copy's phase by 0 or π.

```lean
def PhyslibQuantumMechanics.Activation.fairFlip : PhyslibQuantumMechanics.Activation.PhaseLaw Bool
```

Definition:

```lean
def fairFlip : PhaseLaw Bool where
  mass _ := 1/2
  phase b := if b then π else 0
  nonneg _ := by norm_num
  total := by norm_num
```

### `PhyslibQuantumMechanics.Activation.fairFlip_mean`

```lean
theorem PhyslibQuantumMechanics.Activation.fairFlip_mean :
  PhyslibQuantumMechanics.Activation.fairFlip.mean = 0
```

### `PhyslibQuantumMechanics.Activation.dephased_local`

One completely dephased copy suffices to give a local table.

```lean
theorem PhyslibQuantumMechanics.Activation.dephased_local.{u_2} {κ : Type u_2} [Fintype κ]
  (Y : PhyslibQuantumMechanics.Activation.PhaseLaw κ)
  (s : PhyslibQuantumMechanics.Activation.Statistics) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
  (θ φ η ψ : Bool → ℝ) :
  PhyslibQuantumMechanics.Activation.noisy PhyslibQuantumMechanics.Activation.fairFlip Y s p θ φ η
      ψ ∈
    PhyslibQuantumMechanics.Fine.localPolytope
```

Hypotheses:

- `hp : p ∈ Set.Icc 0 1`
