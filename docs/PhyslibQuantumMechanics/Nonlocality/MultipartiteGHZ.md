# Greenberger–Horne–Zeilinger predictions from three local analysers

Module `PhyslibQuantumMechanics.Nonlocality.MultipartiteGHZ`, source [`PhyslibQuantumMechanics/Nonlocality/MultipartiteGHZ.lean`](../../../PhyslibQuantumMechanics/Nonlocality/MultipartiteGHZ.lean).

The state is (|000⟩ + |111⟩)/√2. At angle θ a station measures the
equatorial spin with off-diagonal entries exp(−iθ) and exp(iθ).
The analyser rows are its two eigenbras. The tensor product of the three
analysers gives the entire table of joint probabilities by Born's rule.

* `born_eq` gives the probability (1 + abc cos(α + β + γ))/8
  for the three output signs a, b and c.
* `experiment_eq` specialises to quadrature settings with a common
  phase offset on Charlie's side and a possible admixture of white noise.
* `ghz_parity` and `ghz_paradox` give four perfect product constraints
  at unit visibility and the contradiction for any local instructions.

The first setting is X and the second Y at zero phase offset.
All measurements are ideal and every trial gives three signs.

### `PhyslibQuantumMechanics.Multipartite.coeff`

Common amplitude of the two computational basis components.

```lean
def PhyslibQuantumMechanics.Multipartite.coeff : ℂ
```

Definition:

```lean
def coeff : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
```

### `PhyslibQuantumMechanics.Multipartite.coeff_sq`

Each GHZ branch has weight one half.

```lean
theorem PhyslibQuantumMechanics.Multipartite.coeff_sq :
  PhyslibQuantumMechanics.Multipartite.coeff * PhyslibQuantumMechanics.Multipartite.coeff = 1 / 2
```

### `PhyslibQuantumMechanics.Multipartite.conj_coeff`

The chosen amplitudes are real.

```lean
theorem PhyslibQuantumMechanics.Multipartite.conj_coeff :
  (starRingEnd ℂ) PhyslibQuantumMechanics.Multipartite.coeff =
    PhyslibQuantumMechanics.Multipartite.coeff
```

### `PhyslibQuantumMechanics.Multipartite.ghz`

Three-qubit computational basis amplitudes of the GHZ state.

```lean
def PhyslibQuantumMechanics.Multipartite.ghz (ijk : Bool × Bool × Bool) : ℂ
```

Definition:

```lean
def ghz (ijk : Bool × Bool × Bool) : ℂ :=
  if ijk.1 = ijk.2.1 ∧ ijk.2.1 = ijk.2.2 then coeff else 0
```

### `PhyslibQuantumMechanics.Multipartite.ghz_total`

The GHZ state is normalised.

```lean
theorem PhyslibQuantumMechanics.Multipartite.ghz_total :
  ∑ ijk, Complex.normSq (PhyslibQuantumMechanics.Multipartite.ghz ijk) = 1
```

### `PhyslibQuantumMechanics.Multipartite.spin`

Equatorial spin at angle θ. Its axes at zero and π/2 are X and Y.

```lean
def PhyslibQuantumMechanics.Multipartite.spin (θ : ℝ) : Matrix Bool Bool ℂ
```

Definition:

```lean
def spin (θ : ℝ) : Matrix Bool Bool ℂ := Matrix.of fun i j =>
  if i = j then 0 else if i then ph θ else ph (-θ)
```

### `PhyslibQuantumMechanics.Multipartite.analyser`

The analyser sends the positive eigenstate to false and the negative
one to true. Each output row is a bra.

```lean
def PhyslibQuantumMechanics.Multipartite.analyser (θ : ℝ) : Matrix Bool Bool ℂ
```

Definition:

```lean
def analyser (θ : ℝ) : Matrix Bool Bool ℂ := Matrix.of fun a i =>
  if i then coeff * (sign a : ℂ) * ph (-θ) else coeff
```

### `PhyslibQuantumMechanics.Multipartite.spin_binary`

The measured spin is Hermitian and squares to the identity.

```lean
theorem PhyslibQuantumMechanics.Multipartite.spin_binary (θ : ℝ) :
  IsSelfAdjoint (PhyslibQuantumMechanics.Multipartite.spin θ) ∧
    PhyslibQuantumMechanics.Multipartite.spin θ * PhyslibQuantumMechanics.Multipartite.spin θ = 1
```

### `PhyslibQuantumMechanics.Multipartite.analyser_unitary`

The analyser is a unitary basis change.

```lean
theorem PhyslibQuantumMechanics.Multipartite.analyser_unitary (θ : ℝ) :
  PhyslibQuantumMechanics.Multipartite.analyser θ ∈ 𝐔[Bool]
```

### `PhyslibQuantumMechanics.Multipartite.analyser_eigen`

Each bra projects onto its labelled sign, at every angle.

```lean
theorem PhyslibQuantumMechanics.Multipartite.analyser_eigen (θ : ℝ) (a i : Bool) :
  (PhyslibQuantumMechanics.Multipartite.analyser θ * PhyslibQuantumMechanics.Multipartite.spin θ) a
      i =
    ↑(PhyslibQuantumMechanics.Multipartite.sign a) *
      PhyslibQuantumMechanics.Multipartite.analyser θ a i
```

### `PhyslibQuantumMechanics.Multipartite.amplitude`

Joint amplitude after the tensor product of the three basis changes.

```lean
def PhyslibQuantumMechanics.Multipartite.amplitude (α β γ : ℝ) (a b c : Bool) : ℂ
```

Definition:

```lean
def amplitude (α β γ : ℝ) (a b c : Bool) : ℂ :=
  ((analyser α ⊗ₖ (analyser β ⊗ₖ analyser γ)) *ᵥ ghz) (a, b, c)
```

### `PhyslibQuantumMechanics.Multipartite.amplitude_eq`

Interference between the all-zero and all-one branches.

```lean
theorem PhyslibQuantumMechanics.Multipartite.amplitude_eq (α β γ : ℝ) (a b c : Bool) :
  PhyslibQuantumMechanics.Multipartite.amplitude α β γ a b c =
    1 / 4 *
      (1 +
        ↑(PhyslibQuantumMechanics.Multipartite.parity a b c) *
          PhyslibQuantumMechanics.Bragg.ph (-(α + β + γ)))
```

### `PhyslibQuantumMechanics.Multipartite.born`

Joint probability by Born's rule.

```lean
def PhyslibQuantumMechanics.Multipartite.born (α β γ : ℝ) (a b c : Bool) : ℝ
```

Definition:

```lean
def born (α β γ : ℝ) (a b c : Bool) : ℝ := normSq (amplitude α β γ a b c)
```

### `PhyslibQuantumMechanics.Multipartite.born_eq`

All eight probabilities have the same fringe up to the output parity.

```lean
theorem PhyslibQuantumMechanics.Multipartite.born_eq (α β γ : ℝ) (a b c : Bool) :
  PhyslibQuantumMechanics.Multipartite.born α β γ a b c =
    (1 + PhyslibQuantumMechanics.Multipartite.parity a b c * Real.cos (α + β + γ)) / 8
```

### `PhyslibQuantumMechanics.Multipartite.turn`

Each second setting adds a quarter turn.

```lean
def PhyslibQuantumMechanics.Multipartite.turn (x : Bool) : ℝ
```

Definition:

```lean
def turn (x : Bool) : ℝ := if x then Real.pi / 2 else 0
```

### `PhyslibQuantumMechanics.Multipartite.experiment`

The pure experiment has weight V. With probability 1 − V all
eight outcomes are equally likely, independently of settings.

```lean
def PhyslibQuantumMechanics.Multipartite.experiment (V φ : ℝ) :
  PhyslibQuantumMechanics.Multipartite.Table
```

Definition:

```lean
def experiment (V φ : ℝ) : Table := fun x y z a b c =>
  V * born (turn x) (turn y) (φ + turn z) a b c + (1 - V) / 8
```

### `PhyslibQuantumMechanics.Multipartite.experiment_eq`

The complete noisy table at all eight setting triples.

```lean
theorem PhyslibQuantumMechanics.Multipartite.experiment_eq (V φ : ℝ) :
  PhyslibQuantumMechanics.Multipartite.experiment V φ =
    PhyslibQuantumMechanics.Multipartite.balanced
      (PhyslibQuantumMechanics.Multipartite.fringe (V * Real.cos φ) (-V * Real.sin φ))
```

### `PhyslibQuantumMechanics.Multipartite.experiment_corr`

The sign correlations are the two phase quadratures with visibility V.

```lean
theorem PhyslibQuantumMechanics.Multipartite.experiment_corr (V φ : ℝ) :
  PhyslibQuantumMechanics.Multipartite.corr (PhyslibQuantumMechanics.Multipartite.experiment V φ) =
    PhyslibQuantumMechanics.Multipartite.fringe (V * Real.cos φ) (-V * Real.sin φ)
```

### `PhyslibQuantumMechanics.Multipartite.experiment_valid`

Every outcome has nonnegative probability and the probabilities
sum to one, including the two endpoints of the noise range.

```lean
theorem PhyslibQuantumMechanics.Multipartite.experiment_valid {V : ℝ} (hV : V ∈ Set.Icc 0 1) (φ : ℝ)
  (x y z : Bool) :
  (∀ (a b c : Bool), 0 ≤ PhyslibQuantumMechanics.Multipartite.experiment V φ x y z a b c) ∧
    ∑ a, ∑ b, ∑ c, PhyslibQuantumMechanics.Multipartite.experiment V φ x y z a b c = 1
```

Hypotheses:

- `hV : V ∈ Set.Icc 0 1`

### `PhyslibQuantumMechanics.Multipartite.experiment_pairs`

Every pair of stations has independent, fair outputs for all settings.
In particular its marginal cannot depend on the third setting.

```lean
theorem PhyslibQuantumMechanics.Multipartite.experiment_pairs (V φ : ℝ) (x y z a b c : Bool) :
  ∑ i, PhyslibQuantumMechanics.Multipartite.experiment V φ x y z i b c = 1 / 4 ∧
    ∑ j, PhyslibQuantumMechanics.Multipartite.experiment V φ x y z a j c = 1 / 4 ∧
      ∑ k, PhyslibQuantumMechanics.Multipartite.experiment V φ x y z a b k = 1 / 4
```

### `PhyslibQuantumMechanics.Multipartite.promised`

The four GHZ settings have an even number of Y measurements.

```lean
def PhyslibQuantumMechanics.Multipartite.promised (x y z : Bool) : Prop
```

Definition:

```lean
def promised (x y z : Bool) : Prop := (x ^^ y ^^ z) = false
```

### `PhyslibQuantumMechanics.Multipartite.target`

For XXX the product must be positive. For XYY, YXY and YYX it
must be negative.

```lean
def PhyslibQuantumMechanics.Multipartite.target (x y z : Bool) : ℝ
```

Definition:

```lean
def target (x y z : Bool) : ℝ := if x || y || z then -1 else 1
```

### `PhyslibQuantumMechanics.Multipartite.ghz_parity`

On each promised setting triple the four outputs with the required
parity all have probability 1/4. Every other output has probability zero.

```lean
theorem PhyslibQuantumMechanics.Multipartite.ghz_parity {x y z : Bool}
  (h : PhyslibQuantumMechanics.Multipartite.promised x y z) (a b c : Bool) :
  PhyslibQuantumMechanics.Multipartite.experiment 1 0 x y z a b c =
    if
        PhyslibQuantumMechanics.Multipartite.parity a b c =
          PhyslibQuantumMechanics.Multipartite.target x y z then
      1 / 4
    else 0
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Multipartite.promised x y z`

### `PhyslibQuantumMechanics.Multipartite.inconsistent`

No real local instructions can satisfy the four GHZ product equations.
Their product would make a real square equal to −1.

```lean
theorem PhyslibQuantumMechanics.Multipartite.inconsistent (f g h : Bool → ℝ)
  (h₀ : f false * g false * h false = 1) (h₁ : f false * g true * h true = -1)
  (h₂ : f true * g false * h true = -1) (h₃ : f true * g true * h false = -1) : False
```

Hypotheses:

- `h₀ : f false * g false * h false = 1`
- `h₁ : f false * g true * h true = -1`
- `h₂ : f true * g false * h true = -1`
- `h₃ : f true * g true * h false = -1`

### `PhyslibQuantumMechanics.Multipartite.ghz_paradox`

Every deterministic set of local instructions predicts a zero-probability
output for at least one of the four promised measurements on the GHZ state.

```lean
theorem PhyslibQuantumMechanics.Multipartite.ghz_paradox (A B C : Bool → Bool) :
  ∃ x y z,
    PhyslibQuantumMechanics.Multipartite.promised x y z ∧
      PhyslibQuantumMechanics.Multipartite.experiment 1 0 x y z (A x) (B y) (C z) = 0
```
