# A CHSH trial with imperfectly random settings

Module `PhyslibQuantumMechanics.Nonlocality.CHSHTrial`, source [`PhyslibQuantumMechanics/Nonlocality/CHSHTrial.lean`](../../../PhyslibQuantumMechanics/Nonlocality/CHSHTrial.lean).

Fix the past and the hidden state, including any randomness used to choose
the two local response tables. Each station sees only its own setting.
The setting pair can depend on this state. If every pair still has probability
at least ℓ, a local strategy wins with probability at most 1 − ℓ.

The bound concerns the actual distribution of settings. The usual conversion
from a win probability to the unweighted CHSH expression requires uniform
settings. Every trial must have two binary outputs, so a protocol with missed
detections must specify how each station scores a miss.

### `PhyslibQuantumMechanics.CHSH.win`

The outputs must agree except when both stations choose their second setting.

```lean
def PhyslibQuantumMechanics.CHSH.win (x y a b : Bool) : Bool
```

Definition:

```lean
def win (x y a b : Bool) : Bool := (a ^^ b) == (x && y)
```

### `PhyslibQuantumMechanics.CHSH.Settings`

Joint setting probabilities at one fixed hidden state and history.

```lean
structure PhyslibQuantumMechanics.CHSH.Settings : Type
```

Definition:

```lean
structure Settings where
  /-- Probability of each setting pair. -/
  mass : Bool × Bool → ℝ
  /-- Each probability is nonnegative. -/
  nonneg : ∀ s, 0 ≤ mass s
  /-- All setting pairs together have probability one. -/
  total : ∑ s, mass s = 1
```

### `PhyslibQuantumMechanics.CHSH.Settings.winProb`

Win probability for local response tables A and B.

```lean
def PhyslibQuantumMechanics.CHSH.Settings.winProb (p : PhyslibQuantumMechanics.CHSH.Settings)
  (A B : Bool → Bool) : ℝ
```

Definition:

```lean
def Settings.winProb (p : Settings) (A B : Bool → Bool) : ℝ :=
  ∑ s, if win s.1 s.2 (A s.1) (B s.2) then p.mass s else 0
```

### `PhyslibQuantumMechanics.CHSH.exists_loss`

Matching at the first three setting pairs forces a match at the fourth.

```lean
theorem PhyslibQuantumMechanics.CHSH.exists_loss (A B : Bool → Bool) :
  ∃ s, PhyslibQuantumMechanics.CHSH.win s.1 s.2 (A s.1) (B s.2) = false
```

### `PhyslibQuantumMechanics.CHSH.Settings.winProb_le`

A local strategy loses at least the probability of one setting pair.

```lean
theorem PhyslibQuantumMechanics.CHSH.Settings.winProb_le (p : PhyslibQuantumMechanics.CHSH.Settings)
  (A B : Bool → Bool) {ℓ : ℝ} (h : ∀ (s : Bool × Bool), ℓ ≤ p.mass s) : p.winProb A B ≤ 1 - ℓ
```

Hypotheses:

- `h : ∀ (s : Bool × Bool), ℓ ≤ p.mass s`

### `PhyslibQuantumMechanics.CHSH.Settings.uniform_le`

Uniform independent setting bits give the usual three-quarter ceiling.

```lean
theorem PhyslibQuantumMechanics.CHSH.Settings.uniform_le (p : PhyslibQuantumMechanics.CHSH.Settings)
  (A B : Bool → Bool) (h : ∀ (s : Bool × Bool), p.mass s = 1 / 4) : p.winProb A B ≤ 3 / 4
```

Hypotheses:

- `h : ∀ (s : Bool × Bool), p.mass s = 1 / 4`

### `PhyslibQuantumMechanics.CHSH.mixture_winProb_le`

Average over a finite hidden state at a fixed history. The response tables
and setting distribution may all vary with the state. The same lower bound
on each setting probability must hold in each state.

```lean
theorem PhyslibQuantumMechanics.CHSH.mixture_winProb_le.{u_1} {ι : Type u_1} [Fintype ι] (w : ι → ℝ)
  (hw : ∀ (i : ι), 0 ≤ w i) (ht : ∑ i, w i = 1) (p : ι → PhyslibQuantumMechanics.CHSH.Settings)
  (A B : ι → Bool → Bool) {ℓ : ℝ} (h : ∀ (i : ι) (s : Bool × Bool), ℓ ≤ (p i).mass s) :
  ∑ i, w i * (p i).winProb (A i) (B i) ≤ 1 - ℓ
```

Hypotheses:

- `hw : ∀ (i : ι), 0 ≤ w i`
- `ht : ∑ i, w i = 1`
- `h : ∀ (i : ι) (s : Bool × Bool), ℓ ≤ (p i).mass s`

### `PhyslibQuantumMechanics.CHSH.winProb_attained`

Sharpness at every feasible floor. Put mass ℓ on the fourth pair,
spread the rest equally and have both stations always return false.

```lean
theorem PhyslibQuantumMechanics.CHSH.winProb_attained {ℓ : ℝ} (h₀ : 0 ≤ ℓ) (h₁ : ℓ ≤ 1 / 4) :
  ∃ p, (∀ (s : Bool × Bool), ℓ ≤ p.mass s) ∧ (p.winProb (fun x => false) fun x => false) = 1 - ℓ
```

Hypotheses:

- `h₀ : 0 ≤ ℓ`
- `h₁ : ℓ ≤ 1 / 4`
