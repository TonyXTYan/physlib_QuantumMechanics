# Win probabilities in the GHZ and Svetlichny games

Module `PhyslibQuantumMechanics.Nonlocality.MultipartiteGames`, source [`PhyslibQuantumMechanics/Nonlocality/MultipartiteGames.lean`](../../../PhyslibQuantumMechanics/Nonlocality/MultipartiteGames.lean).

The GHZ game samples the four even setting triples uniformly. A win
requires a positive product for XXX and a negative product at the other
three settings. The Svetlichny game samples all eight triples uniformly.
The target product is positive for at most one second setting and negative
otherwise.

With the setting distributions specified, both local ceilings are 3/4.
The first concerns fully local responses, the second the larger class of
hybrid responses. The optimal quantum probabilities are 1 and (2 + √2)/4
respectively. These statements concern one trial with three scored outputs.

### `PhyslibQuantumMechanics.Multipartite.success`

The probability that the product of the three signs equals t.

```lean
def PhyslibQuantumMechanics.Multipartite.success (P : PhyslibQuantumMechanics.Multipartite.Table)
  (x y z : Bool) (t : ℝ) : ℝ
```

Definition:

```lean
def success (P : Table) (x y z : Bool) (t : ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, if parity a b c = t then P x y z a b c else 0
```

### `PhyslibQuantumMechanics.Multipartite.ghzWin`

Uniform over the even setting triples.

```lean
def PhyslibQuantumMechanics.Multipartite.ghzWin (P : PhyslibQuantumMechanics.Multipartite.Table) : ℝ
```

Definition:

```lean
def ghzWin (P : Table) : ℝ :=
  (success P false false false 1 + success P false true true (-1) +
    success P true false true (-1) + success P true true false (-1)) / 4
```

### `PhyslibQuantumMechanics.Multipartite.svetWin`

Uniform over all setting triples, using the complementary Mermin
test on the odd settings.

```lean
def PhyslibQuantumMechanics.Multipartite.svetWin (P : PhyslibQuantumMechanics.Multipartite.Table) : ℝ
```

Definition:

```lean
def svetWin (P : Table) : ℝ :=
  (4 * ghzWin P + success P false false true 1 + success P false true false 1 +
    success P true false false 1 + success P true true true (-1)) / 8
```

### `PhyslibQuantumMechanics.Multipartite.Normalised`

Normalisation at every setting triple.

```lean
def PhyslibQuantumMechanics.Multipartite.Normalised (P : PhyslibQuantumMechanics.Multipartite.Table) :
  Prop
```

Definition:

```lean
def Normalised (P : Table) : Prop := ∀ x y z, ∑ a, ∑ b, ∑ c, P x y z a b c = 1
```

### `PhyslibQuantumMechanics.Multipartite.LocalLaw.normalised`

Each conditional product law has total mass one, as does its mixture.

```lean
theorem PhyslibQuantumMechanics.Multipartite.LocalLaw.normalised
  {P : PhyslibQuantumMechanics.Multipartite.Table}
  (h : PhyslibQuantumMechanics.Multipartite.LocalLaw P) :
  PhyslibQuantumMechanics.Multipartite.Normalised P
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Multipartite.LocalLaw P`

### `PhyslibQuantumMechanics.Multipartite.HybridLaw.normalised`

Every cut has total mass one even if the joint pair can signal.

```lean
theorem PhyslibQuantumMechanics.Multipartite.HybridLaw.normalised
  {P : PhyslibQuantumMechanics.Multipartite.Table}
  (h : PhyslibQuantumMechanics.Multipartite.HybridLaw P) :
  PhyslibQuantumMechanics.Multipartite.Normalised P
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Multipartite.HybridLaw P`

### `PhyslibQuantumMechanics.Multipartite.ghzWin_eq`

Conversion of the GHZ game into the even Mermin expression.

```lean
theorem PhyslibQuantumMechanics.Multipartite.ghzWin_eq {P : PhyslibQuantumMechanics.Multipartite.Table}
  (h : PhyslibQuantumMechanics.Multipartite.Normalised P) :
  PhyslibQuantumMechanics.Multipartite.ghzWin P =
    1 / 2 +
      PhyslibQuantumMechanics.Multipartite.mermin (PhyslibQuantumMechanics.Multipartite.corr P) / 8
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Multipartite.Normalised P`

### `PhyslibQuantumMechanics.Multipartite.svetWin_eq`

Conversion of the eight-setting game into the Svetlichny expression.

```lean
theorem PhyslibQuantumMechanics.Multipartite.svetWin_eq {P : PhyslibQuantumMechanics.Multipartite.Table}
  (h : PhyslibQuantumMechanics.Multipartite.Normalised P) :
  PhyslibQuantumMechanics.Multipartite.svetWin P =
    1 / 2 +
      PhyslibQuantumMechanics.Multipartite.svetlichny
          (PhyslibQuantumMechanics.Multipartite.corr P) /
        16
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Multipartite.Normalised P`

### `PhyslibQuantumMechanics.Multipartite.ghzWin_local`

The fully local win ceiling in the four-setting game.

```lean
theorem PhyslibQuantumMechanics.Multipartite.ghzWin_local {P : PhyslibQuantumMechanics.Multipartite.Table}
  (h : PhyslibQuantumMechanics.Multipartite.LocalLaw P) :
  PhyslibQuantumMechanics.Multipartite.ghzWin P ≤ 3 / 4
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Multipartite.LocalLaw P`

### `PhyslibQuantumMechanics.Multipartite.svetWin_hybrid`

The hybrid win ceiling in the eight-setting game.

```lean
theorem PhyslibQuantumMechanics.Multipartite.svetWin_hybrid {P : PhyslibQuantumMechanics.Multipartite.Table}
  (h : PhyslibQuantumMechanics.Multipartite.HybridLaw P) :
  PhyslibQuantumMechanics.Multipartite.svetWin P ≤ 3 / 4
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Multipartite.HybridLaw P`

### `PhyslibQuantumMechanics.Multipartite.quantum_game_limits`

Quantum ceilings under the same setting distributions.

```lean
theorem PhyslibQuantumMechanics.Multipartite.quantum_game_limits.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {P : PhyslibQuantumMechanics.Multipartite.Table}
  (hp : PhyslibQuantumMechanics.Multipartite.Normalised P) {A B C : Bool → H →L[ℂ] H} {ψ : H}
  (h :
    PhyslibQuantumMechanics.Multipartite.Realises (PhyslibQuantumMechanics.Multipartite.corr P) A B
      C ψ) :
  PhyslibQuantumMechanics.Multipartite.ghzWin P ≤ 1 ∧
    PhyslibQuantumMechanics.Multipartite.svetWin P ≤ (2 + √2) / 4
```

Hypotheses:

- `[CompleteSpace H]`
- `hp : PhyslibQuantumMechanics.Multipartite.Normalised P`
- `h : PhyslibQuantumMechanics.Multipartite.Realises (PhyslibQuantumMechanics.Multipartite.corr P) A B C ψ`

### `PhyslibQuantumMechanics.Multipartite.game_values`

The two exhibited pure experiments win with probabilities one
and (2 + √2)/4.

```lean
theorem PhyslibQuantumMechanics.Multipartite.game_values :
  PhyslibQuantumMechanics.Multipartite.ghzWin
        (PhyslibQuantumMechanics.Multipartite.experiment 1 0) =
      1 ∧
    PhyslibQuantumMechanics.Multipartite.svetWin
        (PhyslibQuantumMechanics.Multipartite.experiment 1
          PhyslibQuantumMechanics.Multipartite.tilted) =
      (2 + √2) / 4
```
