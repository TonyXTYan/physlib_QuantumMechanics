# Stern–Gerlach analysers on a pair of spins

Module `PhyslibQuantumMechanics.Nonlocality.SpinBell`, source [`PhyslibQuantumMechanics/Nonlocality/SpinBell.lean`](../../../PhyslibQuantumMechanics/Nonlocality/SpinBell.lean).

Take one spin half at each station. An ideal Stern–Gerlach magnet
resolves the two eigenspaces of the Pauli operator along its axis.
Output 0 has spin +1 in units of ħ/2. The state in the incoming
ports is specified in the common z basis.

* `prob_eq` derives every entry of the joint table from the two
  spin eigenvectors, for arbitrary polar and azimuthal angles.
* `corr_eq` gives minus the scalar product for the singlet. The
  three symmetric Bell states change the signs of two components.
* `singlet_plane` and `singlet_score` specialise to the xz plane.

### `PhyslibQuantumMechanics.SpinBell.Kind`

Bell basis. The last two states are superpositions of the two
fully aligned triplets.

```lean
inductive PhyslibQuantumMechanics.SpinBell.Kind : Type
```

Definition:

```lean
inductive Kind
  | singlet | tripletZero | phiPlus | phiMinus
```

### `PhyslibQuantumMechanics.SpinBell.coeff`

Unnormalised coefficients in Alice row, Bob column order.

```lean
def PhyslibQuantumMechanics.SpinBell.coeff :
  PhyslibQuantumMechanics.SpinBell.Kind → Matrix (Fin 2) (Fin 2) ℂ
```

Definition:

```lean
def coeff : Kind → Matrix (Fin 2) (Fin 2) ℂ
  | .singlet => !![0, 1; -1, 0]
  | .tripletZero => !![0, 1; 1, 0]
  | .phiPlus => !![1, 0; 0, 1]
  | .phiMinus => !![1, 0; 0, -1]
```

### `PhyslibQuantumMechanics.SpinBell.pair`

Unit pair state, with a common phase convention.

```lean
def PhyslibQuantumMechanics.SpinBell.pair (k : PhyslibQuantumMechanics.SpinBell.Kind) :
  PhyslibQuantumMechanics.Bell.PairState
```

Definition:

```lean
def pair (k : Kind) : Bell.PairState :=
  fun ij => ((Real.sqrt 2 / 2 : ℝ) : ℂ) * coeff k ij.1 ij.2
```

### `PhyslibQuantumMechanics.SpinBell.normalised`

```lean
theorem PhyslibQuantumMechanics.SpinBell.normalised (k : PhyslibQuantumMechanics.SpinBell.Kind) :
  ∑ ij, Complex.normSq (PhyslibQuantumMechanics.SpinBell.pair k ij) = 1
```

### `PhyslibQuantumMechanics.SpinBell.exchange`

```lean
theorem PhyslibQuantumMechanics.SpinBell.exchange (k : PhyslibQuantumMechanics.SpinBell.Kind)
  (i j : Fin 2) :
  PhyslibQuantumMechanics.SpinBell.pair k (j, i) =
    (match k with
      | PhyslibQuantumMechanics.SpinBell.Kind.singlet => -1
      | x => 1) *
      PhyslibQuantumMechanics.SpinBell.pair k (i, j)
```

### `PhyslibQuantumMechanics.SpinBell.port`

Stern–Gerlach output eigenvector.

```lean
def PhyslibQuantumMechanics.SpinBell.port (θ φ : ℝ) (i : Fin 2) : PhyslibQuantumMechanics.SpinHalf.State
```

Definition:

```lean
def port (θ φ : ℝ) (i : Fin 2) : State :=
  if i = 0 then up θ φ else down θ φ
```

### `PhyslibQuantumMechanics.SpinBell.analyser`

The rows are the measurement bras.

```lean
def PhyslibQuantumMechanics.SpinBell.analyser (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ
```

Definition:

```lean
def analyser (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  .of (fun i j => conj (port θ φ i j))
```

### `PhyslibQuantumMechanics.SpinBell.port_spin`

```lean
theorem PhyslibQuantumMechanics.SpinBell.port_spin (θ φ : ℝ) (i : Fin 2) :
  (PhyslibQuantumMechanics.SpinHalf.spinAlong θ φ).mulVec
      (PhyslibQuantumMechanics.SpinBell.port θ φ i) =
    if i = 0 then PhyslibQuantumMechanics.SpinBell.port θ φ i
    else -PhyslibQuantumMechanics.SpinBell.port θ φ i
```

### `PhyslibQuantumMechanics.SpinBell.prob`

The joint probability computed by multiplying out the tensor product.

```lean
def PhyslibQuantumMechanics.SpinBell.prob (k : PhyslibQuantumMechanics.SpinBell.Kind) (θ φ η ψ : ℝ) :
  Fin 2 → Fin 2 → ℝ
```

Definition:

```lean
def prob (k : Kind) (θ φ η ψ : ℝ) : Fin 2 → Fin 2 → ℝ :=
  Bell.outProb (analyser θ φ) (analyser η ψ) (pair k)
```

### `PhyslibQuantumMechanics.SpinBell.tensor`

The bilinear correlation of two Bloch vectors.

```lean
def PhyslibQuantumMechanics.SpinBell.tensor (k : PhyslibQuantumMechanics.SpinBell.Kind)
  (x y z u v w : ℝ) : ℝ
```

Definition:

```lean
def tensor (k : Kind) (x y z u v w : ℝ) : ℝ :=
  match k with
    | .singlet => -(x * u + y * v + z * w)
    | .tripletZero => x * u + y * v - z * w
    | .phiPlus => x * u - y * v + z * w
    | .phiMinus => -x * u + y * v + z * w
```

### `PhyslibQuantumMechanics.SpinBell.E`

Evaluate the tensor on the two magnet directions.

```lean
def PhyslibQuantumMechanics.SpinBell.E (k : PhyslibQuantumMechanics.SpinBell.Kind) (θ φ η ψ : ℝ) : ℝ
```

Definition:

```lean
def E (k : Kind) (θ φ η ψ : ℝ) : ℝ :=
  tensor k (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) (Real.cos θ)
    (Real.sin η * Real.cos ψ) (Real.sin η * Real.sin ψ) (Real.cos η)
```

### `PhyslibQuantumMechanics.SpinBell.prob_eq`

Every joint probability for the two independent magnet settings.

```lean
theorem PhyslibQuantumMechanics.SpinBell.prob_eq (k : PhyslibQuantumMechanics.SpinBell.Kind) (θ φ η ψ : ℝ)
  (i j : Fin 2) :
  PhyslibQuantumMechanics.SpinBell.prob k θ φ η ψ i j =
    (1 + (if i = j then 1 else -1) * PhyslibQuantumMechanics.SpinBell.E k θ φ η ψ) / 4
```

### `PhyslibQuantumMechanics.SpinBell.nonneg`

```lean
theorem PhyslibQuantumMechanics.SpinBell.nonneg (k : PhyslibQuantumMechanics.SpinBell.Kind) (θ φ η ψ : ℝ)
  (i j : Fin 2) : 0 ≤ PhyslibQuantumMechanics.SpinBell.prob k θ φ η ψ i j
```

### `PhyslibQuantumMechanics.SpinBell.marginals`

Both local distributions are fair for every distant choice.

```lean
theorem PhyslibQuantumMechanics.SpinBell.marginals (k : PhyslibQuantumMechanics.SpinBell.Kind) (θ φ η ψ : ℝ)
  (i : Fin 2) :
  ∑ j, PhyslibQuantumMechanics.SpinBell.prob k θ φ η ψ i j = 1 / 2 ∧
    ∑ j, PhyslibQuantumMechanics.SpinBell.prob k θ φ η ψ j i = 1 / 2
```

### `PhyslibQuantumMechanics.SpinBell.corr_eq`

```lean
theorem PhyslibQuantumMechanics.SpinBell.corr_eq (k : PhyslibQuantumMechanics.SpinBell.Kind) (θ φ η ψ : ℝ) :
  PhyslibQuantumMechanics.Bell.corr (PhyslibQuantumMechanics.SpinBell.prob k θ φ η ψ) =
    PhyslibQuantumMechanics.SpinBell.E k θ φ η ψ
```

### `PhyslibQuantumMechanics.SpinBell.singlet_plane`

Orientations in the xz plane. Angles are measured from +z towards +x.

```lean
theorem PhyslibQuantumMechanics.SpinBell.singlet_plane (θ η : ℝ) (i j : Fin 2) :
  PhyslibQuantumMechanics.SpinBell.prob PhyslibQuantumMechanics.SpinBell.Kind.singlet θ 0 η 0 i j =
    (1 - (if i = j then 1 else -1) * Real.cos (θ - η)) / 4
```

### `PhyslibQuantumMechanics.SpinBell.singletTable`

Alice uses Z and X. Bob uses the bisectors of Z with X and −X.

```lean
def PhyslibQuantumMechanics.SpinBell.singletTable : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def singletTable : Fine.Table := fun x y a b =>
  prob .singlet (if x then Real.pi / 2 else 0) 0
    (if y then -(Real.pi / 4) else Real.pi / 4) 0
    (if a then 1 else 0) (if b then 1 else 0)
```

### `PhyslibQuantumMechanics.SpinBell.singlet_isotropic`

The sign of the game parameter is negative for these settings.

```lean
theorem PhyslibQuantumMechanics.SpinBell.singlet_isotropic :
  PhyslibQuantumMechanics.SpinBell.singletTable = PhyslibQuantumMechanics.Fine.isotropic (-(√2 / 2))
```

### `PhyslibQuantumMechanics.SpinBell.singlet_score`

```lean
theorem PhyslibQuantumMechanics.SpinBell.singlet_score :
  PhyslibQuantumMechanics.Fine.score PhyslibQuantumMechanics.SpinBell.singletTable false false =
    -(2 * √2)
```

### `PhyslibQuantumMechanics.SpinBell.relabel`

Reversing just Bob's answer gives the entire ideal Bragg table.

```lean
theorem PhyslibQuantumMechanics.SpinBell.relabel (x y a b : Bool) :
  (PhyslibQuantumMechanics.SpinBell.singletTable x y a !b) =
    PhyslibQuantumMechanics.Fine.isotropic (√2 / 2) x y a b
```

### `PhyslibQuantumMechanics.SpinBell.aligned`

The remaining magnetic sublevels of the triplet, prepared with
both spins up (m = +1) or both down (m = −1) along z.

```lean
def PhyslibQuantumMechanics.SpinBell.aligned (r : Fin 2) : PhyslibQuantumMechanics.Bell.PairState
```

Definition:

```lean
def aligned (r : Fin 2) : Bell.PairState := fun ij => if ij = (r,r) then 1 else 0
```

### `PhyslibQuantumMechanics.SpinBell.aligned_prob`

The Stern–Gerlach distribution now factors into two biased marginals.

```lean
theorem PhyslibQuantumMechanics.SpinBell.aligned_prob (r : Fin 2) (θ φ η ψ : ℝ) (i j : Fin 2) :
  PhyslibQuantumMechanics.Bell.outProb (PhyslibQuantumMechanics.SpinBell.analyser θ φ)
      (PhyslibQuantumMechanics.SpinBell.analyser η ψ) (PhyslibQuantumMechanics.SpinBell.aligned r) i
      j =
    (1 + (if i = r then 1 else -1) * Real.cos θ) / 2 *
      ((1 + (if j = r then 1 else -1) * Real.cos η) / 2)
```

### `PhyslibQuantumMechanics.SpinBell.aligned_local`

Neither aligned state violates CHSH for any four magnet directions.

```lean
theorem PhyslibQuantumMechanics.SpinBell.aligned_local (r : Fin 2) (φ₀ φ₁ ψ₀ ψ₁ a₀ a₁ b₀ b₁ : ℝ) :
  |PhyslibQuantumMechanics.Bell.corr
              (PhyslibQuantumMechanics.Bell.outProb
                (PhyslibQuantumMechanics.SpinBell.analyser a₀ φ₀)
                (PhyslibQuantumMechanics.SpinBell.analyser b₀ ψ₀)
                (PhyslibQuantumMechanics.SpinBell.aligned r)) +
            PhyslibQuantumMechanics.Bell.corr
              (PhyslibQuantumMechanics.Bell.outProb
                (PhyslibQuantumMechanics.SpinBell.analyser a₀ φ₀)
                (PhyslibQuantumMechanics.SpinBell.analyser b₁ ψ₁)
                (PhyslibQuantumMechanics.SpinBell.aligned r)) +
          PhyslibQuantumMechanics.Bell.corr
            (PhyslibQuantumMechanics.Bell.outProb (PhyslibQuantumMechanics.SpinBell.analyser a₁ φ₁)
              (PhyslibQuantumMechanics.SpinBell.analyser b₀ ψ₀)
              (PhyslibQuantumMechanics.SpinBell.aligned r)) -
        PhyslibQuantumMechanics.Bell.corr
          (PhyslibQuantumMechanics.Bell.outProb (PhyslibQuantumMechanics.SpinBell.analyser a₁ φ₁)
            (PhyslibQuantumMechanics.SpinBell.analyser b₁ ψ₁)
            (PhyslibQuantumMechanics.SpinBell.aligned r))| ≤
    2
```
