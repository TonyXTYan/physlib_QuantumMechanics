# The full entanglement-swapping table

Module `PhyslibQuantumMechanics.Nonlocality.NetworkTable`, source [`PhyslibQuantumMechanics/Nonlocality/NetworkTable.lean`](../../../PhyslibQuantumMechanics/Nonlocality/NetworkTable.lean).

The visibility parameter `v` multiplies the three-party correlations.
The conditional law keeps every middle result. All pairs of stations
have uniform marginals, even at unit visibility. This gives a direct
no-signalling check and fixes the effect of replacing either edge
output by an independent fair bit.

The pure table is derived from two Bell pairs and three projective
measurements in `NetworkSwap`.

### `PhyslibQuantumMechanics.Network.parity`

The two parity terms of the visibility family.

```lean
def PhyslibQuantumMechanics.Network.parity (x z : PhyslibQuantumMechanics.Network.Bit)
  (b : PhyslibQuantumMechanics.Network.Bits) : ℝ
```

Definition:

```lean
def parity (x z : Bit) (b : Bits) : ℝ :=
  (sign b.1 + sign x * sign z * sign b.2) / 2
```

### `PhyslibQuantumMechanics.Network.family`

Full table on sixteen outputs at visibility `v`.

```lean
def PhyslibQuantumMechanics.Network.family (v : ℝ) : PhyslibQuantumMechanics.Network.Table
```

Definition:

```lean
def family (v : ℝ) : Table := fun x z a b c =>
  (1 + v * sign a * sign c * parity x z b) / 16
```

### `PhyslibQuantumMechanics.Network.edge_marginal`

All four edge outputs are equiprobable after forgetting the middle result.

```lean
theorem PhyslibQuantumMechanics.Network.edge_marginal (v : ℝ)
  (x z a c : PhyslibQuantumMechanics.Network.Bit) :
  ∑ b, PhyslibQuantumMechanics.Network.family v x z a b c = 1 / 4
```

### `PhyslibQuantumMechanics.Network.left_marginal`

Alice and the middle station have a uniform joint distribution.

```lean
theorem PhyslibQuantumMechanics.Network.left_marginal (v : ℝ) (x z a : PhyslibQuantumMechanics.Network.Bit)
  (b : PhyslibQuantumMechanics.Network.Bits) :
  ∑ c, PhyslibQuantumMechanics.Network.family v x z a b c = 1 / 8
```

### `PhyslibQuantumMechanics.Network.right_marginal`

Charlie and the middle station have a uniform joint distribution.

```lean
theorem PhyslibQuantumMechanics.Network.right_marginal (v : ℝ) (x z : PhyslibQuantumMechanics.Network.Bit)
  (b : PhyslibQuantumMechanics.Network.Bits) (c : PhyslibQuantumMechanics.Network.Bit) :
  ∑ a, PhyslibQuantumMechanics.Network.family v x z a b c = 1 / 8
```

### `PhyslibQuantumMechanics.Network.middle_marginal`

Each of the four results at the middle station occurs on a quarter of the trials.

```lean
theorem PhyslibQuantumMechanics.Network.middle_marginal (v : ℝ) (x z : PhyslibQuantumMechanics.Network.Bit)
  (b : PhyslibQuantumMechanics.Network.Bits) :
  ∑ a, ∑ c, PhyslibQuantumMechanics.Network.family v x z a b c = 1 / 4
```

### `PhyslibQuantumMechanics.Network.family_law`

The visibility family is normalised and nonnegative on the physical interval.

```lean
theorem PhyslibQuantumMechanics.Network.family_law {v : ℝ} (h₀ : 0 ≤ v) (h₁ : v ≤ 1) :
  PhyslibQuantumMechanics.Network.IsLaw (PhyslibQuantumMechanics.Network.family v)
```

Hypotheses:

- `h₀ : 0 ≤ v`
- `h₁ : v ≤ 1`

### `PhyslibQuantumMechanics.Network.family_noSignalling`

Every physical visibility gives no-signalling statistics.

```lean
theorem PhyslibQuantumMechanics.Network.family_noSignalling (v : ℝ) :
  PhyslibQuantumMechanics.Network.NoSignalling (PhyslibQuantumMechanics.Network.family v)
```

### `PhyslibQuantumMechanics.Network.family_corr_zero`

Correlation of the first middle bit with both edges.

```lean
theorem PhyslibQuantumMechanics.Network.family_corr_zero (v : ℝ)
  (x z : PhyslibQuantumMechanics.Network.Bit) :
  PhyslibQuantumMechanics.Network.corr (PhyslibQuantumMechanics.Network.family v) 0 x z = v / 2
```

### `PhyslibQuantumMechanics.Network.family_corr_one`

Correlation of the second middle bit with both edges.

```lean
theorem PhyslibQuantumMechanics.Network.family_corr_one (v : ℝ)
  (x z : PhyslibQuantumMechanics.Network.Bit) :
  PhyslibQuantumMechanics.Network.corr (PhyslibQuantumMechanics.Network.family v) 1 x z =
    PhyslibQuantumMechanics.Network.sign x * PhyslibQuantumMechanics.Network.sign z * v / 2
```

### `PhyslibQuantumMechanics.Network.family_scores`

The two signed averages each have value `v / 2`.

```lean
theorem PhyslibQuantumMechanics.Network.family_scores (v : ℝ) :
  PhyslibQuantumMechanics.Network.score (PhyslibQuantumMechanics.Network.family v) 0 = v / 2 ∧
    PhyslibQuantumMechanics.Network.score (PhyslibQuantumMechanics.Network.family v) 1 = v / 2
```

### `PhyslibQuantumMechanics.Network.family_witness`

The witness is the square root of twice the visibility.

```lean
theorem PhyslibQuantumMechanics.Network.family_witness {v : ℝ} (h : 0 ≤ v) :
  PhyslibQuantumMechanics.Network.witness (PhyslibQuantumMechanics.Network.family v) = √(2 * v)
```

Hypotheses:

- `h : 0 ≤ v`

### `PhyslibQuantumMechanics.Network.family_violation`

The nonlinear witness detects a violation exactly above one half.

```lean
theorem PhyslibQuantumMechanics.Network.family_violation {v : ℝ} (h : 0 ≤ v) :
  1 < PhyslibQuantumMechanics.Network.witness (PhyslibQuantumMechanics.Network.family v) ↔ 1 / 2 < v
```

Hypotheses:

- `h : 0 ≤ v`

### `PhyslibQuantumMechanics.Network.readout`

Keep the input bit with probability r. Otherwise generate a fresh fair bit.

```lean
def PhyslibQuantumMechanics.Network.readout (r : ℝ)
  (input output : PhyslibQuantumMechanics.Network.Bit) : ℝ
```

Definition:

```lean
def readout (r : ℝ) (input output : Bit) : ℝ :=
  (if output = input then r else 0) + (1 - r) / 2
```

### `PhyslibQuantumMechanics.Network.readout_law`

This replacement rule defines a binary channel.

```lean
theorem PhyslibQuantumMechanics.Network.readout_law {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1)
  (a : PhyslibQuantumMechanics.Network.Bit) :
  (∀ (b : PhyslibQuantumMechanics.Network.Bit), 0 ≤ PhyslibQuantumMechanics.Network.readout r a b) ∧
    ∑ b, PhyslibQuantumMechanics.Network.readout r a b = 1
```

Hypotheses:

- `h₀ : 0 ≤ r`
- `h₁ : r ≤ 1`

### `PhyslibQuantumMechanics.Network.noisy`

Apply independent replacement channels at Alice and Charlie.

```lean
def PhyslibQuantumMechanics.Network.noisy (r t : ℝ) (P : PhyslibQuantumMechanics.Network.Table) :
  PhyslibQuantumMechanics.Network.Table
```

Definition:

```lean
def noisy (r t : ℝ) (P : Table) : Table := fun x z a b c =>
  ∑ i, ∑ j, readout r i a * readout t j c * P x z i b j
```

### `PhyslibQuantumMechanics.Network.noisy_family`

Independent local replacement multiplies the visibilities.

```lean
theorem PhyslibQuantumMechanics.Network.noisy_family (r t v : ℝ) :
  PhyslibQuantumMechanics.Network.noisy r t (PhyslibQuantumMechanics.Network.family v) =
    PhyslibQuantumMechanics.Network.family (v * (r * t))
```
