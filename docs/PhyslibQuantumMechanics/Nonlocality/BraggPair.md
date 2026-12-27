# Two Bragg observations on an entangled pair

Module `PhyslibQuantumMechanics.Nonlocality.BraggPair`, source [`PhyslibQuantumMechanics/Nonlocality/BraggPair.lean`](../../../PhyslibQuantumMechanics/Nonlocality/BraggPair.lean).

## Overview

A local pulse and a score for every momentum rung give a binary measurement.
Acting on the first or second atom gives a vector in a common complex inner
product space for all phase choices. The real inner product of these vectors
is the unnormalised correlation. Each vector has the norm of the input. No
atom is discarded for leaving the two central rungs.

## Key results

* `norm_left_sub_idealLeft_le` and `norm_right_sub_idealRight_le` bound the
  change of each vector by `0.0199` times the input norm.
* `inner_input_left`, `inner_input_right` and `inner_left_right` give the
  actual single and joint scores from the transition amplitudes to rung one.
* `inner_idealLeft_idealRight` gives the ideal joint score for arbitrary
  complex weights. The ideal single scores vanish.
* `outcome_nonneg` and `outcome_scores` show that the four joint weights
  are nonnegative, sum to the initial weight and reproduce the scores.

## Hypotheses

The distinguishable atoms start in `u|00⟩ + w|11⟩`. All formulas retain
the factor `T = |u|² + |w|²`. Divide by `T` for probabilities when `T > 0`.
Each setting uses its own `CertifiedPulse` on one atom. There is no
interaction during the pulses. A detected atom scores `-1` on rung one and
`+1` everywhere else. The result concerns the pulse and readout before
detector losses. Preparing and assigning the paired modes to the two local
momentum ladders are assumptions.

### `PhyslibQuantumMechanics.Bragg.BraggPair.Space`

Both local momentum ladders in one complex inner product space.

```lean
abbrev PhyslibQuantumMechanics.Bragg.BraggPair.Space : Type
```

Definition:

```lean
abbrev Space := Ladder ⊗[ℂ] Ladder
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.input`

The incident pair `u|00⟩ + w|11⟩`, without a normalisation factor.

```lean
def PhyslibQuantumMechanics.Bragg.BraggPair.input (u w : ℂ) :
  PhyslibQuantumMechanics.Bragg.BraggPair.Space
```

Definition:

```lean
def input (u w : ℂ) : Space := columns ket u w
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.left`

Apply the signed observable to the first atom alone.

```lean
def PhyslibQuantumMechanics.Bragg.BraggPair.left {α : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse α) (u w : ℂ) :
  PhyslibQuantumMechanics.Bragg.BraggPair.Space
```

Definition:

```lean
def left (p : CertifiedPulse α) (u w : ℂ) : Space :=
  columns (fun j => p.observe (ket j)) u w
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.right`

Apply the signed observable to the second atom alone.

```lean
def PhyslibQuantumMechanics.Bragg.BraggPair.right {β : ℝ}
  (q : PhyslibQuantumMechanics.Bragg.CertifiedPulse β) (u w : ℂ) :
  PhyslibQuantumMechanics.Bragg.BraggPair.Space
```

Definition:

```lean
def right (q : CertifiedPulse β) (u w : ℂ) : Space :=
  TensorProduct.comm ℂ Ladder Ladder (left q u w)
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.idealLeft`

The first atom with an ideal splitter.

```lean
def PhyslibQuantumMechanics.Bragg.BraggPair.idealLeft (α : ℝ) (u w : ℂ) :
  PhyslibQuantumMechanics.Bragg.BraggPair.Space
```

Definition:

```lean
def idealLeft (α : ℝ) (u w : ℂ) : Space := columns (ideal α) u w
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.idealRight`

The second atom with an ideal splitter.

```lean
def PhyslibQuantumMechanics.Bragg.BraggPair.idealRight (β : ℝ) (u w : ℂ) :
  PhyslibQuantumMechanics.Bragg.BraggPair.Space
```

Definition:

```lean
def idealRight (β : ℝ) (u w : ℂ) : Space :=
  TensorProduct.comm ℂ Ladder Ladder (idealLeft β u w)
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.singleScore`

Weight times the mean local score. The negative port is rung one.

```lean
def PhyslibQuantumMechanics.Bragg.BraggPair.singleScore {α : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse α) (u w : ℂ) : ℝ
```

Definition:

```lean
def singleScore (p : CertifiedPulse α) (u w : ℂ) : ℝ :=
  ‖u‖ ^ 2 + ‖w‖ ^ 2 - 2 * (‖u * p.negative 0‖ ^ 2 + ‖w * p.negative 1‖ ^ 2)
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.jointScore`

Weight times the mean product of scores, obtained by expanding the product
of `1 - 2·indicator(negative port)` for the two atoms.

```lean
def PhyslibQuantumMechanics.Bragg.BraggPair.jointScore {α β : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse α)
  (q : PhyslibQuantumMechanics.Bragg.CertifiedPulse β) (u w : ℂ) : ℝ
```

Definition:

```lean
def jointScore (p : CertifiedPulse α) (q : CertifiedPulse β) (u w : ℂ) : ℝ :=
  singleScore p u w + singleScore q u w - (‖u‖ ^ 2 + ‖w‖ ^ 2) +
    4 * ‖u * p.negative 0 * q.negative 0 + w * p.negative 1 * q.negative 1‖ ^ 2
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.norm_input`

The squared norm of the pair is the sum of the two incident weights.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.norm_input (u w : ℂ) :
  ‖PhyslibQuantumMechanics.Bragg.BraggPair.input u w‖ = √(‖u‖ ^ 2 + ‖w‖ ^ 2)
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.norm_left`

The first local observation preserves the norm of the full pair.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.norm_left {α : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse α) (u w : ℂ) :
  ‖PhyslibQuantumMechanics.Bragg.BraggPair.left p u w‖ = √(‖u‖ ^ 2 + ‖w‖ ^ 2)
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.norm_right`

The second local observation preserves the norm of the full pair.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.norm_right {β : ℝ}
  (q : PhyslibQuantumMechanics.Bragg.CertifiedPulse β) (u w : ℂ) :
  ‖PhyslibQuantumMechanics.Bragg.BraggPair.right q u w‖ = √(‖u‖ ^ 2 + ‖w‖ ^ 2)
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.norm_idealLeft`

The ideal first observable preserves the pair norm.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.norm_idealLeft (a : ℝ) (u w : ℂ) :
  ‖PhyslibQuantumMechanics.Bragg.BraggPair.idealLeft a u w‖ = √(‖u‖ ^ 2 + ‖w‖ ^ 2)
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.norm_idealRight`

The ideal second observable preserves the pair norm.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.norm_idealRight (b : ℝ) (u w : ℂ) :
  ‖PhyslibQuantumMechanics.Bragg.BraggPair.idealRight b u w‖ = √(‖u‖ ^ 2 + ‖w‖ ^ 2)
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.norm_left_sub_idealLeft_le`

Applying the signed first observable costs at most twice the pulse error
times the norm of the entire pair.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.norm_left_sub_idealLeft_le {α : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse α) (u w : ℂ) :
  ‖PhyslibQuantumMechanics.Bragg.BraggPair.left p u w -
        PhyslibQuantumMechanics.Bragg.BraggPair.idealLeft α u w‖ ≤
    199e-4 * √(‖u‖ ^ 2 + ‖w‖ ^ 2)
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.norm_right_sub_idealRight_le`

The same change bound for the second atom.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.norm_right_sub_idealRight_le {β : ℝ}
  (q : PhyslibQuantumMechanics.Bragg.CertifiedPulse β) (u w : ℂ) :
  ‖PhyslibQuantumMechanics.Bragg.BraggPair.right q u w -
        PhyslibQuantumMechanics.Bragg.BraggPair.idealRight β u w‖ ≤
    199e-4 * √(‖u‖ ^ 2 + ‖w‖ ^ 2)
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.observe_matrix`

Matrix entries of the signed observable between the two input modes.
The negative-port amplitudes come from the entire ladder.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.observe_matrix {α : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse α) (i j : Fin 2) :
  inner ℂ (PhyslibQuantumMechanics.Bragg.CertifiedPulse.ket i)
      (p.observe (PhyslibQuantumMechanics.Bragg.CertifiedPulse.ket j)) =
    inner ℂ (PhyslibQuantumMechanics.Bragg.CertifiedPulse.ket i)
        (PhyslibQuantumMechanics.Bragg.CertifiedPulse.ket j) -
      2 * p.negative j * (starRingEnd ℂ) (p.negative i)
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.inner_input_left`

The inner product with the input gives the first local score.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.inner_input_left {α : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse α) (u w : ℂ) :
  (inner ℂ (PhyslibQuantumMechanics.Bragg.BraggPair.input u w)
        (PhyslibQuantumMechanics.Bragg.BraggPair.left p u w)).re =
    PhyslibQuantumMechanics.Bragg.BraggPair.singleScore p u w
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.inner_input_right`

The inner product with the input gives the second local score.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.inner_input_right {β : ℝ}
  (q : PhyslibQuantumMechanics.Bragg.CertifiedPulse β) (u w : ℂ) :
  (inner ℂ (PhyslibQuantumMechanics.Bragg.BraggPair.input u w)
        (PhyslibQuantumMechanics.Bragg.BraggPair.right q u w)).re =
    PhyslibQuantumMechanics.Bragg.BraggPair.singleScore q u w
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.inner_input_idealLeft`

The ideal first measurement is unbiased for any incident amplitudes.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.inner_input_idealLeft (a : ℝ) (u w : ℂ) :
  (inner ℂ (PhyslibQuantumMechanics.Bragg.BraggPair.input u w)
        (PhyslibQuantumMechanics.Bragg.BraggPair.idealLeft a u w)).re =
    0
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.inner_input_idealRight`

The ideal second measurement is unbiased for any incident amplitudes.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.inner_input_idealRight (b : ℝ) (u w : ℂ) :
  (inner ℂ (PhyslibQuantumMechanics.Bragg.BraggPair.input u w)
        (PhyslibQuantumMechanics.Bragg.BraggPair.idealRight b u w)).re =
    0
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.inner_left_right`

The measured correlation comes from the two negative-port amplitudes on each
side. Every other rung contributes with positive sign.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.inner_left_right {α β : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse α)
  (q : PhyslibQuantumMechanics.Bragg.CertifiedPulse β) (u w : ℂ) :
  (inner ℂ (PhyslibQuantumMechanics.Bragg.BraggPair.left p u w)
        (PhyslibQuantumMechanics.Bragg.BraggPair.right q u w)).re =
    PhyslibQuantumMechanics.Bragg.BraggPair.jointScore p q u w
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.inner_idealLeft_idealRight`

The ideal correlation retains the phase of the incoming pair.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.inner_idealLeft_idealRight (a b : ℝ) (u w : ℂ) :
  (inner ℂ (PhyslibQuantumMechanics.Bragg.BraggPair.idealLeft a u w)
        (PhyslibQuantumMechanics.Bragg.BraggPair.idealRight b u w)).re =
    -((starRingEnd ℂ) u * w * PhyslibQuantumMechanics.Bragg.ph (-(a + b))).re * 2
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.alice`

The signed observable on the first factor of the full two-atom space.

```lean
def PhyslibQuantumMechanics.Bragg.BraggPair.alice {α : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse α) :
  PhyslibQuantumMechanics.Bragg.BraggPair.Space →ₗᵢ[ℂ] PhyslibQuantumMechanics.Bragg.BraggPair.Space
```

Definition:

```lean
def alice (p : CertifiedPulse α) : Space →ₗᵢ[ℂ] Space :=
  p.observe.toLinearIsometry.rTensor Ladder
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.bob`

The signed observable on the second factor of the full two-atom space.

```lean
def PhyslibQuantumMechanics.Bragg.BraggPair.bob {β : ℝ}
  (q : PhyslibQuantumMechanics.Bragg.CertifiedPulse β) :
  PhyslibQuantumMechanics.Bragg.BraggPair.Space →ₗᵢ[ℂ] PhyslibQuantumMechanics.Bragg.BraggPair.Space
```

Definition:

```lean
def bob (q : CertifiedPulse β) : Space →ₗᵢ[ℂ] Space :=
  q.observe.toLinearIsometry.lTensor Ladder
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.alice_tmul`

The first observation leaves the second factor unchanged.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.alice_tmul {α : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse α)
  (x y : ↥PhyslibQuantumMechanics.Bragg.Ladder) :
  (PhyslibQuantumMechanics.Bragg.BraggPair.alice p) (x ⊗ₜ[ℂ] y) = p.observe x ⊗ₜ[ℂ] y
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.bob_tmul`

The second observation leaves the first factor unchanged.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.bob_tmul {β : ℝ}
  (q : PhyslibQuantumMechanics.Bragg.CertifiedPulse β)
  (x y : ↥PhyslibQuantumMechanics.Bragg.Ladder) :
  (PhyslibQuantumMechanics.Bragg.BraggPair.bob q) (x ⊗ₜ[ℂ] y) = x ⊗ₜ[ℂ] q.observe y
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.alice_input`

The first tensor factor gives the first observation vector for the incident pair.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.alice_input {α : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse α) (u w : ℂ) :
  (PhyslibQuantumMechanics.Bragg.BraggPair.alice p)
      (PhyslibQuantumMechanics.Bragg.BraggPair.input u w) =
    PhyslibQuantumMechanics.Bragg.BraggPair.left p u w
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.bob_input`

The second tensor factor gives the second observation vector for the incident pair.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.bob_input {β : ℝ}
  (q : PhyslibQuantumMechanics.Bragg.CertifiedPulse β) (u w : ℂ) :
  (PhyslibQuantumMechanics.Bragg.BraggPair.bob q)
      (PhyslibQuantumMechanics.Bragg.BraggPair.input u w) =
    PhyslibQuantumMechanics.Bragg.BraggPair.right q u w
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.alice_involutive`

Applying the first sign operator twice gives the original state.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.alice_involutive {α : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse α)
  (x : PhyslibQuantumMechanics.Bragg.BraggPair.Space) :
  (PhyslibQuantumMechanics.Bragg.BraggPair.alice p)
      ((PhyslibQuantumMechanics.Bragg.BraggPair.alice p) x) =
    x
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.alice_bob_commute`

The two sign operators commute because they act on different atoms.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.alice_bob_commute {α β : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse α)
  (q : PhyslibQuantumMechanics.Bragg.CertifiedPulse β)
  (x : PhyslibQuantumMechanics.Bragg.BraggPair.Space) :
  (PhyslibQuantumMechanics.Bragg.BraggPair.alice p)
      ((PhyslibQuantumMechanics.Bragg.BraggPair.bob q) x) =
    (PhyslibQuantumMechanics.Bragg.BraggPair.bob q)
      ((PhyslibQuantumMechanics.Bragg.BraggPair.alice p) x)
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.score_rows`

Both rows of the two-outcome table are nonnegative. For the first row,
the two weights are `(T + A ± (B + C))/4`, where `A, B` are the single scores
and `C` is the joint score. The second row uses `T - A` and `B - C`.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.score_rows {α β : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse α)
  (q : PhyslibQuantumMechanics.Bragg.CertifiedPulse β) (u w : ℂ) :
  |PhyslibQuantumMechanics.Bragg.BraggPair.singleScore q u w +
          PhyslibQuantumMechanics.Bragg.BraggPair.jointScore p q u w| ≤
      ‖u‖ ^ 2 + ‖w‖ ^ 2 + PhyslibQuantumMechanics.Bragg.BraggPair.singleScore p u w ∧
    |PhyslibQuantumMechanics.Bragg.BraggPair.singleScore q u w -
          PhyslibQuantumMechanics.Bragg.BraggPair.jointScore p q u w| ≤
      ‖u‖ ^ 2 + ‖w‖ ^ 2 - PhyslibQuantumMechanics.Bragg.BraggPair.singleScore p u w
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.outcome`

Weights for the two local scores. Index zero represents `+1` and index one
represents `-1`. The table sums to the initial pair weight.

```lean
def PhyslibQuantumMechanics.Bragg.BraggPair.outcome {α β : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse α)
  (q : PhyslibQuantumMechanics.Bragg.CertifiedPulse β) (u w : ℂ) (i j : Fin 2) : ℝ
```

Definition:

```lean
def outcome (p : CertifiedPulse α) (q : CertifiedPulse β) (u w : ℂ) (i j : Fin 2) : ℝ :=
  let T := ‖u‖ ^ 2 + ‖w‖ ^ 2
  let A := singleScore p u w
  let B := singleScore q u w
  let C := jointScore p q u w
  if i = 0 then
    if j = 0 then (T + A + (B + C)) / 4 else (T + A - (B + C)) / 4
  else
    if j = 0 then (T - A + (B - C)) / 4 else (T - A - (B - C)) / 4
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.outcome_nonneg`

Every joint weight is nonnegative, including the cases with a single
negative outcome.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.outcome_nonneg {α β : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse α)
  (q : PhyslibQuantumMechanics.Bragg.CertifiedPulse β) (u w : ℂ) (i j : Fin 2) :
  0 ≤ PhyslibQuantumMechanics.Bragg.BraggPair.outcome p q u w i j
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.outcome_scores`

The joint weights reproduce the two single scores and their correlation
without conditioning on the output ports.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.outcome_scores {α β : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse α)
  (q : PhyslibQuantumMechanics.Bragg.CertifiedPulse β) (u w : ℂ) :
  have r := PhyslibQuantumMechanics.Bragg.BraggPair.outcome p q u w;
  r 0 0 + r 0 1 + r 1 0 + r 1 1 = ‖u‖ ^ 2 + ‖w‖ ^ 2 ∧
    r 0 0 + r 0 1 - r 1 0 - r 1 1 = PhyslibQuantumMechanics.Bragg.BraggPair.singleScore p u w ∧
      r 0 0 - r 0 1 + r 1 0 - r 1 1 = PhyslibQuantumMechanics.Bragg.BraggPair.singleScore q u w ∧
        r 0 0 - r 0 1 - r 1 0 + r 1 1 = PhyslibQuantumMechanics.Bragg.BraggPair.jointScore p q u w
```

### `PhyslibQuantumMechanics.Bragg.BraggPair.outcome_both_negative`

The weight at `(-1,-1)` is the squared modulus of the coherent transition
amplitude to rung one on both sides.

```lean
theorem PhyslibQuantumMechanics.Bragg.BraggPair.outcome_both_negative {α β : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse α)
  (q : PhyslibQuantumMechanics.Bragg.CertifiedPulse β) (u w : ℂ) :
  PhyslibQuantumMechanics.Bragg.BraggPair.outcome p q u w 1 1 =
    ‖u * p.negative 0 * q.negative 0 + w * p.negative 1 * q.negative 1‖ ^ 2
```
