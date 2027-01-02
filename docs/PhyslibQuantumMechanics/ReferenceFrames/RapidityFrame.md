# The rest frame of a relativistic quantum particle on a line

Module `PhyslibQuantumMechanics.ReferenceFrames.RapidityFrame`, source [`PhyslibQuantumMechanics/ReferenceFrames/RapidityFrame.lean`](../../../PhyslibQuantumMechanics/ReferenceFrames/RapidityFrame.lean).

## Overview

A laboratory C sees two particles A and B with the momenta `p_A` and `p_B` on one line. In the rest
frame of A, the particle B has the momentum `(p_B E_A - E_B p_A) / (m_A c²)` and the laboratory has
`-(m_C / m_A) p_A`. If A is in a superposition of momenta, each part of the state is boosted by its own
velocity. In rapidities this is `(η_A, η_B) ↦ (η_B - η_A, -η_A)`, the rule `place` of `FrameChange`, so
the theorems there carry over.

The step to A is equation 2 of Giacomini, Castro-Ruiz and Brukner, arXiv:1811.08228, with a second
particle added as in Apadula, Castro-Ruiz and Brukner, arXiv:2212.14081.

## Key results

* `seenMomentum_momentum`, `seenEnergy` : what A sees of B, and `E_B' = (E_A E_B - c² p_A p_B) / (m_A c²)`.
* `restFrame`, `restFrame_ae` : **the unitary from the laboratory's frame to the rest frame of A** on
  states that are square-integrable for the invariant measures `dp/E`, and its formula in momenta.
* `restFrame_eq` : in rapidities it is `frameChange`.
* `restFrame_three` : from C to A, on to B and back to C gives the state back.
* `gamma_reciprocal` : the mean time dilation of the laboratory for A is that of A for the laboratory,
  for every superposition.
* `seenMomentum_boost` : a boost of the laboratory changes nothing that A sees of B.
* `restFrame_entangled` : independent packets for the laboratory are entangled for A.
* `tendsto_seenMomentum` : as `c → ∞`, B has the momentum `p_B - (m_B/m_A) p_A`, the Galilean rule.

## Hypotheses

The masses and the speed of light are positive. All motion is along one line, so there is no Wigner
rotation, and spin would be carried along unchanged. **That A sees the others by this rule is the
definition of the frame, taken from the papers; it isn't derived here.** The frame is fixed by the
velocity of A and not by its position. Interactions and time evolution are not treated. The sum of the
energies is not the same in the two frames, because the clocks differ.

## A. What A sees

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.seenMomentum`

The momentum of B in the rest frame of A, from the momenta in the laboratory.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.seenMomentum (mA mB c pA pB : ℝ) : ℝ
```

Definition:

```lean
noncomputable def seenMomentum (mA mB c pA pB : ℝ) : ℝ :=
  (pB * energy mA c pA - energy mB c pB * pA) / (mA * c ^ 2)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.seenMomentum_momentum`

**A sees the relative rapidity.**

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.seenMomentum_momentum {mA mB c : ℝ}
  (hA : 0 < mA) (hB : 0 < mB) (hc : 0 < c) (a b : ℝ) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.seenMomentum mA mB c
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.momentum mA c a)
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.momentum mB c b) =
    PhyslibQuantumMechanics.ReferenceFrames.Relativistic.momentum mB c (b - a)
```

Hypotheses:

- `hA : 0 < mA`
- `hB : 0 < mB`
- `hc : 0 < c`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.seenEnergy`

**The energy of B for A** is the invariant product of the two energy-momentum vectors, divided by
the mass of A.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.seenEnergy {mA mB c : ℝ} (hA : 0 < mA)
  (hB : 0 < mB) (hc : 0 < c) (pA pB : ℝ) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.energy mB c
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.seenMomentum mA mB c pA pB) =
    (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.energy mA c pA *
          PhyslibQuantumMechanics.ReferenceFrames.Relativistic.energy mB c pB -
        c ^ 2 * (pA * pB)) /
      (mA * c ^ 2)
```

Hypotheses:

- `hA : 0 < mA`
- `hB : 0 < mB`
- `hc : 0 < c`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.seenMomentum_self`

A is at rest in its own frame.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.seenMomentum_self {mA c : ℝ} (p : ℝ) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.seenMomentum mA mA c p p = 0
```

## B. The unitary

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rapidities`

The momenta of two particles as rapidities.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rapidities {mA mB c : ℝ} (h₁ : 0 < mA)
  (h₂ : 0 < mB) (hc : 0 < c) : ℝ × ℝ ≃ᵐ ℝ × ℝ
```

Definition:

```lean
noncomputable def rapidities (h₁ : 0 < mA) (h₂ : 0 < mB) (hc : 0 < c) : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
  (rapidityEquiv h₁ hc).prodCongr (rapidityEquiv h₂ hc)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.measurePreserving_rapidities`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.measurePreserving_rapidities {mA mB c : ℝ}
  (h₁ : 0 < mA) (h₂ : 0 < mB) (hc : 0 < c) :
  MeasureTheory.MeasurePreserving
    (⇑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rapidities h₁ h₂ hc))
    ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mA c).prod
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mB c))
    (MeasureTheory.volume.prod MeasureTheory.volume)
```

Hypotheses:

- `h₁ : 0 < mA`
- `h₂ : 0 < mB`
- `hc : 0 < c`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.toRapidity`

States in momenta as states in rapidities.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.toRapidity {mA mB c : ℝ} (h₁ : 0 < mA)
  (h₂ : 0 < mB) (hc : 0 < c) :
  ↥(MeasureTheory.Lp ℂ 2
        ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mA c).prod
          (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mB c))) ≃ₗᵢ[ℂ]
    ↥(MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.prod MeasureTheory.volume))
```

Definition:

```lean
noncomputable def toRapidity (h₁ : 0 < mA) (h₂ : 0 < mB) (hc : 0 < c) :
    Lp ℂ 2 ((shell mA c).prod (shell mB c)) ≃ₗᵢ[ℂ] Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  transport (rapidities h₁ h₂ hc) (measurePreserving_rapidities h₁ h₂ hc)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.restPlace`

The momenta of B and the laboratory for A, from those of A and B for the laboratory.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.restPlace {mA mB mC c : ℝ} (hA : 0 < mA)
  (hB : 0 < mB) (hC : 0 < mC) (hc : 0 < c) : ℝ × ℝ ≃ᵐ ℝ × ℝ
```

Definition:

```lean
noncomputable def restPlace (hA : 0 < mA) (hB : 0 < mB) (hC : 0 < mC) (hc : 0 < c) : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
  ((rapidities hA hB hc).trans (placeEquiv ℝ)).trans (rapidities hB hC hc).symm
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.restPlace_apply`

**The rule in momenta.** The laboratory recoils with the velocity of A, so its momentum is scaled
by the ratio of the masses.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.restPlace_apply {mA mB mC c : ℝ} (hA : 0 < mA)
  (hB : 0 < mB) (hC : 0 < mC) (hc : 0 < c) (p : ℝ × ℝ) :
  (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.restPlace hA hB hC hc) p =
    (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.seenMomentum mA mB c p.1 p.2,
      -(mC / mA * p.1))
```

Hypotheses:

- `hA : 0 < mA`
- `hB : 0 < mB`
- `hC : 0 < mC`
- `hc : 0 < c`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.restPlace_symm_apply`

Back to the laboratory the same rule holds, with the two bodies exchanged.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.restPlace_symm_apply {mA mB mC c : ℝ}
  (hA : 0 < mA) (hB : 0 < mB) (hC : 0 < mC) (hc : 0 < c) (q : ℝ × ℝ) :
  (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.restPlace hA hB hC hc).symm q =
    (-(mA / mC * q.2),
      PhyslibQuantumMechanics.ReferenceFrames.Relativistic.seenMomentum mC mB c q.2 q.1)
```

Hypotheses:

- `hA : 0 < mA`
- `hB : 0 < mB`
- `hC : 0 < mC`
- `hc : 0 < c`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.measurePreserving_restPlace`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.measurePreserving_restPlace {mA mB mC c : ℝ}
  (hA : 0 < mA) (hB : 0 < mB) (hC : 0 < mC) (hc : 0 < c) :
  MeasureTheory.MeasurePreserving
    (⇑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.restPlace hA hB hC hc))
    ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mA c).prod
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mB c))
    ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mB c).prod
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mC c))
```

Hypotheses:

- `hA : 0 < mA`
- `hB : 0 < mB`
- `hC : 0 < mC`
- `hc : 0 < c`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.restFrame`

**The change to the rest frame of A**, a unitary from the states of A and B for the laboratory to
the states of B and the laboratory for A.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.restFrame {mA mB mC c : ℝ} (hA : 0 < mA)
  (hB : 0 < mB) (hC : 0 < mC) (hc : 0 < c) :
  ↥(MeasureTheory.Lp ℂ 2
        ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mA c).prod
          (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mB c))) ≃ₗᵢ[ℂ]
    ↥(MeasureTheory.Lp ℂ 2
        ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mB c).prod
          (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mC c)))
```

Definition:

```lean
noncomputable def restFrame (hA : 0 < mA) (hB : 0 < mB) (hC : 0 < mC) (hc : 0 < c) :
    Lp ℂ 2 ((shell mA c).prod (shell mB c)) ≃ₗᵢ[ℂ] Lp ℂ 2 ((shell mB c).prod (shell mC c)) :=
  transport (restPlace hA hB hC hc) (measurePreserving_restPlace hA hB hC hc)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.restFrame_ae`

**The formula in momenta.** The amplitude for B at `q.1` and the laboratory at `q.2` is the
laboratory's amplitude for A at `-(m_A/m_C) q.2` and B at the momentum boosted by the same velocity.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.restFrame_ae {mA mB mC c : ℝ} (hA : 0 < mA)
  (hB : 0 < mB) (hC : 0 < mC) (hc : 0 < c)
  (ψ :
    ↥(MeasureTheory.Lp ℂ 2
        ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mA c).prod
          (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mB c)))) :
  ↑↑((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.restFrame hA hB hC hc)
          ψ) =ᵐ[(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mB c).prod
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mC c)]
    fun q =>
    ↑↑ψ
      (-(mA / mC * q.2),
        PhyslibQuantumMechanics.ReferenceFrames.Relativistic.seenMomentum mC mB c q.2 q.1)
```

Hypotheses:

- `hA : 0 < mA`
- `hB : 0 < mB`
- `hC : 0 < mC`
- `hc : 0 < c`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.restFrame_eq`

**In rapidities it is the change of frame of `FrameChange`.**

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.restFrame_eq {mA mB mC c : ℝ} (hA : 0 < mA)
  (hB : 0 < mB) (hC : 0 < mC) (hc : 0 < c)
  (ψ :
    ↥(MeasureTheory.Lp ℂ 2
        ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mA c).prod
          (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mB c)))) :
  (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.toRapidity hB hC hc)
      ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.restFrame hA hB hC hc) ψ) =
    (PhyslibQuantumMechanics.ReferenceFrames.frameChange MeasureTheory.volume)
      ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.toRapidity hA hB hc) ψ)
```

Hypotheses:

- `hA : 0 < mA`
- `hB : 0 < mB`
- `hC : 0 < mC`
- `hc : 0 < c`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.restFrame_three`

**Round the three frames**: from the laboratory to A, on to B and back. Each step uses the masses
of its own three bodies.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.restFrame_three {mA mB mC c : ℝ} (hA : 0 < mA)
  (hB : 0 < mB) (hC : 0 < mC) (hc : 0 < c)
  (ψ :
    ↥(MeasureTheory.Lp ℂ 2
        ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mA c).prod
          (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mB c)))) :
  (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.restFrame hC hA hB hc)
      ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.restFrame hB hC hA hc)
        ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.restFrame hA hB hC hc) ψ)) =
    ψ
```

Hypotheses:

- `hA : 0 < mA`
- `hB : 0 < mB`
- `hC : 0 < mC`
- `hc : 0 < c`

## C. Means

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.integral_restFrame`

The mean of `f` for A is the mean of `f ∘ restPlace` for the laboratory.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.integral_restFrame {mA mB mC c : ℝ}
  (hA : 0 < mA) (hB : 0 < mB) (hC : 0 < mC) (hc : 0 < c)
  (ψ :
    ↥(MeasureTheory.Lp ℂ 2
        ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mA c).prod
          (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mB c))))
  (f : ℝ × ℝ → ℝ) :
  ∫ (q : ℝ × ℝ),
      f q *
        ‖↑↑((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.restFrame hA hB hC hc) ψ) q‖ ^
          2 ∂(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mB c).prod
        (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mC c) =
    ∫ (p : ℝ × ℝ),
      f
          (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.seenMomentum mA mB c p.1 p.2,
            -(mC / mA * p.1)) *
        ‖↑↑ψ p‖ ^
          2 ∂(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mA c).prod
        (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mB c)
```

Hypotheses:

- `hA : 0 < mA`
- `hB : 0 < mB`
- `hC : 0 < mC`
- `hc : 0 < c`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.gamma`

The Lorentz factor of a body, the rate at which its clock runs slow.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.gamma (m c p : ℝ) : ℝ
```

Definition:

```lean
noncomputable def gamma (m c p : ℝ) : ℝ := energy m c p / (m * c ^ 2)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.gamma_reciprocal`

**Time dilation is mutual, also on average.** The mean Lorentz factor of the laboratory for A is the
mean Lorentz factor of A for the laboratory, whatever the superposition of velocities.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.gamma_reciprocal {mA mB mC c : ℝ} (hA : 0 < mA)
  (hB : 0 < mB) (hC : 0 < mC) (hc : 0 < c)
  (ψ :
    ↥(MeasureTheory.Lp ℂ 2
        ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mA c).prod
          (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mB c)))) :
  ∫ (q : ℝ × ℝ),
      PhyslibQuantumMechanics.ReferenceFrames.Relativistic.gamma mC c q.2 *
        ‖↑↑((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.restFrame hA hB hC hc) ψ) q‖ ^
          2 ∂(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mB c).prod
        (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mC c) =
    ∫ (p : ℝ × ℝ),
      PhyslibQuantumMechanics.ReferenceFrames.Relativistic.gamma mA c p.1 *
        ‖↑↑ψ p‖ ^
          2 ∂(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mA c).prod
        (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mB c)
```

Hypotheses:

- `hA : 0 < mA`
- `hB : 0 < mB`
- `hC : 0 < mC`
- `hc : 0 < c`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.mean_seenEnergy`

**The energy that A assigns to B**, as a mean over the laboratory's state.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.mean_seenEnergy {mA mB mC c : ℝ} (hA : 0 < mA)
  (hB : 0 < mB) (hC : 0 < mC) (hc : 0 < c)
  (ψ :
    ↥(MeasureTheory.Lp ℂ 2
        ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mA c).prod
          (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mB c)))) :
  ∫ (q : ℝ × ℝ),
      PhyslibQuantumMechanics.ReferenceFrames.Relativistic.energy mB c q.1 *
        ‖↑↑((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.restFrame hA hB hC hc) ψ) q‖ ^
          2 ∂(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mB c).prod
        (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mC c) =
    ∫ (p : ℝ × ℝ),
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.energy mA c p.1 *
              PhyslibQuantumMechanics.ReferenceFrames.Relativistic.energy mB c p.2 -
            c ^ 2 * (p.1 * p.2)) /
          (mA * c ^ 2) *
        ‖↑↑ψ p‖ ^
          2 ∂(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mA c).prod
        (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mB c)
```

Hypotheses:

- `hA : 0 < mA`
- `hB : 0 < mB`
- `hC : 0 < mC`
- `hc : 0 < c`

## D. Boosts of the laboratory

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.seenMomentum_boost`

**A boost of the laboratory changes nothing that A sees of B.** With both rapidities shifted by
`χ`, the relative one is kept and that of the laboratory moves. By `boost_momentum` the shift is a
Lorentz boost.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.seenMomentum_boost {mA mB c : ℝ} (hA : 0 < mA)
  (hB : 0 < mB) (hc : 0 < c) (χ a b : ℝ) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.seenMomentum mA mB c
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.momentum mA c (a - χ))
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.momentum mB c (b - χ)) =
    PhyslibQuantumMechanics.ReferenceFrames.Relativistic.seenMomentum mA mB c
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.momentum mA c a)
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.momentum mB c b)
```

Hypotheses:

- `hA : 0 < mA`
- `hB : 0 < mB`
- `hc : 0 < c`

## E. Entanglement

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shellPacket`

Two independent packets that are Gaussian in rapidity, as a state in momenta.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shellPacket {mA mB c : ℝ} (hA : 0 < mA)
  (hB : 0 < mB) (hc : 0 < c) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
  ↥(MeasureTheory.Lp ℂ 2
      ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mA c).prod
        (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell mB c)))
```

Definition:

```lean
noncomputable def shellPacket (hA : 0 < mA) (hB : 0 < mB) (hc : 0 < c) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) : Lp ℂ 2 ((shell mA c).prod (shell mB c)) :=
  (toRapidity hA hB hc).symm (packet hα hβ)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.restFrame_entangled`

**For A they are entangled**, in rapidities, for all masses and widths.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.restFrame_entangled {mA mB mC c : ℝ}
  (hA : 0 < mA) (hB : 0 < mB) (hC : 0 < mC) (hc : 0 < c) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
  ¬PhyslibQuantumMechanics.ReferenceFrames.IsProduct MeasureTheory.volume
      ↑↑((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.toRapidity hB hC hc)
            ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.restFrame hA hB hC hc)
              (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shellPacket hA hB hc hα hβ)))
```

Hypotheses:

- `hA : 0 < mA`
- `hB : 0 < mB`
- `hC : 0 < mC`
- `hc : 0 < c`
- `hα : 0 < α`
- `hβ : 0 < β`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.purity_restFrame`

The purity of B for A is `√(α / (α + β))`.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.purity_restFrame {mA mB mC c : ℝ} (hA : 0 < mA)
  (hB : 0 < mB) (hC : 0 < mC) (hc : 0 < c) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
  PhyslibQuantumMechanics.ReferenceFrames.purity
      ↑↑((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.toRapidity hB hC hc)
            ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.restFrame hA hB hC hc)
              (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shellPacket hA hB hc hα hβ))) =
    √(α / (α + β))
```

Hypotheses:

- `hA : 0 < mA`
- `hB : 0 < mB`
- `hC : 0 < mC`
- `hc : 0 < c`
- `hα : 0 < α`
- `hβ : 0 < β`

## F. Slow particles

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.tendsto_seenMomentum`

**The limit of slow particles.** For fixed momenta and `c → ∞`, A sees B with the momentum
`p_B - (m_B/m_A) p_A`, which is `m_B` times the difference of the velocities.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.tendsto_seenMomentum {mA mB : ℝ} (hA : 0 < mA)
  (hB : 0 < mB) (pA pB : ℝ) :
  Filter.Tendsto
    (fun c => PhyslibQuantumMechanics.ReferenceFrames.Relativistic.seenMomentum mA mB c pA pB)
    Filter.atTop (nhds (pB - mB / mA * pA))
```

Hypotheses:

- `hA : 0 < mA`
- `hB : 0 < mB`
