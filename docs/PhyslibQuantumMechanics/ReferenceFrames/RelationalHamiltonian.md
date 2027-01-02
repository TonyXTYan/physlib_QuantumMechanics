# The Hamiltonian in the frame of a quantum particle

Module `PhyslibQuantumMechanics.ReferenceFrames.RelationalHamiltonian`, source [`PhyslibQuantumMechanics/ReferenceFrames/RelationalHamiltonian.lean`](../../../PhyslibQuantumMechanics/ReferenceFrames/RelationalHamiltonian.lean).

## Overview

Three bodies A, B and C move under forces between them, and C carries the frame. With the total
momentum of the three equal to 0, the momentum of C is `-(p_A + p_B)`, and the Hamiltonian is

`H = p_A²/2m_A + p_B²/2m_B + (p_A + p_B)²/2m_C + V_AB(x_B - x_A) + V_BC(-x_B) + V_CA(x_A)`.

Seen from A the Hamiltonian has the same form, with the three masses and the three potentials moved
round by one place. The masses enter through their inverses `w = 1/m`, so a laboratory of infinite
mass is `w_C = 0`, the usual textbook Hamiltonian.

## Key results

* `hamiltonian_change` : **the form of the Hamiltonian is the same in every frame**,
  `H_A S = S H_C`.
* `hamiltonian_heavy_laboratory` : for `w_C = 0` the Hamiltonian in the frame of A, written out. B
  moves with the reduced mass, and a term `w_A π_B · π_C` couples B to the laboratory.
* `solves_change_iff` : **`ψ` solves the Schrödinger equation of the laboratory exactly when `S ψ`
  solves the one of A.**
* `frameChange_evol` : on `L²`, for every bounded Hamiltonian `H`, the evolution under `S H S⁻¹` of
  `S ψ` is `S` of the evolution of `ψ`.

With all masses 1 this is the Hamiltonian in equation 20 of Vanrietvelde, Höhn, Giacomini and
Castro-Ruiz, arXiv:1809.00556.

## Hypotheses

In the first three results the states are Schwartz functions at each time, and nothing is asked of
the potentials, because the equation is read point by point. That a solution exists and stays a
Schwartz function is not shown here. The last result has solutions for every bounded `H`, by
`Dynamics.schrodinger`. Kinetic energies are sums over a finite family of directions `e`: for the
line `e = 1`, and in space an orthonormal basis.

## A. Kinetic energy

### `PhyslibQuantumMechanics.ReferenceFrames.momentumSq`

The sum of the squares of the momenta along the directions `m i`.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.momentumSq.{u_1, u_2, u_3} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {ι : Type u_3} [Fintype ι] (ħ : ℝ) (m : ι → E × E) (ψ : SchwartzMap (E × E) F) :
  SchwartzMap (E × E) F
```

Definition:

```lean
noncomputable def momentumSq (ħ : ℝ) (m : ι → E × E) (ψ : 𝓢(E × E, F)) : 𝓢(E × E, F) :=
  ∑ i, momentum ħ (m i) (momentum ħ (m i) ψ)
```

### `PhyslibQuantumMechanics.ReferenceFrames.momentumSq_change`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.momentumSq_change.{u_1, u_2, u_3} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {ι : Type u_3} [Fintype ι] (ħ : ℝ) (m : ι → E × E) (ψ : SchwartzMap (E × E) F) :
  PhyslibQuantumMechanics.ReferenceFrames.momentumSq ħ m
      (PhyslibQuantumMechanics.ReferenceFrames.change ψ) =
    PhyslibQuantumMechanics.ReferenceFrames.change
      (PhyslibQuantumMechanics.ReferenceFrames.momentumSq ħ
        (fun i => (PhyslibQuantumMechanics.ReferenceFrames.placeL E).symm (m i)) ψ)
```

### `PhyslibQuantumMechanics.ReferenceFrames.momentumSq_neg`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.momentumSq_neg.{u_1, u_2, u_3} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {ι : Type u_3} [Fintype ι] (ħ : ℝ) (m : ι → E × E) (ψ : SchwartzMap (E × E) F) :
  PhyslibQuantumMechanics.ReferenceFrames.momentumSq ħ (fun i => -m i) ψ =
    PhyslibQuantumMechanics.ReferenceFrames.momentumSq ħ m ψ
```

### `PhyslibQuantumMechanics.ReferenceFrames.momentum_comm`

Momenta along two directions commute.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.momentum_comm.{u_1, u_2} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F]
  (ħ : ℝ) (m n : E × E) (ψ : SchwartzMap (E × E) F) :
  (PhyslibQuantumMechanics.ReferenceFrames.momentum ħ m)
      ((PhyslibQuantumMechanics.ReferenceFrames.momentum ħ n) ψ) =
    (PhyslibQuantumMechanics.ReferenceFrames.momentum ħ n)
      ((PhyslibQuantumMechanics.ReferenceFrames.momentum ħ m) ψ)
```

### `PhyslibQuantumMechanics.ReferenceFrames.momentumSq_add`

The square of a sum of momenta.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.momentumSq_add.{u_1, u_2, u_3} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {ι : Type u_3} [Fintype ι] (ħ : ℝ) (m n : ι → E × E) (ψ : SchwartzMap (E × E) F) :
  PhyslibQuantumMechanics.ReferenceFrames.momentumSq ħ (fun i => m i + n i) ψ =
    PhyslibQuantumMechanics.ReferenceFrames.momentumSq ħ m ψ +
        2 •
          ∑ i,
            (PhyslibQuantumMechanics.ReferenceFrames.momentum ħ (m i))
              ((PhyslibQuantumMechanics.ReferenceFrames.momentum ħ (n i)) ψ) +
      PhyslibQuantumMechanics.ReferenceFrames.momentumSq ħ n ψ
```

## B. The Hamiltonian and its change

### `PhyslibQuantumMechanics.ReferenceFrames.hamiltonian`

**The Hamiltonian of two bodies seen from a third.** `w₁`, `w₂` and `w₃` are the inverse masses
of the first body, of the second and of the body that carries the frame. `V₁₂`, `V₂₃` and `V₃₁` are
the potentials, each a function of the position of its second body seen from its first.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.hamiltonian.{u_1, u_2, u_3} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {ι : Type u_3} [Fintype ι] (ħ : ℝ) (e : ι → E) (w₁ w₂ w₃ : ℝ) (V₁₂ V₂₃ V₃₁ : E → ℝ)
  (ψ : SchwartzMap (E × E) F) (p : E × E) : F
```

Definition:

```lean
noncomputable def hamiltonian (ħ : ℝ) (e : ι → E) (w₁ w₂ w₃ : ℝ) (V₁₂ V₂₃ V₃₁ : E → ℝ)
    (ψ : 𝓢(E × E, F)) (p : E × E) : F :=
  ((w₁ / 2 : ℝ) : ℂ) • momentumSq ħ (fun i => (e i, 0)) ψ p +
    ((w₂ / 2 : ℝ) : ℂ) • momentumSq ħ (fun i => (0, e i)) ψ p +
    ((w₃ / 2 : ℝ) : ℂ) • momentumSq ħ (fun i => (e i, e i)) ψ p +
    ((V₁₂ (p.2 - p.1) + V₂₃ (-p.2) + V₃₁ p.1 : ℝ) : ℂ) • ψ p
```

### `PhyslibQuantumMechanics.ReferenceFrames.hamiltonian_change`

**Every frame has the same Hamiltonian**, `H_A S = S H_C`. From A the first body is B, the
second is the laboratory C, and A carries the frame. So the masses and the potentials move round by
one place, and nothing else changes.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.hamiltonian_change.{u_1, u_2, u_3} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {ι : Type u_3} [Fintype ι] (ħ : ℝ) (e : ι → E) (wA wB wC : ℝ) (VAB VBC VCA : E → ℝ)
  (ψ : SchwartzMap (E × E) F) (q : E × E) :
  PhyslibQuantumMechanics.ReferenceFrames.hamiltonian ħ e wB wC wA VBC VCA VAB
      (PhyslibQuantumMechanics.ReferenceFrames.change ψ) q =
    PhyslibQuantumMechanics.ReferenceFrames.hamiltonian ħ e wA wB wC VAB VBC VCA ψ (-q.2, q.1 - q.2)
```

### `PhyslibQuantumMechanics.ReferenceFrames.hamiltonian_heavy_laboratory`

**A laboratory of infinite mass, seen from A.** The laboratory's Hamiltonian is
`p_A²/2m_A + p_B²/2m_B + V(x_B - x_A)`. In the frame of A, particle B has the inverse mass
`1/m_A + 1/m_B` of the relative motion, the laboratory has the mass of A, and the two are coupled
through their momenta.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.hamiltonian_heavy_laboratory.{u_1, u_2, u_3} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {ι : Type u_3} [Fintype ι] (ħ : ℝ) (e : ι → E) (wA wB : ℝ) (V : E → ℝ) (φ : SchwartzMap (E × E) F)
  (q : E × E) :
  PhyslibQuantumMechanics.ReferenceFrames.hamiltonian ħ e wB 0 wA 0 0 V φ q =
    ↑((wA + wB) / 2) •
            (PhyslibQuantumMechanics.ReferenceFrames.momentumSq ħ (fun i => (e i, 0)) φ) q +
          ↑(wA / 2) •
            (PhyslibQuantumMechanics.ReferenceFrames.momentumSq ħ (fun i => (0, e i)) φ) q +
        ↑wA •
          (∑ i,
              (PhyslibQuantumMechanics.ReferenceFrames.momentum₁ ħ (e i))
                ((PhyslibQuantumMechanics.ReferenceFrames.momentum₂ ħ (e i)) φ))
            q +
      ↑(V q.1) • φ q
```

## C. The Schrödinger equation

### `PhyslibQuantumMechanics.ReferenceFrames.Solves`

`iħ ∂ψ/∂t = H ψ` at every time and every pair of positions.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Solves.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F] (ħ : ℝ)
  (H : SchwartzMap (E × E) F → E × E → F) (ψ : ℝ → SchwartzMap (E × E) F) : Prop
```

Definition:

```lean
def Solves (ħ : ℝ) (H : 𝓢(E × E, F) → E × E → F) (ψ : ℝ → 𝓢(E × E, F)) : Prop :=
  ∀ t p, HasDerivAt (fun s => ψ s p) (-(I / ħ) • H (ψ t) p) t
```

### `PhyslibQuantumMechanics.ReferenceFrames.solves_change_iff`

**The dynamics is the same in both frames.** A state obeys the Schrödinger equation of the
laboratory exactly when the state that A sees obeys the one of A.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.solves_change_iff.{u_1, u_2, u_3} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {ι : Type u_3} [Fintype ι] (ħ : ℝ) (e : ι → E) (wA wB wC : ℝ) (VAB VBC VCA : E → ℝ)
  (ψ : ℝ → SchwartzMap (E × E) F) :
  (PhyslibQuantumMechanics.ReferenceFrames.Solves ħ
      (PhyslibQuantumMechanics.ReferenceFrames.hamiltonian ħ e wB wC wA VBC VCA VAB) fun t =>
      PhyslibQuantumMechanics.ReferenceFrames.change (ψ t)) ↔
    PhyslibQuantumMechanics.ReferenceFrames.Solves ħ
      (PhyslibQuantumMechanics.ReferenceFrames.hamiltonian ħ e wA wB wC VAB VBC VCA) ψ
```

## D. Bounded Hamiltonians on `L²`

### `PhyslibQuantumMechanics.ReferenceFrames.seen`

The Hamiltonian that A uses, `S H S⁻¹`, for a bounded `H` of the laboratory.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.seen.{u_2, u_4} {F : Type u_2} [NormedAddCommGroup F]
  [NormedSpace ℂ F] {G : Type u_4} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableNeg G] (μ : MeasureTheory.Measure G) [MeasureTheory.SFinite μ] [μ.IsAddLeftInvariant]
  [μ.IsNegInvariant]
  (H : ↥(MeasureTheory.Lp F 2 (μ.prod μ)) →L[ℂ] ↥(MeasureTheory.Lp F 2 (μ.prod μ))) :
  ↥(MeasureTheory.Lp F 2 (μ.prod μ)) →L[ℂ] ↥(MeasureTheory.Lp F 2 (μ.prod μ))
```

Definition:

```lean
noncomputable def seen (H : Lp F 2 (μ.prod μ) →L[ℂ] Lp F 2 (μ.prod μ)) :
    Lp F 2 (μ.prod μ) →L[ℂ] Lp F 2 (μ.prod μ) :=
  (frameChange μ).toContinuousLinearEquiv.toContinuousLinearMap ∘L H ∘L
    (frameChange μ).symm.toContinuousLinearEquiv.toContinuousLinearMap
```

### `PhyslibQuantumMechanics.ReferenceFrames.seen_frameChange`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.seen_frameChange.{u_2, u_4} {F : Type u_2}
  [NormedAddCommGroup F] [NormedSpace ℂ F] {G : Type u_4} [AddCommGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableNeg G] (μ : MeasureTheory.Measure G) [MeasureTheory.SFinite μ]
  [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  (H : ↥(MeasureTheory.Lp F 2 (μ.prod μ)) →L[ℂ] ↥(MeasureTheory.Lp F 2 (μ.prod μ)))
  (ψ : ↥(MeasureTheory.Lp F 2 (μ.prod μ))) :
  (PhyslibQuantumMechanics.ReferenceFrames.seen μ H)
      ((PhyslibQuantumMechanics.ReferenceFrames.frameChange μ) ψ) =
    (PhyslibQuantumMechanics.ReferenceFrames.frameChange μ) (H ψ)
```

Hypotheses:

- `[MeasurableAdd₂ G]`
- `[MeasurableNeg G]`
- `[MeasureTheory.SFinite μ]`
- `[μ.IsAddLeftInvariant]`
- `[μ.IsNegInvariant]`

### `PhyslibQuantumMechanics.ReferenceFrames.frameChange_evol`

**Evolve and change the frame, in either order.**

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.frameChange_evol.{u_2, u_4} {F : Type u_2}
  [NormedAddCommGroup F] [NormedSpace ℂ F] {G : Type u_4} [AddCommGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableNeg G] (μ : MeasureTheory.Measure G) [MeasureTheory.SFinite μ]
  [μ.IsAddLeftInvariant] [μ.IsNegInvariant] [CompleteSpace F] (ħ : ℝ)
  (H : ↥(MeasureTheory.Lp F 2 (μ.prod μ)) →L[ℂ] ↥(MeasureTheory.Lp F 2 (μ.prod μ))) (t : ℝ)
  (ψ : ↥(MeasureTheory.Lp F 2 (μ.prod μ))) :
  (PhyslibQuantumMechanics.ReferenceFrames.frameChange μ)
      ((PhyslibQuantumMechanics.Dynamics.evol ħ H t) ψ) =
    (PhyslibQuantumMechanics.Dynamics.evol ħ (PhyslibQuantumMechanics.ReferenceFrames.seen μ H) t)
      ((PhyslibQuantumMechanics.ReferenceFrames.frameChange μ) ψ)
```

Hypotheses:

- `[MeasurableAdd₂ G]`
- `[MeasurableNeg G]`
- `[MeasureTheory.SFinite μ]`
- `[μ.IsAddLeftInvariant]`
- `[μ.IsNegInvariant]`
- `[CompleteSpace F]`
