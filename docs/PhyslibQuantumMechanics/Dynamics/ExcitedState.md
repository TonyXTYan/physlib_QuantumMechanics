# Where the light potential comes from: an atom with an excited state

Module `PhyslibQuantumMechanics.Dynamics.ExcitedState`, source [`PhyslibQuantumMechanics/Dynamics/ExcitedState.lean`](../../../PhyslibQuantumMechanics/Dynamics/ExcitedState.lean).

## Overview

Light that is far from the resonance of an atom acts on its ground state like a potential. This file derives it. The atom has a ground state and an excited state, each with
its motion, and the light couples them by `W`:

  `i g' = W† e`,  `i e' = -z e + W g`,  `z = D + iΓ/2`,

in the frame that turns with the kinetic energies and the light. `D` is how far the light is above the resonance, as an angular frequency, and `Γ` is the rate at which an
excited atom emits a photon by itself. An atom that emits is counted as lost, so the norm falls. The excited state follows the ground state,
`e ≈ W g/z`, so the ground state alone obeys `i G' = (W†W/z) G`. For one beam of the Rabi frequency `Ω` and no emission this is the light shift `Ω²/4D`, and for two beams the cross terms couple momentum states.

The proof looks at `x = e - W g/z`, which has a source of the order `1/z` only, and at `u = g + W† e/z`, which obeys the equation of `G` up to the order `1/z²`. In both equations
the large terms don't raise the norm. So the errors add up in proportion to the time and don't grow exponentially.

## Key results

* `norm_le_of_source` : a generator that is self-adjoint or has a loss, and a source of at most `ε`, give a growth of at most `εt`.
* `ExcitedAtom.norm_excited_le` : the excited state holds at most the amplitude `(w/|z|)(2 + s)` with `s = (ν + w²/|z|) t`.
* `ExcitedAtom.norm_ground_sub_le` : **the ground state obeys the equation with the light potential `W†W/z`**, up to `(w/|z|)² (1 + s)(2 + s)`.
* `ExcitedAtom.lost_le` : **at most the part `Γt (w/|z|)² (2 + s)²` of the atoms emits.**

Here `w` bounds `W`, and `ν` is the rate at which `W` changes: the shape of the pulse, the Doppler shift, the recoil, and the difference of the frequencies of the beams.

## Hypotheses

One ground state and one excited state, light as a classical field in the rotating-wave approximation, and an atom that starts in its ground state. Spontaneous emission is the rate `Γ`, not derived
from the quantum field, and nothing is said about an atom after it has emitted.

### `PhyslibQuantumMechanics.Bragg.norm_le_of_re_inner_le_on`

If `Re⟨e, e'⟩ ≤ ε‖e‖` along a curve during `[0, T]`, then `‖e(t)‖ ≤ ‖e(0)‖ + εt`.

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_le_of_re_inner_le_on.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {e e' : ℝ → E} {ε T : ℝ} (hε : 0 ≤ ε)
  (he : ∀ t ∈ Set.Icc 0 T, HasDerivAt e (e' t) t)
  (h : ∀ t ∈ Set.Icc 0 T, (inner ℂ (e t) (e' t)).re ≤ ε * ‖e t‖) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
  ‖e t‖ ≤ ‖e 0‖ + ε * t
```

Hypotheses:

- `hε : 0 ≤ ε`
- `he : ∀ t ∈ Set.Icc 0 T, HasDerivAt e (e' t) t`
- `h : ∀ t ∈ Set.Icc 0 T, (inner ℂ (e t) (e' t)).re ≤ ε * ‖e t‖`
- `ht : t ∈ Set.Icc 0 T`

### `PhyslibQuantumMechanics.Bragg.norm_le_of_source`

**A self-adjoint generator doesn't change the norm, one with a loss lowers it, and a source of at most `ε` adds at most `εt`.**

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_le_of_source.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {y s : ℝ → E} {A : ℝ → E →L[ℂ] E} {ε T : ℝ} (hε : 0 ≤ ε)
  (hy : ∀ t ∈ Set.Icc 0 T, HasDerivAt y (Complex.I • (A t) (y t) + s t) t)
  (hA : ∀ t ∈ Set.Icc 0 T, 0 ≤ (inner ℂ (y t) ((A t) (y t))).im) (hs : ∀ t ∈ Set.Icc 0 T, ‖s t‖ ≤ ε)
  {t : ℝ} (ht : t ∈ Set.Icc 0 T) : ‖y t‖ ≤ ‖y 0‖ + ε * t
```

Hypotheses:

- `hε : 0 ≤ ε`
- `hy : ∀ t ∈ Set.Icc 0 T, HasDerivAt y (Complex.I • (A t) (y t) + s t) t`
- `hA : ∀ t ∈ Set.Icc 0 T, 0 ≤ (inner ℂ (y t) ((A t) (y t))).im`
- `hs : ∀ t ∈ Set.Icc 0 T, ‖s t‖ ≤ ε`
- `ht : t ∈ Set.Icc 0 T`

### `PhyslibQuantumMechanics.Bragg.hasDerivAt_norm_sq`

The slope of the square of the norm.

```lean
theorem PhyslibQuantumMechanics.Bragg.hasDerivAt_norm_sq.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {y : ℝ → E} {y' : E} {t : ℝ} (hy : HasDerivAt y y' t) :
  HasDerivAt (fun s => ‖y s‖ ^ 2) (2 * (inner ℂ (y t) y').re) t
```

Hypotheses:

- `hy : HasDerivAt y y' t`

### `PhyslibQuantumMechanics.Bragg.hasDerivAt_clm_apply`

The slope in time of an operator on a moving vector.

```lean
theorem PhyslibQuantumMechanics.Bragg.hasDerivAt_clm_apply.{u_1, u_2} {Hg : Type u_1} {He : Type u_2}
  [NormedAddCommGroup Hg] [InnerProductSpace ℂ Hg] [NormedAddCommGroup He] [InnerProductSpace ℂ He]
  {W : ℝ → Hg →L[ℂ] He} {W' : Hg →L[ℂ] He} {v : ℝ → Hg} {v' : Hg} {t : ℝ} (hW : HasDerivAt W W' t)
  (hv : HasDerivAt v v' t) : HasDerivAt (fun s => (W s) (v s)) (W' (v t) + (W t) v') t
```

Hypotheses:

- `hW : HasDerivAt W W' t`
- `hv : HasDerivAt v v' t`

### `PhyslibQuantumMechanics.Bragg.hasDerivAt_adjoint`

The slope in time of the adjoint.

```lean
theorem PhyslibQuantumMechanics.Bragg.hasDerivAt_adjoint.{u_1, u_2} {Hg : Type u_1} {He : Type u_2}
  [NormedAddCommGroup Hg] [InnerProductSpace ℂ Hg] [CompleteSpace Hg] [NormedAddCommGroup He]
  [InnerProductSpace ℂ He] [CompleteSpace He] {W : ℝ → Hg →L[ℂ] He} {W' : Hg →L[ℂ] He} {t : ℝ}
  (hW : HasDerivAt W W' t) :
  HasDerivAt (fun s => ContinuousLinearMap.adjoint (W s)) (ContinuousLinearMap.adjoint W') t
```

Hypotheses:

- `[CompleteSpace Hg]`
- `[CompleteSpace He]`
- `hW : HasDerivAt W W' t`

### `PhyslibQuantumMechanics.Bragg.ExcitedAtom`

**An atom with an excited state in the light**, during the time `T`. `g` and `e` are the motion in the ground state and in the excited state, `W` is the coupling and `W'` its slope in time,
`z = D + iΓ/2` has the detuning `D` of the light and the rate `Γ` at which an excited atom emits. An atom that emits is counted as lost. `w` bounds `W`, and `ν` is the rate at which it changes.

```lean
structure PhyslibQuantumMechanics.Bragg.ExcitedAtom.{u_1, u_2} {Hg : Type u_1} {He : Type u_2}
  [NormedAddCommGroup Hg] [InnerProductSpace ℂ Hg] [CompleteSpace Hg] [NormedAddCommGroup He]
  [InnerProductSpace ℂ He] [CompleteSpace He] (W W' : ℝ → Hg →L[ℂ] He) (z : ℂ) (w ν T : ℝ)
  (g : ℝ → Hg) (e : ℝ → He) : Prop
```

Definition:

```lean
structure ExcitedAtom (W W' : ℝ → Hg →L[ℂ] He) (z : ℂ) (w ν T : ℝ) (g : ℝ → Hg) (e : ℝ → He) : Prop where
  detuned : z ≠ 0
  decay : 0 ≤ z.im
  w_nonneg : 0 ≤ w
  ν_nonneg : 0 ≤ ν
  ground : ∀ t ∈ Icc 0 T, HasDerivAt g (-(I • ContinuousLinearMap.adjoint (W t) (e t))) t
  excited : ∀ t ∈ Icc 0 T, HasDerivAt e (I • (z • e t - W t (g t))) t
  slope : ∀ t ∈ Icc 0 T, HasDerivAt W (W' t) t
  le : ∀ t ∈ Icc 0 T, ‖W t‖ ≤ w
  slope_le : ∀ t ∈ Icc 0 T, ‖W' t‖ ≤ ν * w
  start : e 0 = 0
```

### `PhyslibQuantumMechanics.Bragg.ExcitedAtom.hasDerivAt_norm_sq_add`

**Atoms are lost at the rate `Γ = 2 Im z` times the population of the excited state.**

```lean
theorem PhyslibQuantumMechanics.Bragg.ExcitedAtom.hasDerivAt_norm_sq_add.{u_1, u_2} {Hg : Type u_1}
  {He : Type u_2} [NormedAddCommGroup Hg] [InnerProductSpace ℂ Hg] [CompleteSpace Hg]
  [NormedAddCommGroup He] [InnerProductSpace ℂ He] [CompleteSpace He] {W W' : ℝ → Hg →L[ℂ] He}
  {z : ℂ} {w ν T : ℝ} {g : ℝ → Hg} {e : ℝ → He}
  (h : PhyslibQuantumMechanics.Bragg.ExcitedAtom W W' z w ν T g e) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
  HasDerivAt (fun s => ‖g s‖ ^ 2 + ‖e s‖ ^ 2) (-(2 * z.im * ‖e t‖ ^ 2)) t
```

Hypotheses:

- `[CompleteSpace Hg]`
- `[CompleteSpace He]`
- `h : PhyslibQuantumMechanics.Bragg.ExcitedAtom W W' z w ν T g e`
- `ht : t ∈ Set.Icc 0 T`

### `PhyslibQuantumMechanics.Bragg.ExcitedAtom.norm_sq_add_le`

No atom is gained.

```lean
theorem PhyslibQuantumMechanics.Bragg.ExcitedAtom.norm_sq_add_le.{u_1, u_2} {Hg : Type u_1} {He : Type u_2}
  [NormedAddCommGroup Hg] [InnerProductSpace ℂ Hg] [CompleteSpace Hg] [NormedAddCommGroup He]
  [InnerProductSpace ℂ He] [CompleteSpace He] {W W' : ℝ → Hg →L[ℂ] He} {z : ℂ} {w ν T : ℝ}
  {g : ℝ → Hg} {e : ℝ → He} (h : PhyslibQuantumMechanics.Bragg.ExcitedAtom W W' z w ν T g e) {t : ℝ}
  (ht : t ∈ Set.Icc 0 T) : ‖g t‖ ^ 2 + ‖e t‖ ^ 2 ≤ ‖g 0‖ ^ 2
```

Hypotheses:

- `[CompleteSpace Hg]`
- `[CompleteSpace He]`
- `h : PhyslibQuantumMechanics.Bragg.ExcitedAtom W W' z w ν T g e`
- `ht : t ∈ Set.Icc 0 T`

### `PhyslibQuantumMechanics.Bragg.ExcitedAtom.norm_ground_le`

```lean
theorem PhyslibQuantumMechanics.Bragg.ExcitedAtom.norm_ground_le.{u_1, u_2} {Hg : Type u_1} {He : Type u_2}
  [NormedAddCommGroup Hg] [InnerProductSpace ℂ Hg] [CompleteSpace Hg] [NormedAddCommGroup He]
  [InnerProductSpace ℂ He] [CompleteSpace He] {W W' : ℝ → Hg →L[ℂ] He} {z : ℂ} {w ν T : ℝ}
  {g : ℝ → Hg} {e : ℝ → He} (h : PhyslibQuantumMechanics.Bragg.ExcitedAtom W W' z w ν T g e) {t : ℝ}
  (ht : t ∈ Set.Icc 0 T) : ‖g t‖ ≤ ‖g 0‖
```

Hypotheses:

- `[CompleteSpace Hg]`
- `[CompleteSpace He]`
- `h : PhyslibQuantumMechanics.Bragg.ExcitedAtom W W' z w ν T g e`
- `ht : t ∈ Set.Icc 0 T`

### `PhyslibQuantumMechanics.Bragg.ExcitedAtom.norm_excited_le`

**The excited state holds little.**

```lean
theorem PhyslibQuantumMechanics.Bragg.ExcitedAtom.norm_excited_le.{u_1, u_2} {Hg : Type u_1} {He : Type u_2}
  [NormedAddCommGroup Hg] [InnerProductSpace ℂ Hg] [CompleteSpace Hg] [NormedAddCommGroup He]
  [InnerProductSpace ℂ He] [CompleteSpace He] {W W' : ℝ → Hg →L[ℂ] He} {z : ℂ} {w ν T : ℝ}
  {g : ℝ → Hg} {e : ℝ → He} (h : PhyslibQuantumMechanics.Bragg.ExcitedAtom W W' z w ν T g e) {t : ℝ}
  (ht : t ∈ Set.Icc 0 T) : ‖e t‖ ≤ w / ‖z‖ * (2 + (ν + w ^ 2 / ‖z‖) * t) * ‖g 0‖
```

Hypotheses:

- `[CompleteSpace Hg]`
- `[CompleteSpace He]`
- `h : PhyslibQuantumMechanics.Bragg.ExcitedAtom W W' z w ν T g e`
- `ht : t ∈ Set.Icc 0 T`

### `PhyslibQuantumMechanics.Bragg.ExcitedAtom.norm_ground_sub_le_of_source`

The light potential, for a `G` that solves the equation up to a small source `r`.

```lean
theorem PhyslibQuantumMechanics.Bragg.ExcitedAtom.norm_ground_sub_le_of_source.{u_1, u_2} {Hg : Type u_1}
  {He : Type u_2} [NormedAddCommGroup Hg] [InnerProductSpace ℂ Hg] [CompleteSpace Hg]
  [NormedAddCommGroup He] [InnerProductSpace ℂ He] [CompleteSpace He] {W W' : ℝ → Hg →L[ℂ] He}
  {z : ℂ} {w ν T : ℝ} {g : ℝ → Hg} {e : ℝ → He}
  (h : PhyslibQuantumMechanics.Bragg.ExcitedAtom W W' z w ν T g e) {G r : ℝ → Hg} {ρ : ℝ}
  (hG :
    ∀ t ∈ Set.Icc 0 T,
      HasDerivAt G (-(Complex.I • z⁻¹ • (ContinuousLinearMap.adjoint (W t)) ((W t) (G t))) - r t) t)
  (hr : ∀ t ∈ Set.Icc 0 T, ‖r t‖ ≤ ρ) (h0 : G 0 = g 0) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
  ‖g t - G t‖ ≤
    (w / ‖z‖) ^ 2 * ((1 + (ν + w ^ 2 / ‖z‖) * t) * (2 + (ν + w ^ 2 / ‖z‖) * t)) * ‖g 0‖ + ρ * t
```

Hypotheses:

- `[CompleteSpace Hg]`
- `[CompleteSpace He]`
- `h : PhyslibQuantumMechanics.Bragg.ExcitedAtom W W' z w ν T g e`
- `hG : ∀ t ∈ Set.Icc 0 T, HasDerivAt G (-(Complex.I • z⁻¹ • (ContinuousLinearMap.adjoint (W t)) ((W t) (G t))) - r t) t`
- `hr : ∀ t ∈ Set.Icc 0 T, ‖r t‖ ≤ ρ`
- `h0 : G 0 = g 0`
- `ht : t ∈ Set.Icc 0 T`

### `PhyslibQuantumMechanics.Bragg.ExcitedAtom.norm_ground_sub_le`

**The light potential.** The ground state of the atom stays close to the solution `G` of the equation with the potential `W†W/z`. Its imaginary part is the loss by spontaneous emission.

```lean
theorem PhyslibQuantumMechanics.Bragg.ExcitedAtom.norm_ground_sub_le.{u_1, u_2} {Hg : Type u_1}
  {He : Type u_2} [NormedAddCommGroup Hg] [InnerProductSpace ℂ Hg] [CompleteSpace Hg]
  [NormedAddCommGroup He] [InnerProductSpace ℂ He] [CompleteSpace He] {W W' : ℝ → Hg →L[ℂ] He}
  {z : ℂ} {w ν T : ℝ} {g : ℝ → Hg} {e : ℝ → He}
  (h : PhyslibQuantumMechanics.Bragg.ExcitedAtom W W' z w ν T g e) {G : ℝ → Hg}
  (hG :
    ∀ t ∈ Set.Icc 0 T,
      HasDerivAt G (-(Complex.I • z⁻¹ • (ContinuousLinearMap.adjoint (W t)) ((W t) (G t)))) t)
  (h0 : G 0 = g 0) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
  ‖g t - G t‖ ≤ (w / ‖z‖) ^ 2 * ((1 + (ν + w ^ 2 / ‖z‖) * t) * (2 + (ν + w ^ 2 / ‖z‖) * t)) * ‖g 0‖
```

Hypotheses:

- `[CompleteSpace Hg]`
- `[CompleteSpace He]`
- `h : PhyslibQuantumMechanics.Bragg.ExcitedAtom W W' z w ν T g e`
- `hG : ∀ t ∈ Set.Icc 0 T, HasDerivAt G (-(Complex.I • z⁻¹ • (ContinuousLinearMap.adjoint (W t)) ((W t) (G t)))) t`
- `h0 : G 0 = g 0`
- `ht : t ∈ Set.Icc 0 T`

### `PhyslibQuantumMechanics.Bragg.ExcitedAtom.lost_le`

**Few atoms emit.** The part of the atoms that is lost by the time `t` is at most `Γt` times the largest population of the excited state.

```lean
theorem PhyslibQuantumMechanics.Bragg.ExcitedAtom.lost_le.{u_1, u_2} {Hg : Type u_1} {He : Type u_2}
  [NormedAddCommGroup Hg] [InnerProductSpace ℂ Hg] [CompleteSpace Hg] [NormedAddCommGroup He]
  [InnerProductSpace ℂ He] [CompleteSpace He] {W W' : ℝ → Hg →L[ℂ] He} {z : ℂ} {w ν T : ℝ}
  {g : ℝ → Hg} {e : ℝ → He} (h : PhyslibQuantumMechanics.Bragg.ExcitedAtom W W' z w ν T g e) {t : ℝ}
  (ht : t ∈ Set.Icc 0 T) :
  ‖g 0‖ ^ 2 - (‖g t‖ ^ 2 + ‖e t‖ ^ 2) ≤
    2 * z.im * t * (w / ‖z‖ * (2 + (ν + w ^ 2 / ‖z‖) * t)) ^ 2 * ‖g 0‖ ^ 2
```

Hypotheses:

- `[CompleteSpace Hg]`
- `[CompleteSpace He]`
- `h : PhyslibQuantumMechanics.Bragg.ExcitedAtom W W' z w ν T g e`
- `ht : t ∈ Set.Icc 0 T`
