# Where the light potential comes from: an atom with an excited state

Module `PhyslibQuantumMechanics.Dynamics.ExcitedState`, source [`PhyslibQuantumMechanics/Dynamics/ExcitedState.lean`](../../../PhyslibQuantumMechanics/Dynamics/ExcitedState.lean).

## Overview

Light that is far from the resonance of an atom acts on its ground state like a potential. This file derives it. The atom has a ground state and an excited state, each with
its motion, and the light couples them by `W`:

  `i g' = W† e`,  `i e' = -D e + W g`,

in the frame that turns with the kinetic energies and the light. `D` is how far the light is above the resonance, as an angular frequency. The excited state follows the ground state,
`e ≈ W g/D`, so the ground state alone obeys `i G' = (W†W/D) G`. For one beam of the Rabi frequency `Ω` this is the light shift `Ω²/4D`, and for two beams the cross terms couple momentum states.

The proof looks at `x = e - W g/D`, which has a source of the order `1/D` only, and at `u = g + W† e/D`, which obeys the equation of `G` up to the order `1/D²`. In both equations
the large terms are self-adjoint and don't change the norm. So the errors add up in proportion to the time and don't grow exponentially.

## Key results

* `norm_le_of_source` : a self-adjoint generator and a source of at most `ε` give a growth of at most `εt`.
* `ExcitedAtom.norm_excited_le` : the excited state holds at most the amplitude `(w/|D|)(2 + (ν + w²/|D|) t)`.
* `ExcitedAtom.norm_ground_sub_le` : **the ground state obeys the equation with the light potential `W†W/D`**, up to `(w/D)² (1 + s)(2 + s)` with `s = (ν + w²/|D|) t`.

Here `w` bounds `W`, and `ν` is the rate at which `W` changes: the shape of the pulse, the Doppler shift, the recoil, and the difference of the frequencies of the beams.

## Hypotheses

One ground state and one excited state, light as a classical field in the rotating-wave approximation, no spontaneous emission, and an atom that starts in its ground state.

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

**A self-adjoint generator doesn't change the norm, a source of at most `ε` adds at most `εt`.**

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_le_of_source.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {y s : ℝ → E} {A : ℝ → E →L[ℂ] E} {ε T : ℝ} (hε : 0 ≤ ε)
  (hy : ∀ t ∈ Set.Icc 0 T, HasDerivAt y (Complex.I • (A t) (y t) + s t) t)
  (hA : ∀ t ∈ Set.Icc 0 T, (inner ℂ (y t) ((A t) (y t))).im = 0) (hs : ∀ t ∈ Set.Icc 0 T, ‖s t‖ ≤ ε)
  {t : ℝ} (ht : t ∈ Set.Icc 0 T) : ‖y t‖ ≤ ‖y 0‖ + ε * t
```

Hypotheses:

- `hε : 0 ≤ ε`
- `hy : ∀ t ∈ Set.Icc 0 T, HasDerivAt y (Complex.I • (A t) (y t) + s t) t`
- `hA : ∀ t ∈ Set.Icc 0 T, (inner ℂ (y t) ((A t) (y t))).im = 0`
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
`D` the detuning of the light. `w` bounds `W`, and `ν` is the rate at which it changes.

```lean
structure PhyslibQuantumMechanics.Bragg.ExcitedAtom.{u_1, u_2} {Hg : Type u_1} {He : Type u_2}
  [NormedAddCommGroup Hg] [InnerProductSpace ℂ Hg] [CompleteSpace Hg] [NormedAddCommGroup He]
  [InnerProductSpace ℂ He] [CompleteSpace He] (W W' : ℝ → Hg →L[ℂ] He) (D w ν T : ℝ) (g : ℝ → Hg)
  (e : ℝ → He) : Prop
```

Definition:

```lean
structure ExcitedAtom (W W' : ℝ → Hg →L[ℂ] He) (D w ν T : ℝ) (g : ℝ → Hg) (e : ℝ → He) : Prop where
  detuned : D ≠ 0
  w_nonneg : 0 ≤ w
  ν_nonneg : 0 ≤ ν
  ground : ∀ t ∈ Icc 0 T, HasDerivAt g (-(I • ContinuousLinearMap.adjoint (W t) (e t))) t
  excited : ∀ t ∈ Icc 0 T, HasDerivAt e (I • ((D : ℂ) • e t - W t (g t))) t
  slope : ∀ t ∈ Icc 0 T, HasDerivAt W (W' t) t
  le : ∀ t ∈ Icc 0 T, ‖W t‖ ≤ w
  slope_le : ∀ t ∈ Icc 0 T, ‖W' t‖ ≤ ν * w
  start : e 0 = 0
```

### `PhyslibQuantumMechanics.Bragg.ExcitedAtom.norm_sq_add`

No atom is lost.

```lean
theorem PhyslibQuantumMechanics.Bragg.ExcitedAtom.norm_sq_add.{u_1, u_2} {Hg : Type u_1} {He : Type u_2}
  [NormedAddCommGroup Hg] [InnerProductSpace ℂ Hg] [CompleteSpace Hg] [NormedAddCommGroup He]
  [InnerProductSpace ℂ He] [CompleteSpace He] {W W' : ℝ → Hg →L[ℂ] He} {D w ν T : ℝ} {g : ℝ → Hg}
  {e : ℝ → He} (h : PhyslibQuantumMechanics.Bragg.ExcitedAtom W W' D w ν T g e) {t : ℝ}
  (ht : t ∈ Set.Icc 0 T) : ‖g t‖ ^ 2 + ‖e t‖ ^ 2 = ‖g 0‖ ^ 2
```

Hypotheses:

- `[CompleteSpace Hg]`
- `[CompleteSpace He]`
- `h : PhyslibQuantumMechanics.Bragg.ExcitedAtom W W' D w ν T g e`
- `ht : t ∈ Set.Icc 0 T`

### `PhyslibQuantumMechanics.Bragg.ExcitedAtom.norm_ground_le`

```lean
theorem PhyslibQuantumMechanics.Bragg.ExcitedAtom.norm_ground_le.{u_1, u_2} {Hg : Type u_1} {He : Type u_2}
  [NormedAddCommGroup Hg] [InnerProductSpace ℂ Hg] [CompleteSpace Hg] [NormedAddCommGroup He]
  [InnerProductSpace ℂ He] [CompleteSpace He] {W W' : ℝ → Hg →L[ℂ] He} {D w ν T : ℝ} {g : ℝ → Hg}
  {e : ℝ → He} (h : PhyslibQuantumMechanics.Bragg.ExcitedAtom W W' D w ν T g e) {t : ℝ}
  (ht : t ∈ Set.Icc 0 T) : ‖g t‖ ≤ ‖g 0‖
```

Hypotheses:

- `[CompleteSpace Hg]`
- `[CompleteSpace He]`
- `h : PhyslibQuantumMechanics.Bragg.ExcitedAtom W W' D w ν T g e`
- `ht : t ∈ Set.Icc 0 T`

### `PhyslibQuantumMechanics.Bragg.ExcitedAtom.norm_excited_le`

**The excited state holds little.**

```lean
theorem PhyslibQuantumMechanics.Bragg.ExcitedAtom.norm_excited_le.{u_1, u_2} {Hg : Type u_1} {He : Type u_2}
  [NormedAddCommGroup Hg] [InnerProductSpace ℂ Hg] [CompleteSpace Hg] [NormedAddCommGroup He]
  [InnerProductSpace ℂ He] [CompleteSpace He] {W W' : ℝ → Hg →L[ℂ] He} {D w ν T : ℝ} {g : ℝ → Hg}
  {e : ℝ → He} (h : PhyslibQuantumMechanics.Bragg.ExcitedAtom W W' D w ν T g e) {t : ℝ}
  (ht : t ∈ Set.Icc 0 T) : ‖e t‖ ≤ w / |D| * (2 + (ν + w ^ 2 / |D|) * t) * ‖g 0‖
```

Hypotheses:

- `[CompleteSpace Hg]`
- `[CompleteSpace He]`
- `h : PhyslibQuantumMechanics.Bragg.ExcitedAtom W W' D w ν T g e`
- `ht : t ∈ Set.Icc 0 T`

### `PhyslibQuantumMechanics.Bragg.ExcitedAtom.norm_ground_sub_le`

**The light potential.** The ground state of the atom stays close to the solution `G` of the equation with the potential `W†W/D`.

```lean
theorem PhyslibQuantumMechanics.Bragg.ExcitedAtom.norm_ground_sub_le.{u_1, u_2} {Hg : Type u_1}
  {He : Type u_2} [NormedAddCommGroup Hg] [InnerProductSpace ℂ Hg] [CompleteSpace Hg]
  [NormedAddCommGroup He] [InnerProductSpace ℂ He] [CompleteSpace He] {W W' : ℝ → Hg →L[ℂ] He}
  {D w ν T : ℝ} {g : ℝ → Hg} {e : ℝ → He}
  (h : PhyslibQuantumMechanics.Bragg.ExcitedAtom W W' D w ν T g e) {G : ℝ → Hg}
  (hG :
    ∀ t ∈ Set.Icc 0 T,
      HasDerivAt G (-(Complex.I • (↑D)⁻¹ • (ContinuousLinearMap.adjoint (W t)) ((W t) (G t)))) t)
  (h0 : G 0 = g 0) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
  ‖g t - G t‖ ≤ (w / |D|) ^ 2 * ((1 + (ν + w ^ 2 / |D|) * t) * (2 + (ν + w ^ 2 / |D|) * t)) * ‖g 0‖
```

Hypotheses:

- `[CompleteSpace Hg]`
- `[CompleteSpace He]`
- `h : PhyslibQuantumMechanics.Bragg.ExcitedAtom W W' D w ν T g e`
- `hG : ∀ t ∈ Set.Icc 0 T, HasDerivAt G (-(Complex.I • (↑D)⁻¹ • (ContinuousLinearMap.adjoint (W t)) ((W t) (G t)))) t`
- `h0 : G 0 = g 0`
- `ht : t ∈ Set.Icc 0 T`
