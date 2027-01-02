# A Bragg pulse from the light, the excited state and every momentum of the atom

Module `PhyslibQuantumMechanics.Dynamics.LightLadder`, source [`PhyslibQuantumMechanics/Dynamics/LightLadder.lean`](../../../PhyslibQuantumMechanics/Dynamics/LightLadder.lean).

## Overview

`BraggLadder` has every momentum state of an atom in a light potential, and `TwoBeams` has the excited state, but only the two resonant momenta. Here both are together. Two laser beams with the wave numbers
`k₁`, `k₂` take the ground state with the momentum `p + nħ(k₁ - k₂)` to two excited states, and each of these back to two ground states. So the atom moves on a ladder without an end:

  `i gₙ' = ωₙ gₙ + (Ω₂/2) e^{-iφ₂} eₙ + (Ω₁/2) e^{-iφ₁} eₙ₊₁`,
  `i eₘ' = (κₘ - D - iΓ/2) eₘ + (Ω₂/2) e^{iφ₂} gₘ + (Ω₁/2) e^{iφ₁} gₘ₋₁`.

`gₙ` is the ground state with the momentum `p + nħ(k₁ - k₂)`, and `eₘ` the excited state with the momentum `p + mħ(k₁ - k₂) + ħk₂`. The amplitudes are in the frame that turns with the light, so the energies are
`ħωₙ = Eₙ - nħ(ω₁ - ω₂) - ħμ` and `ħ(κₘ - D) = Fₘ - mħ(ω₁ - ω₂) - ħω₂ - ħμ`, with the kinetic energies `Eₙ`, the energies `Fₘ` of the excited states and one free constant `μ`. `D` is the detuning of the light from the
resonance, `κₘ` holds the Doppler shifts and the recoil, and `Γ` is the rate of the spontaneous emission. An atom that emits is counted as lost.

The proof puts the state of the simple pulse into these equations, with the first corrections: the neighbours on the ladder and the excited state that follows the ground state. This state has only a few momenta. So the
energies of the far states of the ladder, which have no bound, never enter the error.

## Key results

* `LadderAtom` : the equations of motion.
* `LadderAtom.norm_sub_pulse_le` : **after the time `t` the whole atom is in the state of the pulse with `Ω = Ω₁Ω₂/2D`**, up to

    `(|Ω|/δ)(1 + t√(3Ω² + Δ²)/4) + (w/|D|)(1 + |Ω|/2δ)(2 + t(√(Ω² + Δ²)/2 + ν + Γ/2))`

  times the size of the start. `δ` is the distance to the neighbours on the ladder, `w = (|Ω₁| + |Ω₂|)/2`, and `ν` bounds five of the numbers `κₘ`.
* `LadderAtom.elsewhere_le` : the atoms in the excited state and in all other momentum states are at most the square of this.

The second term is `O(1/√|D|)` for `w = O(√|D|)`, bounded `t, Δ, ν, Γ` and `δ` bounded away from zero.
Fixing `Ω` alone allows one beam to grow like `D`. The first term need not fall with optical detuning.
The separate two-momentum model in `TwoBeams` gives a ground-state bound of order `1/|D|` under the same scaling.

## Hypotheses

Classical light in the rotating-wave approximation, plane waves of constant strength, the emission as a rate, one momentum `p` at the start (each is treated separately), and a start in the two resonant ground states. The theorems are about every
solution of the equations with square-summable amplitudes. `LightLadderExistence` constructs such a solution with
a norm derivative and proves uniqueness on the pulse interval. The approximation requires `D ≠ 0`,
`Ω² + Δ² ≠ 0` and a common shift `S = (Ω₁² + Ω₂²)/(4D)` such that the ground frequencies plus `S`
are `Δ/2` and `-Δ/2` on the resonant rungs and have magnitude at least `δ > 0` on their neighbours.

## A. Steps on the ladder

### `PhyslibQuantumMechanics.Bragg.step`

A step of `k` rungs up the ladder.

```lean
def PhyslibQuantumMechanics.Bragg.step (k : ℤ) :
  ↥PhyslibQuantumMechanics.Bragg.Ladder →L[ℂ] ↥PhyslibQuantumMechanics.Bragg.Ladder
```

Definition:

```lean
noncomputable def step (k : ℤ) : Ladder →L[ℂ] Ladder :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => x (n - k), memℓp_gen (by simpa [Function.comp_def] using (Equiv.subRight k).summable_iff.mpr (summable_norm_sq x))⟩
      map_add' := fun x y => by ext n; rfl
      map_smul' := fun c x => by ext n; rfl } 1 fun x => by
    rw [one_mul]
    refine le_of_sq_le_sq (le_of_eq ?_) (norm_nonneg _)
    refine (hasSum_norm_sq _).unique ?_
    exact (Equiv.subRight k).hasSum_iff.mpr (hasSum_norm_sq x)
```

### `PhyslibQuantumMechanics.Bragg.step_apply`

```lean
theorem PhyslibQuantumMechanics.Bragg.step_apply (k : ℤ) (x : ↥PhyslibQuantumMechanics.Bragg.Ladder)
  (n : ℤ) : ↑((PhyslibQuantumMechanics.Bragg.step k) x) n = ↑x (n - k)
```

### `PhyslibQuantumMechanics.Bragg.norm_step_le`

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_step_le (k : ℤ) : ‖PhyslibQuantumMechanics.Bragg.step k‖ ≤ 1
```

### `PhyslibQuantumMechanics.Bragg.adjoint_step`

The way back is the adjoint.

```lean
theorem PhyslibQuantumMechanics.Bragg.adjoint_step (k : ℤ) :
  ContinuousLinearMap.adjoint (PhyslibQuantumMechanics.Bragg.step k) =
    PhyslibQuantumMechanics.Bragg.step (-k)
```

### `PhyslibQuantumMechanics.Bragg.lightStep`

**The coupling by two beams on the ladder.** The first beam takes the ground state `m - 1` and the second beam the ground state `m` to the excited state `m`.

```lean
def PhyslibQuantumMechanics.Bragg.lightStep (Ω₁ Ω₂ φ₁ φ₂ : ℝ) :
  ↥PhyslibQuantumMechanics.Bragg.Ladder →L[ℂ] ↥PhyslibQuantumMechanics.Bragg.Ladder
```

Definition:

```lean
noncomputable def lightStep (Ω₁ Ω₂ φ₁ φ₂ : ℝ) : Ladder →L[ℂ] Ladder :=
  (((Ω₁ / 2 : ℝ) : ℂ) * ph φ₁) • step 1 + (((Ω₂ / 2 : ℝ) : ℂ) * ph φ₂) • ContinuousLinearMap.id ℂ Ladder
```

### `PhyslibQuantumMechanics.Bragg.lightStep_apply`

```lean
theorem PhyslibQuantumMechanics.Bragg.lightStep_apply (Ω₁ Ω₂ φ₁ φ₂ : ℝ)
  (x : ↥PhyslibQuantumMechanics.Bragg.Ladder) (n : ℤ) :
  ↑((PhyslibQuantumMechanics.Bragg.lightStep Ω₁ Ω₂ φ₁ φ₂) x) n =
    ↑(Ω₁ / 2) * PhyslibQuantumMechanics.Bragg.ph φ₁ * ↑x (n - 1) +
      ↑(Ω₂ / 2) * PhyslibQuantumMechanics.Bragg.ph φ₂ * ↑x n
```

### `PhyslibQuantumMechanics.Bragg.adjoint_lightStep`

```lean
theorem PhyslibQuantumMechanics.Bragg.adjoint_lightStep (Ω₁ Ω₂ φ₁ φ₂ : ℝ) :
  ContinuousLinearMap.adjoint (PhyslibQuantumMechanics.Bragg.lightStep Ω₁ Ω₂ φ₁ φ₂) =
    (↑(Ω₁ / 2) * PhyslibQuantumMechanics.Bragg.ph (-φ₁)) • PhyslibQuantumMechanics.Bragg.step (-1) +
      (↑(Ω₂ / 2) * PhyslibQuantumMechanics.Bragg.ph (-φ₂)) •
        ContinuousLinearMap.id ℂ ↥PhyslibQuantumMechanics.Bragg.Ladder
```

### `PhyslibQuantumMechanics.Bragg.adjoint_lightStep_apply`

```lean
theorem PhyslibQuantumMechanics.Bragg.adjoint_lightStep_apply (Ω₁ Ω₂ φ₁ φ₂ : ℝ)
  (x : ↥PhyslibQuantumMechanics.Bragg.Ladder) (n : ℤ) :
  ↑((ContinuousLinearMap.adjoint (PhyslibQuantumMechanics.Bragg.lightStep Ω₁ Ω₂ φ₁ φ₂)) x) n =
    ↑(Ω₁ / 2) * PhyslibQuantumMechanics.Bragg.ph (-φ₁) * ↑x (n + 1) +
      ↑(Ω₂ / 2) * PhyslibQuantumMechanics.Bragg.ph (-φ₂) * ↑x n
```

### `PhyslibQuantumMechanics.Bragg.norm_lightStep_le`

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_lightStep_le (Ω₁ Ω₂ φ₁ φ₂ : ℝ) :
  ‖PhyslibQuantumMechanics.Bragg.lightStep Ω₁ Ω₂ φ₁ φ₂‖ ≤ (|Ω₁| + |Ω₂|) / 2
```

### `PhyslibQuantumMechanics.Bragg.adjoint_lightStep_lightStep`

**What the two beams leave for the ground state**: one shift for every momentum, and the ladder of `BraggLadder`.

```lean
theorem PhyslibQuantumMechanics.Bragg.adjoint_lightStep_lightStep (Ω₁ Ω₂ φ₁ φ₂ : ℝ)
  (x : ↥PhyslibQuantumMechanics.Bragg.Ladder) (n : ℤ) :
  ↑((ContinuousLinearMap.adjoint (PhyslibQuantumMechanics.Bragg.lightStep Ω₁ Ω₂ φ₁ φ₂))
          ((PhyslibQuantumMechanics.Bragg.lightStep Ω₁ Ω₂ φ₁ φ₂) x))
      n =
    ↑((Ω₁ ^ 2 + Ω₂ ^ 2) / 4) * ↑x n +
        ↑(Ω₁ * Ω₂ / 4) * PhyslibQuantumMechanics.Bragg.ph (φ₁ - φ₂) * ↑x (n - 1) +
      ↑(Ω₁ * Ω₂ / 4) * PhyslibQuantumMechanics.Bragg.ph (-(φ₁ - φ₂)) * ↑x (n + 1)
```

## B. The atom

### `PhyslibQuantumMechanics.Bragg.LadderAtom`

**The equations of motion of an atom with an excited state and every momentum in the light of two beams**, during the time `T`. `g` holds the amplitudes of the ground state and `e` those of the excited state.

```lean
structure PhyslibQuantumMechanics.Bragg.LadderAtom (ω κ : ℤ → ℝ) (D Γ Ω₁ Ω₂ φ₁ φ₂ T : ℝ)
  (g g' e e' : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder) : Prop
```

Definition:

```lean
structure LadderAtom (ω κ : ℤ → ℝ) (D Γ Ω₁ Ω₂ φ₁ φ₂ T : ℝ) (g g' e e' : ℝ → Ladder) : Prop where
  ground : ∀ t ∈ Icc 0 T, HasDerivAt g (g' t) t
  excited : ∀ t ∈ Icc 0 T, HasDerivAt e (e' t) t
  ground_eq : ∀ t ∈ Icc 0 T, ∀ n : ℤ, I * g' t n = ω n * g t n + (((Ω₁ / 2 : ℝ) : ℂ) * ph (-φ₁) * e t (n + 1) + ((Ω₂ / 2 : ℝ) : ℂ) * ph (-φ₂) * e t n)
  excited_eq : ∀ t ∈ Icc 0 T, ∀ m : ℤ, I * e' t m = (κ m - D - Γ / 2 * I) * e t m + (((Ω₁ / 2 : ℝ) : ℂ) * ph φ₁ * g t (m - 1) + ((Ω₂ / 2 : ℝ) : ℂ) * ph φ₂ * g t m)
  decay : 0 ≤ Γ
```

### `PhyslibQuantumMechanics.Bragg.WholeAtom`

The ground state and the excited state together.

```lean
abbrev PhyslibQuantumMechanics.Bragg.WholeAtom : Type
```

Definition:

```lean
abbrev WholeAtom := WithLp 2 (Ladder × Ladder)
```

### `PhyslibQuantumMechanics.Bragg.im_inner_diag_le`

Energies on the ladder are real, and a loss has one sign.

```lean
theorem PhyslibQuantumMechanics.Bragg.im_inner_diag_le {x y : ↥PhyslibQuantumMechanics.Bragg.Ladder}
  {c : ℤ → ℂ} (h : ∀ (n : ℤ), ↑y n = c n * ↑x n) (hc : ∀ (n : ℤ), (c n).im ≤ 0) :
  (inner ℂ x y).im ≤ 0
```

Hypotheses:

- `h : ∀ (n : ℤ), ↑y n = c n * ↑x n`
- `hc : ∀ (n : ℤ), (c n).im ≤ 0`

### `PhyslibQuantumMechanics.Bragg.hasDerivAt_whole`

The two parts of the atom move together.

```lean
theorem PhyslibQuantumMechanics.Bragg.hasDerivAt_whole {x y : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder}
  {x' y' : ↥PhyslibQuantumMechanics.Bragg.Ladder} {t : ℝ} (dx : HasDerivAt x x' t)
  (dy : HasDerivAt y y' t) :
  HasDerivAt (fun t => WithLp.toLp 2 (x t, y t)) (WithLp.toLp 2 (x', y')) t
```

Hypotheses:

- `dx : HasDerivAt x x' t`
- `dy : HasDerivAt y y' t`

### `PhyslibQuantumMechanics.Bragg.whole_inner`

```lean
theorem PhyslibQuantumMechanics.Bragg.whole_inner (x y r s : ↥PhyslibQuantumMechanics.Bragg.Ladder) :
  inner ℂ (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (r, s)) = inner ℂ x r + inner ℂ y s
```

### `PhyslibQuantumMechanics.Bragg.norm_whole_le`

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_whole_le (x y : ↥PhyslibQuantumMechanics.Bragg.Ladder) :
  ‖WithLp.toLp 2 (x, y)‖ ≤ ‖x‖ + ‖y‖
```

### `PhyslibQuantumMechanics.Bragg.norm_whole_sq`

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_whole_sq (x y : ↥PhyslibQuantumMechanics.Bragg.Ladder) :
  ‖WithLp.toLp 2 (x, y)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2
```

### `PhyslibQuantumMechanics.Bragg.re_whole_le`

The energies and the coupling don't raise the norm.

```lean
theorem PhyslibQuantumMechanics.Bragg.re_whole_le {ω : ℤ → ℝ} {c : ℤ → ℂ} (hc : ∀ (n : ℤ), (c n).im ≤ 0)
  (W : ↥PhyslibQuantumMechanics.Bragg.Ladder →L[ℂ] ↥PhyslibQuantumMechanics.Bragg.Ladder)
  {x y x' y' r s : ↥PhyslibQuantumMechanics.Bragg.Ladder} {ε : ℝ}
  (ex :
    ∀ (n : ℤ), Complex.I * ↑x' n = ↑(ω n) * ↑x n + ↑((ContinuousLinearMap.adjoint W) y) n + ↑r n)
  (ey : ∀ (n : ℤ), Complex.I * ↑y' n = c n * ↑y n + ↑(W x) n + ↑s n)
  (hr : ‖WithLp.toLp 2 (r, s)‖ ≤ ε) :
  (inner ℂ (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (x', y'))).re ≤ ε * ‖WithLp.toLp 2 (x, y)‖
```

Hypotheses:

- `hc : ∀ (n : ℤ), (c n).im ≤ 0`
- `ex : ∀ (n : ℤ), Complex.I * ↑x' n = ↑(ω n) * ↑x n + ↑((ContinuousLinearMap.adjoint W) y) n + ↑r n`
- `ey : ∀ (n : ℤ), Complex.I * ↑y' n = c n * ↑y n + ↑(W x) n + ↑s n`
- `hr : ‖WithLp.toLp 2 (r, s)‖ ≤ ε`

## C. The state of the pulse in these equations

### `PhyslibQuantumMechanics.Bragg.norm_embed_add_chi_le`

The size of what stays of the ground state of the pulse, its neighbours on the ladder included.

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_embed_add_chi_le {ω : ℤ → ℝ} {Ω «δ» : ℝ} (φ : ℝ) (hδ : 0 < «δ»)
  (hm : «δ» ≤ |ω (-1)|) (h2 : «δ» ≤ |ω 2|) (a : PhyslibQuantumMechanics.Rabi.State) :
  ‖PhyslibQuantumMechanics.Bragg.embed a + PhyslibQuantumMechanics.Bragg.chi ω Ω φ a‖ ≤
    (1 + |Ω| / (2 * «δ»)) * ‖PhyslibQuantumMechanics.Bragg.embed a‖
```

Hypotheses:

- `hδ : 0 < «δ»`
- `hm : «δ» ≤ |ω (-1)|`
- `h2 : «δ» ≤ |ω 2|`

### `PhyslibQuantumMechanics.Bragg.lightStep_support`

Only five excited states are next to the four ground states.

```lean
theorem PhyslibQuantumMechanics.Bragg.lightStep_support {Ω₁ Ω₂ φ₁ φ₂ : ℝ} {ω : ℤ → ℝ} {Ω φ : ℝ}
  (a : PhyslibQuantumMechanics.Rabi.State) {m : ℤ} (h : m ∉ {-1, 0, 1, 2, 3}) :
  ↑((PhyslibQuantumMechanics.Bragg.lightStep Ω₁ Ω₂ φ₁ φ₂)
          (PhyslibQuantumMechanics.Bragg.embed a + PhyslibQuantumMechanics.Bragg.chi ω Ω φ a))
      m =
    0
```

Hypotheses:

- `h : m ∉ {-1, 0, 1, 2, 3}`

### `PhyslibQuantumMechanics.Bragg.shifts`

The five numbers `κₘ` acting on the excited state.

```lean
def PhyslibQuantumMechanics.Bragg.shifts (c : ℤ → ℂ) (x : ↥PhyslibQuantumMechanics.Bragg.Ladder) :
  ↥PhyslibQuantumMechanics.Bragg.Ladder
```

Definition:

```lean
noncomputable def shifts (c : ℤ → ℂ) (x : Ladder) : Ladder := ∑ m ∈ ({-1, 0, 1, 2, 3} : Finset ℤ), lp.single 2 m (c m * x m)
```

### `PhyslibQuantumMechanics.Bragg.shifts_apply`

```lean
theorem PhyslibQuantumMechanics.Bragg.shifts_apply (c : ℤ → ℂ) {x : ↥PhyslibQuantumMechanics.Bragg.Ladder}
  (hx : ∀ m ∉ {-1, 0, 1, 2, 3}, ↑x m = 0) (n : ℤ) :
  ↑(PhyslibQuantumMechanics.Bragg.shifts c x) n = c n * ↑x n
```

Hypotheses:

- `hx : ∀ m ∉ {-1, 0, 1, 2, 3}, ↑x m = 0`

### `PhyslibQuantumMechanics.Bragg.norm_shifts_le`

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_shifts_le {c : ℤ → ℂ} {b : ℝ} (hb : 0 ≤ b)
  (hc : ∀ m ∈ {-1, 0, 1, 2, 3}, ‖c m‖ ≤ b) {x : ↥PhyslibQuantumMechanics.Bragg.Ladder}
  (hx : ∀ m ∉ {-1, 0, 1, 2, 3}, ↑x m = 0) : ‖PhyslibQuantumMechanics.Bragg.shifts c x‖ ≤ b * ‖x‖
```

Hypotheses:

- `hb : 0 ≤ b`
- `hc : ∀ m ∈ {-1, 0, 1, 2, 3}, ‖c m‖ ≤ b`
- `hx : ∀ m ∉ {-1, 0, 1, 2, 3}, ↑x m = 0`

## D. The pulse

### `PhyslibQuantumMechanics.Bragg.LadderAtom.norm_sub_pulse_le`

**A Bragg pulse from the light, the excited state and every momentum of the atom.** `a` is the start in the two resonant ground states, and `q` is what the pulse with the coupling `Ω = Ω₁Ω₂/2D`, the phase `φ₁ - φ₂` and the
detuning `Δ` makes of it. After adding the common light shift `S = (Ω₁² + Ω₂²)/4D`, the two frequencies must be
`±Δ/2` and the neighbouring frequencies must have magnitude at least `δ > 0`.

```lean
theorem PhyslibQuantumMechanics.Bragg.LadderAtom.norm_sub_pulse_le {ω κ : ℤ → ℝ} {D Γ Ω₁ Ω₂ φ₁ φ₂ T : ℝ}
  {g g' e e' : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder}
  (h : PhyslibQuantumMechanics.Bragg.LadderAtom ω κ D Γ Ω₁ Ω₂ φ₁ φ₂ T g g' e e') {Ω Δ S «δ» ν w : ℝ}
  (hD : D ≠ 0) (hΩ : Ω = Ω₁ * Ω₂ / (2 * D)) (hS : S = (Ω₁ ^ 2 + Ω₂ ^ 2) / (4 * D))
  (hw : w = (|Ω₁| + |Ω₂|) / 2) (hW : Ω ^ 2 + Δ ^ 2 ≠ 0) (hδ : 0 < «δ») (h0 : ω 0 + S = Δ / 2)
  (h1 : ω 1 + S = -(Δ / 2)) (hm : «δ» ≤ |ω (-1) + S|) (h2 : «δ» ≤ |ω 2 + S|)
  (hκ : ∀ m ∈ {-1, 0, 1, 2, 3}, |κ m| ≤ ν) {a q : PhyslibQuantumMechanics.Rabi.State}
  (g0 : g 0 = PhyslibQuantumMechanics.Bragg.embed a) (e0 : e 0 = 0) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
  (hq : q = (PhyslibQuantumMechanics.Bragg.pulse Ω Δ (φ₁ - φ₂) t).mulVec a) :
  ‖WithLp.toLp 2 (g t - PhyslibQuantumMechanics.Bragg.embed q, e t)‖ ≤
    (|Ω| / «δ» * (1 + t * √(3 * Ω ^ 2 + Δ ^ 2) / 4) +
        w / |D| * (1 + |Ω| / (2 * «δ»)) * (2 + t * (√(Ω ^ 2 + Δ ^ 2) / 2 + ν + Γ / 2))) *
      ‖PhyslibQuantumMechanics.Bragg.embed a‖
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Bragg.LadderAtom ω κ D Γ Ω₁ Ω₂ φ₁ φ₂ T g g' e e'`
- `hD : D ≠ 0`
- `hΩ : Ω = Ω₁ * Ω₂ / (2 * D)`
- `hS : S = (Ω₁ ^ 2 + Ω₂ ^ 2) / (4 * D)`
- `hw : w = (|Ω₁| + |Ω₂|) / 2`
- `hW : Ω ^ 2 + Δ ^ 2 ≠ 0`
- `hδ : 0 < «δ»`
- `h0 : ω 0 + S = Δ / 2`
- `h1 : ω 1 + S = -(Δ / 2)`
- `hm : «δ» ≤ |ω (-1) + S|`
- `h2 : «δ» ≤ |ω 2 + S|`
- `hκ : ∀ m ∈ {-1, 0, 1, 2, 3}, |κ m| ≤ ν`
- `g0 : g 0 = PhyslibQuantumMechanics.Bragg.embed a`
- `e0 : e 0 = 0`
- `ht : t ∈ Set.Icc 0 T`
- `hq : q = (PhyslibQuantumMechanics.Bragg.pulse Ω Δ (φ₁ - φ₂) t).mulVec a`

### `PhyslibQuantumMechanics.Bragg.LadderAtom.elsewhere_le`

**What is anywhere else**, in the excited state or in another momentum state, is at most the square of any bound for the distance from the pulse.

```lean
theorem PhyslibQuantumMechanics.Bragg.LadderAtom.elsewhere_le {q : PhyslibQuantumMechanics.Rabi.State}
  {x y : ↥PhyslibQuantumMechanics.Bragg.Ladder} {R : ℝ}
  (h : ‖WithLp.toLp 2 (x - PhyslibQuantumMechanics.Bragg.embed q, y)‖ ≤ R) :
  (‖y‖ ^ 2 + ∑' (n : ℤ), if n = 0 ∨ n = 1 then 0 else ‖↑x n‖ ^ 2) ≤ R ^ 2
```

Hypotheses:

- `h : ‖WithLp.toLp 2 (x - PhyslibQuantumMechanics.Bragg.embed q, y)‖ ≤ R`
