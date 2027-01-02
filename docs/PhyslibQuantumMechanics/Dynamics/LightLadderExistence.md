# Existence and uniqueness for an atom on two infinite momentum ladders

Module `PhyslibQuantumMechanics.Dynamics.LightLadderExistence`, source [`PhyslibQuantumMechanics/Dynamics/LightLadderExistence.lean`](../../../PhyslibQuantumMechanics/Dynamics/LightLadderExistence.lean).

The ground amplitude `gₙ` and excited amplitude `eₙ` occupy sites `2n` and `2n - 1`
of one ladder. Its real diagonal contains both kinetic frequencies, including
the detuning. The light coupling and the loss `-Γ/2` are bounded, so
`exists_diagonal_evolution` gives derivatives in the norm of the whole state.

* `LadderAtom.exists_of_domain` allows any initial state in the domain of the diagonal.
* `LadderAtom.exists_solution` starts on the two resonant ground rungs with no
  excited population. The same trajectory works for every pulse duration.
* `LadderAtom.norm_sub_le` and `LadderAtom.unique` give forward stability and
  uniqueness on the interval where the equations hold.

Both beams have constant strengths and phases. The emission rate is nonnegative.
Existence and uniqueness need no lower bound on the detuning or kinetic gaps.

## Interleaving the two ladders

## Strong solutions

### `PhyslibQuantumMechanics.Bragg.LadderAtom.exists_of_domain`

Both initial amplitudes may be arbitrary square-summable sequences provided
multiplication by their respective real diagonal frequencies gives square-summable
sequences `dx` and `dy`. A single solution works on every forward interval.

```lean
theorem PhyslibQuantumMechanics.Bragg.LadderAtom.exists_of_domain (ω κ : ℤ → ℝ) (D Γ Ω₁ Ω₂ φ₁ φ₂ : ℝ)
  (hΓ : 0 ≤ Γ) (x y dx dy : ↥PhyslibQuantumMechanics.Bragg.Ladder)
  (hx : ∀ (n : ℤ), ↑dx n = ↑(ω n) * ↑x n) (hy : ∀ (n : ℤ), ↑dy n = ↑(κ n - D) * ↑y n) :
  ∃ g g' e e',
    g 0 = x ∧
      e 0 = y ∧ ∀ (T : ℝ), PhyslibQuantumMechanics.Bragg.LadderAtom ω κ D Γ Ω₁ Ω₂ φ₁ φ₂ T g g' e e'
```

Hypotheses:

- `hΓ : 0 ≤ Γ`
- `hx : ∀ (n : ℤ), ↑dx n = ↑(ω n) * ↑x n`
- `hy : ∀ (n : ℤ), ↑dy n = ↑(κ n - D) * ↑y n`

### `PhyslibQuantumMechanics.Bragg.LadderAtom.exists_solution`

Every superposition of the two resonant ground momenta with no excited
amplitude gives a strong solution on every forward interval.

```lean
theorem PhyslibQuantumMechanics.Bragg.LadderAtom.exists_solution (ω κ : ℤ → ℝ) (D Γ Ω₁ Ω₂ φ₁ φ₂ : ℝ)
  (hΓ : 0 ≤ Γ) (a : PhyslibQuantumMechanics.Rabi.State) :
  ∃ g g' e e',
    g 0 = PhyslibQuantumMechanics.Bragg.embed a ∧
      e 0 = 0 ∧ ∀ (T : ℝ), PhyslibQuantumMechanics.Bragg.LadderAtom ω κ D Γ Ω₁ Ω₂ φ₁ φ₂ T g g' e e'
```

Hypotheses:

- `hΓ : 0 ≤ Γ`

## The forward evolution is a contraction

### `PhyslibQuantumMechanics.Bragg.LadderAtom.norm_sub_le`

With identical beams and loss rate, the full distance between two states
cannot increase during the pulse.

```lean
theorem PhyslibQuantumMechanics.Bragg.LadderAtom.norm_sub_le {ω κ : ℤ → ℝ} {D Γ Ω₁ Ω₂ φ₁ φ₂ T : ℝ}
  {g g' e e' f f' b b' : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder}
  (h : PhyslibQuantumMechanics.Bragg.LadderAtom ω κ D Γ Ω₁ Ω₂ φ₁ φ₂ T g g' e e')
  (k : PhyslibQuantumMechanics.Bragg.LadderAtom ω κ D Γ Ω₁ Ω₂ φ₁ φ₂ T f f' b b') {t : ℝ}
  (ht : t ∈ Set.Icc 0 T) :
  ‖WithLp.toLp 2 (g t - f t, e t - b t)‖ ≤ ‖WithLp.toLp 2 (g 0 - f 0, e 0 - b 0)‖
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Bragg.LadderAtom ω κ D Γ Ω₁ Ω₂ φ₁ φ₂ T g g' e e'`
- `k : PhyslibQuantumMechanics.Bragg.LadderAtom ω κ D Γ Ω₁ Ω₂ φ₁ φ₂ T f f' b b'`
- `ht : t ∈ Set.Icc 0 T`

### `PhyslibQuantumMechanics.Bragg.LadderAtom.unique`

Equal initial states give equal ground and excited amplitudes throughout the pulse.

```lean
theorem PhyslibQuantumMechanics.Bragg.LadderAtom.unique {ω κ : ℤ → ℝ} {D Γ Ω₁ Ω₂ φ₁ φ₂ T : ℝ}
  {g g' e e' f f' b b' : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder}
  (h : PhyslibQuantumMechanics.Bragg.LadderAtom ω κ D Γ Ω₁ Ω₂ φ₁ φ₂ T g g' e e')
  (k : PhyslibQuantumMechanics.Bragg.LadderAtom ω κ D Γ Ω₁ Ω₂ φ₁ φ₂ T f f' b b') (hg : g 0 = f 0)
  (he : e 0 = b 0) {t : ℝ} (ht : t ∈ Set.Icc 0 T) : g t = f t ∧ e t = b t
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Bragg.LadderAtom ω κ D Γ Ω₁ Ω₂ φ₁ φ₂ T g g' e e'`
- `k : PhyslibQuantumMechanics.Bragg.LadderAtom ω κ D Γ Ω₁ Ω₂ φ₁ φ₂ T f f' b b'`
- `hg : g 0 = f 0`
- `he : e 0 = b 0`
- `ht : t ∈ Set.Icc 0 T`
