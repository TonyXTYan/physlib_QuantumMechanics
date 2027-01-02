# Existence on the infinite Bragg ladder

Module `PhyslibQuantumMechanics.Dynamics.LadderExistence`, source [`PhyslibQuantumMechanics/Dynamics/LadderExistence.lean`](../../../PhyslibQuantumMechanics/Dynamics/LadderExistence.lean).

## Overview

The kinetic frequencies grow quadratically with momentum. In the interaction picture the free
phases drop out and only a bounded coupling remains. Its action on a continuous path is continuous
even if the phases turn arbitrarily fast on the distant rungs.

To get a derivative in the norm of the whole ladder, first evolve the initial *velocity* in this
picture. Integrate that velocity in the original frame. On every rung the difference between the
velocity and the right hand side of the equation has zero derivative and starts at zero.

## Key results

* `exists_diagonal_evolution` : a real diagonal Hamiltonian with an arbitrary bounded coupling.
* `exists_ladderSolution` : a square Bragg pulse has a strong solution for any initial amplitudes
  on the two resonant rungs, for all real times.
* `existsUnique_ladderSolution_cutoff` : for every finite start the unique solution is approximated
  by the finite matrix exponential with an error bounded by the integrated edge amplitudes.

## Hypotheses

The frequencies and coupling are constant in time. In the general statement the initial amplitudes
multiplied by their frequencies must be square summable. Every finitely supported start meets this
condition. The Bragg application uses the effective one-level lattice of `BraggLadder`.

### `PhyslibQuantumMechanics.Bragg.freePhase`

Free phases on all rungs, with positive sign for the change to the interaction picture.

```lean
def PhyslibQuantumMechanics.Bragg.freePhase (ω : ℤ → ℝ) (t : ℝ) :
  ↥PhyslibQuantumMechanics.Bragg.Ladder →L[ℂ] ↥PhyslibQuantumMechanics.Bragg.Ladder
```

Definition:

```lean
def freePhase (t : ℝ) : Ladder →L[ℂ] Ladder :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => ph (ω n * t) * x n, memℓp_gen (by
        simpa [norm_mul, norm_ph] using summable_norm_sq x)⟩
      map_add' := fun x y => by ext n; exact mul_add _ _ _
      map_smul' := fun c x => by ext n; exact mul_left_comm _ _ _ } 1 fun x => by
    rw [one_mul]
    refine le_of_sq_le_sq (le_of_eq ?_) (norm_nonneg _)
    refine (hasSum_norm_sq _).unique ?_
    refine (hasSum_norm_sq x).congr_fun ?_
    intro n
    change ‖ph (ω n * t) * x n‖ ^ 2 = ‖x n‖ ^ 2
    rw [norm_mul, norm_ph, one_mul]
```

### `PhyslibQuantumMechanics.Bragg.freePhase_apply`

The free change of frame multiplies each rung by its own phase.

```lean
theorem PhyslibQuantumMechanics.Bragg.freePhase_apply (ω : ℤ → ℝ) (t : ℝ)
  (x : ↥PhyslibQuantumMechanics.Bragg.Ladder) (n : ℤ) :
  ↑((PhyslibQuantumMechanics.Bragg.freePhase ω t) x) n =
    PhyslibQuantumMechanics.Bragg.ph (ω n * t) * ↑x n
```

### `PhyslibQuantumMechanics.Bragg.norm_freePhase`

The free change of frame preserves the norm of every square-summable state.

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_freePhase (ω : ℤ → ℝ) (t : ℝ)
  (x : ↥PhyslibQuantumMechanics.Bragg.Ladder) :
  ‖(PhyslibQuantumMechanics.Bragg.freePhase ω t) x‖ = ‖x‖
```

### `PhyslibQuantumMechanics.Bragg.continuous_freePhase`

Free phases act continuously on each fixed state even for unbounded frequencies.

```lean
theorem PhyslibQuantumMechanics.Bragg.continuous_freePhase (ω : ℤ → ℝ)
  (x : ↥PhyslibQuantumMechanics.Bragg.Ladder) :
  Continuous fun t => (PhyslibQuantumMechanics.Bragg.freePhase ω t) x
```

### `PhyslibQuantumMechanics.Bragg.continuous_freePhase_path`

Passing to the interaction picture preserves continuity of any ladder trajectory.

```lean
theorem PhyslibQuantumMechanics.Bragg.continuous_freePhase_path (ω : ℤ → ℝ)
  {x : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder} (hx : Continuous x) :
  Continuous fun t => (PhyslibQuantumMechanics.Bragg.freePhase ω t) (x t)
```

Hypotheses:

- `hx : Continuous x`

### `PhyslibQuantumMechanics.Bragg.exists_rung_evolution`

Evolving an arbitrary square-summable state in the interaction picture gives a
norm-continuous path with the correct derivative on each individual rung.

```lean
theorem PhyslibQuantumMechanics.Bragg.exists_rung_evolution (ω : ℤ → ℝ)
  (B : ↥PhyslibQuantumMechanics.Bragg.Ladder →L[ℂ] ↥PhyslibQuantumMechanics.Bragg.Ladder)
  (x : ↥PhyslibQuantumMechanics.Bragg.Ladder) :
  ∃ y,
    y 0 = x ∧
      Continuous y ∧
        ∀ (t : ℝ) (n : ℤ),
          HasDerivAt (fun s => ↑(y s) n) (-Complex.I * ↑(ω n) * ↑(y t) n + ↑(B (y t)) n) t
```

### `PhyslibQuantumMechanics.Bragg.exists_diagonal_evolution`

A diagonal Hamiltonian with real frequencies and a bounded, time-independent perturbation
has a strong solution for any start in the domain of the diagonal. Here `B` includes the
factor `-i` on the perturbation and `d` is the diagonal applied to the start.

```lean
theorem PhyslibQuantumMechanics.Bragg.exists_diagonal_evolution (ω : ℤ → ℝ)
  (B : ↥PhyslibQuantumMechanics.Bragg.Ladder →L[ℂ] ↥PhyslibQuantumMechanics.Bragg.Ladder)
  (x d : ↥PhyslibQuantumMechanics.Bragg.Ladder) (hd : ∀ (n : ℤ), ↑d n = ↑(ω n) * ↑x n) :
  ∃ ψ v,
    ψ 0 = x ∧
      ∀ (t : ℝ),
        HasDerivAt ψ (v t) t ∧ ∀ (n : ℤ), ↑(v t) n = -Complex.I * ↑(ω n) * ↑(ψ t) n + ↑(B (ψ t)) n
```

Hypotheses:

- `hd : ∀ (n : ℤ), ↑d n = ↑(ω n) * ↑x n`

### `PhyslibQuantumMechanics.Bragg.exists_ladderSolution_of_domain`

The momentum ladder with a constant drive has a strong solution for every start
in the domain of the diagonal kinetic energy.

```lean
theorem PhyslibQuantumMechanics.Bragg.exists_ladderSolution_of_domain (ω : ℤ → ℝ) (Ω φ : ℝ)
  (x d : ↥PhyslibQuantumMechanics.Bragg.Ladder) (hd : ∀ (n : ℤ), ↑d n = ↑(ω n) * ↑x n) :
  ∃ ψ, PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ ∧ ψ 0 = x
```

Hypotheses:

- `hd : ∀ (n : ℤ), ↑d n = ↑(ω n) * ↑x n`

### `PhyslibQuantumMechanics.Bragg.exists_ladderSolution`

A square pulse on the infinite momentum ladder has a strong solution from every
superposition of rungs zero and one, with no growth constraint on the real frequencies.

```lean
theorem PhyslibQuantumMechanics.Bragg.exists_ladderSolution (ω : ℤ → ℝ) (Ω φ : ℝ)
  (a : PhyslibQuantumMechanics.Rabi.State) :
  ∃ ψ,
    PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ ∧
      ψ 0 = PhyslibQuantumMechanics.Bragg.embed a
```

### `PhyslibQuantumMechanics.Bragg.existsUnique_ladderSolution_cutoff`

For every finite start, the exact finite matrix exponential approximates the unique
infinite-ladder solution. The estimate uses just the two edge amplitudes during the pulse.
Both evolutions use the same energy reference and phase convention.

```lean
theorem PhyslibQuantumMechanics.Bragg.existsUnique_ladderSolution_cutoff (ω : ℤ → ℝ) (Ω φ : ℝ) {l u : ℤ}
  (hlu : l ≤ u) (a : PhyslibQuantumMechanics.Bragg.CutoffState l u) :
  ∃! ψ,
    PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ ∧
      ψ 0 = PhyslibQuantumMechanics.Bragg.cutoffEmbed a ∧
        ∀ (t : ℝ),
          0 ≤ t →
            ‖ψ t -
                  PhyslibQuantumMechanics.Bragg.cutoffEmbed
                    ((PhyslibQuantumMechanics.Dynamics.evol 1
                        (PhyslibQuantumMechanics.Bragg.cutoffHamiltonian ω Ω φ) t)
                      a)‖ ≤
              |Ω| / 2 *
                ∫ (s : ℝ) in 0..t,
                  PhyslibQuantumMechanics.Bragg.edgeNorm
                    ((PhyslibQuantumMechanics.Dynamics.evol 1
                        (PhyslibQuantumMechanics.Bragg.cutoffHamiltonian ω Ω φ) s)
                      a)
```

Hypotheses:

- `hlu : l ≤ u`
