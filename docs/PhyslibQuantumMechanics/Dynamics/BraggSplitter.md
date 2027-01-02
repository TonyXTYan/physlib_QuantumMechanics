# A Bragg splitter with errors in strength, phase and detuning

Module `PhyslibQuantumMechanics.Dynamics.BraggSplitter`, source [`PhyslibQuantumMechanics/Dynamics/BraggSplitter.lean`](../../../PhyslibQuantumMechanics/Dynamics/BraggSplitter.lean).

## Overview

How close is a square pulse on an infinite momentum ladder to the intended
50:50 splitter? First compare the actual evolution with a two-level pulse at
the actual drive and detuning. Then compare that pulse with the intended
unitary. The difference of the two generators is itself a two-level generator.
Its norm is half the distance between the drive vectors in three dimensions.

In units with `ħ = 1`, mass `1/2` and lattice wave number `2`, take nominal
drive `1/50` for duration `25π`. Give an atom on rung zero an initial wave
number within `1/40000` of `-1`. Even with a relative drive error of 0.1 per
cent and a phase error of 0.004 radians together, each output probability is
between 49 and 51 per cent. At most 0.002 per cent of the population leaks
to all other rungs combined.

## Key results

* `norm_sub_square_pulse_le` compares two square pulses of equal duration.
* `splitter_error` separates the two-level reduction and calibration errors.
* `splitter_one_percent` bounds the norm error by `0.00995` for every unit
  superposition on the two central rungs.
* `splitter_fourteen` gives a bound of `0.01` for a calculation retaining
  fourteen rungs, including the error of the momentum cutoff.
* `lattice_splitter` gives existence, uniqueness and the two port probabilities
  for the incident atom, counting all atoms in the normalisation.

## Hypotheses

A single atom in the stationary one-dimensional lattice of `BraggLadder`, with
the excited state already eliminated. The drive, phase and detuning are constant
throughout the pulse. The state comparison removes the common kinetic energy
`ħ²(K²/4 + κ²)/(2m)`. The physical state evolves on the full ladder. The
finite comparison uses an exact matrix exponential. There is no model for
spontaneous emission, interactions or the detection process.

### `PhyslibQuantumMechanics.Bragg.norm_sub_square_pulse_le`

**Calibration error for a square pulse.** The state error for equal durations is
bounded by half the duration times the Euclidean distance between the drive vectors
`(Ω cos φ, Ω sin φ, Δ)`, times the norm of the initial state.

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_sub_square_pulse_le {Ω Δ Ω' Δ' t : ℝ} (φ φ' : ℝ)
  (hW : Ω ^ 2 + Δ ^ 2 ≠ 0) (hW' : Ω' ^ 2 + Δ' ^ 2 ≠ 0) (ht : 0 ≤ t)
  (a : PhyslibQuantumMechanics.Rabi.State) :
  ‖PhyslibQuantumMechanics.Bragg.embed ((PhyslibQuantumMechanics.Bragg.pulse Ω Δ φ t).mulVec a) -
        PhyslibQuantumMechanics.Bragg.embed
          ((PhyslibQuantumMechanics.Bragg.pulse Ω' Δ' φ' t).mulVec a)‖ ≤
    t / 2 *
        √(‖↑Ω * PhyslibQuantumMechanics.Bragg.ph φ - ↑Ω' * PhyslibQuantumMechanics.Bragg.ph φ'‖ ^
              2 +
            (Δ - Δ') ^ 2) *
      ‖PhyslibQuantumMechanics.Bragg.embed a‖
```

Hypotheses:

- `hW : Ω ^ 2 + Δ ^ 2 ≠ 0`
- `hW' : Ω' ^ 2 + Δ' ^ 2 ≠ 0`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Bragg.drive_sub_le`

A bound in terms of the drive strength error and the phase error in radians.

```lean
theorem PhyslibQuantumMechanics.Bragg.drive_sub_le (Ω R φ θ : ℝ) :
  ‖↑Ω * PhyslibQuantumMechanics.Bragg.ph φ - ↑R * PhyslibQuantumMechanics.Bragg.ph θ‖ ≤
    |Ω - R| + |R| * |φ - θ|
```

### `PhyslibQuantumMechanics.Bragg.splitter_error`

**An imperfect square splitter on the infinite ladder.** The intended pulse has
drive `R`, phase `θ` and area `π/2`. The actual drive is `Ω` at phase `φ`, with
detuning `Δ`. The first error term controls the two-level approximation. Its square
alone bounds the leaked population. The second controls the calibration error on
the two levels. Both comparisons use the same shifted energy reference.

```lean
theorem PhyslibQuantumMechanics.Bragg.splitter_error {ω : ℤ → ℝ} {Ω Δ φ R «δ» t : ℝ}
  {ψ : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder} {a : PhyslibQuantumMechanics.Rabi.State}
  (hΩ : Ω ≠ 0) (hR : 0 < R) (ht : 0 ≤ t) (harea : R * t = Real.pi / 2) (hδ : 0 < «δ»)
  (h0 : ω 0 = Δ / 2) (h1 : ω 1 = -(Δ / 2)) (hm : «δ» ≤ |ω (-1)|) (h2 : «δ» ≤ |ω 2|)
  (hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ)
  (hi : ψ 0 = PhyslibQuantumMechanics.Bragg.embed a) (θ : ℝ) :
  have L :=
    |Ω| / «δ» * (1 + t * √(3 * Ω ^ 2 + Δ ^ 2) / 4) * ‖PhyslibQuantumMechanics.Bragg.embed a‖;
  ‖ψ t -
          PhyslibQuantumMechanics.Bragg.embed
            ((PhyslibQuantumMechanics.Bragg.splitter θ).mulVec a)‖ ≤
      L +
        t / 2 * √((|Ω - R| + |R| * |φ - θ|) ^ 2 + Δ ^ 2) * ‖PhyslibQuantumMechanics.Bragg.embed a‖ ∧
    (∑' (n : ℤ), if n = 0 ∨ n = 1 then 0 else ‖↑(ψ t) n‖ ^ 2) ≤ L ^ 2
```

Hypotheses:

- `hΩ : Ω ≠ 0`
- `hR : 0 < R`
- `ht : 0 ≤ t`
- `harea : R * t = Real.pi / 2`
- `hδ : 0 < «δ»`
- `h0 : ω 0 = Δ / 2`
- `h1 : ω 1 = -(Δ / 2)`
- `hm : «δ» ≤ |ω (-1)|`
- `h2 : «δ» ≤ |ω 2|`
- `hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ`
- `hi : ψ 0 = PhyslibQuantumMechanics.Bragg.embed a`

### `PhyslibQuantumMechanics.Bragg.splitter_one_percent`

**A one per cent bound for any unit input on rungs zero and one.** Set the
nominal drive to `1/50` for time `25π`. The tolerances allow, for example, a
relative strength error of 0.1 per cent and phase error of 0.004 radians together,
with detuning at most `0.0001`. The total leakage is at most `0.00002`.

```lean
theorem PhyslibQuantumMechanics.Bragg.splitter_one_percent {ω : ℤ → ℝ} {Ω Δ φ θ : ℝ}
  {ψ : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder} {a : PhyslibQuantumMechanics.Rabi.State}
  (hΔ : |Δ| ≤ 1e-4) (hcal : |Ω - 1 / 50| + 1 / 50 * |φ - θ| ≤ 1e-4) (h0 : ω 0 = Δ / 2)
  (h1 : ω 1 = -(Δ / 2)) (hm : 7.99 ≤ |ω (-1)|) (h2 : 7.99 ≤ |ω 2|)
  (hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ)
  (hi : ψ 0 = PhyslibQuantumMechanics.Bragg.embed a)
  (ha : ‖PhyslibQuantumMechanics.Bragg.embed a‖ = 1) :
  ‖ψ (25 * Real.pi) -
          PhyslibQuantumMechanics.Bragg.embed
            ((PhyslibQuantumMechanics.Bragg.splitter θ).mulVec a)‖ ≤
      995e-5 ∧
    (∑' (n : ℤ), if n = 0 ∨ n = 1 then 0 else ‖↑(ψ (25 * Real.pi)) n‖ ^ 2) ≤ 2e-5
```

Hypotheses:

- `hΔ : |Δ| ≤ 1e-4`
- `hcal : |Ω - 1 / 50| + 1 / 50 * |φ - θ| ≤ 1e-4`
- `h0 : ω 0 = Δ / 2`
- `h1 : ω 1 = -(Δ / 2)`
- `hm : 7.99 ≤ |ω (-1)|`
- `h2 : 7.99 ≤ |ω 2|`
- `hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ`
- `hi : ψ 0 = PhyslibQuantumMechanics.Bragg.embed a`
- `ha : ‖PhyslibQuantumMechanics.Bragg.embed a‖ = 1`

### `PhyslibQuantumMechanics.Bragg.splitter_fourteen`

**A fourteen-rung calculation.** At the same tolerances as `splitter_one_percent`
the exact matrix exponential on rungs `-6, …, 7` is within `0.00005` of the full
ladder and within `0.01` of the intended splitter. This controls the momentum
cutoff. Any rounding or time integration errors need a separate estimate.

```lean
theorem PhyslibQuantumMechanics.Bragg.splitter_fourteen {ω : ℤ → ℝ} {Ω Δ φ θ : ℝ}
  {ψ : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder} {a : PhyslibQuantumMechanics.Rabi.State}
  (hΔ : |Δ| ≤ 1e-4) (hcal : |Ω - 1 / 50| + 1 / 50 * |φ - θ| ≤ 1e-4) (h0 : ω 0 = Δ / 2)
  (h1 : ω 1 = -(Δ / 2)) (hm : 7.99 ≤ |ω (-1)|) (h2 : 7.99 ≤ |ω 2|)
  (hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ)
  (hi : ψ 0 = PhyslibQuantumMechanics.Bragg.embed a)
  (ha : ‖PhyslibQuantumMechanics.Bragg.embed a‖ = 1) :
  have y :=
    PhyslibQuantumMechanics.Bragg.cutoffEmbed
      ((PhyslibQuantumMechanics.Dynamics.evol 1
          (PhyslibQuantumMechanics.Bragg.cutoffHamiltonian ω Ω φ) (25 * Real.pi))
        fun i => ↑(PhyslibQuantumMechanics.Bragg.embed a) ↑i);
  ‖ψ (25 * Real.pi) - y‖ ≤ 5e-5 ∧
    ‖y -
          PhyslibQuantumMechanics.Bragg.embed
            ((PhyslibQuantumMechanics.Bragg.splitter θ).mulVec a)‖ ≤
      1e-2
```

Hypotheses:

- `hΔ : |Δ| ≤ 1e-4`
- `hcal : |Ω - 1 / 50| + 1 / 50 * |φ - θ| ≤ 1e-4`
- `h0 : ω 0 = Δ / 2`
- `h1 : ω 1 = -(Δ / 2)`
- `hm : 7.99 ≤ |ω (-1)|`
- `h2 : 7.99 ≤ |ω 2|`
- `hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ`
- `hi : ψ 0 = PhyslibQuantumMechanics.Bragg.embed a`
- `ha : ‖PhyslibQuantumMechanics.Bragg.embed a‖ = 1`

### `PhyslibQuantumMechanics.Bragg.rung_population_sub_le`

**Probability of a single rung.** For unit vectors the absolute population error
is at most the norm distance of the states. Reflecting in the chosen rung avoids
the factor of two in an estimate of the difference of two squared amplitudes.

```lean
theorem PhyslibQuantumMechanics.Bragg.rung_population_sub_le {x y : ↥PhyslibQuantumMechanics.Bragg.Ladder}
  (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (n : ℤ) : |‖↑x n‖ ^ 2 - ‖↑y n‖ ^ 2| ≤ ‖x - y‖
```

Hypotheses:

- `hx : ‖x‖ = 1`
- `hy : ‖y‖ = 1`

### `PhyslibQuantumMechanics.Bragg.IsLadderSolution.norm_eq`

A strong solution of the momentum ladder conserves the norm.

```lean
theorem PhyslibQuantumMechanics.Bragg.IsLadderSolution.norm_eq {ω : ℤ → ℝ} {Ω φ : ℝ}
  {ψ : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder}
  (hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ) (t : ℝ) : ‖ψ t‖ = ‖ψ 0‖
```

Hypotheses:

- `hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ`

### `PhyslibQuantumMechanics.Bragg.lattice_splitter`

**A splitter for an atom in a lattice.** With `ħ = 1`, mass `1/2` and lattice
wave number `2`, the incident wave number is `-1 + κ`. For the atom starting on
rung zero the full evolution exists and is unique. Both output probabilities
lie in `[0.49, 0.51]`, without renormalising on the output ports.

```lean
theorem PhyslibQuantumMechanics.Bragg.lattice_splitter {κ Ω φ θ : ℝ} (hκ : |κ| ≤ 1 / 40000)
  (hcal : |Ω - 1 / 50| + 1 / 50 * |φ - θ| ≤ 1e-4) :
  ∃! ψ,
    PhyslibQuantumMechanics.Bragg.IsLadderSolution
        (PhyslibQuantumMechanics.Bragg.braggFreq 1 (1 / 2) 2 κ) Ω φ ψ ∧
      ψ 0 = PhyslibQuantumMechanics.Bragg.embed ![1, 0] ∧
        ‖ψ (25 * Real.pi) -
                PhyslibQuantumMechanics.Bragg.embed
                  ((PhyslibQuantumMechanics.Bragg.splitter θ).mulVec ![1, 0])‖ ≤
            1e-2 ∧
          (∑' (n : ℤ), if n = 0 ∨ n = 1 then 0 else ‖↑(ψ (25 * Real.pi)) n‖ ^ 2) ≤ 2e-5 ∧
            ∀ (n : ℤ), n = 0 ∨ n = 1 → |‖↑(ψ (25 * Real.pi)) n‖ ^ 2 - 1 / 2| ≤ 1e-2
```

Hypotheses:

- `hκ : |κ| ≤ 1 / 40000`
- `hcal : |Ω - 1 / 50| + 1 / 50 * |φ - θ| ≤ 1e-4`
