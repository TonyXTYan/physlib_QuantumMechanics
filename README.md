# physlib_QuantumMechanics

Lean 4 formalisations of general (non-optics) quantum mechanics: time evolution under a bounded
Hamiltonian, the one-dimensional infinite square well, Rabi oscillations of a two-level system,
Bragg pulses as atomic beam splitters, and the CHSH inequality with Tsirelson's bound, including a
Bell test with momentum-entangled pairs. Quantum optics lives in
[physlib_QuantumOptics](https://github.com/TonyXTYan/physlib_QuantumOptics), relativity in
[physlib_Relativity](https://github.com/TonyXTYan/physlib_Relativity).
Built on [TonyXTYan/physlib](https://github.com/TonyXTYan/physlib) (fork of
leanprover-community/physlib), pinned to commit `9e41c32` (Lean `v4.36.0`, Mathlib `v4.36.0`).

## Contents

| Result | Lean | Status |
|---|---|---|
| Time evolution `U(t) = exp(-itH/ħ)` for a bounded `H` on a complex Banach space: group law, `ψ(t) = U(t)ψ₀` solves `iħψ' = Hψ`, and **every** solution is `U(t)ψ(0)` (uniqueness); stationary states `Hφ = Eφ ⟹ U(t)φ = e^{-iEt/ħ}φ` | `evol`, `evol_add`, `evol_neg_mul`, `hasDerivAt_evol_apply`, `schrodinger`, `eq_evol_of_hasDerivAt`, `evol_apply_eigenvector` | proved; hypothesis: `H` bounded (all finite-dimensional systems; not `p²/2m + V`) |
| Hilbert space, `H` self-adjoint: `U(t)` unitary, `‖ψ(t)‖ = ‖ψ₀‖`, `U(t)† = U(-t)`; **Ehrenfest** `d/dt⟨A⟩ = (i/ħ)⟨[H, A]⟩`; energy conservation; `\|⟨φ, ψ(t)⟩\|` constant for an energy eigenvector `φ`; Heisenberg picture `A(t) = U(t)†AU(t)` gives the same expectations and obeys `A' = (i/ħ)[H, A(t)]` | `evol_mem_unitary`, `norm_evol_apply`, `adjoint_evol`, `hasDerivAt_expectation`, `expectation_hamiltonian_const`, `norm_inner_eigenvector_evol`, `heisenberg`, `inner_heisenberg`, `hasDerivAt_heisenberg` | proved; same hypothesis |
| Rabi oscillations: for `H = (ħ/2)(Δσ_z + Ωσ_x)`, every solution of `iħψ' = Hψ` with `ψ(0) = \|g⟩` has `\|ψ_e(t)\|² = Ω²/(Ω² + Δ²) · sin²(Wt/2)`, `W = √(Ω² + Δ²)`; on resonance `sin²(\|Ω\|t/2)` | `ham`, `rabiFreq`, `rabi`, `rabi_resonant` | proved; hypothesis: the rotating-frame (RWA) Hamiltonian is taken as given |
| Bragg pulse on two momentum states, `H = (ħ/2)[[Δ, Ωe^{-iφ}], [Ωe^{iφ}, −Δ]]`: every solution is `ψ(t) = pulse(t)ψ(0)` with an explicit unitary `2×2` matrix, i.e. a lossless beam splitter; reflectivity `Ω²/W² · sin²(Wt/2)`; `Ωt = π/2` on resonance is the 50:50 splitter `(1/√2)[[1, −ie^{-iφ}], [−ie^{iφ}, 1]]`, `Ωt = π` a mirror; the laser phase acts as a phase between the arms | `Bragg.pulse`, `eq_pulse_of_hasDerivAt`, `pulse_mem_unitaryGroup`, `normSq_pulse_reflect`, `normSq_pulse_transmit`, `pulse_half`, `pulse_pi`, `pulse_phase` | proved; hypotheses: two states only (see next row), square pulse |
| Two-level reduction of Bragg diffraction: the lattice Hamiltonian `p²/2m + ħΩcos(Kx + φ)` acts on plane waves `\|k₀ + nK⟩` as an infinite ladder (exact); Bragg condition `k₀ = −K/2`; for **every** solution of the ladder in `ℓ²(ℤ)` starting in the two resonant states, with neighbours at least `ħδ` away, `‖ψ(t) − pulse(t)ψ(0)‖ ≤ (\|Ω\|/δ)(1 + t√(3Ω² + Δ²)/4)‖ψ(0)‖`, and the population elsewhere is at most the square; for an atom off resonance by `κ`: `Δ = −ħKκ/m`, `δ = ħK²/m − 3\|Δ\|/2` | `latticeHam_planeWave`, `kinetic_eq_iff`, `kinetic_braggFreq`, `norm_sub_pulse_le`, `leakage_le`, `norm_sub_pulse_le_of_pi`, `norm_sub_pulse_le_bragg` | proved; hypotheses: excited state already eliminated (light = potential), 1D lattice at rest, square pulse, no interactions; existence of a ladder solution not proved |
| Infinite square well on `[0, L]`: `ψₙ = √(2/L) sin(nπx/L)` solves `-(ħ²/2m)ψ'' = Eₙψ`, `Eₙ = ħ²n²π²/(2mL²)`, vanishes at the walls; orthonormal `∫₀ᴸ ψₙψₘ = δₙₘ`; **quantisation**: any solution `C¹` on `[0, L]`, `C²` inside, zero at both walls and not identically zero has `E = Eₙ` for some `n ≥ 1` and is `A sin(nπx/L)` (no states with `E ≤ 0`) | `eigenfunction`, `energy`, `eigenfunction_tise`, `eigenfunction_zero`, `eigenfunction_L`, `integral_eigenfunction_mul`, `quantisation` | proved |
| CHSH: local hidden variables (outcomes in `[-1, 1]`, any probability measure) give `\|E₀₀ + E₀₁ + E₁₀ − E₁₁\| ≤ 2`; for self-adjoint involutions with `[Aᵢ, Bⱼ] = 0` in a C⋆-algebra, `C² = 4 − [A₀, A₁][B₀, B₁]` and **Tsirelson** `‖C‖ ≤ 2√2`, so `\|⟨ψ, Cψ⟩\| ≤ 2√2‖ψ‖²` on a Hilbert space; the Bell state with `σ_z, σ_x, (σ_z ± σ_x)/√2` attains `2√2` | `chsh`, `abs_chsh_le_two`, `abs_chsh_correlations_le_two`, `chsh_mul_self`, `tsirelson`, `norm_inner_chsh_le`, `bell_chsh` | proved; the quantum bound uses only the algebraic relations, no tensor-product structure |
| Bell test with a momentum-entangled pair `(\|0⟩\|0⟩ + e^{iα}\|1⟩\|1⟩)/√2` and a `π/2` Bragg pulse on each side: `E(φ_A, φ_B) = −cos(φ_A + φ_B − α)`, CHSH value `2√2`; a fringe of visibility `V` violates CHSH for some settings iff `V > 1/√2` | `Bell.momentumPair`, `corr_pulses`, `chsh_pulses`, `abs_bellS_cos_le`, `exists_violation_iff` | proved; hypotheses: one pair per trial, ideal two-level pulses |
| Loss in that test, efficiency `η` on each side. Every trial kept: missing atom counted as `±1` ⟹ violation iff `η > 2/(1 + √2V)` (`2(√2 − 1) ≈ 0.828` at `V = 1`); counted as `0` ⟹ iff `Vη² > 1/√2`. Only coincidences kept: `E` does not depend on `η`. Local bound `\|S\| ≤ 2` for normalised number correlations **under fair sampling** (each side's detected total does not depend on its setting) | `trialCorr_eq`, `trialCorr_splitter`, `exists_violation_one_iff`, `threshold_one`, `exists_violation_zero_iff`, `coincCorr_eq`, `abs_chsh_intensity_le_two` | proved; hypotheses: loss independent for each atom, of outcome and of setting; fair sampling only where stated |

No `sorry` and no added axioms: `scripts/CheckAxioms.lean` checks every declaration in the
library and fails unless it uses only `propext`, `Classical.choice` and `Quot.sound`.

## Building

```
lake exe cache get
lake build
lake env lean scripts/CheckAxioms.lean
```
