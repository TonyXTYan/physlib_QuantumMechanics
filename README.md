# physlib_QuantumMechanics

Lean 4 formalisations of general (non-optics) quantum mechanics: time evolution under a bounded
Hamiltonian, the one-dimensional infinite square well, Rabi oscillations of a two-level system, and
the CHSH inequality with Tsirelson's bound. Quantum optics lives in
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
| Infinite square well on `[0, L]`: `ψₙ = √(2/L) sin(nπx/L)` solves `-(ħ²/2m)ψ'' = Eₙψ`, `Eₙ = ħ²n²π²/(2mL²)`, vanishes at the walls; orthonormal `∫₀ᴸ ψₙψₘ = δₙₘ`; **quantisation**: any solution `C¹` on `[0, L]`, `C²` inside, zero at both walls and not identically zero has `E = Eₙ` for some `n ≥ 1` and is `A sin(nπx/L)` (no states with `E ≤ 0`) | `eigenfunction`, `energy`, `eigenfunction_tise`, `eigenfunction_zero`, `eigenfunction_L`, `integral_eigenfunction_mul`, `quantisation` | proved |
| CHSH: local hidden variables (outcomes in `[-1, 1]`, any probability measure) give `\|E₀₀ + E₀₁ + E₁₀ − E₁₁\| ≤ 2`; for self-adjoint involutions with `[Aᵢ, Bⱼ] = 0` in a C⋆-algebra, `C² = 4 − [A₀, A₁][B₀, B₁]` and **Tsirelson** `‖C‖ ≤ 2√2`, so `\|⟨ψ, Cψ⟩\| ≤ 2√2‖ψ‖²` on a Hilbert space; the Bell state with `σ_z, σ_x, (σ_z ± σ_x)/√2` attains `2√2` | `chsh`, `abs_chsh_le_two`, `abs_chsh_correlations_le_two`, `chsh_mul_self`, `tsirelson`, `norm_inner_chsh_le`, `bell_chsh` | proved; the quantum bound uses only the algebraic relations, no tensor-product structure |

No `sorry` and no added axioms: `scripts/CheckAxioms.lean` checks every declaration in the
library and fails unless it uses only `propext`, `Classical.choice` and `Quot.sound`.

## Building

```
lake exe cache get
lake build
lake env lean scripts/CheckAxioms.lean
```
