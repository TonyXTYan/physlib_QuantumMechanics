/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.AtomicPhysics.Zeeman

/-!
# Exact shelving dynamics inside a four-level Zeeman atom

## Overview

The first three coordinates are the lower −, upper + and lower + sublevels
of two J = 1/2 doublets. The last is the upper − sublevel. For pure σ⁺
drive the last coordinate cannot be excited. Its two decay amplitudes and
its detuning need not be small. For every initial matrix supported on the
first three coordinates, the four-level master equation reduces exactly to
the three-level equation at every time.

## Key results

* `laser_sigmaPlus` derives the active Rabi frequency from the drive.
* `evolve_shelving` identifies the complete evolution on the active subspace.
* `benchmark_stationary` recovers the stationary dark weight and bright rate.

## Hypotheses

Use the dipole, reservoir and return assumptions of `Zeeman`. The real
amplitude absorbs the common matrix element and laser phase. The radiation
channels of the two upper sublevels are independent. There is no coherent
mixing of the lower levels, whose energy shifts are absorbed into detuning
and the phase of the dark basis vector. All coefficients are constant.
-/

namespace PhyslibQuantumMechanics.AtomicPhysics.Zeeman

open Matrix Complex Lindblad
open scoped Matrix.Norms.L2Operator ComplexConjugate ComplexOrder
noncomputable section

/-- The addressed three levels followed by the other upper sublevel. -/
abbrev Full := Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ

/-- Zero population and no coherences on the last sublevel. -/
def embed (ρ : Shelving.Mat) : Full := fromBlocks ρ 0 0 0

/-- Rotating-frame Hamiltonian in angular frequencies. Δ and δ refer
to the positive and negative upper sublevels. The field amplitudes
E are in the order σ⁺, π, σ⁻ and include the reduced dipole factor. -/
def laser (Δ δ : ℝ) (E : Fin 3 → ℂ) : Full :=
  let A := coupling E
  let b : Matrix Unit (Fin 3) ℂ := of fun _ => ![A 1 1 / 2, 0, A 1 0 / 2]
  fromBlocks !![0, conj (A 0 1) / 2, 0; A 0 1 / 2, ↑(-Δ), A 0 0 / 2;
    0, conj (A 0 0) / 2, 0] bᴴ b ((-δ : ℂ) • 1)

/-- The angular Rabi frequency for a real σ⁺ component. -/
def rabi (a : ℝ) := -(a * Real.sqrt 2)

/-- The σ⁺ selection rule leaves no coherent coupling to the fourth level. -/
theorem laser_sigmaPlus (Δ δ a : ℝ) :
    laser Δ δ ![↑a, 0, 0] =
    fromBlocks (Shelving.drive Δ (rabi a)) 0 0 ((-δ : ℂ) • 1) := by
  have hb : (of (fun _ : Unit => ![(0 : ℂ), 0, 0])) = (0 : Matrix Unit (Fin 3) ℂ) := by
    ext i j
    fin_cases j <;> rfl
  simp [laser, sigmaPlus, raiseSpin, Shelving.drive, rabi, hb]

/-- The fourth sublevel may emit into either lower sublevel. The
amplitudes are arbitrary because this upper sublevel is never reached. -/
def decays (J : Fin 3 → Shelving.Mat) (u v : ℂ) : Fin 3 ⊕ Fin 2 → Full :=
  Sum.elim (fun k => embed (J k)) fun k =>
    fromBlocks 0 (![single 0 () u, single 2 () v] k) 0 0

private theorem block_generator (H ρ : Shelving.Mat) (J : Fin 3 → Shelving.Mat)
    (δ : ℝ) (u v : ℂ) :
    generator (fromBlocks H 0 0 ((-δ : ℂ) • 1)) (decays J u v) (embed ρ) =
    embed (generator H J ρ) := by
  simp only [generator_apply, Fintype.sum_sum_type, decays, Sum.elim_inl, Sum.elim_inr,
    embed, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, smul_zero, Finset.sum_const_zero,
    Fin.sum_univ_three, sub_eq_add_neg, fromBlocks_add, fromBlocks_neg, neg_zero,
    fromBlocks_smul, fromBlocks_zero]

private theorem block_evolve (H ρ : Shelving.Mat) (J : Fin 3 → Shelving.Mat)
    (δ : ℝ) (u v : ℂ) (t : ℝ) :
    evolve (fromBlocks H 0 0 ((-δ : ℂ) • 1)) (decays J u v) t (embed ρ) =
    embed (evolve H J t ρ) := by
  let L : Shelving.Mat →ₗ[ℂ] Full :=
    { toFun := embed
      map_add' := by intros; simp [embed, fromBlocks_add]
      map_smul' := by intros; simp [embed, fromBlocks_smul] }
  have hd (s : ℝ) :
      HasDerivAt (fun r : ℝ => embed (evolve H J r ρ))
        (generator (fromBlocks H 0 0 ((-δ : ℂ) • 1)) (decays J u v)
          (embed (evolve H J s ρ))) s := by
    rw [block_generator]
    exact (L.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_evolve H J ρ s)
  simpa using (eq_evolve_of_hasDerivAt _ _ hd t).symm

/-- The complete driven four-level trajectory on the active subspace.
Only the two addressed branches enter its linewidth. The spectator
detuning δ and emission amplitudes u and v drop out at every time. -/
theorem evolve_shelving {γ s p : ℝ} (hγ : 0 < γ) (hs : 0 ≤ s) (hp : 0 ≤ p)
    (h : 0 < s + p) (Δ δ a κ t : ℝ) (u v : ℂ) (ρ : Shelving.Mat) :
    evolve (laser Δ δ ![↑a, 0, 0]) (decays (resolvedJumps γ s p κ) u v) t (embed ρ) =
    embed (evolve (Shelving.drive Δ (rabi a))
      (Shelving.jumps (linewidth γ s p) (leakage γ s p) κ) t ρ) := by
  rw [laser_sigmaPlus, block_evolve, resolvedJumps_eq hγ hs hp h]

/-- The bright jump keeps its entire output in the active block. -/
theorem bright_embed (J : Fin 3 → Shelving.Mat) (u v : ℂ) (ρ : Shelving.Mat) :
    let B := decays J u v (.inl 0)
    B * embed ρ * Bᴴ = embed (J 0 * ρ * (J 0)ᴴ) := by
  simp [decays, embed, fromBlocks_multiply, fromBlocks_conjTranspose]

/-- Embedding the active levels leaves the total weight unchanged. -/
theorem trace_embed (ρ : Shelving.Mat) : (embed ρ).trace = ρ.trace := by
  simp [embed, trace, Fintype.sum_sum_type]

/-- Positivity is preserved when the upper spectator sublevel is added. -/
theorem posSemidef_embed {ρ : Shelving.Mat} (hρ : ρ.PosSemidef) : (embed ρ).PosSemidef := by
  let B : Matrix (Fin 3 ⊕ Unit) (Fin 3) ℂ := of (Sum.elim (1 : Shelving.Mat) (fun _ _ => 0))
  have b1 (i j : Fin 3) : B (.inl i) j = (1 : Shelving.Mat) i j := rfl
  have b2 (i : Unit) (j : Fin 3) : B (.inr i) j = 0 := rfl
  have hb : embed ρ = B * ρ * Bᴴ := by
    ext i j
    cases i <;> cases j <;> simp [embed, b1, b2, Matrix.mul_apply, Matrix.one_apply]
  rw [hb]
  exact hρ.mul_mul_conjTranspose_same B

/-- In the active subspace the four-level bright rate equals the
three-level bright rate, with no contribution from the other upper level. -/
theorem bright_rate (Γ β κ : ℝ) (u v : ℂ) (ρ : Shelving.Mat) :
    let B := decays (Shelving.jumps Γ β κ) u v (.inl 0)
    (B * embed ρ * Bᴴ).trace.re = Shelving.brightRate Γ β ρ := by
  dsimp only
  rw [bright_embed, trace_embed]
  exact (Shelving.brightRate_trace Γ β κ ρ).symm

/-- A real field of squared amplitude 25/24 produces the benchmark power. -/
theorem benchmark_power {a : ℝ} (ha : a ^ 2 = 25/24) : (rabi a) ^ 2 = 25/12 := by
  rw [rabi, neg_sq, mul_pow, ha, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The resolved atom realises the stationary shelving benchmark.
At γ = 1 the relative weights 297/200 and 3/100 give Γ = 1. For
instance take the real field amplitude −√(25/24). -/
theorem benchmark_stationary {a : ℝ} (ha : a ^ 2 = 25/24) (δ t : ℝ) (u v : ℂ) :
    let ρ := Shelving.stationary 1 (-1/2) (rabi a) (1/100) (1/100)
    let J := decays (resolvedJumps 1 (297/200) (3/100) (1/100)) u v
    let B := J (.inl 0)
    evolve (laser (-1/2) δ ![↑a, 0, 0]) J t (embed ρ) = embed ρ ∧
    (B * embed ρ * Bᴴ).trace.re = 1/4 ∧ Shelving.dark ρ = 25/99 := by
  dsimp only
  rw [benchmark_jumps]
  constructor
  · rw [laser_sigmaPlus, block_evolve]
    exact congrArg embed (Shelving.stationary_fixed (Γ := 1) (β := 1/100) (κ := 1/100)
      zero_lt_one (by norm_num) (by norm_num) (-1/2) (rabi a) t)
  · rw [bright_rate]
    exact Shelving.benchmark (benchmark_power ha)

end
end PhyslibQuantumMechanics.AtomicPhysics.Zeeman
