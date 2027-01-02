/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The coupling of a contact interaction depends on the cut-off

## Overview

Two particles that meet only at a point couple every relative mode `i` of energy `e i` to every
other with the same strength `g`. The particles can collide any number of times. Adding up the
collisions gives the scattering amplitude `T = g + g L T`, where `L = ∑ 1/(z - e i)` runs over the
modes in between (the bubble diagram of the field theory). Hence `T = g / (1 - g L)`.

In three dimensions `∑ 1/e i` grows without bound as more modes are kept. What is measured at low
energy is `T` at `z = 0`, not `g`. This file shows what that does to the theory.

## Key results

* `amplitude_unique` : `T = g / (1 - g L)` is the only solution.
* `inv_amplitude` : `1/T = 1/g - L`. The energy dependence doesn't contain the coupling.
* `amplitude_renormalised` : choose `g` at every cut-off so that `T = G` at zero energy. Then
  `1/T = 1/G - z ∑ 1/(e i (z - e i))`.
* `tendsto_amplitude` : if `∑ 1/(e i)²` converges, `T` has a limit as all modes are kept, and it
  depends on `G` only.
* `tendsto_bare` : the coupling `g` itself goes to zero.
* `repulsive_le`, `tendsto_repulsive` : **a repulsive contact interaction disappears.** For `g ≥ 0`,
  whatever its size at each cut-off, `0 ≤ T ≤ 1/∑ 1/e i → 0`. Scattering survives only when the bare
  coupling is negative.
* `exists_levels` : there are energies that meet every assumption made here.

## Hypotheses

The mode energies are positive, so the mode at rest is left out of the sums. The cut-offs are finite
sets of modes that grow to contain every mode. The divergence of `∑ 1/e i` and the convergence of
`∑ 1/(e i)²` are assumptions. They are expected for the kinetic energies in a cubic box in three
dimensions, which is not proved here. The volume of the box is included in `g`.
-/

namespace PhyslibQuantumMechanics.QuantumFields.Contact

open Filter Topology
open scoped ComplexConjugate

variable {ι : Type*}

/-- The sum over the modes that the pair passes through between two collisions. -/
noncomputable def bubble (e : ι → ℝ) (s : Finset ι) (z : ℂ) : ℂ := ∑ i ∈ s, (z - e i)⁻¹

/-- The scattering amplitude of a contact interaction of strength `g`. -/
noncomputable def amplitude (g L : ℂ) : ℂ := g / (1 - g * L)

/-- **All repeated collisions are in one fraction.** -/
theorem amplitude_unique {g L T : ℂ} (h : 1 - g * L ≠ 0) :
    T = g + g * L * T ↔ T = amplitude g L := by
  rw [amplitude, eq_div_iff h]
  constructor
  · intro hT
    rw [mul_sub, mul_one, sub_eq_iff_eq_add, mul_comm T]
    exact hT
  · intro hT
    rw [mul_sub, mul_one, sub_eq_iff_eq_add, mul_comm T] at hT
    exact hT

/-- The coupling and the energy enter the inverse amplitude separately. -/
theorem inv_amplitude {g : ℂ} (hg : g ≠ 0) (L : ℂ) : (amplitude g L)⁻¹ = g⁻¹ - L := by
  rw [amplitude, inv_div, sub_div, one_div, mul_div_cancel_left₀ _ hg]

variable {e : ι → ℝ}

/-- At zero energy the bubble is minus the sum of the inverse energies. -/
lemma bubble_zero (s : Finset ι) : bubble e s 0 = -((∑ i ∈ s, (e i)⁻¹ : ℝ) : ℂ) := by
  simp [bubble, Finset.sum_neg_distrib]

/-- The coupling that gives the amplitude `G` at zero energy when the modes `s` are kept. -/
noncomputable def bare (e : ι → ℝ) (G : ℝ) (s : Finset ι) : ℝ := (G⁻¹ - ∑ i ∈ s, (e i)⁻¹)⁻¹

lemma inv_bare (G : ℝ) (s : Finset ι) :
    ((bare e G s : ℝ) : ℂ)⁻¹ = (G : ℂ)⁻¹ + bubble e s 0 := by
  rw [bare, bubble_zero, ← Complex.ofReal_inv, inv_inv]
  push_cast
  ring

/-- The bubble at energy `z`, less its value at rest, has one more power of the energy below. -/
lemma bubble_sub {z : ℂ} (he : ∀ i, 0 < e i) (hz : ∀ i, z ≠ e i) (s : Finset ι) :
    bubble e s z - bubble e s 0 = ∑ i ∈ s, z * ((e i : ℂ) * (z - e i))⁻¹ := by
  rw [bubble, bubble, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (e i : ℂ) ≠ 0 := by exact_mod_cast (he i).ne'
  have h2 : z - e i ≠ 0 := sub_ne_zero.2 (hz i)
  have h3 : (0 : ℂ) - e i ≠ 0 := by simpa using h1
  field_simp
  ring

/-- **The cut-off drops out of the energy dependence.** -/
theorem amplitude_renormalised {z : ℂ} (he : ∀ i, 0 < e i) (hz : ∀ i, z ≠ e i) {G : ℝ}
    {s : Finset ι} (hb : bare e G s ≠ 0) :
    (amplitude (bare e G s) (bubble e s z))⁻¹ =
      (G : ℂ)⁻¹ - ∑ i ∈ s, z * ((e i : ℂ) * (z - e i))⁻¹ := by
  rw [inv_amplitude (by exact_mod_cast hb), inv_bare, ← bubble_sub he hz]
  ring

/-- If the inverse squares can be summed, all but finitely many energies lie above any bound. -/
lemma eventually_ge (he : ∀ i, 0 < e i) (hs : Summable fun i => ((e i)⁻¹) ^ 2) (r : ℝ) :
    ∀ᶠ i in cofinite, r ≤ e i := by
  have h1 : 0 < (|r| + 1)⁻¹ := by positivity
  filter_upwards [hs.tendsto_cofinite_zero.eventually_lt_const (pow_pos h1 2)] with i hi
  have h2 := lt_of_pow_lt_pow_left₀ 2 h1.le hi
  have h3 := (inv_lt_inv₀ (he i) (by positivity)).1 h2
  linarith [le_abs_self r]

/-- The remaining sum converges when the inverse squares of the energies do. -/
theorem summable_rest {z : ℂ} (he : ∀ i, 0 < e i) (hs : Summable fun i => ((e i)⁻¹) ^ 2) :
    Summable fun i => z * ((e i : ℂ) * (z - e i))⁻¹ := by
  refine Summable.mul_left z (Summable.of_norm_bounded_eventually (hs.mul_left 2) ?_)
  filter_upwards [eventually_ge he hs (2 * ‖z‖)] with i hi
  have h0 := he i
  have h1 : e i / 2 ≤ ‖z - e i‖ := by
    have h2 : ‖(e i : ℂ)‖ - ‖z‖ ≤ ‖(e i : ℂ) - z‖ := norm_sub_norm_le _ _
    rw [Complex.norm_real, Real.norm_of_nonneg h0.le, norm_sub_rev] at h2
    linarith
  rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
  calc (e i * ‖z - e i‖)⁻¹ ≤ (e i * (e i / 2))⁻¹ := by
        gcongr
    _ = 2 * ((e i)⁻¹) ^ 2 := by field_simp

/-- **The bare coupling goes to zero**, from below: it is negative once enough modes are kept. -/
theorem tendsto_bare (hd : Tendsto (fun s : Finset ι => ∑ i ∈ s, (e i)⁻¹) atTop atTop) (G : ℝ) :
    Tendsto (bare e G) atTop (𝓝 0) ∧ ∀ᶠ s in atTop, bare e G s < 0 := by
  have h1 : Tendsto (fun s : Finset ι => G⁻¹ - ∑ i ∈ s, (e i)⁻¹) atTop atBot :=
    tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp hd)
  refine ⟨tendsto_inv_atBot_zero.comp h1, ?_⟩
  filter_upwards [h1.eventually_lt_atBot 0] with s hs
  exact inv_lt_zero.2 hs

/-- **A limit without a cut-off.** With the low-energy amplitude `G` held fixed, the amplitude at
energy `z` tends to a value that depends on `G` and on no cut-off. In Lean `0⁻¹ = 0`, so `G = 0` stands for an infinite amplitude at
rest, not for no scattering. -/
theorem tendsto_amplitude {z : ℂ} (he : ∀ i, 0 < e i) (hz : ∀ i, z ≠ e i)
    (hs : Summable fun i => ((e i)⁻¹) ^ 2) {G : ℝ}
    (hd : Tendsto (fun s : Finset ι => ∑ i ∈ s, (e i)⁻¹) atTop atTop)
    (h0 : (G : ℂ)⁻¹ - ∑' i, z * ((e i : ℂ) * (z - e i))⁻¹ ≠ 0) :
    Tendsto (fun s => amplitude (bare e G s) (bubble e s z)) atTop
      (𝓝 ((G : ℂ)⁻¹ - ∑' i, z * ((e i : ℂ) * (z - e i))⁻¹)⁻¹) := by
  have h1 := ((summable_rest he hs).hasSum.const_sub ((G : ℂ)⁻¹)).inv₀ h0
  refine h1.congr' ?_
  filter_upwards [(tendsto_bare hd G).2] with s hs'
  rw [← amplitude_renormalised he hz hs'.ne, inv_inv]

/-- The amplitude at zero energy for a given bare coupling. -/
noncomputable def atRest (e : ι → ℝ) (g : ℝ) (s : Finset ι) : ℝ := g / (1 + g * ∑ i ∈ s, (e i)⁻¹)

lemma atRest_eq (g : ℝ) (s : Finset ι) :
    ((atRest e g s : ℝ) : ℂ) = amplitude g (bubble e s 0) := by
  rw [atRest, amplitude, bubble_zero]; push_cast; ring

/-- A repulsive contact interaction scatters no more than the cut-off allows, however strong. -/
theorem repulsive_le {g : ℝ} (hg : 0 ≤ g) {s : Finset ι} (hS : 0 < ∑ i ∈ s, (e i)⁻¹) :
    0 ≤ atRest e g s ∧ atRest e g s ≤ (∑ i ∈ s, (e i)⁻¹)⁻¹ := by
  have h1 : 0 < 1 + g * ∑ i ∈ s, (e i)⁻¹ := by positivity
  refine ⟨div_nonneg hg h1.le, ?_⟩
  rw [atRest, div_le_iff₀ h1, mul_add, mul_one, mul_left_comm, inv_mul_cancel₀ hS.ne', mul_one]
  linarith [inv_pos.2 hS]

/-- **Repulsive contact interactions vanish** as the cut-off is removed, for every choice of
couplings `g s ≥ 0`, even growing ones. -/
theorem tendsto_repulsive (hd : Tendsto (fun s : Finset ι => ∑ i ∈ s, (e i)⁻¹) atTop atTop)
    {g : Finset ι → ℝ} (hg : ∀ s, 0 ≤ g s) :
    Tendsto (fun s => atRest e (g s) s) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp hd) ?_ ?_
  · filter_upwards [hd.eventually_gt_atTop 0] with s hs using (repulsive_le (hg s) hs).1
  · filter_upwards [hd.eventually_gt_atTop 0] with s hs using (repulsive_le (hg s) hs).2

/-! ### The assumptions can be met -/

/-- The levels `1, 2, 3, …` satisfy both assumptions on the energies. -/
theorem exists_levels : ∃ e : ℕ → ℝ, (∀ i, 0 < e i) ∧
    Tendsto (fun s : Finset ℕ => ∑ i ∈ s, (e i)⁻¹) atTop atTop ∧
    Summable fun i => ((e i)⁻¹) ^ 2 := by
  have h0 : ∀ i : ℕ, 0 ≤ ((i : ℝ) + 1)⁻¹ := fun i => by positivity
  refine ⟨fun i => (i : ℝ) + 1, fun i => by positivity, ?_, ?_⟩
  · refine tendsto_atTop_atTop_of_monotone
      (fun s t h => Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => h0 i) fun b => ?_
    have h1 : Tendsto (fun n => ∑ i ∈ Finset.range n, ((i : ℝ) + 1)⁻¹) atTop atTop := by
      simpa using Real.tendsto_sum_range_one_div_nat_succ_atTop
    obtain ⟨n, hn⟩ := (h1.eventually_ge_atTop b).exists
    exact ⟨Finset.range n, hn⟩
  · have h2 : Summable fun i : ℕ => ((i : ℝ) ^ 2)⁻¹ := Real.summable_nat_pow_inv.2 one_lt_two
    have h3 := (summable_nat_add_iff 1).2 h2
    simpa [inv_pow] using h3

end PhyslibQuantumMechanics.QuantumFields.Contact
