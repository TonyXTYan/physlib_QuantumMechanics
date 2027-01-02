/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.QuantumFields.RelativisticEnergy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A condensate and a cloud of fermions collide, with relativistic atoms

## Overview

An atom of a fermion cloud hits an atom of a condensate, and both leave with new momenta. At first
order the number of atoms that leave is the sum of `|amplitude|²` over the occupied fermion modes.
This file compares relativistic atoms with Newtonian ones in that sum.

## Key results

* `lowestOrder_sub_le` : the relativistic normalisation of the fields changes the strength `g` by at
  most `|g| ∑ p²/(2m²c²)`.
* `detuning_sub_le` : the energy that a collision is off by, over `ħ`, changes by at most
  `∑ p⁴/(8m³c²ħ)`. The rest energies cancel.
* `scatteredNumber_sub_le` : two models with close strengths and detunings scatter nearly the same
  number of atoms.
* `scatteredNumber_relativistic_sub_le` : **relativistic motion changes the number of scattered
  atoms by next to nothing** when the atoms are slow. The bound is explicit.

## Hypotheses

`lowestOrder` and `pairAmplitude` are definitions: the lowest order of perturbation theory for a
contact collision. They are not derived from a field theory here. The condensate is a fixed number
inside `g` and is not used up, the modes that the atoms go into are empty, and there are finitely
many channels. The same two kinds of atoms go out as come in. A force that depends on direction or
on spin isn't included.
-/

namespace PhyslibQuantumMechanics.QuantumFields.Relativistic

open MeasureTheory intervalIntegral
open PhyslibQuantumMechanics.ReferenceFrames.Relativistic (energy)

/-- The factor that a particle of momentum `p` brings to a collision amplitude when its field has
the relativistic normalisation. It is `1` at rest. -/
noncomputable def legFactor (m c p : ℝ) : ℝ := √(m * c ^ 2 / energy m c p)

variable {m c : ℝ}

lemma legFactor_nonneg (m c p : ℝ) : 0 ≤ legFactor m c p := Real.sqrt_nonneg _

lemma legFactor_le_one (hm : 0 < m) (hc : 0 < c) (p : ℝ) : legFactor m c p ≤ 1 := by
  have h0 : 0 < m * c ^ 2 := by positivity
  have h1 := rest_le_energy m c p
  exact Real.sqrt_le_one.2 ((div_le_one (h0.trans_le h1)).2 h1)

lemma one_sub_legFactor_le (hm : 0 < m) (hc : 0 < c) (p : ℝ) :
    1 - legFactor m c p ≤ p ^ 2 / (2 * m ^ 2 * c ^ 2) := by
  have h0 : 0 < m * c ^ 2 := by positivity
  have h1 := rest_le_energy m c p
  have hE := h0.trans_le h1
  have h2 := kinetic_le (c := c) hm p
  have h3 : m * c ^ 2 / energy m c p ≤ legFactor m c p :=
    Real.le_sqrt_of_sq_le (by
      have a := (div_le_one hE).2 h1
      have b : 0 ≤ m * c ^ 2 / energy m c p := by positivity
      nlinarith)
  have h4 : 1 - m * c ^ 2 / energy m c p ≤ p ^ 2 / (2 * m ^ 2 * c ^ 2) := by
    rw [one_sub_div hE.ne', div_le_iff₀ hE]
    calc energy m c p - m * c ^ 2 ≤ p ^ 2 / (2 * m) := h2
      _ = p ^ 2 / (2 * m ^ 2 * c ^ 2) * (m * c ^ 2) := by field_simp
      _ ≤ _ := by gcongr
  linarith

/-- The lowest-order amplitude of a contact collision, with the particles `s` coming in and
going out. -/
noncomputable def lowestOrder {ι : Type*} (g c : ℝ) (s : Finset ι) (m p : ι → ℝ) : ℝ :=
  g * ∏ i ∈ s, legFactor (m i) c (p i)

/-- **Slow collisions are non-relativistic.** -/
theorem lowestOrder_sub_le {ι : Type*} (g : ℝ) (hc : 0 < c) (s : Finset ι) {m : ι → ℝ}
    (hm : ∀ i, 0 < m i) (p : ι → ℝ) :
    |lowestOrder g c s m p - g| ≤ |g| * ∑ i ∈ s, p i ^ 2 / (2 * m i ^ 2 * c ^ 2) := by
  have key : 1 - ∑ i ∈ s, p i ^ 2 / (2 * m i ^ 2 * c ^ 2) ≤ ∏ i ∈ s, legFactor (m i) c (p i) ∧
      ∏ i ∈ s, legFactor (m i) c (p i) ≤ 1 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have h1 := legFactor_nonneg (m a) c (p a)
      have h2 := legFactor_le_one (hm a) hc (p a)
      have h3 := one_sub_legFactor_le (hm a) hc (p a)
      have h4 : 0 ≤ ∏ i ∈ s, legFactor (m i) c (p i) :=
        Finset.prod_nonneg fun i _ => legFactor_nonneg _ _ _
      constructor <;> nlinarith [ih.1, ih.2]
  have h5 : lowestOrder g c s m p - g = g * (∏ i ∈ s, legFactor (m i) c (p i) - 1) := by
    rw [lowestOrder]; ring
  rw [h5, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg g)
  rw [abs_le]
  constructor <;> linarith [key.1, key.2]

/-- The first-order amplitude for a collision of strength `G` (a rate) and detuning `d` (an angular
frequency) after the time `t`. -/
noncomputable def pairAmplitude (G d t : ℝ) : ℂ :=
  -Complex.I * G * ∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * ((d * s : ℝ) : ℂ))

lemma integrable_phase (d t : ℝ) :
    IntervalIntegrable (fun s : ℝ => Complex.exp (Complex.I * ((d * s : ℝ) : ℂ))) volume 0 t :=
  (by fun_prop : Continuous fun s : ℝ =>
    Complex.exp (Complex.I * ((d * s : ℝ) : ℂ))).intervalIntegrable _ _

lemma norm_phase_integral_le (d : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * ((d * s : ℝ) : ℂ))‖ ≤ t := by
  have := norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := 1)
    (f := fun s : ℝ => Complex.exp (Complex.I * ((d * s : ℝ) : ℂ))) fun s _ => by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  simpa [abs_of_nonneg ht] using this

/-- **How far two models of the same collision can drift apart**: by the change of the strength and
by the change of the detuning. -/
theorem pairAmplitude_sub_le (G G' d d' : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖pairAmplitude G' d' t - pairAmplitude G d t‖ ≤
      |G' - G| * t + |G| * (|d' - d| * (t ^ 2 / 2)) := by
  have h1 : pairAmplitude G' d' t - pairAmplitude G d t =
      -Complex.I * ((G' - G : ℝ) : ℂ) *
          (∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * ((d' * s : ℝ) : ℂ))) +
        -Complex.I * (G : ℂ) * ∫ s in (0 : ℝ)..t, (Complex.exp (Complex.I * ((d' * s : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((d * s : ℝ) : ℂ))) := by
    rw [integral_sub (integrable_phase d' t) (integrable_phase d t), pairAmplitude, pairAmplitude]
    push_cast
    ring
  have h2 : ‖∫ s in (0 : ℝ)..t, (Complex.exp (Complex.I * ((d' * s : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((d * s : ℝ) : ℂ)))‖ ≤ |d' - d| * (t ^ 2 / 2) := by
    have hb : ∫ s in (0 : ℝ)..t, |d' - d| * s = |d' - d| * (t ^ 2 / 2) := by
      rw [intervalIntegral.integral_const_mul, integral_id]; ring
    rw [← hb]
    refine norm_integral_le_of_norm_le ht (Filter.Eventually.of_forall fun s hs => ?_)
      ((by fun_prop : Continuous fun s : ℝ => |d' - d| * s).intervalIntegrable _ _)
    have e : Complex.exp (Complex.I * ((d' * s : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((d * s : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((d * s : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (((d' - d) * s : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [e, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs.1]
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  exact norm_phase_integral_le d' ht

/-- The energy that the collision is off by, with `σ i = 1` for a particle that goes out and `-1`
for one that comes in. -/
noncomputable def detuning {ι : Type*} (s : Finset ι) (σ e : ι → ℝ) (ħ : ℝ) : ℝ :=
  (∑ i ∈ s, σ i * e i) / ħ

/-- The relativistic detuning is close to the Newtonian one. The rest energies cancel because the
same particles go out as come in. -/
theorem detuning_sub_le {ι : Type*} (s : Finset ι) {σ m : ι → ℝ} {c ħ : ℝ} (hc : 0 < c) (hħ : 0 < ħ)
    (hm : ∀ i, 0 < m i) (hσ : ∀ i, |σ i| = 1) (hrest : ∑ i ∈ s, σ i * m i = 0) (p : ι → ℝ) :
    |detuning s σ (fun i => energy (m i) c (p i)) ħ -
      detuning s σ (fun i => p i ^ 2 / (2 * m i)) ħ| ≤
      (∑ i ∈ s, p i ^ 4 / (8 * m i ^ 3 * c ^ 2)) / ħ := by
  have h0 : ∑ i ∈ s, σ i * (m i * c ^ 2) = 0 := by
    have : ∑ i ∈ s, σ i * (m i * c ^ 2) = (∑ i ∈ s, σ i * m i) * c ^ 2 := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hrest, zero_mul]
  have h1 : detuning s σ (fun i => energy (m i) c (p i)) ħ -
      detuning s σ (fun i => p i ^ 2 / (2 * m i)) ħ =
      (∑ i ∈ s, σ i * (energy (m i) c (p i) - m i * c ^ 2 - p i ^ 2 / (2 * m i))) / ħ := by
    rw [detuning, detuning, ← sub_div]
    congr 1
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [h0, sub_zero]
  rw [h1, abs_div, abs_of_pos hħ]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, hσ, one_mul, abs_le]
  have a := kinetic_le (c := c) (hm i) (p i)
  have b := le_kinetic (hm i) hc (p i)
  have d : 0 ≤ p i ^ 4 / (8 * m i ^ 3 * c ^ 2) := by have := hm i; positivity
  constructor <;> linarith

lemma norm_pairAmplitude_le (G d : ℝ) {t : ℝ} (ht : 0 ≤ t) : ‖pairAmplitude G d t‖ ≤ |G| * t := by
  rw [pairAmplitude]
  simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  exact norm_phase_integral_le d ht

/-- The number of atoms that a cloud of fermions scatters out of a condensate at first order.
Channel `k` starts from a fermion mode with the occupation `f k`. Its strength `G k` holds the
amplitude of the condensate, and `d k` is its detuning. -/
noncomputable def scatteredNumber {κ : Type*} (S : Finset κ) (f G d : κ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ S, f k * ‖pairAmplitude (G k) (d k) t‖ ^ 2

/-- **Two models of the clouds scatter nearly the same number of atoms** if their strengths and
their detunings are close in every channel. -/
theorem scatteredNumber_sub_le {κ : Type*} (S : Finset κ) {f : κ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (G G' d d' : κ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |scatteredNumber S f G' d' t - scatteredNumber S f G d t| ≤
      ∑ k ∈ S, f k * ((|G' k - G k| * t + |G k| * (|d' k - d k| * (t ^ 2 / 2))) *
        (|G' k| * t + |G k| * t)) := by
  rw [scatteredNumber, scatteredNumber, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hf k)]
  refine mul_le_mul_of_nonneg_left ?_ (hf k)
  have h1 := pairAmplitude_sub_le (G k) (G' k) (d k) (d' k) ht
  have h2 := norm_pairAmplitude_le (G k) (d k) ht
  have h3 := norm_pairAmplitude_le (G' k) (d' k) ht
  rw [sq_sub_sq, abs_mul, mul_comm, abs_of_nonneg (by positivity : (0 : ℝ) ≤
    ‖pairAmplitude (G' k) (d' k) t‖ + ‖pairAmplitude (G k) (d k) t‖)]
  exact mul_le_mul ((abs_norm_sub_norm_le _ _).trans h1) (add_le_add h3 h2) (by positivity)
    ((norm_nonneg _).trans h1)

/-- **Relativistic motion changes the number of scattered atoms by next to nothing.** A condensate
and a cloud of fermions collide. In channel `k` the four atoms `i` have the momenta `p k i`, two
come in and the same two kinds go out. `g` is the strength with the condensate included. The change
is at most `2 g² t²` times the mean over the cloud of `∑ p²/(2m²c²) + (t/2ħ) ∑ p⁴/(8m³c²)`. -/
theorem scatteredNumber_relativistic_sub_le {κ : Type*} (S : Finset κ) {f : κ → ℝ}
    (hf : ∀ k, 0 ≤ f k) (g : ℝ) {c ħ : ℝ} (hc : 0 < c) (hħ : 0 < ħ) {m σ : Fin 4 → ℝ}
    (hm : ∀ i, 0 < m i) (hσ : ∀ i, |σ i| = 1) (hrest : ∑ i, σ i * m i = 0) (p : κ → Fin 4 → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    |scatteredNumber S f (fun k => lowestOrder g c Finset.univ m (p k))
        (fun k => detuning Finset.univ σ (fun i => energy (m i) c (p k i)) ħ) t -
      scatteredNumber S f (fun _ => g)
        (fun k => detuning Finset.univ σ (fun i => p k i ^ 2 / (2 * m i)) ħ) t| ≤
      2 * g ^ 2 * t ^ 2 * ∑ k ∈ S, f k * (∑ i, p k i ^ 2 / (2 * m i ^ 2 * c ^ 2) +
        (∑ i, p k i ^ 4 / (8 * m i ^ 3 * c ^ 2)) / ħ * (t / 2)) := by
  refine (scatteredNumber_sub_le S hf _ _ _ _ ht).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 := lowestOrder_sub_le g hc Finset.univ hm (p k)
  have h2 := detuning_sub_le Finset.univ hc hħ hm hσ hrest (p k)
  have h3 : |lowestOrder g c Finset.univ m (p k)| ≤ |g| := by
    rw [lowestOrder, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg g) ?_
    rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => legFactor_nonneg _ _ _)]
    exact Finset.prod_le_one₀ (fun i _ => legFactor_nonneg _ _ _) fun i _ =>
      legFactor_le_one (hm i) hc (p k i)
  set A := ∑ i, p k i ^ 2 / (2 * m i ^ 2 * c ^ 2)
  set D := (∑ i, p k i ^ 4 / (8 * m i ^ 3 * c ^ 2)) / ħ
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => by have := hm i; positivity
  have hD : 0 ≤ D := (abs_nonneg _).trans h2
  calc _ ≤ f k * ((|g| * A * t + |g| * (D * (t ^ 2 / 2))) * (|g| * t + |g| * t)) := by
        refine mul_le_mul_of_nonneg_left ?_ (hf k)
        gcongr
    _ = 2 * |g| ^ 2 * t ^ 2 * (f k * (A + D * (t / 2))) := by ring
    _ = _ := by rw [sq_abs]

end PhyslibQuantumMechanics.QuantumFields.Relativistic
