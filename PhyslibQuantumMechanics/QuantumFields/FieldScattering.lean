/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.QuantumFields.PairScattering

/-!
# Scattering in the field theory of a boson and a fermion

## Overview

`PairSector` shows that a state of the field with one boson and one fermion moves exactly as its
wave function does. It leaves open whether such motions exist and what they look like long before
and after a collision. This file answers both for a weak force of short range between the two.

## Key results

* `hasDerivAt_state` : Schrödinger's equation for the wave function, and `hasDerivAt_state_of_free`
  for any force between the two.
* `field_scattering` : **every boson and fermion have a motion that solves the Schrödinger equation
  of the field, and they fly apart freely.**
* `exists_kinetic_model` : the hypotheses on the modes and on the field can be met.

## Hypotheses

Those of `PairSector`: a vacuum, and every state of `E` fills finitely many modes. The equation is
tested against the states of `E`. Each mode has a finite kinetic energy. Space has three dimensions,
both rates `τ = 2π²ħ/m` are positive, and the force is weak, `27π³N²M² < (τ₁ + τ₂)³`, as in
`ShortRangeForce`. `ħ` is `1` in the field equation, so energies are counted over `ħ`. States with
more than two particles aren't treated.
-/

namespace PhyslibQuantumMechanics.QuantumFields.PairScattering

open Filter MeasureTheory Set Complex UniformSpace
open PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Dynamics.FreeWaves
open PhyslibQuantumMechanics.Dynamics.PairMotion PhyslibQuantumMechanics.Dynamics.Copies
open PhyslibQuantumMechanics.Dynamics.ShortRange PhyslibQuantumMechanics.ManyParticles
open scoped InnerProductSpace Topology ComplexConjugate

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Schrödinger's equation of the pair -/

lemma real_smul_eq {X : Type*} [MeasurableSpace X] {μ : Measure X} (c : ℝ) (f : Lp ℂ 2 μ) :
    c • f = (c : ℂ) • f := by rw [← algebraMap_smul ℂ c f]; rfl

/-- The product rule. -/
lemma hasDerivAt_bilinear {H₁ H₂ K : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [NormedAddCommGroup K] [NormedSpace ℝ K]
    {m : H₁ → H₂ → K} (hm : IsBoundedBilinearMap ℝ fun p : H₁ × H₂ => m p.1 p.2) {a : ℝ → H₁}
    {b : ℝ → H₂} {a' : H₁} {b' : H₂} {t : ℝ} (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s => m (a s) (b s)) (m (a t) b' + m a' (b t)) t :=
  (hm.hasFDerivAt (a t, b t)).comp_hasDerivAt (f := fun s => (a s, b s)) t (ha.prodMk hb)

lemma isBoundedBilinear_product :
    IsBoundedBilinearMap ℝ fun p : Wave V × Wave V => (product p.1 p.2 : Pair V) where
  add_left := product_add_left
  smul_left c f g := by rw [real_smul_eq, real_smul_eq, product_smul_left]
  add_right := product_add_right
  smul_right c f g := by rw [real_smul_eq, real_smul_eq, product_smul_right]
  bound := ⟨1, one_pos, fun f g => by rw [norm_product, one_mul]⟩

lemma hasDerivAt_product {a b : ℝ → Wave V} {a' b' : Wave V} {t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) : HasDerivAt (fun s => (product (a s) (b s) : Pair V))
      (product (a t) b' + product a' (b t)) t :=
  hasDerivAt_bilinear isBoundedBilinear_product ha hb

variable {B F : Type*} [Countable F] (u : HilbertBasis B ℂ (Wave V)) (v : HilbertBasis F ℂ (Wave V))

/-- Two free particles with finite kinetic energies. -/
lemma hasDerivAt_pairFree {τ₁ τ₂ : ℝ} (h₁ : τ₁ ≠ 0) (h₂ : τ₂ ≠ 0) {f f' g g' : Wave V}
    (hf : IsKinetic τ₁ f f') (hg : IsKinetic τ₂ g g') (t : ℝ) :
    HasDerivAt (fun t => pairFree u v τ₁ τ₂ t (product f g))
      (-I • pairFree u v τ₁ τ₂ t (product f' g + product f g')) t := by
  have h := hasDerivAt_product (hf.hasDerivAt h₁ t) (hg.hasDerivAt h₂ t)
  simp only [pairFree_product, map_add]
  refine h.congr_deriv ?_
  rw [product_smul_left, product_smul_right, ← smul_add, add_comm]

lemma pairFree_zero (τ₁ τ₂ : ℝ) (x : Pair V) : pairFree u v τ₁ τ₂ 0 x = x := by
  have h := pairFree_add u v τ₁ τ₂ 0 0 x
  rw [add_zero] at h
  exact ((pairFree u v τ₁ τ₂ 0).injective h).symm

lemma inner_pairFree (τ₁ τ₂ t : ℝ) (x y : Pair V) :
    ⟪x, pairFree u v τ₁ τ₂ t y⟫_ℂ = ⟪pairFree u v τ₁ τ₂ (-t) x, y⟫_ℂ := by
  rw [← (pairFree u v τ₁ τ₂ t).inner_map_map (pairFree u v τ₁ τ₂ (-t) x) y]
  congr 1
  rw [← pairFree_add, add_neg_cancel, pairFree_zero]

variable (W : Force V)

/-- The state of two colliding particles at the time `t`, in a motion `χ`. -/
def state (τ₁ τ₂ : ℝ) (χ : ℝ → Pair V) (t : ℝ) : Pair V := pairFree u v τ₁ τ₂ t (χ t)

/-- **Schrödinger's equation for two particles with any force between them**, tested against
products
of waves with finite kinetic energies. -/
theorem hasDerivAt_state_of_free {τ₁ τ₂ : ℝ} (h₁ : τ₁ ≠ 0) (h₂ : τ₂ ≠ 0) {f f' g g' : Wave V}
    (hf : IsKinetic τ₁ f f') (hg : IsKinetic τ₂ g g') {C : Collision (Pair V)}
    (hC : C.free = pairFree u v τ₁ τ₂) {χ : ℝ → Pair V} (hχ : C.IsMotion χ) (t : ℝ) :
    HasDerivAt (fun s => ⟪product f g, state u v τ₁ τ₂ χ s⟫_ℂ)
      (-I * ⟪product f' g + product f g' + C.force (product f g), state u v τ₁ τ₂ χ t⟫_ℂ) t := by
  have h1 := (hasDerivAt_pairFree u v h₁ h₂ hf hg (-t)).scomp t (hasDerivAt_neg t)
  have h2 := h1.inner ℂ (hχ t)
  have e : ∀ s, ⟪product f g, state u v τ₁ τ₂ χ s⟫_ℂ =
      ⟪((fun t => pairFree u v τ₁ τ₂ t (product f g)) ∘ Neg.neg) s, χ s⟫_ℂ := fun s =>
    inner_pairFree u v τ₁ τ₂ s _ _
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall e)).congr_deriv ?_
  have e1 : ⟪((fun t => pairFree u v τ₁ τ₂ t (product f g)) ∘ Neg.neg) t, C.rate t (χ t)⟫_ℂ =
      -I * ⟪C.force (product f g), state u v τ₁ τ₂ χ t⟫_ℂ := by
    rw [C.rate_apply, inner_smul_right, C.inner_force, hC]
    congr 1
    exact (pairFree u v τ₁ τ₂ (-t)).inner_map_map _ _
  have e2 : ⟪(-1 : ℝ) • -I • pairFree u v τ₁ τ₂ (-t) (product f' g + product f g'), χ t⟫_ℂ =
      -I * ⟪product f' g + product f g', state u v τ₁ τ₂ χ t⟫_ℂ := by
    rw [real_smul_eq, smul_smul, inner_smul_left, state, inner_pairFree u v]
    congr 1
    simp
  rw [e1, e2, ← mul_add, ← inner_add_left, add_comm (C.force _)]

/-- **Schrödinger's equation for two particles that collide**, tested against products of waves
with finite kinetic energies. -/
theorem hasDerivAt_state {τ₁ τ₂ : ℝ} (h₁ : τ₁ ≠ 0) (h₂ : τ₂ ≠ 0) {f f' g g' : Wave V}
    (hf : IsKinetic τ₁ f f') (hg : IsKinetic τ₂ g g') {χ : ℝ → Pair V}
    (hχ : (pairCollision u v W τ₁ τ₂).IsMotion χ) (t : ℝ) :
    HasDerivAt (fun s => ⟪product f g, state u v τ₁ τ₂ χ s⟫_ℂ)
      (-I * ⟪product f' g + product f g' + (pairCollision u v W τ₁ τ₂).force (product f g),
        state u v τ₁ τ₂ χ t⟫_ℂ) t :=
  hasDerivAt_state_of_free u v h₁ h₂ hf hg rfl hχ t

/-! ### The field -/

variable {E : Type*} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : MixedModes B F E) {Ω : E} (h : IsVacuum M Ω)
  (hB : ∀ x, {n | M.bose.ann n x ≠ 0}.Finite) (hF : ∀ x, {n | M.fermi.ann n x ≠ 0}.Finite)

lemma exists_field (B F : Type*) [DecidableEq B] [LinearOrder F] :
    ∃ (M : MixedModes B F (Fock B F)) (Ω : Fock B F), IsVacuum M Ω ∧
      (∀ x, {n | M.bose.ann n x ≠ 0}.Finite) ∧ ∀ x, {n | M.fermi.ann n x ≠ 0}.Finite :=
  ⟨Fock.modes, Fock.ket (∅, 0), isVacuum_ket, fun x => (finite_fock x).1,
    fun x => (finite_fock x).2⟩

variable (V) in
/-- **There are fields like this**: modes that all have a kinetic energy, and a vacuum where every
state fills finitely many modes. -/
theorem exists_kinetic_model : ∃ (B F : Type) (_ : Countable F) (_ : DecidableEq B)
    (_ : LinearOrder F)
    (u : HilbertBasis B ℂ (Wave V)) (v : HilbertBasis F ℂ (Wave V)) (M : MixedModes B F (Fock B F))
    (Ω : Fock B F), IsVacuum M Ω ∧ (∀ x, {n | M.bose.ann n x ≠ 0}.Finite) ∧
      (∀ x, {n | M.fermi.ann n x ≠ 0}.Finite) ∧ (∀ τ n, ∃ g, IsKinetic τ (u n) g) ∧
      ∀ τ n, ∃ g, IsKinetic τ (v n) g := by
  obtain ⟨N, u, hu⟩ := exists_kinetic_basis V
  obtain ⟨M, Ω, h1, h2, h3⟩ := exists_field N N
  exact ⟨N, N, inferInstance, inferInstance, inferInstance, u, u, M, Ω, h1, h2, h3, hu, hu⟩

/-- The state of the field with one boson and one fermion in the wave function `φ`. -/
def fieldState (φ : Pair V) : Completion E := pairMap M (positionPairs u v) h φ

/-- **In the field theory a boson and a fermion with a weak force fly apart freely after every
collision.** `S` and `T` are the kinetic energies of the modes. Every pair of particles has a motion
in time that solves the Schrödinger equation of the field. Long before and long after they meet,
each of the two moves freely on its own. The map `A` from the state before to the state after acts
on the relative motion alone. -/
theorem field_scattering (hV : Module.finrank ℝ V = 3) {τ₁ τ₂ : ℝ} (h₁ : 0 < τ₁) (h₂ : 0 < τ₂)
    (hW : 27 * Real.pi ^ 3 * W.N ^ 2 * W.M ^ 2 < (τ₁ + τ₂) ^ 3) {S : B → Wave V} {T : F → Wave V}
    (hS : ∀ n, IsKinetic τ₁ (u n) (S n)) (hT : ∀ n, IsKinetic τ₂ (v n) (T n)) :
    ∃ A : Wave V ≃ₗᵢ[ℂ] Wave V, ∀ ψ : Pair V, ∃ (Φ : ℝ → Pair V) (φ : Pair V), Φ 0 = ψ ∧
      (∀ t (w : E), HasDerivAt (fun s => ⟪(w : Completion E), fieldState u v M h (Φ s)⟫_ℂ)
        (-I * ⟪fieldHamiltonian M (positionPairs u v) hB hF S T
          (fun a => (pairCollision u v W τ₁ τ₂).force (product (u a.1) (v a.2))) w,
            fieldState u v M h (Φ t)⟫_ℂ) t) ∧
      Tendsto (fun t => ‖fieldState u v M h (Φ t) - fieldState u v M h (pairFree u v τ₁ τ₂ t φ)‖)
        atBot (𝓝 0) ∧
      Tendsto (fun t => ‖fieldState u v M h (Φ t) - fieldState u v M h (pairFree u v τ₁ τ₂ t
        ((byRelative u v (add_pos h₁ h₂)).lift (asMap A) φ))‖) atTop (𝓝 0) := by
  obtain ⟨A, -, hA⟩ := exists_scattering u v W hV (add_pos h₁ h₂) hW
  refine ⟨A, fun ψ => ?_⟩
  obtain ⟨χ, hχ, h0⟩ := (pairCollision u v W τ₁ τ₂).exists_motion 0 ψ
  obtain ⟨φ, h3, h4⟩ := hA χ hχ
  have key : ∀ {l : Filter ℝ} {η : Pair V}, Tendsto χ l (𝓝 η) → Tendsto (fun t =>
      ‖fieldState u v M h (state u v τ₁ τ₂ χ t) - fieldState u v M h (pairFree u v τ₁ τ₂ t η)‖) l
        (𝓝 0) := fun {l η} hη => by
    refine (tendsto_iff_norm_sub_tendsto_zero.1 hη).congr fun t => ?_
    rw [fieldState, fieldState, ← map_sub, LinearIsometry.norm_map, state, ← map_sub,
      LinearIsometryEquiv.norm_map]
  refine ⟨state u v τ₁ τ₂ χ, φ, ?_, fun t => ?_, key h3, key h4⟩
  · rw [state, h0]
    exact pairFree_zero u v τ₁ τ₂ ψ
  · have h5 := (schrodinger_iff M (positionPairs u v) hB hF h S T
      (fun a => (pairCollision u v W τ₁ τ₂).force (product (u a.1) (v a.2))) 1
      (state u v τ₁ τ₂ χ) t).2 fun a => by
        have h6 := hasDerivAt_state u v W h₁.ne' h₂.ne' (hS a.1) (hT a.2) hχ t
        change HasDerivAt (fun s => ⟪productBasis u v a, _⟫_ℂ) _ t
        rw [productBasis_apply]
        refine h6.congr_deriv ?_
        rw [Complex.ofReal_one, div_one]
        rfl
    simp only [Complex.ofReal_one, div_one] at h5
    exact h5

end

end PhyslibQuantumMechanics.QuantumFields.PairScattering
