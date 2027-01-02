/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.QuantumFields.ProductBasis
import PhyslibQuantumMechanics.QuantumFields.SmearedFields
import PhyslibQuantumMechanics.QuantumFields.TwoBodySector
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# One boson and one fermion, with infinitely many modes

## Overview

`TwoBodySector` shows for finitely many modes that the field theory of two kinds of atoms gives back
two-body quantum mechanics. This file removes the cut-off. A state of the field with one boson and
one fermion is a square-integrable function of their two positions. It moves and scatters exactly as
that wave function does in two-body quantum mechanics.

The Hamiltonian is unbounded, so it needs a domain: the states that fill finitely many modes. Its
Schrödinger equation is tested against those states.

## Key results

* `positionPairs` : the wave functions of a pair are the functions of two positions.
* `pairMap` : the state with the wave function `φ`. It keeps all inner products, and `range_pairMap`
  says that it reaches every state of one boson and one fermion.
* `create_bose`, `create_fermi` : adding a boson in `f` and a fermion in `g` gives `f(x) g(y)`.
* `hasSum_createPair` : adding a pair to any state of the domain converges.
* `fieldHamiltonian_pairKet`, `inner_fieldHamiltonian_pairMap` : the field Hamiltonian acts on a
  pair as the two-particle Hamiltonian acts on its wave function.
* `schrodinger_iff` : **the field moves as the wave function does.**
* `tendsto_pairMap_iff`, `asymptotic_iff`, `amplitude_eq` : **so the scattering is the same**, with
  the same states long before and after, and the same amplitudes.
* `exists_model` : the hypotheses can be met for two particles in ordinary space.

## Hypotheses

The modes are Hilbert bases of the wave functions of each particle, and every state of `E` fills
finitely many of them. The one-particle Hamiltonians are given by what they make of each mode, so
the modes have to lie in their domains. The force between the particles has to turn each pair of
modes into a square-integrable function. That covers bounded potentials, and not a contact
interaction, which needs a cut-off: see `ContactCoupling`. That a solution of the two-body equation
exists, or that the particles move freely long before and after, isn't proved here. What is proved
is that each holds for the field exactly if it holds for the wave function. `FieldScattering` proves
both for weak forces.
-/

namespace PhyslibQuantumMechanics.QuantumFields

open PhyslibQuantumMechanics.ManyParticles UniformSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology

noncomputable section

variable {B F E H₁ H₂ K : Type*} [DecidableEq B] [DecidableEq F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂]
  [InnerProductSpace ℂ H₂] [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The wave functions `K` of a pair, made of those of the boson and of the fermion. -/
structure PairSpace (u : HilbertBasis B ℂ H₁) (v : HilbertBasis F ℂ H₂) (K : Type*)
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  /-- the wave function `f(x) g(y)` -/
  tensor : H₁ → H₂ → K
  /-- a basis labelled by a mode of each -/
  basis : HilbertBasis (B × F) ℂ K
  /-- the coefficients of a product -/
  inner_tensor : ∀ a f g, ⟪basis a, tensor f g⟫_ℂ = ⟪u a.1, f⟫_ℂ * ⟪v a.2, g⟫_ℂ

/-- **The square-integrable functions of two positions** are the wave functions of a pair. -/
def positionPairs {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : MeasureTheory.Measure X} {ν : MeasureTheory.Measure Y} [MeasureTheory.SFinite μ]
    [MeasureTheory.SFinite ν] [Countable F] (u : HilbertBasis B ℂ (MeasureTheory.Lp ℂ 2 μ))
    (v : HilbertBasis F ℂ (MeasureTheory.Lp ℂ 2 ν)) :
    PairSpace u v (MeasureTheory.Lp ℂ 2 (μ.prod ν)) where
  tensor := product
  basis := productBasis u v
  inner_tensor a f g := by rw [productBasis_apply, inner_product]

/-- **All of this exists for two particles in ordinary space**, or wherever the square-integrable
functions are separable: bases of wave functions, the wave functions of the pair, and field modes
with a vacuum where every state fills finitely many modes. -/
theorem exists_model {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : MeasureTheory.Measure X) (ν : MeasureTheory.Measure Y) [MeasureTheory.SFinite μ]
    [MeasureTheory.SFinite ν] [TopologicalSpace.SeparableSpace (MeasureTheory.Lp ℂ 2 ν)] :
    ∃ (B : Set (MeasureTheory.Lp ℂ 2 μ)) (F : Set (MeasureTheory.Lp ℂ 2 ν)) (_ : DecidableEq B)
      (_ : LinearOrder F) (u : HilbertBasis B ℂ (MeasureTheory.Lp ℂ 2 μ))
      (v : HilbertBasis F ℂ (MeasureTheory.Lp ℂ 2 ν))
      (M : MixedModes B F (Fock B F)) (Ω : Fock B F),
      Nonempty (PairSpace u v (MeasureTheory.Lp ℂ 2 (μ.prod ν))) ∧ IsVacuum M Ω ∧
      (∀ x, {n | M.bose.ann n x ≠ 0}.Finite) ∧ ∀ x, {n | M.fermi.ann n x ≠ 0}.Finite := by
  classical
  obtain ⟨B, u, -⟩ := exists_hilbertBasis ℂ (MeasureTheory.Lp ℂ 2 μ)
  obtain ⟨F, v, -⟩ := exists_hilbertBasis ℂ (MeasureTheory.Lp ℂ 2 ν)
  have := countable_basis v
  let _ : LinearOrder F := linearOrderOfSTO WellOrderingRel
  exact ⟨B, F, inferInstance, inferInstance, u, v, Fock.modes, Fock.ket (∅, 0),
    ⟨positionPairs u v⟩, isVacuum_ket, fun x => (finite_fock x).1, fun x => (finite_fock x).2⟩

/-- Ordinary space meets the condition of `exists_model`. -/
example : TopologicalSpace.SeparableSpace
    (MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure
      (EuclideanSpace ℝ (Fin 3)))) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have := MeasureTheory.Lp.SecondCountableTopology (p := 2) (E := ℂ)
    (μ := (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))))
  infer_instance

variable (M : MixedModes B F E) {Ω : E} {u : HilbertBasis B ℂ H₁} {v : HilbertBasis F ℂ H₂}
  (P : PairSpace u v K)

/-- The state with a boson in the mode `a.1` and a fermion in the mode `a.2`. -/
def pairKet (Ω : E) (a : B × F) : E := M.bose.cre a.1 (M.fermi.cre a.2 Ω)

lemma inner_pairKet (h : IsVacuum M Ω) (a b : B × F) :
    ⟪pairKet M Ω a, pairKet M Ω b⟫_ℂ = if a = b then 1 else 0 := by
  rw [pairKet, pairKet, M.bose.inner_cre, M.fermi.inner_cre, ann_ann_pair h]
  split_ifs
  · rw [inner_self_eq_norm_sq_to_K, h.norm]; simp
  · simp

lemma orthonormal_pairKet (h : IsVacuum M Ω) :
    Orthonormal ℂ fun a : B × F => ((pairKet M Ω a : E) : Completion E) := by
  rw [orthonormal_iff_ite]
  intro a b
  rw [Completion.inner_coe, inner_pairKet M h]

/-- **The state of the field with the pair wave function `φ`**, `∑ φ(p,k) b†_p c†_k |0⟩`. It keeps
all inner products. -/
def pairMap (h : IsVacuum M Ω) : K →ₗᵢ[ℂ] Completion E :=
  (orthonormal_pairKet M h).orthogonalFamily.linearIsometry.comp P.basis.repr.toLinearIsometry

lemma hasSum_pairMap (h : IsVacuum M Ω) (φ : K) :
    HasSum (fun a => ⟪P.basis a, φ⟫_ℂ • ((pairKet M Ω a : E) : Completion E))
      (pairMap M P h φ) := by
  have := (orthonormal_pairKet M h).orthogonalFamily.hasSum_linearIsometry (P.basis.repr φ)
  simp only [P.basis.repr_apply_apply, LinearIsometry.toSpanSingleton_apply] at this
  exact this

lemma pairMap_basis (h : IsVacuum M Ω) (a : B × F) :
    pairMap M P h (P.basis a) = ((pairKet M Ω a : E) : Completion E) := by
  refine (hasSum_pairMap M P h (P.basis a)).unique ?_
  convert hasSum_ite_eq a ((pairKet M Ω a : E) : Completion E) using 2 with b
  rw [orthonormal_iff_ite.1 P.basis.orthonormal]
  by_cases hb : b = a
  · subst hb; simp
  · simp [hb]

/-- **Every state with one boson and one fermion has a wave function**: the states that `pairMap`
reaches are the closed span of the pairs. -/
theorem range_pairMap (h : IsVacuum M Ω) [CompleteSpace K] :
    LinearMap.range (pairMap M P h).toLinearMap =
      (Submodule.span ℂ
        (Set.range fun a => ((pairKet M Ω a : E) : Completion E))).topologicalClosure := by
  refine le_antisymm ?_ (Submodule.topologicalClosure_minimal _ ?_ ?_)
  · rintro _ ⟨φ, rfl⟩
    refine mem_closure_of_tendsto (hasSum_pairMap M P h φ) (Eventually.of_forall fun s => ?_)
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact ⟨P.basis a, pairMap_basis M P h a⟩
  · have := (pairMap M P h).isometry.isClosedEmbedding.isClosed_range
    rw [LinearMap.coe_range]
    exact this

/-! ### The fields and the wave function -/

variable (hB : ∀ x, {n | M.bose.ann n x ≠ 0}.Finite) (hF : ∀ x, {n | M.fermi.ann n x ≠ 0}.Finite)

/-- Adding a boson in the state `f` to a fermion in the mode `k`. -/
lemma create_bose (h : IsVacuum M Ω) (f : H₁) (k : F) :
    (bosonRules M.bose hB).create u f (M.fermi.cre k Ω) = pairMap M P h (P.tensor f (v k)) := by
  have h1 := hasSum_pairMap M P h (P.tensor f (v k))
  have hi : Function.Injective fun p : B => (p, k) := fun p q e => (Prod.ext_iff.1 e).1
  refine ((bosonRules M.bose hB).hasSum_create u (by norm_num) f _).unique ?_
  rw [← hi.hasSum_iff] at h1
  · refine h1.congr_fun fun p => ?_
    simp only [Function.comp_apply, P.inner_tensor, orthonormal_iff_ite.1 v.orthonormal, ite_true,
      mul_one, pairKet]
  · intro a ha
    have : a.2 ≠ k := fun e => ha ⟨a.1, Prod.ext rfl e.symm⟩
    rw [P.inner_tensor, orthonormal_iff_ite.1 v.orthonormal, ite_eq_right this, mul_zero, zero_smul]

/-- Adding a fermion in the state `g` to a boson in the mode `p`. -/
lemma create_fermi (h : IsVacuum M Ω) (g : H₂) (p : B) :
    (fermionRules M.fermi hF).create v g (M.bose.cre p Ω) = pairMap M P h (P.tensor (u p) g) := by
  have h1 := hasSum_pairMap M P h (P.tensor (u p) g)
  have hi : Function.Injective fun k : F => (p, k) := fun p q e => (Prod.ext_iff.1 e).2
  refine ((fermionRules M.fermi hF).hasSum_create v (by norm_num) g _).unique ?_
  rw [← hi.hasSum_iff] at h1
  · refine h1.congr_fun fun k => ?_
    have e : M.fermi.cre k (M.bose.cre p Ω) = M.bose.cre p (M.fermi.cre k Ω) := by
      simpa using (congrArg (fun T : Module.End ℂ E => T Ω) (M.cre_cre p k)).symm
    simp only [Function.comp_apply, P.inner_tensor, orthonormal_iff_ite.1 u.orthonormal, ite_true,
      one_mul, pairKet, e]
  · intro a ha
    have : a.1 ≠ p := fun e => ha ⟨a.2, Prod.ext e.symm rfl⟩
    rw [P.inner_tensor, orthonormal_iff_ite.1 u.orthonormal, ite_eq_right this, zero_mul, zero_smul]

/-! ### Adding a pair -/

/-- The size of `w` and of what is left of it when a fermion is taken out. -/
def fermiSize (w : E) : ℝ :=
  ‖w‖ ^ 2 + ∑ n ∈ (fermionRules M.fermi hF).filled w, ‖M.fermi.ann n w‖ ^ 2

/-- A bound for adding pairs to the state `w`. -/
def pairSize (w : E) : ℝ :=
  fermiSize M hF w + ∑ p ∈ (bosonRules M.bose hB).filled w, fermiSize M hF (M.bose.ann p w)

lemma fermiSize_nonneg (w : E) : 0 ≤ fermiSize M hF w :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma pairSize_nonneg (w : E) : 0 ≤ pairSize M hB hF w :=
  add_nonneg (fermiSize_nonneg M hF w) (Finset.sum_nonneg fun _ _ => fermiSize_nonneg M hF _)

include hB in
/-- Adding bosons to states that differ from mode to mode. -/
lemma norm_sum_cre_sq_le (s : Finset B) (x : B → E) :
    ‖∑ p ∈ s, M.bose.cre p (x p)‖ ^ 2 ≤ ∑ p ∈ s, ‖x p‖ ^ 2 +
      ∑ p ∈ s, ∑ q ∈ s, ‖M.bose.ann q (x p)‖ * ‖M.bose.ann p (x q)‖ := by
  have h1 : ⟪∑ p ∈ s, M.bose.cre p (x p), ∑ p ∈ s, M.bose.cre p (x p)⟫_ℂ =
      ∑ p ∈ s, ⟪x p, x p⟫_ℂ + ∑ p ∈ s, ∑ q ∈ s, ⟪M.bose.ann q (x p), M.bose.ann p (x q)⟫_ℂ := by
    rw [sum_inner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [inner_sum]
    have h2 : ∀ q, ⟪M.bose.cre p (x p), M.bose.cre q (x q)⟫_ℂ =
        (if p = q then ⟪x p, x q⟫_ℂ else 0) + ⟪M.bose.ann q (x p), M.bose.ann p (x q)⟫_ℂ :=
      fun q => by simpa using (bosonRules M.bose hB).inner_cre_cre p q (x p) (x q)
    simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hp]
  have h3 : ‖∑ p ∈ s, M.bose.cre p (x p)‖ ^ 2 =
      (⟪∑ p ∈ s, M.bose.cre p (x p), ∑ p ∈ s, M.bose.cre p (x p)⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h3, h1, Complex.add_re, Complex.re_sum, Complex.re_sum]
  refine add_le_add (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
    (Finset.sum_le_sum fun p _ => ?_)
  · rw [inner_self_eq_norm_sq_to_K]; norm_cast
  · rw [Complex.re_sum]
    exact Finset.sum_le_sum fun q _ => (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

lemma norm_pairs_sq_le (w : E) (χ : B × F → ℂ) (t : Finset (B × F)) :
    ‖∑ a ∈ t, χ a • pairKet M w a‖ ^ 2 ≤ (∑ a ∈ t, ‖χ a‖ ^ 2) * pairSize M hB hF w := by
  set s := t.image Prod.fst
  set r := t.image Prod.snd
  let χ' : B × F → ℂ := fun a => if a ∈ t then χ a else 0
  let x : B → E := fun p => ∑ k ∈ r, χ' (p, k) • M.fermi.cre k w
  let A : B → ℝ := fun p => ∑ k ∈ r, ‖χ' (p, k)‖ ^ 2
  have hA : ∀ p, 0 ≤ A p := fun p => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsub : t ⊆ s ×ˢ r := fun a ha => Finset.mem_product.2
    ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ ha⟩
  have e1 : ∑ a ∈ t, χ a • pairKet M w a = ∑ p ∈ s, M.bose.cre p (x p) := by
    have h1 : ∑ a ∈ t, χ a • pairKet M w a = ∑ a ∈ s ×ˢ r, χ' a • pairKet M w a := by
      rw [← Finset.sum_subset hsub fun a _ ha => by simp [χ', ha]]
      exact Finset.sum_congr rfl fun a ha => by simp [χ', ha]
    rw [h1, Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [x, map_sum, map_smul, pairKet]
  have e2 : ∑ a ∈ t, ‖χ a‖ ^ 2 = ∑ p ∈ s, A p := by
    have h1 : ∑ a ∈ t, ‖χ a‖ ^ 2 = ∑ a ∈ s ×ˢ r, ‖χ' a‖ ^ 2 := by
      rw [← Finset.sum_subset hsub fun a _ ha => by simp [χ', ha]]
      exact Finset.sum_congr rfl fun a ha => by simp [χ', ha]
    rw [h1, Finset.sum_product]
  have hη : |(-1 : ℝ)| ≤ 1 := by norm_num
  have b1 : ∀ p, ‖x p‖ ^ 2 ≤ A p * fermiSize M hF w := fun p =>
    (fermionRules M.fermi hF).norm_sum_sq_le hη (fun k => χ' (p, k)) w r
  have b2 : ∀ p q, ‖M.bose.ann q (x p)‖ ^ 2 ≤ A p * fermiSize M hF (M.bose.ann q w) := fun p q => by
    have e : M.bose.ann q (x p) = ∑ k ∈ r, χ' (p, k) • M.fermi.cre k (M.bose.ann q w) := by
      simp only [x, map_sum, map_smul, bose_ann_fermi_cre]
    rw [e]
    exact (fermionRules M.fermi hF).norm_sum_sq_le hη (fun k => χ' (p, k)) _ r
  let D : B → ℝ := fun q => fermiSize M hF (M.bose.ann q w)
  have hD : ∀ q, 0 ≤ D q := fun q => fermiSize_nonneg M hF _
  have b3 : ∑ p ∈ s, ∑ q ∈ s, ‖M.bose.ann q (x p)‖ * ‖M.bose.ann p (x q)‖ ≤
      (∑ p ∈ s, √(A p) * √(D p)) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
    have c1 : ‖M.bose.ann q (x p)‖ ≤ √(A p) * √(D q) := by
      rw [← Real.sqrt_mul (hA p)]; exact Real.le_sqrt_of_sq_le (b2 p q)
    have c2 : ‖M.bose.ann p (x q)‖ ≤ √(A q) * √(D p) := by
      rw [← Real.sqrt_mul (hA q)]; exact Real.le_sqrt_of_sq_le (b2 q p)
    calc _ ≤ (√(A p) * √(D q)) * (√(A q) * √(D p)) := by gcongr
      _ = _ := by ring
  have b4 : (∑ p ∈ s, √(A p) * √(D p)) ^ 2 ≤ (∑ p ∈ s, A p) * ∑ p ∈ s, D p := by
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
    simp only [Real.sq_sqrt (hA _), Real.sq_sqrt (hD _)]
  have b5 : ∑ p ∈ s, D p ≤ ∑ p ∈ (bosonRules M.bose hB).filled w, D p := by
    rw [← Finset.sum_inter_add_sum_sdiff s ((bosonRules M.bose hB).filled w),
      Finset.sum_eq_zero (s := s \ _), add_zero]
    · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => hD _
    · intro p hp
      have := (bosonRules M.bose hB).ann_eq_zero (Finset.mem_sdiff.1 hp).2
      simp [D, fermiSize, this]
  have hS : 0 ≤ ∑ p ∈ s, A p := Finset.sum_nonneg fun p _ => hA p
  rw [e1, e2, pairSize, mul_add, Finset.sum_mul]
  refine (norm_sum_cre_sq_le M hB s x).trans (add_le_add (Finset.sum_le_sum fun p _ => b1 p) ?_)
  exact b3.trans (b4.trans (mul_le_mul_of_nonneg_left b5 hS))

/-- Adding a pair with the wave function `χ` to the state `w`. -/
def createPair (χ : K) (w : E) : Completion E :=
  ∑' a, ⟪P.basis a, χ⟫_ℂ • ((pairKet M w a : E) : Completion E)

include hB hF in
/-- The sum over the modes of both particles converges. -/
lemma hasSum_createPair (χ : K) (w : E) :
    HasSum (fun a => ⟪P.basis a, χ⟫_ℂ • ((pairKet M w a : E) : Completion E))
      (createPair M P χ w) := by
  refine Summable.hasSum (summable_iff_vanishing_norm.2 fun ε hε => ?_)
  have hC := pairSize_nonneg M hB hF w
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1
    (P.basis.orthonormal.inner_products_summable χ) (ε ^ 2 / (pairSize M hB hF w + 1))
    (by positivity)
  refine ⟨s, fun t ht => ?_⟩
  have h1 := hs t ht
  have h0 : 0 ≤ ∑ a ∈ t, ‖⟪P.basis a, χ⟫_ℂ‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_of_nonneg h0, lt_div_iff₀ (by positivity)] at h1
  have h2 := norm_pairs_sq_le M hB hF w (fun a => ⟪P.basis a, χ⟫_ℂ) t
  have h3 : ∑ a ∈ t, ⟪P.basis a, χ⟫_ℂ • ((pairKet M w a : E) : Completion E) =
      ((∑ a ∈ t, ⟪P.basis a, χ⟫_ℂ • pairKet M w a : E) : Completion E) := by
    refine (Eq.trans (map_sum (Completion.toComplₗᵢ (𝕜 := ℂ) (E := E))
      (fun a => ⟪P.basis a, χ⟫_ℂ • pairKet M w a) t) (Finset.sum_congr rfl fun n _ => ?_)).symm
    exact Completion.coe_smul _ _
  rw [h3, Completion.norm_coe]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le (h2.trans_lt ?_)
  nlinarith

/-! ### The Hamiltonian -/

/-- **The Hamiltonian of the field**, on states that fill finitely many modes. `S p` and `T k` are
what the one-particle Hamiltonians make of the modes, and `V (p, k)` is what the force between the
two particles makes of a pair. Each term takes out the particles it acts on and puts back the
result. -/
def fieldHamiltonian (S : B → H₁) (T : F → H₂) (V : B × F → K) (w : E) : Completion E :=
  ∑ q ∈ (bosonRules M.bose hB).filled w, (bosonRules M.bose hB).create u (S q) (M.bose.ann q w) +
  ∑ l ∈ (fermionRules M.fermi hF).filled w,
    (fermionRules M.fermi hF).create v (T l) (M.fermi.ann l w) +
  ∑ a ∈ (bosonRules M.bose hB).filled w ×ˢ (fermionRules M.fermi hF).filled w,
    createPair M P (V a) (M.fermi.ann a.2 (M.bose.ann a.1 w))

/-- What the Hamiltonian of two particles makes of a pair of modes. -/
def twoParticle (S : B → H₁) (T : F → H₂) (V : B × F → K) (a : B × F) : K :=
  P.tensor (S a.1) (v a.2) + P.tensor (u a.1) (T a.2) + V a

lemma pairKet_eq (a : B × F) (w : E) :
    pairKet M w a = M.fermi.cre a.2 (M.bose.cre a.1 w) := by
  simpa [pairKet] using congrArg (fun T : Module.End ℂ E => T w) (M.cre_cre a.1 a.2)

lemma inner_pairKet_right (w z : E) (a : B × F) :
    ⟪w, pairKet M z a⟫_ℂ = ⟪M.fermi.ann a.2 (M.bose.ann a.1 w), z⟫_ℂ := by
  rw [pairKet, ← inner_conj_symm, M.bose.inner_cre, M.fermi.inner_cre, inner_conj_symm]

/-- A state has no overlap with a pair of modes that it doesn't fill. -/
lemma inner_pairKet_eq_zero {w z : E} {a : B × F}
    (ha : a ∉ (bosonRules M.bose hB).filled w ×ˢ (fermionRules M.fermi hF).filled w) :
    ⟪w, pairKet M z a⟫_ℂ = 0 := by
  rw [Finset.mem_product, not_and_or] at ha
  rcases ha with h | h
  · rw [inner_pairKet_right, (bosonRules M.bose hB).ann_eq_zero h, map_zero, inner_zero_left]
  · rw [pairKet_eq, ← inner_conj_symm, M.fermi.inner_cre,
      (fermionRules M.fermi hF).ann_eq_zero h, inner_zero_right, map_zero]

lemma create_zero {η : ℝ} {ann cre : B → Module.End ℂ E} (R : ModeRules η ann cre) (f : H₁) :
    R.create u f 0 = 0 := by
  simp [ModeRules.create]

lemma ann_filled_bose (h : IsVacuum M Ω) (f : H₁) (b : B × F) :
    (bosonRules M.bose hB).annihilate u f (pairKet M Ω b) =
      ⟪f, u b.1⟫_ℂ • M.fermi.cre b.2 Ω := by
  rw [ModeRules.annihilate, Finset.sum_eq_single b.1]
  · rw [pairKet, bose_ann_pair h, ite_eq_left rfl]
  · intro q _ hq
    rw [pairKet, bose_ann_pair h, ite_eq_right hq, smul_zero]
  · intro hb
    rw [(bosonRules M.bose hB).ann_eq_zero hb, smul_zero]

lemma ann_filled_fermi (h : IsVacuum M Ω) (g : H₂) (b : B × F) :
    (fermionRules M.fermi hF).annihilate v g (pairKet M Ω b) =
      ⟪g, v b.2⟫_ℂ • M.bose.cre b.1 Ω := by
  rw [ModeRules.annihilate, Finset.sum_eq_single b.2]
  · rw [pairKet, fermi_ann_pair h, ite_eq_left rfl]
  · intro q _ hq
    rw [pairKet, fermi_ann_pair h, ite_eq_right hq, smul_zero]
  · intro hb
    rw [(fermionRules M.fermi hF).ann_eq_zero hb, smul_zero]

include hB hF in
lemma inner_createPair (h : IsVacuum M Ω) (χ : K) (z : E) (b : B × F) :
    ⟪createPair M P χ z, ((pairKet M Ω b : E) : Completion E)⟫_ℂ =
      ⟪z, Ω⟫_ℂ * ⟪χ, P.basis b⟫_ℂ := by
  have h1 : HasSum (fun a => ⟪⟪P.basis a, χ⟫_ℂ • ((pairKet M z a : E) : Completion E),
      ((pairKet M Ω b : E) : Completion E)⟫_ℂ)
      ⟪createPair M P χ z, ((pairKet M Ω b : E) : Completion E)⟫_ℂ :=
    (hasSum_createPair M P hB hF χ z).mapL
      ((innerSL ℂ).flip ((pairKet M Ω b : E) : Completion E))
  refine h1.unique ?_
  have h2 : ∀ a, ⟪⟪P.basis a, χ⟫_ℂ • ((pairKet M z a : E) : Completion E),
      ((pairKet M Ω b : E) : Completion E)⟫_ℂ =
      if a = b then ⟪z, Ω⟫_ℂ * ⟪χ, P.basis b⟫_ℂ else 0 := fun a => by
    rw [inner_smul_left, inner_conj_symm, Completion.inner_coe, pairKet, M.bose.inner_cre,
      M.fermi.inner_cre, pairKet, ann_ann_pair h]
    by_cases hab : a = b
    · subst hab; simp [mul_comm]
    · simp [hab]
  simp only [h2]
  exact hasSum_ite_eq b _

omit [DecidableEq B] [DecidableEq F] in
lemma inner_tensor_basis (f : H₁) (g : H₂) (b : B × F) :
    ⟪P.tensor f g, P.basis b⟫_ℂ = ⟪f, u b.1⟫_ℂ * ⟪g, v b.2⟫_ℂ := by
  rw [← inner_conj_symm, P.inner_tensor, map_mul, inner_conj_symm, inner_conj_symm]

/-- The Hamiltonian between any state in its domain and a pair of modes. -/
lemma inner_fieldHamiltonian_pairKet (h : IsVacuum M Ω) (S : B → H₁) (T : F → H₂) (V : B × F → K)
    (w : E) (b : B × F) :
    ⟪fieldHamiltonian M P hB hF S T V w, ((pairKet M Ω b : E) : Completion E)⟫_ℂ =
      ∑ a ∈ (bosonRules M.bose hB).filled w ×ˢ (fermionRules M.fermi hF).filled w,
        ⟪w, pairKet M Ω a⟫_ℂ * ⟪twoParticle P S T V a, P.basis b⟫_ℂ := by
  have t1 : ∑ q ∈ (bosonRules M.bose hB).filled w,
      ⟪(bosonRules M.bose hB).create u (S q) (M.bose.ann q w),
        ((pairKet M Ω b : E) : Completion E)⟫_ℂ =
      ∑ a ∈ (bosonRules M.bose hB).filled w ×ˢ (fermionRules M.fermi hF).filled w,
        ⟪w, pairKet M Ω a⟫_ℂ * ⟪P.tensor (S a.1) (v a.2), P.basis b⟫_ℂ := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [ModeRules.inner_create _ _ (by norm_num), ann_filled_bose M hB h, inner_smul_right,
      Finset.sum_eq_single b.2]
    · rw [inner_tensor_basis, orthonormal_iff_ite.1 v.orthonormal, ite_eq_left rfl, mul_one,
        pairKet, ← inner_conj_symm w, M.bose.inner_cre, inner_conj_symm, mul_comm]
    · intro l _ hl
      rw [inner_tensor_basis, orthonormal_iff_ite.1 v.orthonormal, ite_eq_right hl, mul_zero,
        mul_zero]
    · intro hl
      rw [inner_pairKet_eq_zero M hB hF (a := (q, b.2))
        (fun h' => hl (Finset.mem_product.1 h').2), zero_mul]
  have t2 : ∑ l ∈ (fermionRules M.fermi hF).filled w,
      ⟪(fermionRules M.fermi hF).create v (T l) (M.fermi.ann l w),
        ((pairKet M Ω b : E) : Completion E)⟫_ℂ =
      ∑ a ∈ (bosonRules M.bose hB).filled w ×ˢ (fermionRules M.fermi hF).filled w,
        ⟪w, pairKet M Ω a⟫_ℂ * ⟪P.tensor (u a.1) (T a.2), P.basis b⟫_ℂ := by
    rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [ModeRules.inner_create _ _ (by norm_num), ann_filled_fermi M hF h, inner_smul_right,
      Finset.sum_eq_single b.1]
    · rw [inner_tensor_basis, orthonormal_iff_ite.1 u.orthonormal, ite_eq_left rfl, one_mul,
        pairKet_eq, ← inner_conj_symm w, M.fermi.inner_cre, inner_conj_symm, mul_comm]
    · intro q _ hq
      rw [inner_tensor_basis, orthonormal_iff_ite.1 u.orthonormal, ite_eq_right hq, zero_mul,
        mul_zero]
    · intro hq
      rw [inner_pairKet_eq_zero M hB hF (a := (b.1, l))
        (fun h' => hq (Finset.mem_product.1 h').1), zero_mul]
  rw [fieldHamiltonian, inner_add_left, inner_add_left, sum_inner, sum_inner, sum_inner, t1, t2,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_createPair M P hB hF h, ← inner_pairKet_right, twoParticle, inner_add_left,
    inner_add_left]
  ring

/-- **The field Hamiltonian acts on a pair as the two-particle Hamiltonian acts on its wave
function**, between any state in its domain and any pair state. -/
theorem inner_fieldHamiltonian_pairMap (h : IsVacuum M Ω) (S : B → H₁) (T : F → H₂)
    (V : B × F → K) (w : E) (φ : K) :
    ⟪fieldHamiltonian M P hB hF S T V w, pairMap M P h φ⟫_ℂ =
      ∑ a ∈ (bosonRules M.bose hB).filled w ×ˢ (fermionRules M.fermi hF).filled w,
        ⟪w, pairKet M Ω a⟫_ℂ * ⟪twoParticle P S T V a, φ⟫_ℂ := by
  have h1 : HasSum (fun b => ⟪fieldHamiltonian M P hB hF S T V w,
      ⟪P.basis b, φ⟫_ℂ • ((pairKet M Ω b : E) : Completion E)⟫_ℂ)
      ⟪fieldHamiltonian M P hB hF S T V w, pairMap M P h φ⟫_ℂ :=
    (hasSum_pairMap M P h φ).mapL (innerSL ℂ (fieldHamiltonian M P hB hF S T V w))
  refine h1.unique ?_
  have h2 : ∀ b, ⟪fieldHamiltonian M P hB hF S T V w,
      ⟪P.basis b, φ⟫_ℂ • ((pairKet M Ω b : E) : Completion E)⟫_ℂ =
      ∑ a ∈ (bosonRules M.bose hB).filled w ×ˢ (fermionRules M.fermi hF).filled w,
        ⟪w, pairKet M Ω a⟫_ℂ * (⟪twoParticle P S T V a, P.basis b⟫_ℂ * ⟪P.basis b, φ⟫_ℂ) :=
    fun b => by
      rw [inner_smul_right, inner_fieldHamiltonian_pairKet M P hB hF h, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
  simp only [h2]
  exact hasSum_sum fun a _ => (P.basis.hasSum_inner_mul_inner _ φ).mul_left _

/-- The overlap of any state with a pair state. -/
lemma inner_coe_pairMap (h : IsVacuum M Ω) (w : E) (φ : K) :
    ⟪(w : Completion E), pairMap M P h φ⟫_ℂ =
      ∑ a ∈ (bosonRules M.bose hB).filled w ×ˢ (fermionRules M.fermi hF).filled w,
        ⟪w, pairKet M Ω a⟫_ℂ * ⟪P.basis a, φ⟫_ℂ := by
  have h1 : HasSum (fun b => ⟪(w : Completion E),
      ⟪P.basis b, φ⟫_ℂ • ((pairKet M Ω b : E) : Completion E)⟫_ℂ)
      ⟪(w : Completion E), pairMap M P h φ⟫_ℂ :=
    (hasSum_pairMap M P h φ).mapL (innerSL ℂ (w : Completion E))
  refine h1.unique ?_
  have h2 : ∀ b, ⟪(w : Completion E), ⟪P.basis b, φ⟫_ℂ • ((pairKet M Ω b : E) : Completion E)⟫_ℂ =
      ⟪w, pairKet M Ω b⟫_ℂ * ⟪P.basis b, φ⟫_ℂ := fun b => by
    rw [inner_smul_right, Completion.inner_coe, mul_comm]
  simp only [h2]
  exact hasSum_sum_of_ne_finset_zero fun b hb => by
    rw [inner_pairKet_eq_zero M hB hF hb, zero_mul]

/-- **On a pair of modes** the field Hamiltonian gives the state whose wave function is the one that
the two-particle Hamiltonian gives. -/
theorem fieldHamiltonian_pairKet (h : IsVacuum M Ω) (S : B → H₁) (T : F → H₂) (V : B × F → K)
    (b : B × F) :
    fieldHamiltonian M P hB hF S T V (pairKet M Ω b) =
      pairMap M P h (twoParticle P S T V b) := by
  have f1 : ∑ q ∈ (bosonRules M.bose hB).filled (pairKet M Ω b),
      (bosonRules M.bose hB).create u (S q) (M.bose.ann q (pairKet M Ω b)) =
      pairMap M P h (P.tensor (S b.1) (v b.2)) := by
    rw [Finset.sum_eq_single b.1]
    · rw [pairKet, bose_ann_pair h, ite_eq_left rfl, create_bose M P hB h]
    · intro q _ hq
      rw [pairKet, bose_ann_pair h, ite_eq_right hq, create_zero]
    · intro hb
      rw [(bosonRules M.bose hB).ann_eq_zero hb, create_zero]
  have f2 : ∑ l ∈ (fermionRules M.fermi hF).filled (pairKet M Ω b),
      (fermionRules M.fermi hF).create v (T l) (M.fermi.ann l (pairKet M Ω b)) =
      pairMap M P h (P.tensor (u b.1) (T b.2)) := by
    rw [Finset.sum_eq_single b.2]
    · rw [pairKet, fermi_ann_pair h, ite_eq_left rfl, create_fermi M P hF h]
    · intro q _ hq
      rw [pairKet, fermi_ann_pair h, ite_eq_right hq, create_zero]
    · intro hb
      rw [(fermionRules M.fermi hF).ann_eq_zero hb, create_zero]
  have hz : ∀ χ : K, createPair M P χ 0 = 0 := fun χ => by simp [createPair, pairKet]
  have f3 : ∑ a ∈ (bosonRules M.bose hB).filled (pairKet M Ω b) ×ˢ
      (fermionRules M.fermi hF).filled (pairKet M Ω b),
      createPair M P (V a) (M.fermi.ann a.2 (M.bose.ann a.1 (pairKet M Ω b))) =
      pairMap M P h (V b) := by
    rw [Finset.sum_eq_single b]
    · rw [pairKet, ann_ann_pair h, ite_eq_left rfl]
      exact (hasSum_createPair M P hB hF (V b) Ω).unique (hasSum_pairMap M P h (V b))
    · intro a _ ha
      rw [pairKet, ann_ann_pair h, ite_eq_right ha, hz]
    · intro hb
      rw [Finset.mem_product, not_and_or] at hb
      rcases hb with hb | hb
      · rw [(bosonRules M.bose hB).ann_eq_zero hb, map_zero, hz]
      · have e : M.fermi.ann b.2 (pairKet M Ω b) = 0 :=
          (fermionRules M.fermi hF).ann_eq_zero hb
        rw [pairKet, fermi_ann_pair h, ite_eq_left rfl] at e
        have e' : pairKet M Ω b = 0 := by rw [pairKet_eq, e, map_zero]
        rw [e', map_zero, map_zero, hz]
  rw [fieldHamiltonian, f1, f2, f3, twoParticle, map_add, map_add]

/-! ### Motion and scattering -/

/-- **The pair moves as in two-body quantum mechanics.** The state of the field solves the
Schrödinger equation of the field exactly if the wave function solves that of two particles. Both
equations are tested against the states in the domain of the Hamiltonian. -/
theorem schrodinger_iff (h : IsVacuum M Ω) (S : B → H₁) (T : F → H₂) (V : B × F → K) (ħ : ℝ)
    (φ : ℝ → K) (t : ℝ) :
    (∀ w : E, HasDerivAt (fun s => ⟪(w : Completion E), pairMap M P h (φ s)⟫_ℂ)
      (-(Complex.I / ħ) * ⟪fieldHamiltonian M P hB hF S T V w, pairMap M P h (φ t)⟫_ℂ) t) ↔
    ∀ a, HasDerivAt (fun s => ⟪P.basis a, φ s⟫_ℂ)
      (-(Complex.I / ħ) * ⟪twoParticle P S T V a, φ t⟫_ℂ) t := by
  constructor
  · intro H a
    have h1 := H (pairKet M Ω a)
    rw [fieldHamiltonian_pairKet M P hB hF h, LinearIsometry.inner_map_map] at h1
    simpa only [← pairMap_basis M P h, LinearIsometry.inner_map_map] using h1
  · intro H w
    simp only [inner_coe_pairMap M P hB hF h, inner_fieldHamiltonian_pairMap M P hB hF h]
    have h1 := HasDerivAt.fun_sum (u := (bosonRules M.bose hB).filled w ×ˢ
      (fermionRules M.fermi hF).filled w) fun a _ => (H a).const_mul ⟪w, pairKet M Ω a⟫_ℂ
    refine h1.congr_deriv ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring

/-- **The same scattering.** The state of the field approaches that of a pair `χ`, along any limit
such as late times, exactly if the wave function does. -/
theorem tendsto_pairMap_iff (h : IsVacuum M Ω) {ι : Type*} {l : Filter ι} {φ : ι → K} {χ : K} :
    Tendsto (fun t => pairMap M P h (φ t)) l (𝓝 (pairMap M P h χ)) ↔ Tendsto φ l (𝓝 χ) :=
  (pairMap M P h).isometry.isEmbedding.tendsto_nhds_iff.symm

/-- The state of the field comes ever closer to one that moves without a force exactly if the wave
function does. -/
theorem asymptotic_iff (h : IsVacuum M Ω) {l : Filter ℝ} {φ φ₀ : ℝ → K} :
    Tendsto (fun t => ‖pairMap M P h (φ t) - pairMap M P h (φ₀ t)‖) l (𝓝 0) ↔
      Tendsto (fun t => ‖φ t - φ₀ t‖) l (𝓝 0) := by
  simp only [← map_sub, LinearIsometry.norm_map]

/-- **The same amplitudes.** An element of the scattering matrix is the overlap of the states that
two pairs come from or go to, and the field gives the same number. -/
theorem amplitude_eq (h : IsVacuum M Ω) (φ χ : K) :
    ⟪pairMap M P h φ, pairMap M P h χ⟫_ℂ = ⟪φ, χ⟫_ℂ := LinearIsometry.inner_map_map _ _ _

end

end PhyslibQuantumMechanics.QuantumFields
