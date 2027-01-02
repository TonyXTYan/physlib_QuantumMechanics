/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.LadderExistence

/-!
# Existence and uniqueness for an atom on two infinite momentum ladders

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
-/

namespace PhyslibQuantumMechanics.Bragg.LadderAtom

open Complex Set PhyslibQuantumMechanics.Rabi

noncomputable section

/-! ## Interleaving the two ladders -/

private lemma rung_injective (k : ℤ) : Function.Injective (fun n : ℤ => 2 * n + k) := by
  intro n m h
  dsimp at h
  omega

private def selected (k : ℤ) (x : Ladder) : Ladder :=
  ⟨fun n => x (2 * n + k), memℓp_gen (by
    simpa [Function.comp_def] using (summable_norm_sq x).comp_injective (rung_injective k))⟩

private lemma selected_le (k : ℤ) (x : Ladder) : ‖selected k x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  refine hasSum_le_inj (fun n : ℤ => 2 * n + k) (rung_injective k)
    (f := fun n => ‖selected k x n‖ ^ 2) (g := fun n => ‖x n‖ ^ 2)
    (fun _ _ => sq_nonneg _) (fun _ => le_rfl) (hasSum_norm_sq (selected k x)) (hasSum_norm_sq x)

/-- Reading every other site is a contraction on square-summable amplitudes. -/
private def readRungs (k : ℤ) : Ladder →L[ℂ] Ladder :=
  LinearMap.mkContinuous
    { toFun := selected k
      map_add' := fun _ _ => by ext1; rfl
      map_smul' := fun _ _ => by ext1; rfl } 1 (selected_le k)

private lemma read_adjoint (j k : ℤ) (hj : j = 0 ∨ j = -1) (hk : k = 0 ∨ k = -1)
    (x : Ladder) :
    readRungs j (ContinuousLinearMap.adjoint (readRungs k) x) = if j = k then x else 0 := by
  ext n
  have h : readRungs k (lp.single 2 (2 * n + j) 1) =
      if j = k then (lp.single 2 n 1 : Ladder) else 0 := by
    ext m
    change (lp.single 2 (2 * n + j) 1 : Ladder) (2 * m + k) = _
    split_ifs with he
    · rw [single_apply', single_apply']
      split_ifs <;> first | rfl | omega
    · rw [single_apply', ite_eq_right (show 2 * m + k ≠ 2 * n + j by omega)]
      rfl
  have e := ContinuousLinearMap.adjoint_inner_right (readRungs k)
    (lp.single 2 (2 * n + j) 1) x
  rw [lp.inner_single_left, h] at e
  change (ContinuousLinearMap.adjoint (readRungs k) x) (2 * n + j) = _
  split_ifs at e ⊢ <;> simpa [lp.inner_single_left, RCLike.inner_apply] using e

private def interleave (x y : Ladder) : Ladder :=
  ContinuousLinearMap.adjoint (readRungs 0) x + ContinuousLinearMap.adjoint (readRungs (-1)) y

private lemma read_ground (x y : Ladder) : readRungs 0 (interleave x y) = x := by
  rw [interleave, map_add, read_adjoint 0 0 (by decide) (by decide),
    read_adjoint 0 (-1) (by decide) (by decide)]
  simp

private lemma read_excited (x y : Ladder) : readRungs (-1) (interleave x y) = y := by
  rw [interleave, map_add, read_adjoint (-1) 0 (by decide) (by decide),
    read_adjoint (-1) (-1) (by decide) (by decide)]
  simp

private def frequencies (ω κ : ℤ → ℝ) (D : ℝ) (n : ℤ) :=
  if n % 2 = 0 then ω (n / 2) else κ ((n + 1) / 2) - D

private lemma frequencies_ground (ω κ : ℤ → ℝ) (D : ℝ) (n : ℤ) :
    frequencies ω κ D (2 * n + 0) = ω n := by
  rw [frequencies, ite_eq_left (by omega), show (2 * n + 0) / 2 = n by omega]

private lemma frequencies_excited (ω κ : ℤ → ℝ) (D : ℝ) (n : ℤ) :
    frequencies ω κ D (2 * n + (-1)) = κ n - D := by
  rw [frequencies, ite_eq_right (by omega), show (2 * n + (-1) + 1) / 2 = n by omega]

private def coupling (W : Ladder →L[ℂ] Ladder) (Γ : ℝ) : Ladder →L[ℂ] Ladder :=
  (ContinuousLinearMap.adjoint (readRungs 0)).comp
    ((-I) • (ContinuousLinearMap.adjoint W).comp (readRungs (-1))) +
  (ContinuousLinearMap.adjoint (readRungs (-1))).comp
    ((-I) • W.comp (readRungs 0) - ((Γ : ℂ) / 2) • readRungs (-1))

private lemma coupling_apply (W : Ladder →L[ℂ] Ladder) (Γ : ℝ) (x : Ladder) :
    coupling W Γ x = interleave ((-I) • ContinuousLinearMap.adjoint W (readRungs (-1) x))
      ((-I) • W (readRungs 0 x) - ((Γ : ℂ) / 2) • readRungs (-1) x) := rfl

/-! ## Strong solutions -/

/-- Both initial amplitudes may be arbitrary square-summable sequences provided
multiplication by their respective real diagonal frequencies gives square-summable
sequences `dx` and `dy`. A single solution works on every forward interval. -/
theorem exists_of_domain (ω κ : ℤ → ℝ) (D Γ Ω₁ Ω₂ φ₁ φ₂ : ℝ) (hΓ : 0 ≤ Γ)
    (x y dx dy : Ladder) (hx : ∀ n, dx n = ω n * x n)
    (hy : ∀ n, dy n = (κ n - D : ℝ) * y n) :
    ∃ g g' e e' : ℝ → Ladder, g 0 = x ∧ e 0 = y ∧
      ∀ T, LadderAtom ω κ D Γ Ω₁ Ω₂ φ₁ φ₂ T g g' e e' := by
  let W := lightStep Ω₁ Ω₂ φ₁ φ₂
  have hd : ∀ n, interleave dx dy n = frequencies ω κ D n * interleave x y n := by
    intro n
    obtain ⟨m, hm | hm⟩ : ∃ m : ℤ, n = 2 * m + 0 ∨ n = 2 * m + (-1) :=
      ⟨(n + 1) / 2, by omega⟩
    · subst n
      rw [frequencies_ground]
      change readRungs 0 (interleave dx dy) m = _ * readRungs 0 (interleave x y) m
      rw [read_ground, read_ground, hx]
    · subst n
      rw [frequencies_excited]
      change readRungs (-1) (interleave dx dy) m = _ * readRungs (-1) (interleave x y) m
      rw [read_excited, read_excited, hy]
  obtain ⟨ψ, v, h0, h⟩ := exists_diagonal_evolution (frequencies ω κ D)
    (coupling W Γ) (interleave x y) (interleave dx dy) hd
  have deriv (k : ℤ) (t : ℝ) : HasDerivAt (fun s => readRungs k (ψ s)) (readRungs k (v t)) t :=
    ((readRungs k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (h t).1
  refine ⟨fun t => readRungs 0 (ψ t), fun t => readRungs 0 (v t),
    fun t => readRungs (-1) (ψ t), fun t => readRungs (-1) (v t),
    by simp only [h0, read_ground], by simp only [h0, read_excited], fun T =>
      ⟨fun t _ => deriv 0 t, fun t _ => deriv (-1) t, ?_, ?_, hΓ⟩⟩
  · intro t _ n
    have hg := (h t).2 (2 * n + 0)
    change readRungs 0 (v t) n = -I * frequencies ω κ D (2 * n + 0) * readRungs 0 (ψ t) n +
      readRungs 0 (coupling W Γ (ψ t)) n at hg
    rw [frequencies_ground, coupling_apply, read_ground] at hg
    unfold W at hg
    rw [hg, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, adjoint_lightStep_apply]
    ring_nf
    simp [I_sq]
  · intro t _ n
    have he := (h t).2 (2 * n + (-1))
    change readRungs (-1) (v t) n =
      -I * frequencies ω κ D (2 * n + (-1)) * readRungs (-1) (ψ t) n +
      readRungs (-1) (coupling W Γ (ψ t)) n at he
    rw [frequencies_excited, coupling_apply, read_excited] at he
    unfold W at he
    rw [he, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, lightStep_apply, Complex.ofReal_sub]
    ring_nf
    simp [I_sq]
    ring

/-- Every superposition of the two resonant ground momenta with no excited
amplitude gives a strong solution on every forward interval. -/
theorem exists_solution (ω κ : ℤ → ℝ) (D Γ Ω₁ Ω₂ φ₁ φ₂ : ℝ) (hΓ : 0 ≤ Γ) (a : State) :
    ∃ g g' e e' : ℝ → Ladder, g 0 = embed a ∧ e 0 = 0 ∧
      ∀ T, LadderAtom ω κ D Γ Ω₁ Ω₂ φ₁ φ₂ T g g' e e' := by
  let dx := embed (fun i : Fin 2 => (ω i.val : ℂ) * a i)
  refine exists_of_domain ω κ D Γ Ω₁ Ω₂ φ₁ φ₂ hΓ (embed a) 0 dx 0 ?_ (by simp)
  intro n
  by_cases h0 : n = 0
  · simp [dx, h0]
  by_cases h1 : n = 1
  · simp [dx, h1]
  simp [dx, embed_apply, h0, h1]

/-! ## The forward evolution is a contraction -/

variable {ω κ : ℤ → ℝ} {D Γ Ω₁ Ω₂ φ₁ φ₂ T : ℝ}
  {g g' e e' f f' b b' : ℝ → Ladder}

/-- With identical beams and loss rate, the full distance between two states
cannot increase during the pulse. -/
theorem norm_sub_le (h : LadderAtom ω κ D Γ Ω₁ Ω₂ φ₁ φ₂ T g g' e e')
    (k : LadderAtom ω κ D Γ Ω₁ Ω₂ φ₁ φ₂ T f f' b b') {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖(WithLp.toLp 2 (g t - f t, e t - b t) : WholeAtom)‖ ≤
      ‖(WithLp.toLp 2 (g 0 - f 0, e 0 - b 0) : WholeAtom)‖ := by
  have hΓ := h.decay
  have key := norm_le_of_re_inner_le_on (E := WholeAtom)
    (e := fun s => WithLp.toLp 2 (g s - f s, e s - b s))
    (e' := fun s => WithLp.toLp 2 (g' s - f' s, e' s - b' s))
    (ε := 0) (T := T) le_rfl (fun s hs =>
      hasDerivAt_whole ((h.ground s hs).sub (k.ground s hs))
        ((h.excited s hs).sub (k.excited s hs))) (fun s hs => ?_) ht
  · simpa only [zero_mul, add_zero] using key
  · refine re_whole_le (ω := ω) (c := fun n => κ n - D - Γ / 2 * I)
      (fun n => by simp; positivity) (lightStep Ω₁ Ω₂ φ₁ φ₂)
      (r := 0) (s := 0) (fun n => ?_) (fun n => ?_) ?_
    · rw [adjoint_lightStep_apply]
      simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_zero, Pi.zero_apply, add_zero]
      linear_combination h.ground_eq s hs n - k.ground_eq s hs n
    · rw [lightStep_apply]
      simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_zero, Pi.zero_apply, add_zero]
      linear_combination h.excited_eq s hs n - k.excited_eq s hs n
    · simp

/-- Equal initial states give equal ground and excited amplitudes throughout the pulse. -/
theorem unique (h : LadderAtom ω κ D Γ Ω₁ Ω₂ φ₁ φ₂ T g g' e e')
    (k : LadderAtom ω κ D Γ Ω₁ Ω₂ φ₁ φ₂ T f f' b b') (hg : g 0 = f 0) (he : e 0 = b 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) : g t = f t ∧ e t = b t := by
  have hk := h.norm_sub_le k ht
  rw [hg, he, sub_self, sub_self] at hk
  have hz := norm_le_zero_iff.mp (hk.trans ((norm_whole_le 0 0).trans (by simp)))
  exact ⟨sub_eq_zero.mp (congrArg (fun x : WholeAtom => x.ofLp.1) hz),
    sub_eq_zero.mp (congrArg (fun x : WholeAtom => x.ofLp.2) hz)⟩

end

end PhyslibQuantumMechanics.Bragg.LadderAtom
