/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Commutators and shared eigenstates

## Overview

What a commutator says about states in which two quantities are both sharp, and the commutators of
functions of `x` with `p = -iħ d/dx` and `T = -(ħ²/2m) d²/dx²`, acting on smooth waves.

## Key results

* `no_common_eigenvector` : if `[A, B] = c` with `c ≠ 0`, no state is an eigenvector of both.
* `commute_of_common_basis` : if a set of common eigenvectors spans the space, then `AB = BA`.
* `no_finite_canonical_pair` : no finite matrices satisfy `[X, P] = iħ`.
* `comm_function_momentum`, `comm_potential_kinetic` : `[F(x), p] f = iħ F' f` and
  `[V, T] f = (ħ²/2m)(V'' f + 2V' f')`.
* `comm_momentum_potential` : for a constant force, `V = -F₀x`, `[p, V] f = iħ F₀ f`.
* `norm_mul_norm_ge` : if `⟨a, b⟩ - ⟨b, a⟩ = ic`, then `|c|/2 ≤ ‖a‖‖b‖`.
* `mirror_momentum` : the mirror and the momentum do not commute, yet both have the constant wave as
  an eigenvector.
* `planeWave_end_term` : for a plane wave on `[0, D]` the end term of `p` accounts for the whole of
  `⟨[x, p]⟩ = iħ`.
* `exchange_pair` : `(ψ₁₂ ± ψ₂₁)/√2` are the eigenstates of the exchange of two coordinates.
* `example_matrices` : two commuting 3×3 matrices and their shared basis.
-/

namespace PhyslibQuantumMechanics.Commutators

open Complex
open scoped ComplexConjugate

/-! ## A. General statements -/

section General

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- **Two quantities that cannot both be sharp.** If `(AB - BA) v = c v` with `c ≠ 0`, then a common
eigenvector of `A` and `B` must be zero. So no state has sharp `x` and `p`. -/
theorem no_common_eigenvector {A B : E →ₗ[ℂ] E} {c a b : ℂ} (hc : c ≠ 0) {v : E}
    (h : A (B v) - B (A v) = c • v) (hA : A v = a • v) (hB : B v = b • v) : v = 0 := by
  rw [hB, hA, map_smul, map_smul, hA, hB, smul_smul, smul_smul, mul_comm b a, sub_self] at h
  exact (smul_eq_zero.mp h.symm).resolve_left hc

/-- **A full set of common eigenvectors forces the commutator to vanish.** -/
theorem commute_of_common_basis {ι : Type*} {A B : E →ₗ[ℂ] E} {e : ι → E}
    (he : Submodule.span ℂ (Set.range e) = ⊤) {a b : ι → ℂ} (hA : ∀ i, A (e i) = a i • e i)
    (hB : ∀ i, B (e i) = b i • e i) : A ∘ₗ B = B ∘ₗ A := by
  refine LinearMap.ext_on_range he fun i => ?_
  simp only [LinearMap.comp_apply, hA, hB, map_smul, smul_smul, mul_comm]

/-- **No finite matrices satisfy `[X, P] = iħ`**, because a commutator has trace zero. -/
theorem no_finite_canonical_pair {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {ħ : ℝ}
    (hħ : ħ ≠ 0) (X P : Matrix n n ℂ) : X * P - P * X ≠ (I * ħ) • (1 : Matrix n n ℂ) := by
  intro h
  have h1 := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, Matrix.trace_smul, Matrix.trace_one,
    smul_eq_mul] at h1
  have h2 : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h3 : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  exact mul_ne_zero (mul_ne_zero I_ne_zero h3) h2 h1.symm

end General

/-- **Lower bound from a commutator.** With `a = (A - ⟨A⟩)ψ` and `b = (B - ⟨B⟩)ψ` for symmetric
`A`, `B`, `⟨a, b⟩ - ⟨b, a⟩` is the average of `[A, B]`. If it is `ic` then `|c|/2 ≤ ΔA ΔB`. For a
constant force `F₀`, `[p, H] = iħF₀` gives `Δp ΔE ≥ ħ|F₀|/2`. -/
theorem norm_mul_norm_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {a b : E}
    {c : ℝ} (h : inner ℂ a b - inner ℂ b a = I * c) : |c| / 2 ≤ ‖a‖ * ‖b‖ := by
  have h1 : ‖(inner ℂ a b : ℂ) - inner ℂ b a‖ = |c| := by
    rw [h, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 := norm_sub_le (inner ℂ a b : ℂ) (inner ℂ b a)
  have h3 := norm_inner_le_norm (𝕜 := ℂ) a b
  have h4 := norm_inner_le_norm (𝕜 := ℂ) b a
  rw [h1] at h2
  nlinarith

/-! ## B. Functions of `x` with `p` and `T` -/

/-- `p f = -iħ f'`. -/
noncomputable def momentum (ħ : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ := -(I * ħ) * deriv f x

/-- `T f = -(ħ²/2m) f''`. -/
noncomputable def kinetic (ħ m : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * deriv (deriv f) x

variable {ħ m : ℝ} {f f' f'' : ℝ → ℂ} {V V' V'' : ℝ → ℝ}

/-- `[F(x), p] f = iħ F' f`. -/
theorem comm_function_momentum (dV : ∀ x, HasDerivAt V (V' x) x)
    (df : ∀ x, HasDerivAt f (f' x) x) (x : ℝ) :
    V x * momentum ħ f x - momentum ħ (fun y => V y * f y) x = I * ħ * (V' x * f x) := by
  have h : HasDerivAt (fun y => (V y : ℂ) * f y) ((V' x : ℂ) * f x + V x * f' x) x :=
    (dV x).ofReal_comp.mul (df x)
  rw [momentum, momentum, h.deriv, (df x).deriv]; ring

/-- `[V, T] f = (ħ²/2m)(V'' f + 2V' f')`. -/
theorem comm_potential_kinetic (dV : ∀ x, HasDerivAt V (V' x) x)
    (dV' : ∀ x, HasDerivAt V' (V'' x) x) (df : ∀ x, HasDerivAt f (f' x) x)
    (df' : ∀ x, HasDerivAt f' (f'' x) x) (x : ℝ) :
    V x * kinetic ħ m f x - kinetic ħ m (fun y => V y * f y) x =
      ((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * (V'' x * f x + 2 * V' x * f' x) := by
  have h : ∀ x, HasDerivAt (fun y => (V y : ℂ) * f y) ((V' x : ℂ) * f x + V x * f' x) x :=
    fun x => (dV x).ofReal_comp.mul (df x)
  have h2 : HasDerivAt (fun y => (V' y : ℂ) * f y + V y * f' y)
      (((V'' x : ℂ) * f x + V' x * f' x) + ((V' x : ℂ) * f' x + V x * f'' x)) x :=
    ((dV' x).ofReal_comp.mul (df x)).add ((dV x).ofReal_comp.mul (df' x))
  have e1 : deriv f = f' := funext fun x => (df x).deriv
  have e2 : deriv (fun y => (V y : ℂ) * f y) = fun y => (V' y : ℂ) * f y + V y * f' y :=
    funext fun x => (h x).deriv
  rw [kinetic, kinetic, e1, e2, h2.deriv, (df' x).deriv]; ring

/-- **A constant force.** For `V(x) = -F₀ x`, `[p, V] f = iħ F₀ f`. Since `p` commutes with `T`, this
is `[p, H]`. -/
theorem comm_momentum_potential (F₀ : ℝ) (df : ∀ x, HasDerivAt f (f' x) x) (x : ℝ) :
    momentum ħ (fun y => ((-F₀ * y : ℝ) : ℂ) * f y) x - ((-F₀ * x : ℝ) : ℂ) * momentum ħ f x =
      I * ħ * F₀ * f x := by
  have h := comm_function_momentum (ħ := ħ) (V := fun y => -F₀ * y) (V' := fun _ => -F₀)
    (fun x => by simpa using (hasDerivAt_id x).const_mul (-F₀)) df x
  push_cast at h ⊢
  linear_combination -h

/-! ## C. The mirror -/

/-- The mirror `(Πf)(x) = f(-x)`. -/
def mirror (f : ℝ → ℂ) (x : ℝ) : ℂ := f (-x)

/-- `p Π = -Π p`. -/
theorem momentum_mirror (df : ∀ x, HasDerivAt f (f' x) x) (x : ℝ) :
    momentum ħ (mirror f) x = -mirror (momentum ħ f) x := by
  have h : HasDerivAt (mirror f) (-f' (-x)) x :=
    ((df (-x)).scomp x (hasDerivAt_neg x)).congr_deriv (by simp)
  rw [momentum, mirror, momentum, h.deriv, (df (-x)).deriv]; ring

/-- **A shared eigenvector without commuting.** The constant wave is an eigenvector of the mirror
(value 1) and of the momentum (value 0), but the two do not commute: on `f(x) = x` they give
opposite results. -/
theorem mirror_momentum (hħ : ħ ≠ 0) :
    mirror (fun _ => 1) = (fun _ => (1 : ℂ)) ∧ momentum ħ (fun _ => 1) = (fun _ => (0 : ℂ)) ∧
      momentum ħ (mirror fun x => (x : ℂ)) 0 ≠ mirror (momentum ħ fun x => (x : ℂ)) 0 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := fun x =>
    ofRealCLM.hasDerivAt (x := x)
  refine ⟨rfl, funext fun x => by simp [momentum], ?_⟩
  rw [momentum_mirror hd]
  have h : mirror (momentum ħ fun x => (x : ℂ)) 0 = -(I * ħ) := by
    rw [mirror, momentum, (hd _).deriv, mul_one]
  rw [h, neg_neg]
  intro h1
  have h2 : I * (ħ : ℂ) = 0 := by linear_combination h1 / 2
  exact mul_ne_zero I_ne_zero (by exact_mod_cast hħ) h2

/-! ## D. A plane wave on a closed interval -/

/-- **Where `iħ` comes from.** For `φ = e^{ikx}` on `[0, D]`, `x φ` leaves the periodic waves, so
`p` is not symmetric on it. The end term `∫ φ* p(xφ) - ∫ (pφ)* xφ = -iħD` is minus the whole
commutator average `∫ φ* [x, p] φ = iħD`, while `∫ φ* x pφ` and `∫ (pφ)* xφ` are equal. -/
theorem planeWave_end_term (ħ k D : ℝ) :
    let φ : ℝ → ℂ := fun x => exp ((k * x : ℝ) * I)
    let xφ : ℝ → ℂ := fun x => x * φ x
    (∀ x, momentum ħ φ x = ħ * k * φ x) ∧
    (∫ x in (0 : ℝ)..D, conj (φ x) * (x * momentum ħ φ x)) =
      (∫ x in (0 : ℝ)..D, conj (momentum ħ φ x) * xφ x) ∧
    (∫ x in (0 : ℝ)..D, conj (φ x) * momentum ħ xφ x) -
      (∫ x in (0 : ℝ)..D, conj (momentum ħ φ x) * xφ x) = -(I * ħ * D) ∧
    (∫ x in (0 : ℝ)..D, conj (φ x) * (x * momentum ħ φ x - momentum ħ xφ x)) = I * ħ * D := by
  intro φ xφ
  have dφ : ∀ x, HasDerivAt φ (k * I * φ x) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => ((k * x : ℝ) : ℂ) * I) (k * I) x := by
      have : HasDerivAt (fun x : ℝ => k * x) k x := by simpa using (hasDerivAt_id x).const_mul k
      exact this.ofReal_comp.mul_const I
    exact h1.cexp.congr_deriv (by simp only [φ]; ring)
  have hp : ∀ x, momentum ħ φ x = ħ * k * φ x := fun x => by
    rw [momentum, (dφ x).deriv]; linear_combination (-(ħ : ℂ) * k * φ x) * I_sq
  have dxφ : ∀ x, HasDerivAt xφ (φ x + x * (k * I * φ x)) x := fun x =>
    ((ofRealCLM.hasDerivAt (x := x)).mul (dφ x)).congr_deriv (by simp)
  have hpx : ∀ x, momentum ħ xφ x = -(I * ħ) * φ x + x * (ħ * k * φ x) := fun x => by
    rw [momentum, (dxφ x).deriv]; linear_combination (-(ħ : ℂ) * k * x * φ x) * I_sq
  have hn : ∀ x, conj (φ x) * φ x = 1 := fun x => by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]; simp
  have e1 : ∀ x : ℝ, conj (φ x) * (x * momentum ħ φ x) = ((ħ * k * x : ℝ) : ℂ) := fun x => by
    rw [hp]; push_cast; linear_combination ((ħ : ℂ) * k * x) * hn x
  have e2 : ∀ x : ℝ, conj (momentum ħ φ x) * xφ x = ((ħ * k * x : ℝ) : ℂ) := fun x => by
    rw [hp]; simp only [map_mul, conj_ofReal, xφ]; push_cast
    linear_combination ((ħ : ℂ) * k * x) * hn x
  have e3 : ∀ x : ℝ, conj (φ x) * momentum ħ xφ x = -(I * ħ) + ((ħ * k * x : ℝ) : ℂ) :=
    fun x => by rw [hpx]; push_cast; linear_combination (-(I * ħ) + (ħ : ℂ) * k * x) * hn x
  have e4 : ∀ x : ℝ, conj (φ x) * (x * momentum ħ φ x - momentum ħ xφ x) = I * ħ := fun x => by
    rw [mul_sub, e1, e3]; ring
  have ci : IntervalIntegrable (fun x : ℝ => ((ħ * k * x : ℝ) : ℂ)) MeasureTheory.volume 0 D :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  refine ⟨hp, ?_, ?_, ?_⟩
  · simp_rw [e1, e2]
  · simp_rw [e2, e3]
    rw [intervalIntegral.integral_add intervalIntegrable_const ci]
    simp; ring
  · simp_rw [e4]; simp; ring

/-! ## E. Exchange, and an example -/

/-- **Exchange of two coordinates.** Let `u(x,y) = g(x)h(y)` and let the exchange swap `x` and `y`.
Then `(u ± u∘swap)/√2` are eigenstates with values `±1`. -/
theorem exchange_pair (g h : ℝ → ℂ) (s : ℂ) :
    let u : ℝ × ℝ → ℂ := fun p => g p.1 * h p.2
    (∀ p : ℝ × ℝ, s * (u p.swap + u p.swap.swap) = 1 * (s * (u p + u p.swap))) ∧
      ∀ p : ℝ × ℝ, s * (u p.swap - u p.swap.swap) = -1 * (s * (u p - u p.swap)) := by
  intro u
  constructor <;> intro p <;> rw [Prod.swap_swap] <;> ring

/-- For real weights `a`, `b` on `u` and its exchange (two orthonormal states) the value `+1` has
probability `(a+b)²/2`; for `0.8` and `0.6` it is `0.98`. -/
example : ((0.8 : ℝ) + 0.6) ^ 2 / 2 = 0.98 := by norm_num

open Matrix in
/-- **A shared basis.** `A = diag(1, 1, -1)` and `B`, which exchanges the first two states and
leaves the third, commute. `(1, 1, 0)`, `(1, -1, 0)` and `(0, 0, 1)` are eigenvectors of both, with
the pairs of values `(1, 1)`, `(1, -1)` and `(-1, 1)`, which tell the three apart. -/
theorem example_matrices :
    let A : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 1, 0; 0, 0, -1]
    let B : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
    A * B = B * A ∧
    (A *ᵥ ![1, 1, 0] = ![1, 1, 0] ∧ B *ᵥ ![1, 1, 0] = ![1, 1, 0]) ∧
    (A *ᵥ ![1, -1, 0] = ![1, -1, 0] ∧ B *ᵥ ![1, -1, 0] = -![1, -1, 0]) ∧
    (A *ᵥ ![0, 0, 1] = -![0, 0, 1] ∧ B *ᵥ ![0, 0, 1] = ![0, 0, 1]) := by
  intro A B
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_three]
  all_goals
    ext i; fin_cases i <;> simp [A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

end PhyslibQuantumMechanics.Commutators
